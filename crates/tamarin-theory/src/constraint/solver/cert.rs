//! Proof-certificate export: the log of solver events that a constraint
//! system carries while a found proof is replayed for export, and the
//! writer of the certificate files.
//!
//! The log is `None` on every system unless an export is running, so the
//! prover's behaviour without the option is unchanged.  It takes no part in
//! the equality, ordering or hashing of systems.  Events are immutable JSON
//! values in the names the system had when they were recorded; the renaming
//! at the end of a proof step is itself an event (`rename`).
//!
//! # Format
//!
//! The files are certificate format version 7, specified in
//! `docs/certificate-format.md` (at the root of this repository), which is
//! the reference for every event, record and witness this module and the
//! solver write; it cites, for each, the Tamarin (Haskell) function whose
//! step it records and the function here that writes it.  In short:
//!
//! - a lemma file `<Theory>.<lemma>.json`: `{"version": 7, "backend",
//!   "theory", "lemma", "theoryFile", "rules", "sources", "logs", "proof",
//!   "prunedOther"}` (or `"fragment": false` and `reasons`), where `rules`
//!   and `sources` are digests of records of the theory file and every
//!   `log` is an index into `logs`;
//! - a theory file `<Theory>.theory.jsonl` shared by the theory's lemma
//!   files: a header `{"theory", "version": 7}`, then records
//!   `{"digest": "sha256:..", "rules": ..}` / `{"digest", "source": ..}`,
//!   each digest the SHA-256 of the record's text as written
//!   ([`store_theory_records`]);
//! - logs as a tree (a log may start with a range of an earlier one,
//!   [`LogTable`]); `subst` events as changes of the domain of the equation
//!   store's substitution ([`CertLog::subst_applied`]); fields no consumer
//!   needs are not written ([`shape`]).
//!
//! `tools/cert/validate.py` checks a certificate against the specification
//! (independently of this exporter).

use std::collections::{BTreeMap, HashMap};
use std::sync::{Arc, Mutex, OnceLock};

use serde_json::{json, Value};
use tamarin_term::function_symbols::{AcSym, FunSym};
use tamarin_term::lterm::{BVar, LNTerm, LSort, LVar, Name, NameTag};
use tamarin_term::term::Term;
use tamarin_term::vterm::Lit;

use crate::atom::{Atom, ProtoAtom};
use crate::constraint::constraints::{Goal, NodeConc, NodeId, NodePrem, Reason};
use crate::fact::{fact_tag_name, Fact, LNFact};
use crate::formula::BLNTerm;
use crate::guarded::Guarded;
use crate::rule::{IntrRuleACInfo, ProtoRuleName, RuleACInst, RuleInfo};

/// The version of the certificate format this module writes.
pub const CERT_FORMAT_VERSION: u32 = 7;

/// The application of a case of a precomputed source: the log of the
/// refined case continues the case's log (`base` events) with the events of
/// the application.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SourceApp {
    /// The source: its number in the session's table
    /// ([`CertSession::source_id`]).
    pub src: usize,
    /// The case: its place in the source's list of cases.
    pub case: usize,
    /// The number of events of the case's log.
    pub base: usize,
}

/// A branch that the solver dropped: why, and its log up to that point.
#[derive(Debug, Clone)]
pub struct Pruned {
    pub why: String,
    pub log: Events,
    /// Further fields of the entry: `method` and `unsupported` of the
    /// contradiction that refutes the branch.
    pub extra: Vec<(&'static str, Arc<Value>)>,
    /// The application of a source case whose refinement dropped the branch
    /// (the log is that of the refined case).
    pub app: Option<SourceApp>,
}

/// A single occurrence in a log. The outer pointer identifies a shared
/// prefix of two branches (see `LogTable`). The inner pointer shares
/// repeated JSON text even for unrelated branches.
pub type Event = Arc<Arc<str>>;

fn event_text(ev: &Value) -> Event {
    Arc::new(Arc::from(ev.to_string()))
}

fn event_value(ev: &str) -> Value {
    serde_json::from_str(ev).expect("an event is JSON text")
}

/// A list of events that shares its beginning with its copies: a system is
/// copied at every case distinction, and a dropped branch keeps its log.
#[derive(Debug, Clone, Default)]
pub struct Events {
    /// All but the last few events, newest block first.
    blocks: Option<Arc<EventBlock>>,
    last: Vec<Event>,
    /// The number of events.
    len: usize,
}

#[derive(Debug)]
struct EventBlock {
    before: Option<Arc<EventBlock>>,
    events: Vec<Event>,
}

impl Drop for EventBlock {
    /// Not recursive: a log has many blocks.
    fn drop(&mut self) {
        let mut next = self.before.take();
        while let Some(block) = next {
            match Arc::try_unwrap(block) {
                Ok(mut block) => next = block.before.take(),
                Err(_) => break,
            }
        }
    }
}

/// The blocks of logs that a walk has visited, by address.
#[derive(Default)]
struct SeenBlocks(#[allow(clippy::disallowed_types)] std::collections::HashSet<usize>);

impl Events {
    /// The events a copy has to copy, at most.
    const BLOCK: usize = 32;

    fn push(&mut self, ev: Event) {
        self.len += 1;
        self.last.push(ev);
        if self.last.len() >= Self::BLOCK {
            let events = std::mem::take(&mut self.last);
            self.blocks = Some(Arc::new(EventBlock {
                before: self.blocks.take(),
                events,
            }));
        }
    }

    /// The number of events.
    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The blocks, oldest first.
    fn block_list(&self) -> Vec<&EventBlock> {
        let mut blocks = Vec::new();
        let mut next = self.blocks.as_deref();
        while let Some(block) = next {
            blocks.push(block);
            next = block.before.as_deref();
        }
        blocks.reverse();
        blocks
    }

    /// The events in order.
    pub fn iter(&self) -> impl Iterator<Item = &Event> {
        self.block_list()
            .into_iter()
            .flat_map(|block| block.events.iter())
            .chain(self.last.iter())
    }

    /// The events of the blocks that `seen` does not have yet, in no
    /// particular order, for a walk that needs each event once.
    fn unseen(&self, seen: &mut SeenBlocks) -> Vec<&Event> {
        let mut events: Vec<&Event> = self.last.iter().collect();
        let mut next = self.blocks.as_ref();
        while let Some(block) = next {
            // a block that was seen was seen with all before it
            if !seen.0.insert(Arc::as_ptr(block) as usize) {
                break;
            }
            events.extend(block.events.iter());
            next = block.before.as_ref();
        }
        events
    }

    /// What tells this list from every other one that is alive.
    fn identity(&self) -> (usize, Vec<usize>) {
        (
            self.blocks.as_ref().map_or(0, |b| Arc::as_ptr(b) as usize),
            self.last
                .iter()
                .map(|e| Arc::as_ptr(e) as *const u8 as usize)
                .collect(),
        )
    }
}

/// Where dropped branches are recorded.
#[derive(Debug, Default)]
pub struct CertSink {
    /// Only unsnapshotted source precomputation uses dead-chain markers.
    compact_chains: bool,
    pruned: Mutex<Vec<Pruned>>,
    /// Intern only within a recording pass. Branches often repeat the
    /// same node, unification problem or explanation of a failed step.
    texts: Mutex<tamarin_utils::FastSet<Arc<str>>>,
    /// Keep structured witnesses intact. Re-parsing their text can fail
    /// for deeply nested terms at the JSON parser's recursion limit.
    extras: Mutex<tamarin_utils::FastSet<Arc<Value>>>,
    /// Branches recorded elsewhere and shared (a source's cases that do not
    /// fit a goal, kept with the memoised refinement), each list once.
    shared: Mutex<Vec<Arc<[Pruned]>>>,
    /// The sources (by their numbers in the session's table) that the logs
    /// with this sink applied, each once: a source whose cases all vanish
    /// leaves no `source` event.
    used: Mutex<Vec<usize>>,
    /// The sources applied since [`CertSink::take_applied`] was last called,
    /// in order: a proof step reads the source it applied here.
    applied: Mutex<Vec<usize>>,
    /// The lists of branches added with [`CertSink::extend_shared`] since
    /// [`CertSink::take_applied`] was last called: a proof step reads here
    /// the cases of the source it applied that do not fit.
    applied_lists: Mutex<Vec<Arc<[Pruned]>>>,
}

impl CertSink {
    pub fn new() -> Arc<Self> {
        Arc::new(Self::default())
    }

    pub(super) fn for_source(snapshots: bool) -> Arc<Self> {
        Arc::new(Self {
            compact_chains: !snapshots,
            ..Self::default()
        })
    }

    fn intern(&self, text: String) -> Arc<str> {
        let mut texts = self.texts.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(have) = texts.get(text.as_str()) {
            return have.clone();
        }
        let event: Arc<str> = Arc::from(text);
        texts.insert(event.clone());
        event
    }

    fn intern_extra(&self, value: Value) -> Arc<Value> {
        let mut extras = self.extras.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(have) = extras.get(&value) {
            return have.clone();
        }
        let extra = Arc::new(value);
        extras.insert(extra.clone());
        extra
    }

    fn push(&self, p: Pruned) {
        self.pruned
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .push(p);
    }

    /// Add a list of branches recorded elsewhere, unless it is there.  A
    /// source is applied many times in a proof, and its list is long.
    pub fn extend_shared(&self, pruned: &Arc<[Pruned]>) {
        if pruned.is_empty() {
            return;
        }
        let mut shared = self.shared.lock().unwrap_or_else(|e| e.into_inner());
        if !shared.iter().any(|have| Arc::ptr_eq(have, pruned)) {
            shared.push(pruned.clone());
        }
        self.applied_lists
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .push(pruned.clone());
    }

    /// Record that a log with this sink applied source `src`.
    pub fn note_source(&self, src: usize) {
        let mut used = self.used.lock().unwrap_or_else(|e| e.into_inner());
        if !used.contains(&src) {
            used.push(src);
        }
        self.applied
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .push(src);
    }

    /// Take the sources applied since the last call, leaving none.
    pub fn take_applied(&self) -> Vec<usize> {
        std::mem::take(&mut *self.applied_lists.lock().unwrap_or_else(|e| e.into_inner()));
        std::mem::take(&mut *self.applied.lock().unwrap_or_else(|e| e.into_inner()))
    }

    /// [`take_applied`](Self::take_applied), with the lists of the cases
    /// that do not fit, each named by its address (see [`drain_lists`]).
    ///
    /// [`drain_lists`]: Self::drain_lists
    pub fn take_applied_with_unfit(&self) -> (Vec<usize>, Vec<usize>) {
        let lists =
            std::mem::take(&mut *self.applied_lists.lock().unwrap_or_else(|e| e.into_inner()));
        let mut ptrs: Vec<usize> = lists
            .iter()
            .map(|l| Arc::as_ptr(l) as *const Pruned as usize)
            .collect();
        ptrs.sort_unstable();
        ptrs.dedup();
        (self.take_applied(), ptrs)
    }

    /// Take the recorded branches, leaving the sink empty.
    pub fn drain(&self) -> Vec<Pruned> {
        self.drain_lists().0
    }

    /// [`drain`](Self::drain), with the place in it of each shared list
    /// (by the list's address, which the sink kept alive until now): its
    /// first index and its length.
    pub fn drain_lists(&self) -> (Vec<Pruned>, BTreeMap<usize, (usize, usize)>) {
        let mut all = std::mem::take(&mut *self.pruned.lock().unwrap_or_else(|e| e.into_inner()));
        let shared = std::mem::take(&mut *self.shared.lock().unwrap_or_else(|e| e.into_inner()));
        let mut places = BTreeMap::new();
        for list in &shared {
            places.insert(
                Arc::as_ptr(list) as *const Pruned as usize,
                (all.len(), list.len()),
            );
            all.extend(list.iter().cloned());
        }
        (all, places)
    }

    /// Take the recorded sources, leaving none.
    pub fn drain_sources(&self) -> Vec<usize> {
        std::mem::take(&mut *self.used.lock().unwrap_or_else(|e| e.into_inner()))
    }
}

/// A chain candidate can fail to unify immediately after insertion of a
/// single edge. The checker tries every direct edge and every destructor
/// from the chain goal itself. Recognize only this suffix, before JSON
/// serialization. Any other event (including store splits or simplification)
/// cancels the candidate and keeps its entire log.
#[derive(Clone, Copy, Debug)]
enum ChainStage {
    Goal,
    Destructor,
    Connecting,
    Edge,
    NoUnifier,
}

impl ChainStage {
    fn advance(self, ev: &Value) -> Option<Self> {
        use ChainStage::*;
        match (self, ev.get("ev")?.as_str()?) {
            (Goal, "node") if ev.get("variants")?.as_bool() == Some(false) => Some(Destructor),
            (Destructor, "exploitKU" | "requiresKU" | "less") => Some(Destructor),
            (Goal, "chainDirect") | (Destructor, "chainExt") => Some(Connecting),
            (Connecting, "edges") if ev.get("edges")?.as_array()?.len() == 1 => Some(Edge),
            (Edge, "eqs")
                if ev.get("dead")?.as_bool() == Some(true)
                    && ev.get("reason")?.as_str() == Some("noUnifier")
                    && ev.get("unifiers")?.as_array()?.is_empty()
                    && ev.get("later").is_none()
                    && ev.get("k").is_none() =>
            {
                Some(NoUnifier)
            }
            _ => None,
        }
    }
}

/// The event log of one constraint system.
#[derive(Debug, Clone)]
pub struct CertLog {
    events: Events,
    /// Stage and actual shared prefix through the chain's `solveGoal`.
    chain: Option<(ChainStage, Arc<Events>)>,
    sink: Option<Arc<CertSink>>,
    /// Where the cases of a source that do not fit the goal it is applied to
    /// are recorded (the certificate's `prunedOther`); `sink` when `None`.
    other: Option<Arc<CertSink>>,
    /// The branch was already recorded as dropped.
    dead: bool,
    /// The pending disjunctions of the equation store as last recorded
    /// (`eqDisj`); none recorded means none pending.
    disj: Option<Arc<str>>,
    cached_conj: Arc<Vec<crate::tools::equation_store::EqDisj>>,
    /// The substitution of the last `subst` event.
    subst: Option<Arc<crate::tools::equation_store::LNSubst>>,
    /// The domain of the substitution as the `subst` events of this log
    /// state it (the base of the next one's `add` and `del`).
    subst_dom: Arc<std::collections::BTreeSet<LVar>>,
    /// An event of this log (since its last `reset`) holds a term with a
    /// built-in AC or C symbol: a certificate with this log is outside the
    /// fragment, and the log records no detail of the equation store.
    outside: bool,
    /// This is the log of a source case being applied: the case and where
    /// its own log ends.
    app: Option<SourceApp>,
    /// The formula `false` entered the formula store: the event that put it
    /// there and the one before it (the witness of `FormulasFalse`).
    false_formula: Option<Value>,
    /// The ids of the nodes being merged (`nodeMerge`) while their rule
    /// equations are posed.
    merging: Option<Vec<LVar>>,
    /// Each merge whose rule equations were left to a split: the merged
    /// ids and the id of the disjunction (for `staleGoal`).
    merges: Vec<(Vec<LVar>, i64)>,
    /// The ground (`why`, `witness`) of the formula about to be inserted,
    /// for its formula event.
    ground: Option<Value>,
    /// An equation between rule instances or facts of different shapes
    /// refuted the branch (the `clash` of its entry).
    clash: Option<Value>,
    /// The last listing of each disjunction of the store, under the names
    /// of the variables since (for `from` of `eqDisj`).
    listed: Arc<BTreeMap<i64, Arc<Listing>>>,
    /// The listings of the disjunctions of a source case being applied,
    /// under the names of the live system, until `disjImport` gives them
    /// their ids.
    imports: Arc<BTreeMap<i64, Arc<Listing>>>,
}

/// An alternative of a disjunction as its bindings (the key and the term,
/// as JSON text), sorted.
type Alt = Vec<(String, String)>;

/// The alternatives of a disjunction in the order of a listing.
type Listing = Vec<Alt>;

/// The alternative that the JSON substitution `s` writes.
fn alt_of(s: &Value) -> Option<Alt> {
    let mut alt = s
        .as_array()?
        .iter()
        .map(|b| Some((b.get("v")?.to_string(), b.get("t")?.to_string())))
        .collect::<Option<Alt>>()?;
    alt.sort();
    Some(alt)
}

/// The listing that the JSON list of substitutions `l` writes.
fn listing_of(l: &Value) -> Option<Listing> {
    l.as_array()?.iter().map(alt_of).collect()
}

/// `listing` with the keys of its alternatives renamed by `map` (variable
/// JSON texts): the solver renames the domain of an alternative and keeps
/// its range (local variables) as it is.
fn rename_listing(listing: &Listing, map: &HashMap<String, String>) -> Listing {
    listing
        .iter()
        .map(|alt| {
            let mut alt: Alt = alt
                .iter()
                .map(|(v, t)| (map.get(v).cloned().unwrap_or_else(|| v.clone()), t.clone()))
                .collect();
            alt.sort();
            alt
        })
        .collect()
}

impl CertLog {
    pub fn new(sink: Option<Arc<CertSink>>) -> Self {
        CertLog {
            events: Events::default(),
            chain: None,
            sink,
            other: None,
            dead: false,
            disj: None,
            cached_conj: Default::default(),
            subst: None,
            subst_dom: Arc::default(),
            outside: false,
            app: None,
            false_formula: None,
            merging: None,
            merges: Vec::new(),
            ground: None,
            clash: None,
            listed: Arc::default(),
            imports: Arc::default(),
        }
    }

    /// Keep the listings of disjunctions that the event `ev` gives (`eqSimp`,
    /// `node` with `variantsId`, `eqs` with `later`, `disjImport`), and
    /// rename them by a `rename`.  `eqDisj` is kept by [`sync_disj`].
    fn note_listing(&mut self, ev: &Value) {
        match ev.get("ev").and_then(Value::as_str) {
            Some("eqSimp") => {
                let Some(id) = ev.get("id").and_then(Value::as_i64) else {
                    return;
                };
                let listing = match ev.get("removed") {
                    Some(Value::Bool(true)) => None,
                    _ => ev.get("substs").and_then(listing_of),
                };
                let listed = Arc::make_mut(&mut self.listed);
                match listing {
                    Some(l) => listed.insert(id, Arc::new(l)),
                    None => listed.remove(&id),
                };
            }
            Some("node") => {
                if let (Some(id), Some(l)) = (
                    ev.get("variantsId").and_then(Value::as_i64),
                    ev.get("variantSubsts").and_then(listing_of),
                ) {
                    Arc::make_mut(&mut self.listed).insert(id, Arc::new(l));
                }
            }
            Some("eqs") => {
                if let (Some(id), Some(l)) = (
                    ev.get("later").and_then(Value::as_i64),
                    ev.get("unifiers").and_then(listing_of),
                ) {
                    Arc::make_mut(&mut self.listed).insert(id, Arc::new(l));
                }
            }
            Some("disjImport") => {
                let imports = std::mem::take(&mut self.imports);
                for pair in ev
                    .get("ids")
                    .and_then(Value::as_array)
                    .into_iter()
                    .flatten()
                {
                    let (Some(case_id), Some(id)) = (
                        pair.get(0).and_then(Value::as_i64),
                        pair.get(1).and_then(Value::as_i64),
                    ) else {
                        continue;
                    };
                    if let Some(l) = imports.get(&case_id) {
                        Arc::make_mut(&mut self.listed).insert(id, l.clone());
                    }
                }
            }
            Some("rename") => {
                let map: HashMap<String, String> = ev
                    .get("map")
                    .and_then(Value::as_array)
                    .into_iter()
                    .flatten()
                    .filter_map(|p| Some((p.get(0)?.to_string(), p.get(1)?.to_string())))
                    .collect();
                if map.is_empty() || self.listed.is_empty() {
                    return;
                }
                for l in Arc::make_mut(&mut self.listed).values_mut() {
                    *l = Arc::new(rename_listing(l, &map));
                }
            }
            _ => {}
        }
    }

    /// The source case whose log is `case` is applied to this system under
    /// the renaming `inst`: the listings of its disjunctions, renamed, wait
    /// for the ids that `disjImport` gives them.
    pub fn stage_import(&mut self, case: &CertLog, inst: &[(LVar, LVar)]) {
        let map: HashMap<String, String> = inst
            .iter()
            .map(|(a, b)| (var(a).to_string(), var(b).to_string()))
            .collect();
        self.imports = Arc::new(
            case.listed
                .iter()
                .map(|(id, l)| (*id, Arc::new(rename_listing(l, &map))))
                .collect(),
        );
    }

    /// The ground of the next formula inserted (`{"why", "witness"}`): its
    /// formula event gets these keys.
    pub fn set_ground(&mut self, ground: Option<Value>) {
        self.ground = ground;
    }

    /// An equation between two rule instances or two facts whose shapes
    /// differ (`{"rules": [l, r]}` or `{"facts": [l, r]}`) refutes the
    /// branch: its dropped entry gets it as `clash`.
    pub fn note_clash(&mut self, clash: Value) {
        if self.clash.is_none() {
            self.clash = Some(clash);
        }
    }

    /// Take the ground [`set_ground`](Self::set_ground) left.
    pub fn take_ground(&mut self) -> Option<Value> {
        self.ground.take()
    }

    /// Nodes `ids` are merged (`None`: the merge's rule equations are posed).
    pub fn set_merging(&mut self, ids: Option<Vec<LVar>>) {
        self.merging = ids;
    }

    /// The rule equations being posed are left to disjunction `id`: noted
    /// with the merge, if one is going on.
    pub fn note_later(&mut self, id: i64) {
        if let Some(ids) = &self.merging {
            self.merges.push((ids.clone(), id));
        }
    }

    /// The merges whose rule equations were left to a split (see
    /// [`note_later`]), oldest first.
    pub fn merges(&self) -> &[(Vec<LVar>, i64)] {
        &self.merges
    }

    pub fn with_other(mut self, other: Arc<CertSink>) -> Self {
        self.other = Some(other);
        self
    }

    /// The sink for source cases that do not fit a goal of this system.
    pub fn other_sink(&self) -> Option<Arc<CertSink>> {
        self.other.clone().or_else(|| self.sink.clone())
    }

    /// Called immediately after recording a chain goal, before any of
    /// its candidates. Clones of this system share that exact prefix.
    pub(super) fn begin_chain(&mut self) {
        if self.app.is_none() && self.sink.as_ref().is_some_and(|s| s.compact_chains) {
            self.chain = Some((ChainStage::Goal, Arc::new(self.events.clone())));
        }
    }

    pub fn push(&mut self, mut ev: Value) {
        if let Some((stage, prefix)) = self.chain.take() {
            self.chain = stage.advance(&ev).map(|next| (next, prefix));
        }
        self.note_listing(&ev);
        shape(&mut ev);
        let text = match &self.sink {
            Some(sink) => Arc::new(sink.intern(ev.to_string())),
            None => event_text(&ev),
        };
        // as `collect_outside` reads a term: `"k"` is the kind of its symbol
        if !self.outside && outside_builtin_in(&text) {
            self.outside = true;
        }
        self.events.push(text);
    }

    /// Whether the log records the simplification of the equation store
    /// (`eqSimp`, `eqDisj`, the reason of a dead branch): not once it holds
    /// an unsupported built-in AC or C symbol, whose disjunctions are large and whose
    /// certificate has no proof.
    pub fn store_detail(&self) -> bool {
        !self.outside
    }

    /// Note that the event just logged put the formula `false` into the
    /// formula store (kept until the branch ends, across steps).
    pub fn note_false_formula(&mut self) {
        let events: Vec<&Event> = self.events.iter().collect();
        let at = |k: usize| {
            events
                .len()
                .checked_sub(k)
                .and_then(|i| events.get(i))
                .map(|e| event_value(e))
                .unwrap_or(Value::Null)
        };
        self.false_formula = Some(json!({"inserted": at(1), "after": at(2)}));
    }

    /// The witness of `FormulasFalse` (see [`note_false_formula`]).
    pub fn false_formula(&self) -> Option<&Value> {
        self.false_formula.as_ref()
    }

    /// The events so far.
    pub fn events(&self) -> &Events {
        &self.events
    }

    /// Start the log of a new proof step.
    pub fn reset(&mut self, step: u64) {
        self.events = Events::default();
        self.chain = None;
        self.restart_deltas();
        self.events
            .push(event_text(&json!({"ev": "step", "id": step})));
        self.dead = false;
        self.outside = false;
        self.app = None;
    }

    /// Unchanged disjunctions share their substitutions across copies of
    /// the store. Compare them before constructing the JSON snapshot.
    pub fn sync_store(&mut self, store: &crate::tools::equation_store::EquationStore) {
        if self.cached_conj.as_ref() == &store.conj {
            return;
        }
        self.cached_conj = Arc::new(store.conj.clone());
        self.sync_disj(disjunctions(store));
    }

    /// Record the pending disjunctions of the equation store (`conj`, from
    /// [`disjunctions`]) if they are not the ones recorded last.
    /// An entry of a disjunction listed before gets `from`: for each
    /// alternative, its index in the last listing of the disjunction (`null`
    /// if it has none there, which the solver rules out).
    pub fn sync_disj(&mut self, mut conj: Value) {
        let text = conj.to_string();
        if self.disj.as_deref().unwrap_or("[]") == text {
            return;
        }
        self.disj = Some(Arc::from(text));
        let mut listed = BTreeMap::new();
        for entry in conj.as_array_mut().into_iter().flatten() {
            let (Some(id), Some(now)) = (
                entry.get("id").and_then(Value::as_i64),
                entry.get("substs").and_then(listing_of),
            ) else {
                continue;
            };
            if let Some(before) = self.listed.get(&id) {
                entry["from"] = now
                    .iter()
                    .map(|alt| json!(before.iter().position(|b| b == alt)))
                    .collect::<Vec<_>>()
                    .into();
            }
            listed.insert(id, Arc::new(now));
        }
        // the snapshot lists every pending disjunction
        self.listed = Arc::new(listed);
        self.push(json!({"ev": "eqDisj", "conj": conj}));
    }

    /// Record that the substitution `s` (from [`subst`]) is applied to the
    /// system: always, or (`always` false) if it is not the one the last
    /// `subst` event listed.
    pub fn subst_applied(&mut self, s: &crate::tools::equation_store::LNSubst, always: bool) {
        if !always && self.subst.as_deref() == Some(s) {
            return;
        }
        self.subst = Some(Arc::new(s.clone()));
        let dom: std::collections::BTreeSet<LVar> = s.dom().cloned().collect();
        let add: Vec<Value> = dom.difference(&self.subst_dom).map(var).collect();
        let del: Vec<Value> = self.subst_dom.difference(&dom).map(var).collect();
        self.subst_dom = Arc::new(dom);
        let mut ev = json!({"ev": "subst"});
        if !add.is_empty() {
            ev["add"] = add.into();
        }
        if !del.is_empty() {
            ev["del"] = del.into();
        }
        self.push(ev);
    }

    /// The events written from here on are a log of their own (a proof
    /// step, an application of a source case): the `add` of the next
    /// `subst` event starts from the empty domain.
    fn restart_deltas(&mut self) {
        self.subst_dom = Arc::default();
    }

    pub fn set_sink(&mut self, sink: Option<Arc<CertSink>>) {
        self.sink = sink;
    }

    /// Mark the log as that of an application of a source case whose log
    /// is the first `base` events.
    pub fn set_app(&mut self, src: usize, case: usize, base: usize) {
        self.app = Some(SourceApp { src, case, base });
        self.restart_deltas();
    }

    /// The application of a source case that this log is the log of, and
    /// its events (after the case's log).
    pub fn app_events(&self) -> Option<(SourceApp, Vec<Value>)> {
        let app = self.app?;
        Some((
            app,
            self.events
                .iter()
                .skip(app.base)
                .map(|e| event_value(e))
                .collect(),
        ))
    }

    /// Record the branch as dropped (once).
    pub fn prune(&mut self, why: &str) {
        self.prune_with(why, Vec::new());
    }

    /// Record the branch as dropped (once), with further fields of the
    /// entry.
    pub fn prune_with(&mut self, why: &str, extra: Vec<(&'static str, Value)>) {
        if self.dead {
            return;
        }
        self.dead = true;
        let mut extra = extra;
        if let Some(clash) = &self.clash
            && !extra.iter().any(|(k, _)| *k == "clash")
        {
            extra.push(("clash", clash.clone()));
        }
        if let Some(sink) = &self.sink {
            // The source writer already deduplicates by reason and log
            // identity. Thus all such candidates at one goal share a
            // single marker, including when no candidate is live.
            let (why, events) = match &self.chain {
                Some((ChainStage::NoUnifier, prefix))
                    if sink.compact_chains
                        && self.app.is_none()
                        && why == "eqStore"
                        && extra.is_empty() =>
                {
                    ("deadChain", prefix.as_ref())
                }
                _ => (why, &self.events),
            };
            sink.push(Pruned {
                why: why.to_string(),
                log: events.clone(),
                extra: extra
                    .into_iter()
                    .map(|(k, v)| (k, sink.intern_extra(v)))
                    .collect(),
                app: self.app,
            });
        }
    }
}

/// What the export keeps with a precomputed source: which set it belongs to
/// and the branches its precomputation dropped.
#[derive(Debug)]
pub struct SourceCert {
    refined: bool,
    derivation: Option<Arc<Derivation>>,
    /// The source's number in the session's table, once it has one.
    id: OnceLock<usize>,
}

/// The branches dropped and the sources applied while a source was
/// precomputed, pass by pass.
#[derive(Debug)]
pub struct Derivation {
    before: Option<Arc<Derivation>>,
    pruned: Vec<Pruned>,
    used: Vec<usize>,
}

impl Derivation {
    /// `before` followed by what `sink` recorded (`before` itself if that
    /// is nothing).
    fn extend(before: Option<Arc<Derivation>>, sink: &CertSink) -> Option<Arc<Derivation>> {
        let pruned = sink.drain();
        let used = sink.drain_sources();
        if pruned.is_empty() && used.is_empty() {
            return before;
        }
        Some(Arc::new(Derivation {
            before,
            pruned,
            used,
        }))
    }

    /// The passes, oldest first.
    fn parts(this: &Option<Arc<Derivation>>) -> Vec<&Derivation> {
        let mut parts = Vec::new();
        let mut next = this.as_deref();
        while let Some(part) = next {
            parts.push(part);
            next = part.before.as_deref();
        }
        parts.reverse();
        parts
    }
}

impl SourceCert {
    /// The source of the first pass of a set, whose precomputation recorded
    /// into `sink`.
    pub fn initial(refined: bool, sink: &CertSink) -> Arc<Self> {
        Arc::new(SourceCert {
            refined,
            derivation: Derivation::extend(None, sink),
            id: OnceLock::new(),
        })
    }

    /// The source that a pass of the saturation computes from this one,
    /// recording into `sink`.
    pub fn next_pass(&self, sink: &CertSink) -> Arc<Self> {
        Arc::new(SourceCert {
            refined: self.refined,
            derivation: Derivation::extend(self.derivation.clone(), sink),
            id: OnceLock::new(),
        })
    }

    /// This source's derivation for a source of the given set.
    pub fn in_set(&self, refined: bool) -> Arc<Self> {
        Arc::new(SourceCert {
            refined,
            derivation: self.derivation.clone(),
            id: OnceLock::new(),
        })
    }
}

/// What the export needs for a whole prover session: the precomputed
/// sources that proofs apply.
#[derive(Debug, Default)]
pub struct CertSession {
    table: Mutex<SourceTable>,
    /// Records already flushed to the current theory file. Writers share
    /// these digests only after the referenced records are on disk.
    published: Mutex<PublishedTheory>,
    /// `--cert-snapshots`: write the system at each proof node and at the
    /// end of each source case's precomputation (debug only).
    snapshots: bool,
}

#[derive(Debug, Default)]
struct PublishedTheory {
    path: std::path::PathBuf,
    size: u64,
    rules: String,
    sources: BTreeMap<usize, String>,
}

#[derive(Debug, Default)]
struct SourceTable {
    entries: Vec<Arc<SourceEntry>>,
    /// The number of each source by what tells it from others (see
    /// [`CertSession::source_id`]).
    by_key: BTreeMap<SourceKey, usize>,
}

/// The set, the goal (as JSON text), the identities of the case logs and of
/// the derivation of a source.  The table keeps all of them alive, so the
/// addresses name them.
type SourceKey = (bool, String, Vec<(usize, Vec<usize>)>, usize);

#[derive(Debug)]
struct SourceEntry {
    goal: Value,
    refined: bool,
    cases: Vec<Events>,
    /// With snapshots: the system of each case as JSON text (see
    /// [`system_snapshot`]).
    systems: Vec<Option<String>>,
    derivation: Option<Arc<Derivation>>,
}

impl CertSession {
    pub fn new() -> Arc<Self> {
        Arc::new(CertSession::default())
    }

    /// A session whose certificates have snapshots of the systems
    /// (`--cert-snapshots`) when `snapshots`.
    pub fn with_snapshots(snapshots: bool) -> Arc<Self> {
        Arc::new(CertSession {
            snapshots,
            ..CertSession::default()
        })
    }

    /// Whether the certificates have snapshots of the systems.
    pub fn snapshots(&self) -> bool {
        self.snapshots
    }

    /// The number of a source in the session's table, which `source` events
    /// and `pruned` entries refer to: `cert` is what the export keeps with
    /// the source, `src_goal` its goal and `cases` gives the logs of its
    /// cases.  The
    /// source gets its number the first time; another source with the same
    /// goal, set, case logs and derivation gets the same.
    pub fn source_id(
        &self,
        cert: &SourceCert,
        src_goal: &Goal,
        cases: impl FnOnce() -> Vec<(Events, Option<String>)>,
    ) -> usize {
        *cert.id.get_or_init(|| {
            let (cases, systems): (Vec<Events>, Vec<Option<String>>) = cases().into_iter().unzip();
            let goal = goal(src_goal);
            let key: SourceKey = (
                cert.refined,
                goal.to_string(),
                cases.iter().map(Events::identity).collect(),
                cert.derivation
                    .as_ref()
                    .map_or(0, |d| Arc::as_ptr(d) as usize),
            );
            let mut table = self.table.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(k) = table.by_key.get(&key) {
                return *k;
            }
            let k = table.entries.len();
            table.entries.push(Arc::new(SourceEntry {
                goal,
                refined: cert.refined,
                cases,
                systems,
                derivation: cert.derivation.clone(),
            }));
            table.by_key.insert(key, k);
            k
        })
    }

    fn entries(&self) -> Vec<Arc<SourceEntry>> {
        self.table
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .entries
            .clone()
    }
}

/// What the export of a source case's refinement needs: where the cases
/// that do not fit go, and the source's number.
#[derive(Debug, Clone)]
pub struct RefineCert {
    pub unfit: Arc<CertSink>,
    pub src: usize,
}

/// The reference to source `src` (of the session's table) in an event or
/// entry; the file writer puts the source's number in the file in its
/// place.
pub fn source_ref(src: usize) -> Value {
    json!({ SRC_REF: src })
}

/// The key of a reference to a source.
const SRC_REF: &str = "$src";

// ---------------------------------------------------------------------------
// Encoders
// ---------------------------------------------------------------------------

pub fn sort_str(s: LSort) -> &'static str {
    match s {
        LSort::Msg => "msg",
        LSort::Fresh => "fresh",
        LSort::Pub => "pub",
        LSort::Node => "node",
        LSort::Nat => "nat",
    }
}

/// The built-in AC and C symbols with a checked deduction in Lean.
const DH_MULT: &str = "Mult";
const BP_EMAP: &str = "EMap";

/// Match the exclusions of `collect_outside` while the branch is being
/// built. The checker needs the equation-store trace for pairings too.
/// In a serialized term the key "f" immediately precedes the key "k".
fn outside_builtin_in(text: &str) -> bool {
    text.matches("\"k\":\"c-builtin\"").count()
        > text.matches("\"f\":\"EMap\",\"k\":\"c-builtin\"").count()
        || text.matches("\"k\":\"ac-builtin\"").count()
            > text.matches("\"f\":\"Mult\",\"k\":\"ac-builtin\"").count()
}

/// An event as format 7 writes it: without what the record of the solver
/// keeps for itself (`note_listing`, the reason of a dead branch) and no
/// consumer needs, and without the witnesses a consumer recomputes from the
/// system (the order paths of `less`, the valuation of `evalAtoms`).
fn shape(ev: &mut Value) {
    let Some(m) = ev.as_object_mut() else { return };
    let remove = |m: &mut serde_json::Map<String, Value>, keys: &[&str]| {
        for k in keys {
            m.remove(*k);
        }
    };
    match m.get("ev").and_then(Value::as_str).unwrap_or_default() {
        "eqSimp" => remove(m, &["substs", "removed"]),
        "eqDisj" => {
            if let Some(Value::Array(cs)) = m.get_mut("conj") {
                for c in cs.iter_mut().filter_map(Value::as_object_mut) {
                    c.remove("substs");
                }
            }
        }
        "eqs" => remove(m, &["residual", "subst"]),
        "node" => remove(m, &["variants"]),
        "fatom" | "fall" => {
            if let Some(Value::Object(w)) = m.get_mut("witness") {
                for k in ["first", "leaf", "pos", "terms"] {
                    w.remove(k);
                }
            }
        }
        "evalAtoms" => {
            // whether an atom was decided by the last node (R4, R5)
            let by_last = m
                .get("valuation")
                .and_then(Value::as_array)
                .is_some_and(|vs| {
                    vs.iter().any(|v| {
                        v.pointer("/why/rule")
                            .and_then(Value::as_str)
                            .is_some_and(|r| {
                                matches!(
                                    r,
                                    "lastBefore"
                                        | "lastNonUnifiable"
                                        | "isLast"
                                        | "after"
                                        | "lastAtomNonUnifiable"
                                )
                            })
                    })
                });
            m.remove("valuation");
            if by_last {
                m.insert("byLast".into(), true.into());
            }
        }
        _ => {}
    }
}

/// Construct a JSON object by moving its children. The json! macro
/// serializes each nested Value again, copying the whole subtree at
/// each level of a term, fact, rule and event.
pub(super) fn object<const N: usize>(fields: [(&str, Value); N]) -> Value {
    Value::Object(fields.into_iter().map(|(k, v)| (k.to_owned(), v)).collect())
}

pub fn var(v: &LVar) -> Value {
    json!({"n": v.name, "i": v.idx, "s": sort_str(v.sort)})
}

fn fun_sym(f: &FunSym) -> (String, &'static str) {
    match f {
        FunSym::NoEq(s) => (String::from_utf8_lossy(s.name).into_owned(), "free"),
        // An AC symbol without rewrite rules: one the theory declares, and
        // multiset union.
        FunSym::Ac(AcSym::AcFct(s)) => (String::from_utf8_lossy(s.name).into_owned(), "ac"),
        FunSym::Ac(AcSym::Union) => ("union".to_string(), "ac-union"),
        // The built-in theories with rewrite rules, and natural numbers.
        FunSym::Ac(a) => (format!("{a:?}"), "ac-builtin"),
        FunSym::C(c) => (format!("{c:?}"), "c-builtin"),
        FunSym::List => ("list".to_string(), "list"),
    }
}

fn name(n: &Name) -> Value {
    let t = match n.tag {
        NameTag::Pub => "pub",
        NameTag::Fresh => "fresh",
        NameTag::Node => "node",
        NameTag::Nat => "nat",
        NameTag::Abbrev => "abbrev",
        NameTag::Skolem { .. } => "skolem",
    };
    json!({"c": n.id.as_str(), "t": t})
}

pub fn term(t: &LNTerm) -> Value {
    match t {
        Term::Lit(Lit::Var(v)) => object([("v", var(v))]),
        Term::Lit(Lit::Con(n)) => name(n),
        Term::App(f, args) => {
            let (n, k) = fun_sym(f);
            object([
                ("f", n.into()),
                ("k", k.into()),
                ("a", Value::Array(args.iter().map(term).collect())),
            ])
        }
    }
}

fn bterm(t: &BLNTerm) -> Value {
    match t {
        Term::Lit(Lit::Var(BVar::Bound(k))) => json!({"v": {"b": k}}),
        Term::Lit(Lit::Var(BVar::Free(v))) => object([("v", var(v))]),
        Term::Lit(Lit::Con(n)) => name(n),
        Term::App(f, args) => {
            let (n, k) = fun_sym(f);
            object([
                ("f", n.into()),
                ("k", k.into()),
                ("a", Value::Array(args.iter().map(bterm).collect())),
            ])
        }
    }
}

fn fact_with<T>(f: &Fact<T>, enc: impl Fn(&T) -> Value) -> Value {
    object([
        ("n", fact_tag_name(&f.tag).into()),
        ("p", f.is_persistent().into()),
        ("a", Value::Array(f.terms().iter().map(enc).collect())),
    ])
}

pub fn fact(f: &LNFact) -> Value {
    fact_with(f, term)
}

/// The kind and the name of a rule, as the builder's `ruleRefOf` reads them.
/// The function symbol of a construction or deconstruction rule: its stored
/// name without the leading `_` (`intruder_rules.rs`).
fn symbol_of(name: &[u8]) -> String {
    let s = String::from_utf8_lossy(name);
    s.strip_prefix('_').unwrap_or(&s).to_string()
}

fn rule_kind_name(r: &RuleACInst) -> (String, String) {
    let name = crate::constraint::solver::reduction::rule_case_name(r);
    let kind = match &r.info {
        RuleInfo::Proto(p) => match &p.name {
            ProtoRuleName::Fresh => "freshRule".to_string(),
            ProtoRuleName::Stand(_) => "proto".to_string(),
        },
        RuleInfo::Intr(i) => match i {
            // the function symbol, without the `_` of the stored rule name
            IntrRuleACInfo::ConstrRule { name, .. } => format!("constr:{}", symbol_of(name)),
            IntrRuleACInfo::DestrRule { name, .. } => format!("destr:{}", symbol_of(name)),
            IntrRuleACInfo::Coerce => "coerce".to_string(),
            IntrRuleACInfo::IRecv => "irecv".to_string(),
            IntrRuleACInfo::ISend => "isend".to_string(),
            IntrRuleACInfo::PubConstr => "pub".to_string(),
            IntrRuleACInfo::FreshConstr => "fresh".to_string(),
            other => format!("unsupported:{other:?}"),
        },
    };
    (kind, name)
}

pub fn rule(r: &RuleACInst) -> Value {
    let (kind, name) = rule_kind_name(r);
    let prems = r.premises.iter().map(fact).collect::<Vec<_>>();
    let acts = r.actions.iter().map(fact).collect::<Vec<_>>();
    let concs = r.conclusions.iter().map(fact).collect::<Vec<_>>();
    let row = dh_row(&kind, &prems, &acts, &concs);
    let mut out = object([
        ("name", name.into()),
        ("kind", kind.into()),
        ("prems", Value::Array(prems)),
        ("acts", Value::Array(acts)),
        ("concs", Value::Array(concs)),
    ]);
    if let Some(row) = row {
        out["row"] = json!(row);
    }
    out
}

/// A rule of the theory as a `node` event names it: `[class, index]`, the
/// rule's place in `rules` (`"protocol"`, `"construct"` or `"destruct"`);
/// `null` for a rule that is not one of them.
pub(crate) fn rule_index(
    classified: &crate::constraint::solver::context::ClassifiedRules,
    r: &RuleACInst,
) -> Value {
    let classes = [
        ("protocol", &classified.protocol),
        ("construct", &classified.construct),
        ("destruct", &classified.destruct),
    ];
    for (class, rules) in classes {
        if let Some(i) = rules.iter().position(|(x, _)| std::ptr::eq(x, r) || x == r) {
            return json!([class, i]);
        }
    }
    // An intruder rule whose premises and actions carry the annotations of
    // the goal it solves (HS `annotatePrems`): the record's rule, as
    // annotations are not written.
    let plain = |x: &RuleACInst| {
        let mut x = x.clone();
        for f in x
            .premises
            .iter_mut()
            .chain(x.actions.iter_mut())
            .chain(x.conclusions.iter_mut())
        {
            f.annotations.clear();
        }
        x
    };
    let bare = plain(r);
    for (class, rules) in classes {
        if let Some(i) = rules.iter().position(|(x, _)| plain(x) == bare) {
            return json!([class, i]);
        }
    }
    // not a rule of the record: written out
    rule(r)
}

/// The rules of Tamarin's `data/intruder_variants_dh.spthy` (the
/// Diffie-Hellman intruder rules, `mkDhIntruderVariants`), as `rule` writes
/// their facts, in the order of the file.
fn dh_rows() -> &'static [(Vec<Value>, Vec<Value>, Vec<Value>)] {
    static ROWS: OnceLock<Vec<(Vec<Value>, Vec<Value>, Vec<Value>)>> = OnceLock::new();
    ROWS.get_or_init(|| {
        crate::intruder_variants::IntruderVariantsFile::Dh
            .fixed_reading()
            .iter()
            .map(|r| {
                (
                    r.premises.iter().map(fact).collect(),
                    r.actions.iter().map(fact).collect(),
                    r.conclusions.iter().map(fact).collect(),
                )
            })
            .collect()
    })
}

/// `row` of a rule: for a construction or destruction rule of a
/// Diffie-Hellman symbol, the index of the rule of
/// `data/intruder_variants_dh.spthy` with the same premises, actions and
/// conclusions (its 45 `d_exp` rules share one name); `None` for another
/// rule, or for an instance whose variables were renamed.
fn dh_row(kind: &str, prems: &[Value], acts: &[Value], concs: &[Value]) -> Option<usize> {
    let sym = kind
        .strip_prefix("constr:")
        .or_else(|| kind.strip_prefix("destr:"))?;
    if !matches!(sym, "exp" | "inv" | "mult" | "one" | "DH_neutral") {
        return None;
    }
    dh_rows()
        .iter()
        .position(|(p, a, c)| p == prems && a == acts && c == concs)
}

pub fn prem_pos(p: &NodePrem) -> Value {
    json!([var(&p.0), p.1 .0])
}

pub fn conc_pos(c: &NodeConc) -> Value {
    json!([var(&c.0), c.1 .0])
}

fn atom(a: &Atom<BLNTerm>) -> Value {
    match a {
        ProtoAtom::Action(at, fa) => json!({"action": fact_with(fa, bterm), "at": bterm(at)}),
        ProtoAtom::EqE(l, r) => json!({"eq": [bterm(l), bterm(r)]}),
        ProtoAtom::Less(l, r) => json!({"less": [bterm(l), bterm(r)]}),
        ProtoAtom::Subterm(l, r) => {
            json!({"unsupported": "subterm atom", "subterm": [bterm(l), bterm(r)]})
        }
        // (a `last` atom of the initial system is a reason, see
        // `user_last`; the induction hypothesis's are not)
        ProtoAtom::Last(t) => json!({"last": bterm(t)}),
        ProtoAtom::Syntactic(_) => json!({"unsupported": "syntactic atom"}),
    }
}

/// Whether `g` has a `last` atom (in a guard or in its body).
fn has_last_atom(g: &Guarded) -> bool {
    match g {
        Guarded::Atom(a) => matches!(a, ProtoAtom::Last(_)),
        Guarded::GGuarded { guards, body, .. } => {
            guards.iter().any(|a| matches!(a, ProtoAtom::Last(_))) || has_last_atom(body)
        }
        Guarded::Disj(xs) | Guarded::Conj(xs) => xs.iter().any(has_last_atom),
    }
}

/// Why the node `i` is in the trace (Tamarin's `isInTrace`, in its order):
/// `{"node": i}` (a node of the graph), `"last"` (the last node), or
/// `{"action": fact}` (the time of an unsolved action goal of `fact`);
/// `null` if it is not.
pub fn in_trace(sys: &crate::constraint::system::System, i: &LVar) -> Value {
    if sys.nodes.iter().any(|(n, _)| n == i) {
        json!({"node": var(i)})
    } else if sys.is_last(i) {
        json!("last")
    } else if let Some((_, fa)) = sys.unsolved_action_atoms().find(|(n, _)| n == i) {
        json!({"action": fact(fa)})
    } else {
        Value::Null
    }
}

pub fn formula(g: &Guarded) -> Value {
    match g {
        Guarded::Atom(a) => json!({"ato": atom(a)}),
        Guarded::Disj(fs) => json!({"disj": fs.iter().map(formula).collect::<Vec<_>>()}),
        Guarded::Conj(fs) => json!({"conj": fs.iter().map(formula).collect::<Vec<_>>()}),
        Guarded::GGuarded {
            qua,
            vars,
            guards,
            body,
        } => json!({
            "q": match qua {
                crate::formula::Quantifier::All => "all",
                crate::formula::Quantifier::Ex => "ex",
            },
            "vars": vars.iter().map(|(n, s)| json!({"n": n, "s": sort_str(*s)})).collect::<Vec<_>>(),
            "guards": guards.iter().map(atom).collect::<Vec<_>>(),
            "body": formula(body),
        }),
    }
}

pub fn goal(g: &Goal) -> Value {
    match g {
        Goal::Action(i, fa) => json!({"ev": "action", "fact": fact(fa), "at": var(i)}),
        Goal::Premise(p, fa) => json!({"ev": "premise", "fact": fact(fa), "p": prem_pos(p)}),
        Goal::Chain(c, p) => json!({"ev": "chain", "c": conc_pos(c), "p": prem_pos(p)}),
        Goal::Disj(d) => json!({
            "ev": "disj",
            "f": {"disj": d.0.iter().map(formula).collect::<Vec<_>>()},
        }),
        Goal::Split(id) => json!({"ev": "splitGoal", "id": id.0}),
        Goal::Subterm(_) => json!({"ev": "unsupported", "what": "subterm goal"}),
    }
}

/// The bindings of `now` that `before` does not have (a variable it does
/// not bind, or binds to another term): what a step changed in the store's
/// substitution.
pub fn subst_delta(
    before: &tamarin_term::subst::Subst<Name, LVar>,
    now: &tamarin_term::subst::Subst<Name, LVar>,
) -> Value {
    bindings(now.iter().filter(|(v, t)| before.image_of(v) != Some(*t)))
}

pub fn subst(s: &tamarin_term::subst::Subst<Name, LVar>) -> Value {
    bindings(s.iter())
}

/// Bindings of variables to terms, `[{"v", "t"}, ..]`, in the order given.
pub fn bindings<'a>(it: impl IntoIterator<Item = (&'a LVar, &'a LNTerm)>) -> Value {
    Value::Array(
        it.into_iter()
            .map(|(v, t)| object([("v", var(v)), ("t", term(t))]))
            .collect(),
    )
}

/// The `rename` event of the renaming `map`, with the variables of its domain
/// that the store's substitution eliminated (`eliminated`): they occur in the
/// system no more.
pub(crate) fn rename_event(map: &[(LVar, LVar)], eliminated: impl Fn(&LVar) -> bool) -> Value {
    json!({
        "ev": "rename",
        "map": var_pairs(map.iter().map(|(a, b)| (a, b))),
        "eliminated": map.iter().map(|(a, _)| a).filter(|a| eliminated(a)).map(var).collect::<Vec<_>>(),
    })
}

/// Pairs of variables, `[[a, b], ..]`, in the order given.
pub fn var_pairs<'a>(it: impl IntoIterator<Item = (&'a LVar, &'a LVar)>) -> Value {
    Value::Array(
        it.into_iter()
            .map(|(a, b)| json!([var(a), var(b)]))
            .collect(),
    )
}

/// A substitution of a disjunction of the equation store.  The variables
/// of its range are its own: they are named when the substitution is
/// chosen.
pub fn subst_vfresh(s: &tamarin_term::subst_vfresh::LNSubstVFresh) -> Value {
    bindings(s.iter())
}

/// The substitutions of a disjunction, in the order given (the store's).
pub fn disjunction(substs: &[tamarin_term::subst_vfresh::LNSubstVFresh]) -> Vec<Value> {
    substs.iter().map(subst_vfresh).collect()
}

/// The pending disjunctions of an equation store.
pub fn disjunctions(store: &crate::tools::equation_store::EquationStore) -> Value {
    Value::Array(
        store
            .conj
            .iter()
            .map(|d| {
                object([
                    ("id", d.split_id.0.into()),
                    ("substs", Value::Array(disjunction(&d.substs))),
                ])
            })
            .collect(),
    )
}

pub fn reason(r: Reason) -> &'static str {
    match r {
        Reason::Formula => "formula",
        Reason::InjectiveFacts => "injective facts",
        Reason::Fresh => "fresh value",
        Reason::Adversary => "adversary",
        Reason::NormalForm => "normal form condition",
    }
}

// ---------------------------------------------------------------------------
// Fragment check
// ---------------------------------------------------------------------------

/// Everything in a certificate that the checker's fragment does not cover:
/// what the encoders marked (`unsupported`), a function symbol that is not
/// free, a variable or constant of a sort other than message, fresh, public
/// or node.  Each kind of thing is named once.
struct Outside<'a> {
    logs: &'a [Events],
    /// The shared logs already looked at.
    seen: Vec<bool>,
    blocks: SeenBlocks,
    texts: tamarin_utils::FastSet<Arc<str>>,
    reasons: std::collections::BTreeSet<String>,
}

/// The key of a reference to a log of the export.
const LOG_REF: &str = "$log";

/// The log of the export that `v` refers to, if it is a reference.
fn log_ref(v: &Value) -> Option<usize> {
    single_key(v, LOG_REF)
}

fn single_key(v: &Value, key: &str) -> Option<usize> {
    let m = v.as_object()?;
    (m.len() == 1)
        .then(|| m.get(key)?.as_u64())
        .flatten()
        .map(|k| k as usize)
}

fn collect_outside(v: &Value, out: &mut Outside<'_>) {
    if let Some(k) = log_ref(v) {
        if let Some(log) = out.logs.get(k)
            && !std::mem::replace(&mut out.seen[k], true)
        {
            collect_outside_events(log, out);
        }
        return;
    }
    match v {
        Value::Array(xs) => xs.iter().for_each(|x| collect_outside(x, out)),
        Value::Object(m) => {
            if let Some(Value::String(w)) = m.get("unsupported") {
                out.reasons.insert(w.clone());
            }
            if m.get("ev").and_then(Value::as_str) == Some("unsupported") {
                out.reasons.insert(
                    m.get("what")
                        .and_then(Value::as_str)
                        .unwrap_or("unsupported event")
                        .to_string(),
                );
            }
            if let (Some(Value::String(f)), Some(Value::String(k))) = (m.get("f"), m.get("k"))
                && !matches!(k.as_str(), "free" | "ac" | "ac-union")
                && !(k == "ac-builtin" && f == DH_MULT)
                && !(k == "c-builtin" && f == BP_EMAP)
            {
                out.reasons
                    .insert(format!("built-in function symbol {f} ({k})"));
            }
            if let (Some(Value::String(_)), Some(Value::String(t))) = (m.get("c"), m.get("t"))
                && t != "pub"
            {
                out.reasons.insert(format!("constant of kind {t}"));
            }
            if let (Some(Value::String(_)), Some(Value::String(s))) = (m.get("n"), m.get("s"))
                && s == "nat"
            {
                out.reasons.insert("variable of sort nat".to_string());
            }
            if let Some(Value::String(k)) = m.get("kind")
                && let Some(kind) = k.strip_prefix("unsupported:")
            {
                out.reasons.insert(format!("rule kind {kind}"));
            }
            // (a debug snapshot of the system is no part of the proof)
            m.iter()
                .filter(|(k, _)| k.as_str() != SNAPSHOT_KEY)
                .for_each(|(_, x)| collect_outside(x, out));
        }
        _ => {}
    }
}

/// Check a repeated event only once across the logs of a certificate.
fn scan_event(e: &Event, out: &mut Outside<'_>) {
    if out.texts.insert(e.as_ref().clone()) && may_be_outside(e) {
        collect_outside(&event_value(e), out);
    }
}

/// [`collect_outside`] of each event of a log that the walk has not seen.
fn collect_outside_events(log: &Events, out: &mut Outside<'_>) {
    for e in log.unseen(&mut out.blocks) {
        scan_event(e, out);
    }
}

/// Whether the text of an event may hold something [`collect_outside`]
/// reports (so that an event without any is not parsed again).
fn may_be_outside(text: &str) -> bool {
    text.contains("unsupported")
        || text.contains("-builtin\"")
        || text.contains("\"s\":\"nat\"")
        || text
            .match_indices("\"t\":\"")
            .any(|(i, m)| !text[i + m.len()..].starts_with("pub\""))
}

/// [`collect_outside`] of a dropped branch as the file has it.
fn collect_outside_pruned(p: &Pruned, out: &mut Outside<'_>) {
    // (as one object: the entry's own `unsupported` is a reason)
    let extra: serde_json::Map<String, Value> = p
        .extra
        .iter()
        .map(|(k, v)| (k.to_string(), v.as_ref().clone()))
        .collect();
    collect_outside(&Value::Object(extra), out);
    match p.app {
        Some(app) => {
            for e in p.log.iter().skip(app.base) {
                scan_event(e, out);
            }
        }
        None => collect_outside_events(&p.log, out),
    }
}

// ---------------------------------------------------------------------------
// References to sources, and the file writer
// ---------------------------------------------------------------------------

/// The sources of the session's table that a file refers to, numbered in
/// the order of first reference.
#[derive(Default)]
struct Numbering {
    /// The number in the file of each source, by its number in the table.
    ids: BTreeMap<usize, usize>,
    /// The sources in the order of their numbers in the file.
    order: Vec<usize>,
}

impl Numbering {
    fn note(&mut self, src: usize) {
        if !self.ids.contains_key(&src) {
            self.ids.insert(src, self.order.len());
            self.order.push(src);
        }
    }

    /// The references to sources in JSON text, in order.
    fn note_text(&mut self, text: &str) {
        let mut rest = text;
        while let Some(at) = rest.find(SRC_REF_TEXT) {
            let after = &rest[at + SRC_REF_TEXT.len()..];
            let end = after.find('}').unwrap_or(after.len());
            if let Ok(k) = after[..end].parse() {
                self.note(k);
            }
            rest = &after[end..];
        }
    }

    fn note_value(&mut self, v: &Value, logs: &[Events], skips: &[usize]) {
        if let Some(k) = log_ref(v) {
            if let Some(log) = logs.get(k) {
                let skip = skips.get(k).copied().unwrap_or(0);
                log.iter().skip(skip).for_each(|e| self.note_text(e));
            }
            return;
        }
        if let Some(k) = single_key(v, SRC_REF) {
            self.note(k);
            return;
        }
        match v {
            Value::Array(xs) => xs.iter().for_each(|x| self.note_value(x, logs, skips)),
            Value::Object(m) => m.values().for_each(|x| self.note_value(x, logs, skips)),
            _ => {}
        }
    }

    fn note_pruned(&mut self, p: &Pruned) {
        match p.app {
            Some(app) => {
                self.note(app.src);
                p.log.iter().skip(app.base).for_each(|e| self.note_text(e));
            }
            None => p.log.iter().for_each(|e| self.note_text(e)),
        }
    }
}

/// A reference to a source as JSON text (`source_ref` written out).
const SRC_REF_TEXT: &str = "{\"$src\":";

/// Copy JSON text, with each reference to a source replaced by the source's
/// number in the file.
/// Where the file's text goes: a `String`, or a writer (the file itself,
/// so that a large certificate is not held in memory as a whole).
trait TextOut {
    fn push_str(&mut self, s: &str);
    fn push(&mut self, c: char) {
        self.push_str(c.encode_utf8(&mut [0; 4]));
    }
}

impl TextOut for String {
    fn push_str(&mut self, s: &str) {
        String::push_str(self, s);
    }
    fn push(&mut self, c: char) {
        String::push(self, c);
    }
}

/// A writer as [`TextOut`]: the first error is kept, and nothing is
/// written after it.
struct WriteOut<'a> {
    w: &'a mut dyn std::io::Write,
    err: Option<std::io::Error>,
}

impl TextOut for WriteOut<'_> {
    fn push_str(&mut self, s: &str) {
        if self.err.is_none()
            && let Err(e) = self.w.write_all(s.as_bytes())
        {
            self.err = Some(e);
        }
    }
}

fn write_text(text: &str, ids: &BTreeMap<usize, usize>, out: &mut impl TextOut) {
    let mut rest = text;
    while let Some(at) = rest.find(SRC_REF_TEXT) {
        out.push_str(&rest[..at]);
        let after = &rest[at + SRC_REF_TEXT.len()..];
        let end = after.find('}').unwrap_or(after.len());
        match after[..end].parse::<usize>().ok().and_then(|k| ids.get(&k)) {
            Some(id) => out.push_str(&id.to_string()),
            None => out.push_str("null"),
        }
        rest = after.get(end + 1..).unwrap_or_default();
    }
    out.push_str(rest);
}

/// `v` as JSON text, with the logs of the export in place of their
/// references and the numbers of the sources in the file in place of
/// theirs.
fn write_expanded(
    v: &Value,
    log_ids: &[usize],
    snaps: &[String],
    ids: &BTreeMap<usize, usize>,
    out: &mut impl TextOut,
) {
    if let Some(snap) = single_key(v, SNAP_REF).and_then(|k| snaps.get(k)) {
        out.push_str(snap);
        return;
    }
    if let Some(k) = log_ref(v).and_then(|k| log_ids.get(k)) {
        out.push_str(&k.to_string());
        return;
    }
    if let Some(k) = single_key(v, SRC_REF) {
        match ids.get(&k) {
            Some(id) => out.push_str(&id.to_string()),
            None => out.push_str("null"),
        }
        return;
    }
    match v {
        Value::Array(xs) => {
            out.push('[');
            for (i, x) in xs.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_expanded(x, log_ids, snaps, ids, out);
            }
            out.push(']');
        }
        Value::Object(m) => {
            out.push('{');
            for (i, (k, x)) in m.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push_str(&Value::String(k.clone()).to_string());
                out.push(':');
                write_expanded(x, log_ids, snaps, ids, out);
            }
            out.push('}');
        }
        scalar => write_text(&scalar.to_string(), ids, out),
    }
}

/// Tables local to one proof or source. The numbers reflect first use,
/// never hash iteration order. Moving each value into the index keeps
/// large unifier families out of the individual split arms.
#[derive(Default)]
struct FieldTable(tamarin_utils::FastMap<Value, usize>);

impl FieldTable {
    fn replace(&mut self, value: &mut Value) {
        let next = self.0.len();
        *value = (*self.0.entry(value.take()).or_insert(next)).into();
    }

    fn write(self, out: &mut impl TextOut) {
        let mut ordered = vec![Value::Null; self.0.len()];
        for (value, i) in self.0 {
            ordered[i] = value;
        }
        out.push('[');
        for (i, value) in ordered.into_iter().enumerate() {
            if i != 0 {
                out.push(',');
            }
            out.push_str(&value.to_string());
        }
        out.push(']');
    }
}

#[derive(Default)]
struct LogFields {
    vars: FieldTable,
    unifiers: FieldTable,
}

impl LogFields {
    /// Only shorten fields whose types are fixed by the event schema.
    /// A source's nested application uses the same tables as its parent.
    fn pack(&mut self, e: &mut Value) {
        match e.get("ev").and_then(Value::as_str) {
            Some("eqs") => {
                if let Some(us) = e.get_mut("unifiers")
                    && us.as_array().is_some_and(|xs| xs.len() > 1)
                {
                    self.unifiers.replace(us);
                }
                for (field, other) in [("eqs", "posed"), ("chosen", "free")] {
                    if e[field].is_array() && e[field] == e[other] {
                        e[field] = 0.into();
                    }
                }
            }
            Some(kind @ ("rename" | "source")) => {
                let (names, pairs) = if kind == "rename" {
                    ("eliminated", "map")
                } else {
                    ("new", "inst")
                };
                if let Some(Value::Array(xs)) = e.get_mut(names) {
                    for x in xs {
                        self.vars.replace(x);
                    }
                }
                if let Some(Value::Array(ps)) = e.get_mut(pairs) {
                    for pair in ps.iter_mut().filter_map(Value::as_array_mut) {
                        for x in pair {
                            self.vars.replace(x);
                        }
                    }
                }
                if let Some(Value::Array(app)) = e.get_mut("app") {
                    for event in app {
                        self.pack(event);
                    }
                }
            }
            _ => {}
        }
    }
}

/// The logs of one certificate file or one source record, as a tree: a log
/// that continues an earlier one names it (`base`), the place in it where
/// it starts (`from`) and how many of its events it shares (`n`), and
/// lists only the events after those (`ev`).
#[derive(Default)]
struct LogTable {
    /// Each log's events, those it shares included.
    seqs: Vec<Vec<Event>>,
    /// Each log's `(base, from, n)`, if it shares events.
    heads: Vec<Option<(usize, usize, usize)>>,
    /// The first place of each event (by its address) in the logs.
    at: HashMap<usize, (usize, usize)>,
    /// The logs by their identity and the number of events they skip.
    by_id: BTreeMap<((usize, Vec<usize>), usize), usize>,
}

fn event_addr(e: &Event) -> usize {
    Arc::as_ptr(e) as *const u8 as usize
}

impl LogTable {
    /// The number of the log `events` without its first `skip`.
    fn add(&mut self, events: &Events, skip: usize) -> usize {
        let key = (events.identity(), skip);
        if let Some(&k) = self.by_id.get(&key) {
            return k;
        }
        let seq: Vec<Event> = events.iter().skip(skip).cloned().collect();
        let k = self.seqs.len();
        let head = self.longest_shared(&seq);
        let shared = head.map_or(0, |(_, _, n)| n);
        for (i, e) in seq.iter().enumerate().skip(shared) {
            self.at.entry(event_addr(e)).or_insert((k, i));
        }
        self.seqs.push(seq);
        self.heads.push(head);
        self.by_id.insert(key, k);
        k
    }

    /// The range `(base, from, n)` of an earlier log that `seq` starts with,
    /// as long as there is one.  The log where the first event is first
    /// written can share only the beginning: two branches that part after
    /// a branch that parted from it share more with that branch, which
    /// holds the next event.  So when the shared events end, the range
    /// moves to the log where the next event is first written, if the
    /// events before it there are the same.
    fn longest_shared(&self, seq: &[Event]) -> Option<(usize, usize, usize)> {
        let &(mut b, mut from) = self.at.get(&event_addr(seq.first()?))?;
        let mut n = 0;
        loop {
            n += seq[n..]
                .iter()
                .zip(&self.seqs[b][from + n..])
                .take_while(|(x, y)| Arc::ptr_eq(x, y))
                .count();
            let Some(&(b2, i2)) = seq.get(n).and_then(|e| self.at.get(&event_addr(e))) else {
                break;
            };
            if i2 < n
                || !seq[..n]
                    .iter()
                    .zip(&self.seqs[b2][i2 - n..i2])
                    .all(|(x, y)| Arc::ptr_eq(x, y))
            {
                break;
            }
            (b, from) = (b2, i2 - n);
        }
        Some((b, from, n))
    }

    /// The references to sources in the events of the logs, in order.
    fn note_sources(&self, numbering: &mut Numbering) {
        for (seq, head) in self.seqs.iter().zip(&self.heads) {
            let shared = head.map_or(0, |(_, _, n)| n);
            seq[shared..].iter().for_each(|e| numbering.note_text(e));
        }
    }

    /// Both lemma proofs and precomputed sources use this representation.
    /// Keep occurrences distinct when finding log prefixes. Once the
    /// prefixes are fixed, equal event text can share a dictionary entry.
    fn write(&self, ids: &BTreeMap<usize, usize>, out: &mut impl TextOut) {
        let mut index = tamarin_utils::FastMap::<&str, usize>::default();
        let mut events = Vec::new();
        out.push_str(r#"{"entries":["#);
        for (k, (seq, head)) in self.seqs.iter().zip(&self.heads).enumerate() {
            if k != 0 {
                out.push(',');
            }
            out.push('{');
            let shared = match head {
                Some((b, from, n)) => {
                    out.push_str(&format!(r#""base":{b},"from":{from},"n":{n},"#));
                    *n
                }
                None => 0,
            };
            out.push_str(r#""ev":["#);
            for (i, e) in seq[shared..].iter().enumerate() {
                if i != 0 {
                    out.push(',');
                }
                let id = index.entry(e).or_insert_with(|| {
                    events.push(e);
                    events.len() - 1
                });
                out.push_str(&id.to_string());
            }
            out.push_str("]}");
        }
        drop(index);
        let mut fields = LogFields::default();
        out.push_str(r#"],"events":["#);
        for (i, text) in events.into_iter().enumerate() {
            if i != 0 {
                out.push(',');
            }
            // Unchanged events go directly to the output. The text is
            // already JSON from the recorder. If a term exceeds the parser's
            // nesting limit, its fields stay inline. Source numbering still
            // applies to the entire event, including nested applications.
            if [r#""ev":"source""#, r#""ev":"rename""#, r#""ev":"eqs""#]
                .iter()
                .any(|key| text.contains(key))
                && let Ok(mut event) = serde_json::from_str(text)
            {
                fields.pack(&mut event);
                write_text(&event.to_string(), ids, out);
            } else {
                write_text(text, ids, out);
            }
        }
        out.push_str(r#"],"vars":"#);
        fields.vars.write(out);
        out.push_str(r#","unifiers":"#);
        fields.unifiers.write(out);
        out.push('}');
    }
}

/// A dropped branch, with its log in `table`: one of an application of a
/// source case (`app`) holds the events after the case's log, and names the
/// source (a reference) and the case; one of the precomputation of a
/// source (`own`) is of phase `precompute`.
fn pruned_entry(p: &Pruned, own: bool, table: &mut LogTable) -> Value {
    let mut head = json!({ "why": p.why });
    for (k, v) in &p.extra {
        head[*k] = v.as_ref().clone();
    }
    let skip = match (p.app, own) {
        (Some(app), _) => {
            head["srcId"] = source_ref(app.src);
            head["caseId"] = app.case.into();
            head["phase"] = "apply".into();
            app.base
        }
        (None, true) => {
            head["phase"] = "precompute".into();
            0
        }
        (None, false) => 0,
    };
    head["log"] = table.add(&p.log, skip).into();
    head
}

/// The record of source `k` of the session's table in the theory file:
/// `{"goal", "refined", "refs", "logs", "cases", "pruned"}`, with the
/// digests of the sources it refers to (`refs`, a reference is an index
/// into it).
fn source_record(entry: &SourceEntry, digest_of: &dyn Fn(usize) -> String) -> String {
    let mut table = LogTable::default();
    let cases: Vec<usize> = entry.cases.iter().map(|l| table.add(l, 0)).collect();
    let mut seen = tamarin_utils::FastSet::default();
    let mut pruned = Vec::new();
    let mut numbering = Numbering::default();
    // in the order of the passes, each entry once (an application's list of
    // cases that do not fit can be recorded in several passes)
    for part in Derivation::parts(&entry.derivation) {
        for p in &part.pruned {
            let e = pruned_entry(p, true, &mut table);
            let text: Arc<str> = Arc::from(e.to_string());
            if seen.insert(text.clone()) {
                numbering.note_text(&text);
                pruned.push(text);
            }
        }
        part.used.iter().for_each(|&k| numbering.note(k));
    }
    // No more logs can be added. Release the construction indices
    // before allocating the full record.
    drop(seen);
    drop(std::mem::take(&mut table.at));
    drop(std::mem::take(&mut table.by_id));
    table.note_sources(&mut numbering);
    let ids = &numbering.ids;
    let refs: Vec<String> = numbering.order.iter().map(|&k| digest_of(k)).collect();
    let head = json!({"goal": entry.goal, "refined": entry.refined, "refs": refs}).to_string();
    let mut out = String::new();
    out.push_str(head.strip_suffix('}').unwrap_or(&head));
    out.push_str(",\"logs\":");
    table.write(ids, &mut out);
    out.push_str(",\"cases\":[");
    for (c, k) in cases.iter().enumerate() {
        if c > 0 {
            out.push(',');
        }
        out.push_str(&format!("{{\"log\":{k}"));
        if let Some(Some(system)) = entry.systems.get(c) {
            out.push_str(&format!(",\"{SNAPSHOT_KEY}\":"));
            out.push_str(system);
        }
        out.push('}');
    }
    out.push_str("],\"pruned\":[");
    for (i, text) in pruned.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write_text(text, ids, &mut out);
    }
    out.push_str("]}");
    out
}

/// A record of the theory file: `{"digest": "sha256:<hex>", "<key>": text}`,
/// the digest that of `text` exactly as written.
fn theory_record(key: &str, mut text: String) -> (String, String) {
    let digest = format!("sha256:{}", crate::intruder_variants::sha256_hex(&text));
    text.insert_str(0, &format!("{{\"digest\":\"{digest}\",\"{key}\":"));
    text.push('}');
    (digest, text)
}

/// The digest of the record of source `k` (computed once per theory file),
/// and the records of it and of the sources it refers to that `new` does
/// not have yet.
fn source_digest(
    digests: &mut BTreeMap<usize, String>,
    entries: &[Arc<SourceEntry>],
    k: usize,
    stack: &mut Vec<usize>,
    new: &mut Vec<(String, String)>,
) -> Result<String, String> {
    if let Some(d) = digests.get(&k) {
        return Ok(d.clone());
    }
    if stack.contains(&k) {
        return Err(format!("certificate: source {k} refers to itself"));
    }
    let entry = entries
        .get(k)
        .ok_or_else(|| format!("certificate: source {k} is not in the session's table"))?;
    stack.push(k);
    // the digests of the sources it refers to, first
    let mut numbering = Numbering::default();
    for log in &entry.cases {
        log.iter().for_each(|e| numbering.note_text(e));
    }
    for part in Derivation::parts(&entry.derivation) {
        part.pruned.iter().for_each(|p| numbering.note_pruned(p));
        part.used.iter().for_each(|&r| numbering.note(r));
    }
    let mut refs = BTreeMap::new();
    for &r in &numbering.order {
        refs.insert(r, source_digest(digests, entries, r, stack, new)?);
    }
    stack.pop();
    let text = source_record(entry, &|r| refs.get(&r).cloned().unwrap_or_default());
    let (digest, line) = theory_record("source", text);
    digests.insert(k, digest.clone());
    new.push((digest.clone(), line));
    Ok(digest)
}

/// Add the records `new` to the theory file `path` (JSON Lines: the header
/// `{"version": 7, "theory"}`, then one record per line), those it does not
/// have yet, under an exclusive lock: lemmas of one theory proved by
/// several processes share it.
pub fn store_theory_records(
    path: &std::path::Path,
    theory: &str,
    new: &[(String, String)],
) -> std::io::Result<()> {
    use std::io::{BufRead, Seek, Write};
    let mut f = std::fs::OpenOptions::new()
        .read(true)
        .append(true)
        .create(true)
        .open(path)?;
    f.lock()?;
    let header = json!({"version": CERT_FORMAT_VERSION, "theory": theory}).to_string();
    let mut have = std::collections::BTreeSet::new();
    let mut first = None;
    f.seek(std::io::SeekFrom::Start(0))?;
    let mut reader = std::io::BufReader::new(&f);
    let mut line = String::new();
    while reader.read_line(&mut line)? != 0 {
        // A killed writer can leave a digest prefix without its record.
        if !line.ends_with('\n') {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                format!("incomplete certificate record in {}", path.display()),
            ));
        }
        if first.is_none() {
            first = Some(line.trim_end().to_owned());
        } else if let Some(d) = line
            .strip_prefix("{\"digest\":\"")
            .and_then(|r| r.get(..71))
        {
            have.insert(d.to_string());
        }
        line.clear();
    }
    let mut w = std::io::BufWriter::new(&f);
    if first.as_deref() != Some(header.as_str()) {
        // a file of another format or theory: start it again
        f.set_len(0)?;
        have.clear();
        writeln!(w, "{header}")?;
    }
    for (digest, line) in new {
        if have.insert(digest.clone()) {
            writeln!(w, "{line}")?;
        }
    }
    w.flush()?;
    drop(w);
    f.unlock()
}

// ---------------------------------------------------------------------------
// Export: replay of a found proof
// ---------------------------------------------------------------------------

/// Why no certificate tree was produced.
#[derive(Debug)]
pub enum ExportError {
    /// Replaying the proof did not reproduce it (an internal error).
    Replay(String),
    Prove(crate::prove::ProveError),
}

impl From<crate::prove::ProveError> for ExportError {
    fn from(e: crate::prove::ProveError) -> Self {
        ExportError::Prove(e)
    }
}

/// The replay of a proof: its tree, whose logs refer to `logs`
/// (`{"$log": k}`), and what the file needs besides.
#[derive(Debug)]
pub struct ExportedProof {
    proof: Value,
    /// The cases of the sources the proof applies that do not fit the goals
    /// they are applied to (`prunedOther`).
    unfit: Vec<Pruned>,
    /// The place in `unfit` of each list of them, by the list's address: a
    /// proof node names the lists of its application (`{"$unfit": [..]}`).
    unfit_lists: BTreeMap<usize, (usize, usize)>,
    /// The sources the proof applies.
    used: Vec<usize>,
    logs: Vec<Events>,
    /// For each of `logs`, the number of its first events that are not part
    /// of it.
    skips: Vec<usize>,
    /// The snapshots of the systems that `proof` refers to.
    snapshots: Vec<String>,
    /// The theory's rules, by class (`rules`).
    rules: Value,
    /// Whether the lemma's initial system has a `last` atom (in its formula
    /// or its lemmas: the lemma, a restriction or a reused lemma), which the
    /// checker does not have (reason `last atom`).
    user_last: bool,
    /// The theory's restrictions, `[{"name", "safety"}]` (the header's
    /// `restrictions` of a proof by induction); `null` if not set.
    restrictions: Value,
}

impl ExportedProof {
    /// Set the theory's restrictions for the header (see `restrictions`).
    pub fn set_restrictions(&mut self, restrictions: Value) {
        self.restrictions = restrictions;
    }
}

/// The logs of a proof tree, each once: a case's log and the logs of the
/// branches dropped beside it share their events.
#[derive(Default)]
struct ExportLogs {
    logs: Vec<Events>,
    /// For each log, the number of its first events that are not part of it
    /// (those of the source case an application starts from).
    skips: Vec<usize>,
    /// The snapshots of the systems (`--cert-snapshots`), as JSON text, by
    /// the number in their references (`$snap`).
    snapshots: Vec<String>,
    /// The place of each log, by its identity (the events are kept alive by
    /// `logs`, so that names one log).
    by_addr: BTreeMap<((usize, Vec<usize>), usize), usize>,
}

impl ExportLogs {
    /// A reference to a list of events.
    fn share(&mut self, events: &Events) -> Value {
        self.share_from(events, 0)
    }

    /// A reference to a list of events without its first `skip`.
    fn share_from(&mut self, events: &Events, skip: usize) -> Value {
        let id = (events.identity(), skip);
        let k = match self.by_addr.get(&id) {
            Some(k) => *k,
            None => {
                let k = self.logs.len();
                self.logs.push(events.clone());
                self.skips.push(skip);
                self.by_addr.insert(id, k);
                k
            }
        };
        json!({ LOG_REF: k })
    }

    /// A reference to the snapshot of `sys`, which is kept as text (the
    /// snapshots of a large proof do not fit in memory as values).
    fn snapshot(&mut self, sys: &crate::constraint::system::System) -> Value {
        let k = self.snapshots.len();
        self.snapshots.push(system_snapshot(sys).to_string());
        json!({ SNAP_REF: k })
    }
}

/// The key of a reference to a snapshot of a system.
const SNAP_REF: &str = "$snap";

/// The certificate's proof tree for `root`, a complete proof of the system
/// `sys`: every method of the proof is executed again, single-threaded, on a
/// system that records the solver's events.  Nothing is recorded during the
/// search itself, so the result depends neither on the number of workers nor
/// on work the search discarded.
pub fn export_proof(
    ctx: &crate::constraint::solver::context::ProofContext,
    mut sys: crate::constraint::system::System,
    root: &crate::constraint::solver::search::ProofNode,
) -> Result<ExportedProof, ExportError> {
    let user_last = sys
        .formulas
        .iter()
        .chain(sys.lemmas.iter())
        .any(|g| has_last_atom(g));
    let sink = CertSink::new();
    let other = CertSink::new();
    sys.set_cert_log(Some(
        CertLog::new(Some(sink.clone())).with_other(other.clone()),
    ));
    let mut step = 0u64;
    let mut logs = ExportLogs::default();
    let root_log = logs.share(&Events::default());
    let proof = export_node(ctx, sys, root, root_log, &sink, &mut step, &mut logs)?;
    let (unfit, unfit_lists) = other.drain_lists();
    let class = |rules: &[crate::constraint::solver::context::RuleWithConstrs]| -> Value {
        rules.iter().map(|(r, _)| rule(r)).collect()
    };
    let classified = &ctx.classified_rules;
    Ok(ExportedProof {
        proof,
        unfit,
        unfit_lists,
        used: other.drain_sources(),
        logs: logs.logs,
        skips: logs.skips,
        snapshots: logs.snapshots,
        rules: json!({
            "protocol": class(&classified.protocol),
            "construct": class(&classified.construct),
            "destruct": class(&classified.destruct),
        }),
        user_last,
        restrictions: Value::Null,
    })
}

/// A branch dropped in a proof step.  If the step applied a source case, the
/// entry names the last case applied.
fn node_pruned_json(p: &Pruned, logs: &mut ExportLogs) -> Value {
    if let Some(app) = p.app {
        let mut out = json!({
            "why": p.why,
            "srcId": source_ref(app.src),
            "caseId": app.case,
            "phase": "apply",
            "log": logs.share_from(&p.log, app.base),
        });
        for (k, v) in &p.extra {
            out[*k] = v.as_ref().clone();
        }
        return out;
    }
    let mut out = json!({ "why": p.why, "log": logs.share(&p.log) });
    for (k, v) in &p.extra {
        out[*k] = v.as_ref().clone();
    }
    let applied = p
        .log
        .iter()
        .filter(|e| e.contains("\"ev\":\"source\""))
        .map(|e| event_value(e))
        .filter(|e| e.get("ev").and_then(Value::as_str) == Some("source"))
        .last();
    if let Some(ev) = applied {
        out["srcId"] = ev["srcId"].clone();
        out["caseId"] = ev["caseId"].clone();
        out["phase"] = "apply".into();
    }
    out
}

/// The kind of a contradiction that the checker does not have, as a reason
/// of the certificate (`contradiction <Kind>`).
fn unsupported_contradiction(
    kind: Option<&crate::constraint::solver::contradictions::Contradiction>,
) -> Option<String> {
    use crate::constraint::solver::contradictions::Contradiction;
    match kind {
        None
        | Some(
            Contradiction::Cyclic
            | Contradiction::FormulasFalse
            | Contradiction::IncompatibleEqs
            | Contradiction::ForbiddenKD
            | Contradiction::ImpossibleChain
            | Contradiction::NonNormalTerms
            | Contradiction::NonInjectiveFactInstance(..)
            | Contradiction::NodeAfterLast(..),
        ) => None,
        Some(other) => {
            // the kind of contradiction, without its arguments
            let kind = format!("{other:?}");
            let kind = kind
                .split(|c: char| !c.is_alphanumeric())
                .next()
                .unwrap_or_default()
                .to_string();
            Some(format!("contradiction {kind}"))
        }
    }
}

/// The fields with which a branch closed by a contradiction records it, as
/// a proof leaf does: `method` as Tamarin prints the method, `unsupported`
/// for a kind that the checker does not have, and `witness`.
pub fn contradiction_fields(
    ctx: &crate::constraint::solver::context::ProofContext,
    sys: &crate::constraint::system::System,
    kind: Option<&crate::constraint::solver::contradictions::Contradiction>,
) -> Result<Vec<(&'static str, Value)>, crate::prove::ProveError> {
    let (witness, unsupported) = contradiction_evidence(ctx, sys, kind)?;
    let mut out = contradiction_method_fields(kind, unsupported);
    out.push(("witness", witness));
    Ok(out)
}

/// The step of a relation `from < to` of `rawLessRel`, with what gives it:
/// `{"less": reason}`, `{"edge": [c, p]}`, `{"chain": [c, p]}`.
pub(crate) fn order_step(
    sys: &crate::constraint::system::System,
    (from, to): &(LVar, LVar),
) -> Value {
    let mut by = Vec::new();
    for l in sys.less_atoms.iter() {
        if l.smaller == *from && l.larger == *to {
            by.push(json!({"less": reason(l.reason)}));
        }
    }
    for e in sys.edges.iter() {
        if e.src.0 == *from && e.tgt.0 == *to {
            by.push(json!({"edge": [conc_pos(&e.src), prem_pos(&e.tgt)]}));
        }
    }
    for (c, p) in sys.unsolved_chains() {
        if c.0 == *from && p.0 == *to {
            by.push(json!({"chain": [conc_pos(&c), prem_pos(&p)]}));
        }
    }
    json!({"from": var(from), "to": var(to), "by": by})
}

/// Certificate export: a substitution `σ` of the local variables of
/// `unifier` (the variables of its range) with `unifier(x)σ = subst(x)` for
/// every `x` of its domain, modulo AC and C (`subst(x)` is `x` outside the
/// domain of `subst`); `None` if the search finds none within its budget.
/// The search is a plain matching modulo AC and C, and its answer is
/// checked by applying it.
pub fn instance_of(
    unifier: &crate::tools::equation_store::LNSubstVFresh,
    subst: &crate::tools::equation_store::LNSubst,
) -> Option<Vec<(LVar, LNTerm)>> {
    use std::cell::Cell;
    use tamarin_term::subst::apply_vterm;
    type Bind = BTreeMap<LVar, LNTerm>;
    type K<'k> = &'k mut dyn FnMut(Bind) -> Option<Bind>;

    fn sort_ok(w: &LVar, t: &LNTerm) -> bool {
        let st = tamarin_term::lterm::sort_of_lnterm(t);
        st == w.sort
            || tamarin_term::lterm::sort_compare(st, w.sort) == Some(std::cmp::Ordering::Less)
    }

    fn m(p: &LNTerm, t: &LNTerm, b: &Bind, budget: &Cell<usize>, k: K<'_>) -> Option<Bind> {
        if budget.get() == 0 {
            return None;
        }
        budget.set(budget.get() - 1);
        match p {
            Term::Lit(Lit::Var(w)) => match b.get(w) {
                Some(v) => (v == t).then(|| k(b.clone())).flatten(),
                None if sort_ok(w, t) => {
                    let mut b2 = b.clone();
                    b2.insert(*w, t.clone());
                    k(b2)
                }
                None => None,
            },
            Term::Lit(_) => (p == t).then(|| k(b.clone())).flatten(),
            Term::App(f, ps) => {
                let Term::App(g, ts) = t else {
                    return None;
                };
                if f != g {
                    return None;
                }
                match f {
                    FunSym::Ac(sym) => {
                        let ps: Vec<&LNTerm> = ps.iter().collect();
                        m_ac(*sym, &ps, ts.to_vec(), b, budget, k)
                    }
                    FunSym::C(_) if ps.len() == 2 && ts.len() == 2 => {
                        let ps: Vec<&LNTerm> = ps.iter().collect();
                        let straight: Vec<&LNTerm> = ts.iter().collect();
                        let swapped = vec![&ts[1], &ts[0]];
                        // `k` is tried with both orders
                        let mut first = m_list(&ps, &straight, b, budget, &mut *k);
                        if first.is_none() {
                            first = m_list(&ps, &swapped, b, budget, k);
                        }
                        first
                    }
                    _ if ps.len() == ts.len() => {
                        let ps: Vec<&LNTerm> = ps.iter().collect();
                        let ts: Vec<&LNTerm> = ts.iter().collect();
                        m_list(&ps, &ts, b, budget, k)
                    }
                    _ => None,
                }
            }
        }
    }

    fn m_list(
        ps: &[&LNTerm],
        ts: &[&LNTerm],
        b: &Bind,
        budget: &Cell<usize>,
        k: K<'_>,
    ) -> Option<Bind> {
        match (ps.split_first(), ts.split_first()) {
            (None, None) => k(b.clone()),
            (Some((p, prest)), Some((t, trest))) => m(p, t, b, budget, &mut |b2| {
                m_list(prest, trest, &b2, budget, &mut *k)
            }),
            _ => None,
        }
    }

    /// Remove one occurrence of each of `items` from `from`.
    fn remove_all(from: &[LNTerm], items: &[LNTerm]) -> Option<Vec<LNTerm>> {
        let mut rest = from.to_vec();
        for it in items {
            let at = rest.iter().position(|x| x == it)?;
            rest.remove(at);
        }
        Some(rest)
    }

    fn m_ac(
        sym: AcSym,
        ps: &[&LNTerm],
        ts: Vec<LNTerm>,
        b: &Bind,
        budget: &Cell<usize>,
        k: K<'_>,
    ) -> Option<Bind> {
        if budget.get() == 0 {
            return None;
        }
        budget.set(budget.get() - 1);
        if ps.is_empty() {
            return ts.is_empty().then(|| k(b.clone())).flatten();
        }
        let f = FunSym::Ac(sym);
        let unbound = |p: &LNTerm| matches!(p, Term::Lit(Lit::Var(w)) if !b.contains_key(w));
        // a pattern that is not an unbound variable takes one argument (or,
        // a bound variable whose value is an application of the symbol, its
        // arguments)
        if let Some(at) = ps.iter().position(|p| !unbound(p)) {
            let p0 = ps[at];
            let mut prest = ps.to_vec();
            prest.remove(at);
            if let Term::Lit(Lit::Var(w)) = p0 {
                let v = &b[w];
                let items: Vec<LNTerm> = match v {
                    Term::App(g, vs) if *g == f => vs.to_vec(),
                    _ => vec![v.clone()],
                };
                let rest = remove_all(&ts, &items)?;
                return m_ac(sym, &prest, rest, b, budget, k);
            }
            let mut tried: Vec<&LNTerm> = Vec::new();
            for (i, t) in ts.iter().enumerate() {
                if tried.contains(&t) {
                    continue;
                }
                tried.push(t);
                let mut rest = ts.clone();
                rest.remove(i);
                let found = m(p0, t, b, budget, &mut |b2| {
                    m_ac(sym, &prest, rest.clone(), &b2, budget, &mut *k)
                });
                if found.is_some() {
                    return found;
                }
            }
            return None;
        }
        // only unbound variables: the first takes a nonempty part of the
        // arguments (as often as it occurs), the others the rest
        let Term::Lit(Lit::Var(w)) = ps[0] else {
            return None;
        };
        let times = ps.iter().filter(|p| **p == ps[0]).count();
        let prest: Vec<&LNTerm> = ps.iter().copied().filter(|p| *p != ps[0]).collect();
        let distinct_rest = {
            let mut d: Vec<&&LNTerm> = prest.iter().collect();
            d.dedup();
            d.len()
        };
        if ts.len() > 16 {
            return None;
        }
        let n = ts.len();
        let mut seen: Vec<Vec<LNTerm>> = Vec::new();
        for mask in 1u32..(1u32 << n) {
            let mut part: Vec<LNTerm> = (0..n)
                .filter(|i| mask & (1 << i) != 0)
                .map(|i| ts[i].clone())
                .collect();
            part.sort();
            if seen.contains(&part) {
                continue;
            }
            seen.push(part.clone());
            let mut rest = Some(ts.clone());
            for _ in 0..times {
                rest = rest.and_then(|r| remove_all(&r, &part));
            }
            let Some(rest) = rest else { continue };
            if rest.len() < distinct_rest || (prest.is_empty() && !rest.is_empty()) {
                continue;
            }
            let value = match part.len() {
                1 => part[0].clone(),
                _ => tamarin_term::term::f_app_ac(sym, part.clone()),
            };
            if !sort_ok(w, &value) {
                continue;
            }
            let mut b2 = b.clone();
            b2.insert(*w, value);
            let found = m_ac(sym, &prest, rest, &b2, budget, &mut *k);
            if found.is_some() {
                return found;
            }
            if budget.get() == 0 {
                return None;
            }
        }
        None
    }

    let pairs: Vec<(LNTerm, LNTerm)> = unifier
        .iter()
        .map(|(x, p)| (p.clone(), apply_vterm(subst, Term::Lit(Lit::Var(*x)))))
        .collect();
    let budget = Cell::new(200_000usize);
    fn all(pairs: &[(LNTerm, LNTerm)], b: &Bind, budget: &Cell<usize>) -> Option<Bind> {
        match pairs.split_first() {
            None => Some(b.clone()),
            Some(((p, t), rest)) => m(p, t, b, budget, &mut |b2| all(rest, &b2, budget)),
        }
    }
    let found = all(&pairs, &Bind::new(), &budget)?;
    // checked by applying it
    let sigma =
        tamarin_term::subst::Subst::from_list(found.clone().into_iter().collect::<Vec<_>>());
    pairs
        .iter()
        .all(|(p, t)| apply_vterm(&sigma, p.clone()) == *t)
        .then(|| found.into_iter().collect())
}

/// A path of order steps (see [`order_step`]) from `from` to `to` in the
/// relation `adj` of `sys` (`build_always_before_adj`); `null` if none.
pub(crate) fn order_path(
    sys: &crate::constraint::system::System,
    adj: &crate::constraint::system::PrebuiltAdj,
    from: &LVar,
    to: &LVar,
) -> Value {
    match crate::constraint::solver::contradictions::find_path(adj.map(), from, to) {
        Some(path) => Value::Array(path.iter().map(|s| order_step(sys, s)).collect()),
        None => Value::Null,
    }
}

/// `known` of a `chainUnion` event: for each component of `args` that is a
/// message variable, in order, `{"k", "node", "path"}` with `node` the
/// first node (in Tamarin's `allKUActions` order) other than the chain's
/// start `c` that has the action `KU(args[k])` and an order path from it to
/// `c`, and `path` that path; both `null` if there is none.
pub(crate) fn union_known(
    sys: &crate::constraint::system::System,
    c: &NodeConc,
    args: &[LNTerm],
) -> Value {
    let adj = sys.build_always_before_adj();
    let kus = sys.all_ku_actions();
    let mut out = Vec::new();
    for (k, a) in args.iter().enumerate() {
        if !tamarin_term::lterm::is_msg_var(a) {
            continue;
        }
        let found = kus
            .iter()
            .filter(|(j, _, m)| *m == a && *j != c.0)
            .find_map(|(j, _, _)| {
                crate::constraint::solver::contradictions::find_path(adj.map(), j, &c.0)
                    .map(|path| (*j, path))
            });
        out.push(match found {
            Some((j, path)) => json!({
                "k": k,
                "node": var(&j),
                "path": path.iter().map(|s| order_step(sys, s)).collect::<Vec<_>>(),
            }),
            None => json!({"k": k, "node": null, "path": null}),
        });
    }
    Value::Array(out)
}

/// The witness and fragment decision must use the same conclusion. In
/// particular, `KD(g)` can have an empty `known` list too, but the checker
/// only closes a node concluding `KD(g^c)`.
fn forbidden_exp_evidence(
    sys: &crate::constraint::system::System,
    i: &NodeId,
) -> (Value, Option<String>) {
    use crate::constraint::solver::contradictions::Contradiction;
    let unsupported = || unsupported_contradiction(Some(&Contradiction::ForbiddenExp));
    let Some(conc) = sys
        .node_rule_safe(i)
        .and_then(|r| r.conclusions.first())
        .and_then(|f| f.terms().first())
    else {
        return (json!({"node": var(i), "known": null}), unsupported());
    };
    let (base, power) = match conc {
        Term::App(FunSym::NoEq(s), args) if s.is_exp_sym() && args.len() == 2 => (&args[0], true),
        _ => (conc, false),
    };
    let known = forbidden_exp_known(sys, i, base);
    let reason = if power && known.is_empty() {
        None
    } else {
        unsupported()
    };
    (json!({"node": var(i), "known": known}), reason)
}

/// `known` of a `ForbiddenExp` witness at the `d_exp` node `i`: for each
/// message variable of the base `g` of its conclusion `KD(g^c)` (or
/// `KD(g)`), in the order of `frees`, `{"v", "node", "path"}`: the first node
/// (in Tamarin's `allKUActions` order) with the action `KU(v)` and an order
/// path from it to `i` (Tamarin's `alwaysBefore`); both `null` if none.
fn forbidden_exp_known(
    sys: &crate::constraint::system::System,
    i: &NodeId,
    base: &LNTerm,
) -> Vec<Value> {
    let adj = sys.build_always_before_adj();
    let kus = sys.all_ku_actions();
    let mut out = Vec::new();
    for v in tamarin_term::lterm::frees(base) {
        let vt: LNTerm = Term::Lit(Lit::Var(v));
        if !tamarin_term::lterm::is_msg_var(&vt) {
            continue;
        }
        let found = kus
            .iter()
            .filter(|(_, _, m)| **m == vt)
            .find_map(|(j, _, _)| {
                crate::constraint::solver::contradictions::find_path(adj.map(), j, i)
                    .map(|path| (*j, path))
            });
        out.push(match found {
            Some((j, path)) => json!({
                "v": var(&v),
                "node": var(&j),
                "path": path.iter().map(|s| order_step(sys, s)).collect::<Vec<_>>(),
            }),
            None => json!({"v": var(&v), "node": null, "path": null}),
        });
    }
    out
}

/// The edge and the place of `j`'s fact of an injective-fact triple
/// `(i, j, k)`, as Tamarin's `nonInjectiveFactInstances` finds them: the
/// first edge `i -> k` (in the edge order) out of a conclusion with an
/// injective tag that a premise or conclusion of `j` shares, with its first
/// term (`[[i, c], [k, p]]`), and the first such premise of `j`, else
/// conclusion (`{"prem": idx}` or `{"conc": idx}`); both `null` if none.
pub(crate) fn injective_edge_at(
    ctx: &crate::constraint::solver::context::ProofContext,
    sys: &crate::constraint::system::System,
    rules: &crate::constraint::system::NodeRuleMap<'_>,
    i: &NodeId,
    j: &NodeId,
    k: &NodeId,
) -> (Value, Value) {
    let mut edges: Vec<_> = sys
        .edges
        .iter()
        .filter(|e| e.src.0 == *i && e.tgt.0 == *k)
        .collect();
    edges.sort();
    let found = edges.into_iter().find_map(|e| {
        let fa = rules.get(i)?.conclusions.get(e.src.1 .0)?;
        if !ctx.is_injective_tag(&fa.tag) {
            return None;
        }
        let same =
            |g: &crate::fact::LNFact| g.tag == fa.tag && g.terms().first() == fa.terms().first();
        let jr = rules.get(j)?;
        let at = match jr.premises.iter().position(same) {
            Some(p) => json!({"prem": p}),
            None => json!({"conc": jr.conclusions.iter().position(same)?}),
        };
        Some((json!([conc_pos(&e.src), prem_pos(&e.tgt)]), at))
    });
    found.unwrap_or((Value::Null, Value::Null))
}

/// An atom over terms (the system's atoms, as the valuation reads them).
pub fn atom_ln(a: &Atom<LNTerm>) -> Value {
    match a {
        ProtoAtom::Action(at, fa) => json!({"action": fact(fa), "at": term(at)}),
        ProtoAtom::EqE(l, r) => json!({"eq": [term(l), term(r)]}),
        ProtoAtom::Less(l, r) => json!({"less": [term(l), term(r)]}),
        ProtoAtom::Subterm(l, r) => json!({"subterm": [term(l), term(r)]}),
        ProtoAtom::Last(t) => json!({"last": term(t)}),
        ProtoAtom::Syntactic(_) => json!({"syntactic": null}),
    }
}

/// The place of a fact argument (`term_place` shape) in which `pred` holds,
/// searched in the premises, then the conclusions, then the actions of `r`.
pub(crate) fn find_place(r: &RuleACInst, pred: impl Fn(&LNTerm) -> bool) -> Value {
    for (key, list) in [
        ("prem", &r.premises),
        ("conc", &r.conclusions),
        ("act", &r.actions),
    ] {
        for (fact, f) in list.iter().enumerate() {
            for (arg, t) in f.terms().iter().enumerate() {
                if pred(t) {
                    return json!({key: fact, "arg": arg});
                }
            }
        }
    }
    Value::Null
}

/// The place of a term in a rule instance: `{"prem"|"conc"|"act": fact,
/// "arg": arg}` or `{"newVar": idx}`.
pub fn term_place(place: &crate::constraint::solver::contradictions::TermPlace) -> Value {
    use crate::constraint::solver::contradictions::TermPlace;
    match *place {
        TermPlace::Prem { fact, arg } => json!({"prem": fact, "arg": arg}),
        TermPlace::Conc { fact, arg } => json!({"conc": fact, "arg": arg}),
        TermPlace::Act { fact, arg } => json!({"act": fact, "arg": arg}),
        TermPlace::NewVar(idx) => json!({"newVar": idx}),
    }
}

/// The `witness` of a contradiction (`docs/certificate-format.md`, contradictions).
pub fn contradiction_witness(
    ctx: &crate::constraint::solver::context::ProofContext,
    sys: &crate::constraint::system::System,
    kind: Option<&crate::constraint::solver::contradictions::Contradiction>,
) -> Result<Value, crate::prove::ProveError> {
    Ok(contradiction_evidence(ctx, sys, kind)?.0)
}

/// The witness and, for an unsupported contradiction, the certificate reason.
fn contradiction_evidence(
    ctx: &crate::constraint::solver::context::ProofContext,
    sys: &crate::constraint::system::System,
    kind: Option<&crate::constraint::solver::contradictions::Contradiction>,
) -> Result<(Value, Option<String>), crate::prove::ProveError> {
    use crate::constraint::solver::contradictions::{Contradiction, Witness};
    let Some(kind) = kind else {
        return Ok((Value::Null, None));
    };
    let evidence = |witness| Ok((witness, unsupported_contradiction(Some(kind))));
    match kind {
        Contradiction::FormulasFalse => {
            return evidence(
                sys.cert_log()
                    .and_then(|l| l.false_formula().cloned())
                    .unwrap_or(Value::Null),
            );
        }
        Contradiction::NonInjectiveFactInstance(i, j, k) => {
            // whether the detector's other test (`k` the last node, the
            // rules of `j` and `k` not unifiable) is the one that holds
            let last_incompatible =
                crate::constraint::solver::contradictions::non_injective_by_last(ctx, sys, j, k)?;
            let (edge, at) = injective_edge_at(ctx, sys, &sys.node_rule_map(), i, j, k);
            return evidence(json!({
                "i": var(i), "j": var(j), "k": var(k), "lastIncompatible": last_incompatible,
                "edge": edge, "at": at,
            }));
        }
        Contradiction::SuperfluousLearn(t, i) => {
            return evidence(json!({"term": term(t), "node": var(i)}));
        }
        _ => {}
    }
    let found = crate::constraint::solver::contradictions::witness(ctx, sys, kind)?;
    let witness = match found {
        None => Value::Null,
        Some(Witness::Cycle(steps)) => {
            json!({"cycle": steps.iter().map(|s| order_step(sys, s)).collect::<Vec<_>>()})
        }
        Some(Witness::NonNormal {
            node,
            place,
            term: t,
            subterm,
        }) => {
            let place = term_place(&place);
            let (redex, rule) =
                crate::constraint::solver::contradictions::non_normal_redex(ctx, &subterm)?;
            let (rule, matcher) = match rule {
                Some((r, m)) => (
                    json!({"lhs": term(&r.lhs), "rhs": term(&r.rhs)}),
                    bindings(m.iter().map(|(v, t)| (v, t))),
                ),
                None => (Value::Null, Value::Null),
            };
            json!({
                "node": var(&node), "place": place, "term": term(&t), "subterm": term(&redex),
                "rule": rule, "matcher": matcher,
            })
        }
        Some(Witness::ForbiddenKd {
            node,
            conc,
            term: t,
        }) => {
            json!({"node": var(&node), "conc": conc, "term": term(&t)})
        }
        Some(Witness::ImpossibleChain { c, p, start, end }) => json!({
            "c": conc_pos(&c), "p": prem_pos(&p), "start": term(&start), "end": term(&end),
            "trueSubterm": ctx.pc_true_subterm,
        }),
        Some(Witness::ForbiddenChain { c, p, start, ku }) => json!({
            "c": conc_pos(&c), "p": prem_pos(&p), "start": term(&start), "ku": var(&ku),
        }),
        Some(Witness::Node(n)) if matches!(kind, Contradiction::ForbiddenExp) => {
            return Ok(forbidden_exp_evidence(sys, &n));
        }
        Some(Witness::Node(n)) => json!({"node": var(&n)}),
        Some(Witness::Nodes(ns)) => json!({"nodes": ns.iter().map(var).collect::<Vec<_>>()}),
        Some(Witness::EmptyDisj(id)) => json!({"disj": id}),
        Some(Witness::AfterLast { last, after, path }) => json!({
            "last": var(&last),
            "after": var(&after),
            "path": path.iter().map(|s| order_step(sys, s)).collect::<Vec<_>>(),
            "inTrace": in_trace(sys, &after),
        }),
    };
    evidence(witness)
}

/// `method` and `unsupported` of a contradiction.
fn contradiction_method_fields(
    kind: Option<&crate::constraint::solver::contradictions::Contradiction>,
    unsupported: Option<String>,
) -> Vec<(&'static str, Value)> {
    use crate::constraint::solver::proof_method::{ProofMethod, Result as MethodResult};
    let method = ProofMethod::Finished(MethodResult::Contradictory(kind.cloned()));
    let mut out = vec![(
        "method",
        json!(crate::pretty_theory::pretty_proof_method_doc(&method).render()),
    )];
    if let Some(unsupported) = unsupported {
        out.push(("unsupported", json!(unsupported)));
    }
    out
}

fn export_node(
    ctx: &crate::constraint::solver::context::ProofContext,
    mut sys: crate::constraint::system::System,
    node: &crate::constraint::solver::search::ProofNode,
    log: Value,
    sink: &Arc<CertSink>,
    step: &mut u64,
    logs: &mut ExportLogs,
) -> Result<Value, ExportError> {
    use crate::constraint::solver::proof_method::{ProofMethod, Result as MethodResult};

    let method = crate::pretty_theory::pretty_proof_method_doc(&node.method).render();
    let goal_json = match &node.method {
        ProofMethod::SolveGoal(g) => goal(g),
        _ => Value::Null,
    };
    match &node.method {
        // (each case of an induction starts with its `induction` event)
        ProofMethod::Simplify | ProofMethod::SolveGoal(_) | ProofMethod::Induction => {}
        ProofMethod::Finished(MethodResult::Contradictory(kind)) => {
            // A proof read from the theory file says `contradiction` without
            // its kind (`Contradictory(None)`); the replay accepts it when
            // the system has a contradiction (`is_finished`), the first one,
            // which is the one recorded.
            let found;
            let kind = match kind {
                Some(k) => Some(k),
                None => {
                    found = super::contradictions::first_contradiction(ctx, &sys).map_err(|e| {
                        ExportError::Replay(format!("the kind of a contradiction: {e}"))
                    })?;
                    found.as_ref()
                }
            };
            // `method`, `unsupported` and `witness`, as a pruned branch has them
            let fields = contradiction_fields(ctx, &sys, kind)
                .map_err(|e| ExportError::Replay(format!("the witness of a contradiction: {e}")))?;
            let mut leaf = json!({"goal": goal_json, "log": log, "cases": [], "pruned": []});
            for (k, v) in fields {
                leaf[k] = v;
            }
            if snapshots(ctx) {
                leaf[SNAPSHOT_KEY] = logs.snapshot(&sys);
            }
            return Ok(leaf);
        }
        other => {
            return Err(ExportError::Replay(format!(
                "the proof is not complete: {other:?}"
            )));
        }
    }

    // A premise goal whose fact is not the node's premise (see "Stale
    // goals").
    let stale = match &node.method {
        ProofMethod::SolveGoal(Goal::Premise((i, v), fa)) => stale_goal(&sys, i, v.0, fa),
        _ => None,
    };
    let snapshot = snapshots(ctx).then(|| logs.snapshot(&sys));
    let id = *step;
    *step += 1;
    if let Some(l) = sys.cert_log_mut() {
        l.reset(id);
    }
    // The source that the step applies, as the solver selects it: the
    // applications of sources are noted with the log's sink for cases that
    // do not fit, which nothing else writes to during the step.
    let other = sys.cert_log().and_then(|l| l.other_sink());
    if let Some(other) = &other {
        other.take_applied();
    }
    let cases =
        crate::constraint::solver::proof_method::exec_proof_method(ctx, &node.method, &sys)?
            .ok_or_else(|| ExportError::Replay(format!("method does not apply: {method}")))?;
    let (applied, unfit_lists) = other
        .map(|o| o.take_applied_with_unfit())
        .unwrap_or_default();
    let src_id = match applied.as_slice() {
        [] => Value::Null,
        [src] => source_ref(*src),
        more => {
            return Err(ExportError::Replay(format!(
                "{method}: the step applied {} sources",
                more.len()
            )));
        }
    };
    let pruned: Vec<Value> = sink
        .drain()
        .iter()
        .map(|p| node_pruned_json(p, logs))
        .collect();
    // (A proof read from a file may hold cases that the method does not
    // give; they are not part of the proof.  A case that the proof lacks
    // fails below.)
    // The cases in the order of the proof (by name), as Tamarin lists them.
    let mut cases = cases;
    cases.sort_by(|a, b| a.0.cmp(&b.0));
    let mut out_cases = Vec::with_capacity(cases.len());
    for (name, case_sys) in cases {
        let child = node.children.get(&name).ok_or_else(|| {
            ExportError::Replay(format!("{method}: case {name} is not in the proof"))
        })?;
        let case_log = match case_sys.cert_log() {
            Some(l) => logs.share(l.events()),
            None => logs.share(&Events::default()),
        };
        let proof = export_node(ctx, case_sys, child, case_log, sink, step, logs)?;
        out_cases.push(object([("name", name.into()), ("proof", proof)]));
    }
    let mut out = object([
        ("method", method.into()),
        ("goal", goal_json),
        ("srcId", src_id),
        ("log", log),
        ("cases", Value::Array(out_cases)),
        ("pruned", Value::Array(pruned)),
    ]);
    if let Some(stale) = stale {
        out["staleGoal"] = stale;
    }
    if !unfit_lists.is_empty() {
        // the indices in `prunedOther`, once the file numbers them
        out["prunedOther"] = json!({ UNFIT_REF: unfit_lists });
    }
    if let Some(snapshot) = snapshot {
        out[SNAPSHOT_KEY] = snapshot;
    }
    Ok(out)
}

/// The key of a debug snapshot of the system (`--cert-snapshots`).
pub const SNAPSHOT_KEY: &str = "system";

/// Whether the export writes snapshots of the systems.
pub(super) fn snapshots(ctx: &crate::constraint::solver::context::ProofContext) -> bool {
    ctx.cert.as_deref().is_some_and(CertSession::snapshots)
}

/// A debug snapshot of the constraint system `sys`, in its own names (see
/// "Debug: snapshots of the system"): its nodes, edges, less atoms, goals,
/// formulas, solved formulas, reused lemmas, last atom and equation store,
/// each in a fixed order.  The subterm store is left out.
pub fn system_snapshot(sys: &crate::constraint::system::System) -> Value {
    let mut less: Vec<&crate::constraint::constraints::LessAtom> = sys.less_atoms.iter().collect();
    less.sort_by(|a, b| (a.smaller, a.larger).cmp(&(b.smaller, b.larger)));
    let mut goals: Vec<&(Goal, crate::constraint::system::GoalStatus)> = sys.goals.iter().collect();
    goals.sort_by_key(|(_, st)| st.nr);
    let formulas = |fs: &[Arc<Guarded>]| -> Value {
        crate::constraint::system::formulas_in_set_order(fs)
            .into_iter()
            .map(|f| formula(f))
            .collect()
    };
    let store = sys.eq_store();
    json!({
        "nodes": sys
            .nodes_in_map_order()
            .into_iter()
            .map(|(id, r)| json!({"id": var(id), "rule": rule(r)}))
            .collect::<Vec<_>>(),
        "edges": sys
            .edges_in_set_order()
            .into_iter()
            .map(|e| json!([conc_pos(&e.src), prem_pos(&e.tgt)]))
            .collect::<Vec<_>>(),
        "less": less
            .into_iter()
            .map(|l| json!({"i": var(&l.smaller), "j": var(&l.larger), "why": reason(l.reason)}))
            .collect::<Vec<_>>(),
        "goals": goals
            .into_iter()
            .map(|(g, st)| json!({"goal": goal(g), "solved": st.solved, "looping": st.looping, "nr": st.nr}))
            .collect::<Vec<_>>(),
        "formulas": formulas(&sys.formulas),
        "solvedFormulas": formulas(&sys.solved_formulas),
        "lemmas": formulas(&sys.lemmas),
        "last": sys.last_atom.as_ref().map(var),
        "eqStore": {
            "false": store.is_false(),
            "subst": subst(&store.subst),
            "disj": disjunctions(store),
        },
    })
}

/// `staleGoal` of a node that solves premise `v` of node `i` with fact `fa`
/// (see "Stale goals"); `None` if `fa` is the node's premise.
fn stale_goal(
    sys: &crate::constraint::system::System,
    i: &LVar,
    v: usize,
    fa: &LNFact,
) -> Option<Value> {
    use tamarin_term::subst::apply_vterm;
    let current = sys.node_rule_safe(i).and_then(|r| r.premises.get(v));
    if current == Some(fa) {
        return None;
    }
    // the last merge of the node whose rule equations were left to a split,
    // its ids as the store's substitution renames them now
    let store = sys.eq_store();
    let now = |x: &LVar| match apply_vterm(&store.subst, Term::Lit(Lit::Var(*x))) {
        Term::Lit(Lit::Var(y)) => y,
        _ => *x,
    };
    let merge = sys.cert_log().and_then(|l| {
        l.merges()
            .iter()
            .rev()
            .find(|(ids, _)| ids.iter().any(|x| now(x) == *i))
            .map(|(ids, disj)| {
                json!({
                    "ids": ids.iter().map(var).collect::<Vec<_>>(),
                    "disj": disj,
                    "pending": store.conj.iter().any(|d| d.split_id.0 == *disj),
                })
            })
    });
    Some(json!({"nodeFact": current.map(fact), "merge": merge}))
}

/// The key of a proof node's reference to the lists of the cases of its
/// application that do not fit (by their addresses; see [`ExportedProof`]).
const UNFIT_REF: &str = "$unfit";

/// Replace each node's `{"$unfit": [lists]}` by the indices in
/// `prunedOther` of the entries of those lists, sorted and once each.
fn resolve_unfit(v: &mut Value, places: &BTreeMap<usize, Vec<usize>>) {
    match v {
        Value::Object(m) => {
            if let Some(refs) = m.get("prunedOther").and_then(|p| p.get(UNFIT_REF)) {
                let mut at: Vec<usize> = refs
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(Value::as_u64)
                    .flat_map(|l| places.get(&(l as usize)).into_iter().flatten().copied())
                    .collect();
                at.sort_unstable();
                at.dedup();
                m.insert("prunedOther".into(), json!(at));
            }
            if let Some(Value::Array(cases)) = m.get_mut("cases") {
                for c in cases {
                    if let Some(p) = c.get_mut("proof") {
                        resolve_unfit(p, places);
                    }
                }
            }
        }
        _ => {}
    }
}

/// The file for a lemma whose proof could not be exported.
pub fn error_certificate(theory: &str, lemma: &str, backend: &str, error: &str) -> String {
    json!({
        "version": CERT_FORMAT_VERSION,
        "backend": backend,
        "theory": theory,
        "lemma": lemma,
        "error": error,
    })
    .to_string()
}

/// Whether a reason for being outside the fragment is a contradiction that
/// the checker does not have (`contradiction <kind>`, the `unsupported` of a
/// leaf of the proof tree or of a branch dropped while precomputing a
/// source): the log of such a proof is complete, and only the branches that
/// the contradiction closes have no counterpart in the checker.
fn is_contradiction_reason(reason: &str) -> bool {
    reason.starts_with("contradiction ")
}

/// Whether `--cert-force` writes the proof of a certificate with this
/// reason: a contradiction the checker does not have, or a `last` atom of
/// the lemma, a restriction or a reused lemma (the log is complete; the
/// checker has no `last` outside the induction hypothesis).
fn is_forceable_reason(reason: &str) -> bool {
    is_contradiction_reason(reason) || reason == USER_LAST_REASON
}

/// The reason of a `last` atom in the lemma's initial system.
const USER_LAST_REASON: &str = "last atom";

/// The certificate file for a lemma: the proof tree with the sources it
/// refers to, or the reason why the proof is outside the checker's fragment.
/// With `force` (`--cert-force`), a proof that is outside only by
/// contradictions the checker does not have or by a `last` atom of its
/// initial system (see `is_forceable_reason`) still gets its proof tree,
/// with `fragment: false`, the reasons, and `forced: true`.
pub fn certificate(
    theory: &str,
    lemma: &str,
    backend: &str,
    tree: Result<ExportedProof, ExportError>,
    session: &CertSession,
    force: bool,
) -> Result<String, String> {
    let mut out = String::new();
    certificate_into(theory, lemma, backend, tree, session, force, None, &mut out)?
        .map_err(|e| e.to_string())?;
    Ok(out)
}

/// [`certificate`], written to `w` as it is made (a large certificate is
/// not held in memory as a whole).  `Err` if there is no certificate (as
/// for [`certificate`]); then nothing has been written.  `Ok(Err(e))` if
/// writing failed. A successful proof returns its header and root method.
/// Diagnostics are already small and need no separate summary.
pub fn write_certificate(
    theory: &str,
    lemma: &str,
    backend: &str,
    tree: Result<ExportedProof, ExportError>,
    session: &CertSession,
    force: bool,
    dir: &std::path::Path,
    w: &mut dyn std::io::Write,
) -> Result<std::io::Result<Option<Value>>, String> {
    let mut out = WriteOut { w, err: None };
    let stored = certificate_into(
        theory,
        lemma,
        backend,
        tree,
        session,
        force,
        Some(dir),
        &mut out,
    )?;
    Ok(out.err.map_or(stored, Err))
}

/// The name of the theory file of the certificates of `theory` (in the
/// directory of the certificates).
pub fn theory_file_name(theory: &str) -> String {
    format!("{theory}.theory.jsonl")
}

/// Emit the referenced theory records first when writing to a directory.
/// A replay error leaves the lemma output untouched.
#[allow(clippy::too_many_arguments)]
fn certificate_into(
    theory: &str,
    lemma: &str,
    backend: &str,
    tree: Result<ExportedProof, ExportError>,
    session: &CertSession,
    force: bool,
    dir: Option<&std::path::Path>,
    out: &mut impl TextOut,
) -> Result<std::io::Result<Option<Value>>, String> {
    let outside = |reasons: std::collections::BTreeSet<String>| {
        let reasons: Vec<String> = reasons.into_iter().collect();
        json!({
            "version": CERT_FORMAT_VERSION,
            "backend": backend,
            "theory": theory,
            "lemma": lemma,
            "fragment": false,
            "reasons": reasons,
        })
    };
    let mut ex = match tree {
        Err(ExportError::Replay(msg)) => return Err(format!("certificate replay failed: {msg}")),
        Err(ExportError::Prove(e)) => return Err(format!("certificate replay failed: {e:?}")),
        Ok(ex) => ex,
    };
    let entries = session.entries();
    // The logs of the file, as a tree; the sources the file refers to: those
    // of the proof (its `source` events, the sources it applies without a
    // case, the cases that do not fit).
    let mut table = LogTable::default();
    let log_ids: Vec<usize> = ex
        .logs
        .iter()
        .zip(&ex.skips)
        .map(|(log, &skip)| table.add(log, skip))
        .collect();
    let unfit: Vec<Value> = ex
        .unfit
        .iter()
        .map(|p| pruned_entry(p, false, &mut table))
        .collect();
    let mut numbering = Numbering::default();
    numbering.note_value(&ex.proof, &[], &[]);
    unfit.iter().for_each(|e| numbering.note_value(e, &[], &[]));
    table.note_sources(&mut numbering);
    ex.used.iter().for_each(|&k| numbering.note(k));
    // and those that these refer to, for the reasons
    let mut closure = numbering.order.clone();
    let mut next = 0;
    while let Some(&k) = closure.get(next) {
        next += 1;
        let Some(entry) = entries.get(k) else {
            return Err(format!(
                "certificate: source {k} is not in the session's table"
            ));
        };
        let mut inner = Numbering::default();
        for log in &entry.cases {
            log.iter().for_each(|e| inner.note_text(e));
        }
        for part in Derivation::parts(&entry.derivation) {
            part.pruned.iter().for_each(|p| inner.note_pruned(p));
            part.used.iter().for_each(|&r| inner.note(r));
        }
        for r in inner.order {
            if !closure.contains(&r) {
                closure.push(r);
            }
        }
    }

    let mut scan = Outside {
        logs: &ex.logs,
        seen: vec![false; ex.logs.len()],
        blocks: SeenBlocks::default(),
        texts: Default::default(),
        reasons: std::collections::BTreeSet::new(),
    };
    collect_outside(&ex.proof, &mut scan);
    if ex.user_last {
        scan.reasons.insert(USER_LAST_REASON.to_string());
    }
    ex.unfit
        .iter()
        .for_each(|p| collect_outside_pruned(p, &mut scan));
    for &k in &closure {
        let entry = &entries[k];
        collect_outside(&entry.goal, &mut scan);
        for log in &entry.cases {
            collect_outside_events(log, &mut scan);
        }
        for part in Derivation::parts(&entry.derivation) {
            part.pruned
                .iter()
                .for_each(|p| collect_outside_pruned(p, &mut scan));
        }
    }
    let forced =
        force && !scan.reasons.is_empty() && scan.reasons.iter().all(|r| is_forceable_reason(r));
    if !scan.reasons.is_empty() && !forced {
        out.push_str(&outside(scan.reasons).to_string());
        return Ok(Ok(None));
    }
    let theory_file = theory_file_name(theory);
    let (rules_digest, rules_line) =
        theory_record("rules", std::mem::take(&mut ex.rules).to_string());
    let mut digests = Vec::with_capacity(numbering.order.len());
    {
        // Only source serialization and publication are shared. No proof
        // search, replay or writes to the lemma writer occur under this lock.
        // Taking the index makes every error a cache miss on the next call.
        let path = dir.map(|d| d.join(&theory_file));
        let mut published = session.published.lock().unwrap_or_else(|e| e.into_inner());
        let mut sources = BTreeMap::new();
        let mut records = Vec::new();
        let current = path.as_ref().is_some_and(|p| {
            *p == published.path
                && published.size != 0
                && p.metadata().is_ok_and(|m| m.len() == published.size)
        });
        if current {
            sources = std::mem::take(&mut published.sources);
        }
        if path.is_some() && (!current || published.rules != rules_digest) {
            records.push((rules_digest.clone(), rules_line));
        }
        for &k in &numbering.order {
            digests.push(source_digest(
                &mut sources,
                &entries,
                k,
                &mut Vec::new(),
                &mut records,
            )?);
        }
        if let Some(path) = path {
            if !records.is_empty()
                && let Err(e) = store_theory_records(&path, theory, &records)
            {
                return Ok(Err(e));
            }
            *published = PublishedTheory {
                size: path.metadata().map_or(0, |m| m.len()),
                path,
                rules: rules_digest.clone(),
                sources,
            };
        }
    }
    let ids = &numbering.ids;
    let texts: Vec<String> = unfit
        .iter()
        .map(|e| {
            let mut text = String::new();
            write_text(&e.to_string(), ids, &mut text);
            text
        })
        .collect();
    // in a fixed order and without repetitions
    let mut other: Vec<&str> = texts.iter().map(String::as_str).collect();
    other.sort_unstable();
    other.dedup();
    // the entries of each application's list, by their places in `other`
    let places: BTreeMap<usize, Vec<usize>> = ex
        .unfit_lists
        .iter()
        .map(|(list, (start, len))| {
            let at = texts[*start..start + len]
                .iter()
                .filter_map(|t| other.binary_search(&t.as_str()).ok())
                .collect();
            (*list, at)
        })
        .collect();
    resolve_unfit(&mut ex.proof, &places);
    let mut head = if forced {
        let mut head = outside(scan.reasons);
        head["forced"] = true.into();
        head
    } else {
        json!({
            "version": CERT_FORMAT_VERSION,
            "backend": backend,
            "theory": theory,
            "lemma": lemma,
        })
    };
    // A small report for the driver. The root method selects the Lean
    // checker. The proof and its source references stay in the file.
    head["theoryFile"] = theory_file.into();
    let mut summary = head.clone();
    summary["proof"] = json!({"method": ex.proof.get("method")});
    // the restrictions of a proof by induction (see "Induction")
    if ex.proof.get("method").and_then(Value::as_str) == Some("induction")
        && !ex.restrictions.is_null()
    {
        head["restrictions"] = std::mem::take(&mut ex.restrictions);
    }
    head["rules"] = rules_digest.into();
    head["sources"] = digests.into();
    let head = head.to_string();
    out.push_str(head.strip_suffix('}').unwrap_or(&head));
    out.push_str(",\"logs\":");
    table.write(ids, out);
    out.push_str(",\"proof\":");
    write_expanded(&ex.proof, &log_ids, &ex.snapshots, ids, out);
    out.push_str(",\"prunedOther\":[");
    for (i, o) in other.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(o);
    }
    out.push_str("]}");
    Ok(Ok(Some(summary)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn forbidden_exp_requires_a_power_without_known_base_variables() {
        use crate::constraint::constraints::LessAtom;
        use crate::constraint::solver::{context::ProofContext, contradictions::Contradiction};
        use crate::constraint::system::System;
        use crate::fact::{kd_fact, ku_fact};
        use crate::rule::Rule;
        use tamarin_term::algebra_session::AlgebraSession;
        use tamarin_term::builtin::{exp, inv, msg_var, mult, pub_var};
        let Some(mp) = tamarin_test_support::require_maude_path() else {
            return;
        };
        let h = AlgebraSession::start(&mp, tamarin_term::maude_sig::dh_maude_sig()).unwrap();
        let ctx = ProofContext::new(h, vec![]);
        let i = LVar::new("i", LSort::Node, 0);
        let j = LVar::new("j", LSort::Node, 0);
        let x = msg_var("x", 0);
        let y = msg_var("y", 0);
        let g = pub_var("g", 0);
        let z = msg_var("z", 0);
        // The cancellation rows of d_exp, with or without a factor left.
        let fields = |base: LNTerm, power: bool| {
            let (ku, conc) = if power {
                (
                    mult(y.clone(), inv(z.clone())),
                    exp(base.clone(), y.clone()),
                )
            } else {
                (inv(z.clone()), base.clone())
            };
            let mut sys = System::empty();
            sys.add_node(
                j,
                Rule::new(
                    RuleInfo::Intr(IntrRuleACInfo::Coerce),
                    vec![],
                    vec![],
                    vec![ku_fact(x.clone())],
                ),
            );
            sys.add_less(LessAtom::new(j, i, Reason::Adversary));
            sys.add_node(
                i,
                Rule::new(
                    RuleInfo::Intr(IntrRuleACInfo::DestrRule {
                        name: b"_exp".to_vec(),
                        remaining_applications: 0,
                        rhs_is_proper_subterm: false,
                        rhs_is_constant: false,
                        funs: vec![],
                    }),
                    vec![kd_fact(exp(base, z.clone())), ku_fact(ku)],
                    vec![kd_fact(conc)],
                    vec![],
                ),
            );
            contradiction_fields(&ctx, &sys, Some(&Contradiction::ForbiddenExp))
                .unwrap()
                .into_iter()
                .collect::<BTreeMap<_, _>>()
        };
        let power = fields(g.clone(), true);
        assert_eq!(power["witness"], json!({"node": var(&i), "known": []}));
        assert!(!power.contains_key("unsupported"));
        let bare = fields(g, false);
        assert_eq!(bare["witness"], power["witness"]);
        assert_eq!(bare["unsupported"], "contradiction ForbiddenExp");
        let known = fields(x.clone(), true);
        assert_eq!(known["witness"]["known"][0]["node"], var(&j));
        assert_eq!(known["unsupported"], "contradiction ForbiddenExp");
    }

    /// `inTrace`: a node of the graph, the last node, or the time of an
    /// unsolved action goal, in the order Tamarin's `isInTrace` asks;
    /// `null` for a node of none of them.
    #[test]
    fn in_trace_says_why_a_node_is_in_the_trace() {
        use crate::constraint::system::System;
        let node = |n: &str| LVar::new(n, LSort::Node, 0);
        let mut sys = System::empty();
        let rule = crate::rule::Rule::new(
            RuleInfo::Intr(IntrRuleACInfo::Coerce),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        sys.add_node(node("n"), rule);
        sys.set_last_atom(Some(node("l")));
        let fa = crate::fact::proto_fact(crate::fact::Multiplicity::Linear, "A", vec![]);
        sys.add_goal(Goal::Action(node("a"), fa.clone()));
        sys.add_goal(Goal::Action(node("n"), fa.clone()));
        assert_eq!(in_trace(&sys, &node("n")), json!({"node": var(&node("n"))}));
        assert_eq!(in_trace(&sys, &node("l")), json!("last"));
        assert_eq!(in_trace(&sys, &node("a")), json!({"action": fact(&fa)}));
        assert_eq!(in_trace(&sys, &node("x")), Value::Null);
    }

    #[test]
    fn pairing_keeps_equation_store_details() {
        let point = json!({"a":[],"f":"EMap","k":"c-builtin"});
        let product = json!({"a":[],"f":"Mult","k":"ac-builtin"});
        let unknown = json!({"a":[],"f":"Other","k":"c-builtin"});
        let xor = json!({"a":[],"f":"Xor","k":"ac-builtin"});
        assert!(!outside_builtin_in(&json!([point, product]).to_string()));
        assert!(outside_builtin_in(&json!([point, unknown]).to_string()));
        assert!(outside_builtin_in(&json!([point, xor]).to_string()));
    }

    /// A `last` atom is encoded as `{"last": term}` and marks nothing: the
    /// reason `last atom` is one of the initial system (`has_last_atom`),
    /// which `--cert-force` writes anyway, as a contradiction the checker
    /// does not have; the other reasons it does not.
    #[test]
    fn a_last_atom_is_a_reason_only_in_the_initial_system() {
        let i = Term::Lit(Lit::Var(BVar::Free(LVar::new("i", LSort::Node, 0))));
        let last = Guarded::Atom(ProtoAtom::Last(i.clone()));
        assert_eq!(formula(&last), json!({"ato": {"last": bterm(&i)}}));
        let neg = crate::guarded::gnot(&last);
        assert!(has_last_atom(&neg) && has_last_atom(&last));
        assert!(!has_last_atom(&Guarded::Atom(ProtoAtom::Less(
            i.clone(),
            i
        ))));
        assert!(is_forceable_reason(USER_LAST_REASON));
        assert!(is_forceable_reason(
            "contradiction NonInjectiveFactInstance"
        ));
        assert!(!is_forceable_reason("negated subterm atom"));
        assert!(!is_forceable_reason("induction"));
    }

    /// `from` of `eqDisj`: none on a first listing; after a `rename` that
    /// re-sorts the alternatives, the index of each in the listing before;
    /// the last `eqSimp` is the listing a snapshot refers to; a source
    /// case's listings, renamed by the application's `inst`, are those of
    /// the ids `disjImport` gives them.
    #[test]
    fn eq_disj_from_follows_the_last_listing() {
        let x = LVar::new("x", LSort::Msg, 1);
        let y = LVar::new("y", LSort::Msg, 1);
        let x2 = LVar::new("x", LSort::Msg, 9);
        let alt = |v: &LVar, c: &str| json!([{"v": var(v), "t": {"c": c, "t": "pub"}}]);
        let last_from = |log: &CertLog| -> Vec<Value> {
            let ev = event_value(log.events().iter().last().unwrap());
            assert_eq!(ev["ev"], "eqDisj");
            ev["conj"]
                .as_array()
                .unwrap()
                .iter()
                .map(|c| c.get("from").cloned().unwrap_or(Value::Null))
                .collect()
        };
        let mut log = CertLog::new(None);
        log.sync_disj(json!([{"id": 0, "substs": [alt(&x, "a"), alt(&y, "b")]}]));
        assert_eq!(last_from(&log), vec![Value::Null]);
        // y < x2 after x -> x2: the store re-sorts the set
        log.push(rename_event(&[(x, x2)], |_| false));
        log.sync_disj(json!([{"id": 0, "substs": [alt(&y, "b"), alt(&x2, "a")]}]));
        assert_eq!(last_from(&log), vec![json!([1, 0])]);
        // an eqSimp listing in between
        log.push(json!({"ev": "eqSimp", "id": 0, "rule": "minimize", "substs": [alt(&x2, "a")]}));
        log.sync_disj(json!([{"id": 0, "substs": [alt(&x2, "a")]}]));
        assert_eq!(last_from(&log), vec![json!([0])]);
        // a case's disjunction 3 comes in as 5 under inst x -> y
        let mut case = CertLog::new(None);
        case.sync_disj(json!([{"id": 3, "substs": [alt(&x, "c"), alt(&x, "d")]}]));
        log.stage_import(&case, &[(x, y)]);
        log.push(json!({"ev": "disjImport", "ids": [[3, 5]]}));
        log.sync_disj(json!([{"id": 0, "substs": [alt(&x2, "a")]},
                             {"id": 5, "substs": [alt(&y, "c"), alt(&y, "d")]}]));
        assert_eq!(last_from(&log), vec![json!([0]), json!([0, 1])]);
    }

    /// `instance` of an `eqs` event: matching modulo AC finds the
    /// substitution of the unifier's local variables, checked by applying it.
    #[test]
    fn instance_of_matches_a_unifier_modulo_ac() {
        use tamarin_term::subst::{apply_vterm, Subst};
        let v = |n: &'static str, i: u64| Term::Lit(Lit::Var(LVar::new(n, LSort::Msg, i)));
        let union = |args: Vec<LNTerm>| tamarin_term::term::f_app_ac(AcSym::Union, args);
        let x = LVar::new("x", LSort::Msg, 0);
        let w = LVar::new("w", LSort::Msg, 0);
        // x -> a ++ b ++ c, w -> c
        let subst = Subst::from_list(vec![
            (x, union(vec![v("a", 1), v("b", 1), v("c", 1)])),
            (w, v("c", 1)),
        ]);
        // x -> y ++ z, w -> z: y must take a ++ b
        let unifier = crate::tools::equation_store::LNSubstVFresh::from_list(vec![
            (x, union(vec![v("y", 2), v("z", 2)])),
            (w, v("z", 2)),
        ]);
        let sigma = instance_of(&unifier, &subst).expect("an instance");
        let sigma = Subst::from_list(sigma);
        for (dom, pattern) in unifier.iter() {
            assert_eq!(
                apply_vterm(&sigma, pattern.clone()),
                apply_vterm(&subst, Term::Lit(Lit::Var(*dom)))
            );
        }
        assert_eq!(
            sigma.image_of(&LVar::new("y", LSort::Msg, 2)),
            Some(&union(vec![v("a", 1), v("b", 1)]))
        );
        // no instance: w -> a, which is not the z of x
        let subst = Subst::from_list(vec![(x, union(vec![v("a", 1), v("b", 1)])), (w, v("d", 1))]);
        assert!(instance_of(&unifier, &subst).is_none());
    }

    fn events(log: &CertLog) -> Vec<Value> {
        log.events().iter().map(|e| event_value(e)).collect()
    }

    #[test]
    fn a_subst_event_is_written_when_the_applied_substitution_changes() {
        use crate::tools::equation_store::LNSubst;
        let v = |n: &'static str, i: u64| Term::Lit(Lit::Var(LVar::new(n, LSort::Msg, i)));
        let x = LVar::new("x", LSort::Msg, 1);
        let y = LVar::new("y", LSort::Msg, 1);
        let s1: LNSubst = tamarin_term::subst::Subst::from_list(vec![(x.clone(), v("a", 1))]);
        let s2: LNSubst = tamarin_term::subst::Subst::from_list(vec![
            (x.clone(), v("a", 1)),
            (y.clone(), v("b", 1)),
        ]);
        let s3: LNSubst = tamarin_term::subst::Subst::from_list(vec![(y.clone(), v("c", 1))]);
        let mut log = CertLog::new(None);
        log.subst_applied(&s1, true);
        // the same substitution again within the application: nothing
        log.subst_applied(&s1, false);
        // another one: written, as the change of its domain
        log.subst_applied(&s2, false);
        // the start of an application: always written
        log.subst_applied(&s2, true);
        // y's image changes, x leaves the domain
        log.subst_applied(&s3, false);
        assert_eq!(
            events(&log),
            vec![
                json!({"ev": "subst", "add": [var(&x)]}),
                json!({"ev": "subst", "add": [var(&y)]}),
                json!({"ev": "subst"}),
                json!({"ev": "subst", "del": [var(&x)]}),
            ]
        );
    }

    /// The logs of `table`, as written.
    fn written(table: &LogTable) -> Value {
        let mut out = String::new();
        table.write(&BTreeMap::new(), &mut out);
        serde_json::from_str(&out).expect("the logs are JSON")
    }

    #[test]
    fn only_flushed_sources_are_shared_between_lemmas() {
        use std::fs;
        let session = CertSession::default();
        session
            .table
            .lock()
            .unwrap()
            .entries
            .push(Arc::new(SourceEntry {
                goal: json!({"ev":"test"}),
                refined: false,
                cases: vec![],
                systems: vec![],
                derivation: None,
            }));
        let tree = || {
            Ok(ExportedProof {
                proof: json!({"srcId": source_ref(0)}),
                unfit: vec![],
                unfit_lists: BTreeMap::new(),
                used: vec![0],
                logs: vec![],
                skips: vec![],
                snapshots: vec![],
                rules: json!({}),
                user_last: false,
                restrictions: Value::Null,
            })
        };
        let dir = std::env::temp_dir().join(format!("tamarin_records_{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let write = |dir: &std::path::Path, out: &mut Vec<u8>| {
            write_certificate("T", "L", "native", tree(), &session, false, dir, out).unwrap()
        };
        // An in-memory export and a failed file write must not poison
        // the next worker's first publication of this shared source.
        let expected = certificate("T", "L", "native", tree(), &session, false).unwrap();
        let mut lemma = Vec::new();
        let next = dir.join("next");
        assert!(write(&next, &mut lemma).is_err());
        assert!(lemma.is_empty());
        fs::create_dir(&next).unwrap();
        for path in [&dir, &next] {
            for _ in 0..2 {
                lemma.clear();
                write(path, &mut lemma).unwrap();
                assert_eq!(lemma, expected.as_bytes());
            }
            let file = path.join(theory_file_name("T"));
            let records = fs::read_to_string(&file).unwrap();
            let lines: Vec<Value> = records
                .lines()
                .map(|s| serde_json::from_str(s).unwrap())
                .collect();
            let proof: Value = serde_json::from_slice(&lemma).unwrap();
            assert_eq!(lines.len(), 3);
            assert_eq!(proof["rules"], lines[1]["digest"]);
            assert_eq!(proof["sources"][0], lines[2]["digest"]);
            // Even a complete digest must not hide an interrupted append.
            let partial = records.trim_end();
            fs::write(&file, partial).unwrap();
            lemma.clear();
            let err = write(path, &mut lemma).unwrap_err();
            assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);
            assert!(lemma.is_empty());
            assert_eq!(fs::read_to_string(&file).unwrap(), partial);
            fs::remove_file(file).unwrap();
        }
        fs::remove_dir(next).unwrap();
        fs::remove_dir(dir).unwrap();
    }

    #[test]
    fn packed_fields_are_local_to_the_table_and_preserve_order_and_sort() {
        let x = json!({"i":1,"n":"x","s":"msg"});
        let t = json!({"i":1,"n":"x","s":"node"});
        let arm = json!({"ev":"eqs","unifiers":[[1],[2]],"chosen":[],"free":[],
                         "eqs":[[1,2]],"posed":[[1,2]]});
        let mut log = CertLog::new(None);
        log.push(
            json!({"ev":"source","srcId":source_ref(5),"new":[x],"inst":[[x,t]],"app":[
                {"ev":"rename","map":[[t,x]],"eliminated":[t]},arm
            ]}),
        );
        log.push(arm.clone());
        log.push(json!({"ev":"eqs","unifiers":[[2],[1]],"eqs":[],"posed":[[1,2]]}));
        log.push(arm);
        let mut table = LogTable::default();
        table.add(log.events(), 0);
        let mut out = String::new();
        table.write(&BTreeMap::from([(5, 0)]), &mut out);
        let got: Value = serde_json::from_str(&out).unwrap();
        let packed = json!({"ev":"eqs","unifiers":0,"chosen":0,"free":[],
                            "eqs":0,"posed":[[1,2]]});
        assert_eq!(
            got,
            json!({
                "entries":[{"ev":[0,1,2,1]}], "vars":[x,t], "unifiers":[[[1],[2]],[[2],[1]]],
                "events":[
                    {"ev":"source","srcId":0,"new":[0],"inst":[[0,1]],"app":[
                        {"ev":"rename","map":[[1,0]],"eliminated":[1]},packed
                    ]},
                    packed,{"ev":"eqs","unifiers":1,"eqs":[],"posed":[[1,2]]}
                ]
            })
        );
    }

    #[test]
    fn deep_events_keep_inline_fields_and_source_numbers() {
        // A term can exceed serde_json's parse depth. The writer already
        // holds valid JSON and can emit the event without sharing fields.
        let mut deep = Value::Null;
        for _ in 0..160 {
            deep = Value::Array(vec![deep]);
        }
        let mut log = CertLog::new(None);
        log.push(json!({"ev":"node","rule":deep}));
        log.push(json!({"ev":"source","srcId":source_ref(17),
                        "new":[{"i":1,"n":"x","s":"msg"}],"app":[{"ev":"eqs","posed":[deep]}]}));
        let mut table = LogTable::default();
        table.add(log.events(), 0);
        let mut out = String::new();
        table.write(&BTreeMap::from([(17, 2)]), &mut out);
        assert!(!out.contains("$src"));
        let shallow: Value = serde_json::from_str(&out.replace(&deep.to_string(), "null")).unwrap();
        assert_eq!(shallow["events"][1]["srcId"], 2);
        assert_eq!(shallow["events"][1]["new"][0]["n"], "x");
        assert_eq!(shallow["entries"][0]["ev"], json!([0, 1]));
    }

    #[test]
    fn interning_text_preserves_distinct_log_prefixes() {
        let sink = CertSink::new();
        let mut a = CertLog::new(Some(sink.clone()));
        let mut b = CertLog::new(Some(sink));
        let event = json!({"ev": "solveGoal"});
        a.push(event.clone());
        b.push(event.clone());
        let x = a.events().iter().next().unwrap();
        let y = b.events().iter().next().unwrap();
        assert!(Arc::ptr_eq(x.as_ref(), y.as_ref()));
        let mut table = LogTable::default();
        assert_eq!(table.add(a.events(), 0), 0);
        assert_eq!(table.add(b.events(), 0), 1);
        assert_eq!(
            written(&table),
            json!({"events":[event], "entries":[{"ev":[0]}, {"ev":[0]}], "vars":[], "unifiers":[]})
        );
    }

    #[test]
    fn only_immediate_unification_failures_share_a_chain_marker() {
        let sink = CertSink::for_source(false);
        let mut goal = CertLog::new(Some(sink.clone()));
        let solve = json!({"ev": "solveGoal", "goal": {"ev": "chain"}});
        goal.push(solve.clone());
        goal.begin_chain();
        let dead = json!({"ev": "eqs", "dead": true, "reason": "noUnifier", "unifiers": []});
        let edges = json!({"ev": "edges", "edges": [[0,1]]});
        let mut direct = goal.clone();
        direct.push(json!({"ev": "chainDirect"}));
        direct.push(edges.clone());
        direct.push(dead.clone());
        direct.prune("eqStore");
        let mut extended = goal.clone();
        extended.push(json!({"ev": "node", "variants": false}));
        extended.push(json!({"ev": "exploitKU"}));
        extended.push(json!({"ev": "less"}));
        extended.push(json!({"ev": "requiresKU"}));
        extended.push(json!({"ev": "chainExt"}));
        extended.push(edges.clone());
        for other in [
            json!({"ev": "eqDisj"}),
            json!({"ev": "eqs", "dead": true, "reason": "emptyDisj", "unifiers": []}),
            json!({"ev": "eqs", "dead": true, "reason": "noUnifier", "unifiers": [[]]}),
        ] {
            let mut branch = extended.clone();
            branch.push(other);
            branch.prune("eqStore");
        }
        extended.push(dead.clone());
        extended.prune("eqStore");
        let pruned = sink.drain();
        assert_eq!(pruned.len(), 5);
        let mut table = LogTable::default();
        for i in [0, 4] {
            assert_eq!(
                pruned_entry(&pruned[i], true, &mut table),
                json!({"why": "deadChain", "phase": "precompute", "log": 0})
            );
        }
        assert_eq!(
            written(&table),
            json!({"events":[solve], "entries":[{"ev":[0]}], "vars":[], "unifiers":[]})
        );
        assert!(pruned[1..4]
            .iter()
            .all(|p| p.why == "eqStore" && p.log.len() > 1));
        // Normal proof steps, debug exports and case applications always
        // keep the actual unification failure.
        for (sink, app) in [
            (CertSink::new(), false),
            (CertSink::for_source(true), false),
            (CertSink::for_source(false), true),
        ] {
            let mut branch = CertLog::new(Some(sink.clone()));
            branch.push(solve.clone());
            if app {
                branch.set_app(1, 0, 1);
            }
            branch.begin_chain();
            branch.push(json!({"ev": "chainDirect"}));
            branch.push(edges.clone());
            branch.push(dead.clone());
            branch.prune("eqStore");
            let full = sink.drain();
            assert_eq!(full[0].why, "eqStore");
            assert_eq!(full[0].log.len(), 4);
        }
    }

    #[test]
    fn a_deep_pruning_witness_survives_interning() {
        let sink = CertSink::new();
        let mut log = CertLog::new(Some(sink.clone()));
        let witness = (0..135).fold(Value::Null, |v, _| Value::Array(vec![v]));
        log.prune_with("contradiction", vec![("witness", witness.clone())]);
        let entry = pruned_entry(&sink.drain()[0], true, &mut LogTable::default());
        assert_eq!(entry["witness"], witness);
    }

    #[test]
    fn an_application_of_a_source_case_holds_the_events_after_the_case_log() {
        let sink = CertSink::new();
        let mut log = CertLog::new(Some(sink.clone()));
        log.push(json!({"ev": "solveGoal"}));
        log.set_app(7, 2, log.events().len());
        log.push(json!({"ev": "rename"}));
        let (app, app_events) = log.app_events().expect("an application");
        assert_eq!(
            app,
            SourceApp {
                src: 7,
                case: 2,
                base: 1
            }
        );
        assert_eq!(app_events, vec![json!({"ev": "rename"})]);
        log.prune("eqStore");
        let pruned = sink.drain();
        assert_eq!(pruned.len(), 1);
        let mut table = LogTable::default();
        assert_eq!(
            pruned_entry(&pruned[0], false, &mut table),
            json!({"why": "eqStore", "srcId": {"$src": 7}, "caseId": 2, "phase": "apply",
                   "log": 0})
        );
        assert_eq!(
            written(&table),
            json!({"events":[{"ev":"rename"}], "entries":[{"ev":[0]}], "vars":[], "unifiers":[]})
        );
    }

    #[test]
    fn a_branch_of_a_precomputation_is_of_its_own_source() {
        let sink = CertSink::new();
        let mut log = CertLog::new(Some(sink.clone()));
        log.push(json!({"ev": "solveGoal"}));
        log.prune_with(
            "system",
            vec![("method", json!("contradiction /* cyclic */"))],
        );
        let pruned = sink.drain();
        let mut table = LogTable::default();
        assert_eq!(
            pruned_entry(&pruned[0], true, &mut table),
            json!({"why": "system", "method": "contradiction /* cyclic */",
                   "phase": "precompute", "log": 0})
        );
    }

    #[test]
    fn a_log_shares_with_the_branch_it_parted_from_last() {
        let mut log = CertLog::new(None);
        log.push(json!({"ev": "step", "id": 0}));
        let mut a = log.clone();
        a.push(json!({"ev": "a"}));
        log.push(json!({"ev": "b"}));
        let mut b = log.clone();
        b.push(json!({"ev": "c"}));
        log.push(json!({"ev": "d"}));
        let mut table = LogTable::default();
        table.add(a.events(), 0);
        table.add(b.events(), 0);
        table.add(log.events(), 0);
        // the third log parts from the first after one event, from the
        // second after two: it shares the two
        assert_eq!(
            written(&table),
            json!({
                "events":[{"ev":"step","id":0}, {"ev":"a"}, {"ev":"b"}, {"ev":"c"}, {"ev":"d"}],
                "vars":[], "unifiers":[],
                "entries":[{"ev":[0,1]},
                {"base": 0, "from": 0, "n": 1, "ev": [2,3]},
                {"base": 1, "from": 0, "n": 2, "ev": [4]}]
            })
        );
    }

    #[test]
    fn a_log_that_continues_another_names_the_shared_events() {
        let mut log = CertLog::new(None);
        log.push(json!({"ev": "step", "id": 0}));
        log.push(json!({"ev": "solveGoal"}));
        let mut a = log.clone();
        a.push(json!({"ev": "a"}));
        let mut b = log.clone();
        b.push(json!({"ev": "b"}));
        let mut table = LogTable::default();
        assert_eq!(table.add(a.events(), 0), 0);
        assert_eq!(table.add(b.events(), 0), 1);
        // the same log again: the same number
        assert_eq!(table.add(a.events(), 0), 0);
        assert_eq!(
            written(&table),
            json!({
                "events":[{"ev":"step","id":0}, {"ev":"solveGoal"}, {"ev":"a"}, {"ev":"b"}],
                "vars":[], "unifiers":[],
                "entries":[{"ev":[0,1,2]}, {"base": 0, "from": 0, "n": 2, "ev": [3]}]
            })
        );
    }

    #[test]
    fn a_step_reads_the_sources_applied_since_it_started() {
        let sink = CertSink::new();
        sink.note_source(4);
        assert_eq!(sink.take_applied(), vec![4]);
        assert_eq!(sink.take_applied(), Vec::<usize>::new());
        sink.note_source(4);
        sink.note_source(2);
        assert_eq!(sink.take_applied(), vec![4, 2]);
        // the sources of the whole proof stay noted once each
        assert_eq!(sink.drain_sources(), vec![4, 2]);
    }

    #[test]
    fn references_to_sources_get_the_numbers_of_the_file() {
        let mut numbering = Numbering::default();
        numbering.note_text(r#"{"ev":"source","srcId":{"$src":5}}"#);
        numbering.note(3);
        numbering.note(5);
        let mut out = String::new();
        write_text(
            r#"[{"$src":3},{"$src":5},{"$src":9}]"#,
            &numbering.ids,
            &mut out,
        );
        assert_eq!(out, "[1,0,null]");
        let mut out = String::new();
        write_expanded(
            &json!({"a": [source_ref(5)]}),
            &[],
            &[],
            &numbering.ids,
            &mut out,
        );
        assert_eq!(out, r#"{"a":[0]}"#);
    }
}
