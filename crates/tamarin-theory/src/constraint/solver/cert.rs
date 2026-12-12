//! Proof-certificate export: the log of solver events that a constraint
//! system carries while a found proof is replayed for export.
//!
//! The log is `None` on every system unless an export is running, so the
//! prover's behaviour without the option is unchanged.  It takes no part in
//! the equality, ordering or hashing of systems.  Events are immutable JSON
//! values in the names the system had when they were recorded; the renaming
//! at the end of a proof step is itself an event (`rename`).
//!
//! The format is the one the Lean checker's certificate builder reads
//! (`TamarinDyLean/Cert/Builder.lean`): see the encoders below.
//!
//! # The file (format version 5)
//!
//! `{"version": 5, "backend", "theory", "lemma", "rules", "sources":
//! [source], "proof": node, "prunedOther": [pruned]}`.  `rules` is
//! `{"protocol", "construct", "destruct"}`: the theory's rules as the solver
//! uses them, each a list of rules as in `node` (`rule`) in the solver's
//! order: Tamarin's `crProtocol` (the intruder rules that neither
//! construct nor destruct, then the protocol rules), `crConstruct` (the
//! construction rules and `coerce`) and `crDestruct` (the destruction
//! rules).  A premise goal draws its candidates from
//! `protocol` and `construct`, an action at a new node from the rules of
//! all three with an action, and a chain extension from `destruct`.  A
//! proof by induction also has `restrictions` (see "Induction and the last
//! node").  For a proof outside the
//! checker's fragment the file has `"fragment": false` and `reasons` (a
//! sorted list of what is outside) instead of `sources`, `proof` and
//! `prunedOther` (but see "Forced export"); for a proof that could not be
//! replayed, `error`.
//!
//! A proof node is `{"method", "goal", "srcId", "log", "cases": [{"name",
//! "proof"}], "pruned": [pruned]}`: `method` as Tamarin prints it, `goal` the
//! goal that the method solves (`null` for other methods), `srcId` the source
//! (its `id` in `sources`) that the solver selected for the goal and applied
//! in the node's step, `null` if the step applied none, `log` the events of
//! the parent's step that lead to this case (empty at the root), `cases` in
//! the order of their names, and `pruned` the branches of the node's own
//! step that the solver dropped.  A node whose step applied a source with
//! cases that do not fit the goal also has `prunedOther`: the indices of
//! those cases' entries in the file's `prunedOther` (sorted; an entry can
//! be named by several nodes).  The log of a step starts with `{"ev":
//! "step", "id"}` and continues the logs of the steps above it.  A leaf
//! (a node whose method ends the proof) has no `srcId`.
//!
//! Stale goals.  When two nodes get the same id (`nodeMerge`), the solver
//! keeps the rule instance of one and poses the equations between the two
//! instances; when they have several unifiers it leaves them to a split
//! (`eqs` with `later`).  The premise goals of both instances stay open
//! until that split is solved, so a step may solve a premise goal of the
//! instance that was not kept: a goal whose fact is not the node's premise
//! (it equals it in every solution of the pending equations).  Such a node
//! has `staleGoal`: `{"nodeFact", "merge"}`, `nodeFact` the premise of the
//! node (as the system holds it at the node), and `merge` the last merge of
//! the node that left its equations to a split, `{"ids", "disj",
//! "pending"}`: the ids of the `nodeMerge` event, the id of the disjunction
//! (the `later` of the `eqs` event after it), and whether that disjunction
//! is still pending; `merge` is `null` if the log the node continues has
//! no such merge (one made in a source's derivation).  Haskell Tamarin
//! behaves the same way.
//!
//! # Sources
//!
//! Tamarin precomputes a source for each of a list of generic goals (the
//! first premise of each protocol fact, and the `KU` actions of a fresh
//! variable and of each function symbol): a case distinction over the ways
//! of solving the goal, computed once and applied to every goal it matches.
//! `sources` lists each source that the file refers to once:
//! `{"id", "goal", "refined", "cases": [{"id", "log"}], "pruned": [pruned]}`.
//! - `id`: its number in this file, 0, 1, .. in a fixed order: the sources
//!   that the proof refers to, in the order of first reference as the file
//!   is written; then the other sources it applies (those of `prunedOther`,
//!   and those with no case that fits the goal); then those that the cases
//!   and `pruned` entries of the sources listed so far refer to.
//! - `goal`: the generic goal (as `goal` of `solveGoal`).
//! - `refined`: the set it belongs to.  The session precomputes two sets: the
//!   raw sources, from the safety restrictions alone, and the refined ones,
//!   which are the raw ones with the formulas of the lemmas marked `[sources]`
//!   added to every case and saturated again.  A lemma marked `[sources]` is
//!   proved with the raw set, every other lemma with the refined set.  (The
//!   added formulas are not an event: a refined case's log continues the log
//!   of the raw case it comes from.)
//!
//!   Within a set, Tamarin finds the source to apply by its goal.  Each pass
//!   of the saturation that computes a set gives a source for each goal: pass
//!   n + 1 applies the sources of pass n that have at most one case to the
//!   cases of pass n.  So the proof applies the sources of the last pass of
//!   its set, and a source applied while a source is precomputed (a `source`
//!   event in a case's log) is one of the pass before.  An entry of `sources`
//!   is a source of one pass of one set; two that have the same goal, set,
//!   cases and `pruned` are one entry.
//! - `cases[].log`: the derivation of case `id` (its place in the source's
//!   list of cases): the log of the case's system from the `solveGoal` of the
//!   generic goal on, through every pass of the saturation (a pass continues
//!   the logs of the cases of the pass before).  At the end of each pass the
//!   store's substitution is restricted to the variables of the source's
//!   goal (Tamarin's `refineSource`): a `restrict` event (see "Events")
//!   names the variables of the bindings it drops, which are no longer
//!   variables of the system.
//! - `pruned`: the branches that the precomputation dropped, in every pass
//!   up to this source's (`phase` = `"precompute"`, see below), and the cases
//!   of the sources applied in its derivation that did not fit the goal they
//!   were applied to (`phase` = `"apply"`).
//!
//! `source` — a case of a source applied to a goal:
//! `{"srcId", "caseId", "goal", "srcGoal", "inst", "new", "names", "app"}`
//! (`new`: see "New variables").
//! - `srcId`, `caseId`: the source and its case.
//! - `goal`: the goal solved; `srcGoal`: the source's generic goal.
//! - `app`: the events of the application, which continue the case's log
//!   `cases[caseId].log` (the state of the equation store, the last `subst`
//!   and the pending disjunctions carry over from it).  The application
//!   starts where Tamarin's `refineSource` takes the stored case: it renames
//!   the case's variables away from those of the goal (an `eqDisj` of the
//!   renamed pending disjunctions if there are any, then `rename`), poses the
//!   equations of the generic goal against the goal (`eqs`), and applies the
//!   equation store (`subst`), which may refute the case or split it.
//! - `inst`: the renaming of the variables of the refined case to new
//!   variables of the system (Tamarin's `someInst`), sorted, which follows
//!   `app`.
//! - `names`: the name of the case in the proof.
//! - `refinedIdx`: the place of the case among the refined cases of this
//!   application that remain once the redundant ones are removed (a source
//!   case can give several, one per unifier of the goal's equations); the
//!   `keep` of a `"redundant"` entry of the application names it.
//!
//! The events after `source` in the log are those of the conjunction of the
//! instantiated case with the system; the `source` events of the cases of a
//! node's step name the node's `srcId`.  A source with no case that fits the
//! goal (or with no case at all) closes it without a `source` event: the
//! node's `srcId` names it, and the cases that did not fit are `pruned`
//! entries with `phase` = `"apply"`.
//!
//! # Dropped branches
//!
//! A `pruned` entry is `{"why", "log"}` and, where a source is involved,
//! `"srcId"`, `"caseId"` and `"phase"`:
//! - `phase` = `"precompute"`: a branch that the precomputation of source
//!   `srcId` dropped (`caseId` is `null`: it did not become a case).  `log`
//!   is the branch's whole log from the `solveGoal` of the generic goal.
//! - `phase` = `"apply"` in `prunedOther` or a source's `pruned`: case `caseId`
//!   of source `srcId` did not fit the goal it was applied to.  `log` holds
//!   only the events of the application, as `app` of a `source` event (the
//!   case's log is in `sources`).  These are the entries of `prunedOther`,
//!   for the applications in the proof (each list of the cases of one
//!   source that do not fit one goal once, sorted; the proof nodes of the
//!   applications name them by index), and entries of a source's `pruned`,
//!   for the applications in its derivation.
//! - at a proof node, a branch of the node's step; `log` is the step's log
//!   up to the drop.  If the step applied a source case (a `source` event in
//!   `log`), the entry also has `srcId` and `caseId` of the last one and
//!   `phase` = `"apply"`.
//!
//! `why` is `"eqStore"` (the equation store refutes the branch: see `eqs`),
//! `"unifier"`, `"split"`, `"edgeIndex"`, or `"system"`: the precomputation
//! dropped a branch whose system has a contradiction.  Such an entry has
//! `method`, the contradiction as a proof leaf has it, and `unsupported` for
//! a contradiction that the checker does not have (see "Contradictions").
//!
//! The problem that refutes an `"eqStore"` branch is stated by the dead
//! `eqs` event that ends its log (`eqs`, `posed`, and the event before it,
//! which posed it: `edges`, `actCase`, `nodeMerge`, ...), except when an
//! equation has no unifier because of its shape alone, which the solver
//! decides before it unifies (Tamarin's `contradictoryIf` in
//! `solveRuleEqs` and `solveFactEqs`): two rule instances of different
//! rules or with fact lists of different lengths (the rule equations of
//! merged nodes: the log ends at `nodeMerge`), or two facts with different
//! tags or arities.  Such an entry has `clash`: `{"rules": [l, r]}` or
//! `{"facts": [l, r]}`, the first such equation, its sides as the system
//! holds them (rule instances as in `node`), and no dead `eqs` event.
//!
//! `why` = `"edgeIndex"`: two edges clash (Tamarin's
//! `enforceEdgeUniqueness`): a premise has one incoming edge, so two edges
//! into one premise come from one conclusion, which they cannot when their
//! conclusion indices differ; likewise for two edges out of one linear
//! conclusion whose premise indices differ.  The `mergeEdges` event before
//! lists the nodes of each clash with the merges the rule found (and the
//! edges of each); `witness`
//! is the first clash, `[[c, p], [c', p']]` (`c`/`p` as `[node, index]`,
//! the edges as the system has them at the drop: none of the merges is
//! made).
//!
//! `why` = `"redundant"`: Tamarin's `removeRedundantCases` (theories with
//! multisets or bilinear pairing) dropped the branch because its system
//! equals one that is kept, up to the renaming of the variables that are
//! not the goal's.  `keep` names the kept one (`null` if the comparison
//! names none): in a source's precomputation (`phase` `"precompute"`) its
//! `caseId` in that source; in an application (`phase` `"apply"`) its
//! `refinedIdx`; at a proof node, the name of the case.  `compared` says
//! where the two systems are compared, which is where the entry's `log`
//! ends: `"stepEnd"`, the end of a proof step (after its `rename`; the
//! kept case's log of the step ends there too, and its proof node
//! continues it); `"passEnd"`, the end of a pass of a source's
//! precomputation (every safe goal of the case solved, so possibly several
//! goal solutions past the fork; the kept case's log in the source of that
//! pass ends there); `"refineEnd"`, the end of the refinement of a source
//! case applied to a goal (the kept refined case's `app` ends there).
//! `renaming` is the renaming of the dropped system's variables onto the
//! kept one's under which the two compare equal: pairs `[dropped, kept]`
//! of the names the two systems have at that point (the names the dropped
//! entry's log ends with, and those the kept case's log has at the same
//! point), without the variables that are the same in both.  The solver
//! finds it by normalising both systems (renaming each system's variables
//! in the order they occur, those of the goal kept) and pairing the
//! variables with the same normal name; the normal names are not written.
//!
//! Dropped candidates.  Solving a chain goal `c ~~> p` (`solveGoal` of a
//! `chain`), the solver drops some candidates by a filter before they
//! become cases; each such drop is an entry of the step (at a proof node, in
//! a source's derivation or an application, as any branch of the step),
//! whose `log` is the step's log up to the `solveGoal`, `why` the filter,
//! `candidate` the edge or rule dropped and `witness` what makes the
//! filter hold:
//! - `why` = `"forbiddenEdge"` (Tamarin's `forbiddenEdge`): an edge from
//!   a conclusion of rule `c` into a premise of rule `p` is not considered.
//!   `witness` = `{"clause", "c", "p"}` with the names of the two rules and
//!   the clause that holds: `"dExp"` (both `d_exp`), `"dPmult"` (both
//!   `d_pmult`), `"dPmultEmap"` (`d_pmult` then `d_em`), `"lastApplication"`
//!   (the same destructor with `remaining` = 1 application left), `"ndc"`
//!   (both destructors of NDC symbols, any two: Tamarin compares only
//!   whether each rule is NDC, not the symbol; see finding 3 of the
//!   soundness report — the drop is recorded, not justified).
//! - `why` = `"illegalCoerce"` (Tamarin's `illegalCoerce`): the direct edge
//!   into the premise of a `coerce` node is not considered when the chain's
//!   message (`witness.term`) is a `"pair"`, an `"inverse"` or a `"product"`
//!   (`witness.shape`).
//! - `why` = `"openChain"` (Tamarin's `contradictoryIf (isMsgVar m)` in
//!   `solveChain`): the chain is not extended by any destructor when its
//!   message (`witness.term`) is a message variable; only the direct edge
//!   is a case.
//! `candidate` is `{"edge": [c, p]}` for the direct edge from the chain's
//! conclusion into its premise, `{"rule", "c", "prem": 0}` for the
//! extension of the chain at conclusion `c` by destructor `rule` (a rule
//! reference as in `node`; its first premise is the one the edge would
//! enter), or `{"extensions": c}` for every extension at `c`.  So every
//! chain step covers the direct edge and every rule of `rules.destruct`
//! (at a multiset union: every component, see `chainUnion`):
//! each is the first event of a branch after the `solveGoal`
//! (`chainDirect`, a `node` with the destructor, or `chainUnion`), whether that branch
//! became a case, a later step's branch or an entry, or the `candidate` of
//! an entry that ends at the `solveGoal`.  These are
//! the only filters of a candidate in the solving of a goal: a premise,
//! action or chain-extension candidate is otherwise skipped only when no
//! fact of the rule has the goal fact's name and arity (it cannot unify),
//! and such a skip is not recorded; a candidate that dies after it is
//! labelled is an entry with its own `why` (`"eqStore"`, ...).
//!
//! `why` = `"noRule"`: a premise or action goal with no candidate at all,
//! so the step has no case: no rule has a fact of the goal fact's name,
//! persistence and arity among the facts `witness.among` names.
//! `witness` = `{"fact", "among"}`, `fact` the goal's fact and `among`
//! `"conclusions"` (a premise goal: the conclusions of `rules.protocol`
//! and `rules.construct`), `"actions"` (an action at a node not yet
//! labelled: the actions of every rule of `rules`), or `"nodeActions"` (an
//! action at a labelled node whose rule has no action).  The entry's `log`
//! ends where the step starts, in one of two forms:
//! - at the goal's `solveGoal`, for a premise or action goal of the system;
//! - at the `chain` goal event that follows a `kdPremise`, for the `Out(t)`
//!   premise of the `irecv` node that the `kdPremise` added (`fact` is
//!   `Out(t)` with the `kdPremise`'s `t`, `among` is `"conclusions"`).
//!   Solving a `KD` premise adds that node, its chain and this premise step
//!   at once, so the `Out` premise has no `solveGoal` of its own; its
//!   candidates, like a premise goal's, are the `node` events that follow
//!   the `chain` event.  (The `KD` premise itself always has a case: the
//!   `irecv` node.)
//!
//! # Events
//!
//! `restrict` — `{"dropped": [var]}`: the store's substitution is
//! restricted to the variables of a source's goal (Tamarin's
//! `refineSource`): at the end of each pass of a source's precomputation
//! (the last event of the pass in a case's log), and at the end of the
//! refinement of a source case applied to a goal (the last event of `app`).
//! `dropped` lists, sorted, the variables of the bindings it removes; the
//! substitution has been applied to the system, so they occur nowhere else,
//! and they are no longer variables of the system: the next `subst` event
//! lists the bindings that remain, and a later event can list one of them
//! as new again (the solver's counter may draw it).  No event when the
//! restriction removes nothing.
//!
//! `subst` — `{"s": substitution}`: the substitution of the equation store
//! as it is applied to the system.  It is written at the start of each
//! application of the store to the system, at the end of a proof step
//! (before `rename`), and again whenever the
//! substitution that is applied differs from the one the last `subst` event
//! listed: when nodes merge (`nodeMerge`), the rule equations of the merged
//! nodes are solved (`eqs`) and the store is applied again within the same
//! pass.  So the substitution that has been applied to the system is the one
//! of the last `subst` event before (in the log, or in the logs it
//! continues).  After the `rename` at the end of a proof step the store's
//! substitution is empty (Tamarin's `cleanup`): the variables of its domain
//! (under the renaming) are no longer variables of the system, and a later
//! event can list one of them as new.  Likewise for the variables that a
//! `restrict` event drops.
//!
//! `chainUnion` — `{"c", "p", "j", "new", "k", "args", "prems", "concs",
//! "known"}`: the first event of a case of a chain step `c ~~> p` whose
//! conclusion is `KD(t1 ++ .. ++ tn)` (Tamarin's `solveChain`, union arm).
//! Such a step does not consult `rules.destruct`: besides the direct edge
//! it has one case per component, in which the new node `j` (the same in
//! every case of the step; `new` = `[j]`) is the instance of Tamarin's
//! `mkDUnionRule args t_k`, with premise `prems` = `[KD(t1 ++ .. ++ tn)]`
//! (the conclusion at `c` itself, so no unification) and conclusion
//! `concs` = `[KD(t_k)]`, no action, and no variable that is not the
//! system's.  `args` are the components `t1, .., tn` (flattened, in
//! Tamarin's order, duplicates kept), the same in every case, and `k` the
//! index of this case's component.  The events of the case follow: the edge
//! from `c` into premise 0 of `j` and the chain `(j, 0) ~~> p` (as after a
//! `chainExt`).  `known` lists, for each component that is a message
//! variable, in order, `{"k", "node", "path"}`: a node `node` other than
//! `c`'s with the action `KU(t_k)` (an unsolved action goal or a node's
//! action) and an order path `path` (as in `less`) from it to `c`'s node,
//! in the system the step starts from; both `null` if the system has none.
//! Tamarin does not require one: it leaves a union chain unsolved only when
//! every component is a message variable with such an action (reflexively:
//! at `c`'s node or before), and otherwise solves it whatever `known` is.
//!
//! New variables.  Every event whose step introduces variables lists them
//! in `new`, as the solver draws them (from its fresh counter, or by
//! renaming a rule away from the system).  A variable that an event lists
//! is not a variable of the system before the event, and a variable of the
//! system that no earlier event of the path lists (nor the formula of the
//! lemma, nor a `rename`) comes from one that does:
//! - `exploitFr` (`{"id", "j", "prem", "new"}`: the `Fr` premise `prem` of
//!   node `id` gets the fresh rule node `j`): `j`, and, unless the premise's
//!   term is a fresh variable or name, the fresh variable `~n` to which the
//!   `eqs` event that follows narrows it;
//! - `exploitIn`, `exploitKU`, `requiresKU`: the node variable they add;
//!   `kdPremise`: the node `vl` and the message variable `t`; `fex`: the
//!   variables of the opened quantifier (`vars`);
//! - `node`: the variables of `inst`, the rule renamed away from the system
//!   (Tamarin's `someRuleACInst`), and `id` when the solver drew it for the
//!   node (a premise solved by a protocol or construction rule, `premCase`,
//!   and the extension of a chain, `chainExt`; not for an action goal,
//!   whose node is a variable of the system already);
//! - `chainUnion`: the node `j`;
//! - `eqSimp`: the variables of `factor` that the pass drew: the free
//!   variables that `freshToFree` gives the local variables of a singleton
//!   (the variables a unifier or a variant introduces become variables of
//!   the system here, so the new variables of `chosen` of an `eqs` event are
//!   listed by its `eqSimp` events), the `y` of `abstractSortedVar` and the
//!   `xi` of `abstractFun`; `[]` for the other passes.
//! - `source`: every variable of the instantiated case that is not a
//!   variable of the system before the application (computed from the two
//!   systems, sorted).  These are images of `inst`, but not only those that
//!   differ from their variable: `someInst` draws each image from the
//!   solver's counter, which can give a variable its own name back; the
//!   images that are no new variables are the goal's.  In `app` the system
//!   is the refined case, whose variables are renamed away from the goal's
//!   only, so there `new` is new with respect to the case and the goal.
//! A `rename` event (`map`) renames every variable it lists; its images are
//! the variables' names from there on.  `eliminated` lists the variables of
//! `map` that are in the domain of the store's substitution: they occur
//! nowhere else in the system (the store's substitution has been applied),
//! and the store forgets them after the `rename`.
//!
//! Terms.  A variable is `{"v": var}`, a constant `{"c": name, "t": tag}`
//! with `tag` one of `"pub"`, `"fresh"`, `"node"`, `"nat"`, `"abbrev"`,
//! `"skolem"`, and an application `{"f": name, "k": kind, "a": [args]}`;
//! `kind` is `"free"`, `"list"` (Tamarin's internal `LIST`, `f` =
//! `"list"`), `"ac"` (an AC symbol that the theory declares; no unit, no
//! rewrite rules), `"ac-union"` (multiset union, `f` = `"union"`), or
//! `"ac-builtin"` / `"c-builtin"` (Diffie-Hellman `Mult`, `Xor`, `NatPlus`,
//! the bilinear `EMap`; a proof that mentions one other than `Mult` is
//! outside the fragment).  An AC application is flattened: `a` has two or more
//! arguments, none of them an application of the same symbol, in Tamarin's
//! term order.
//!
//! Rules.  A rule instance is `{"name", "kind", "prems", "acts", "concs"}`
//! (and `row` for a rule of Tamarin's Diffie-Hellman intruder rules, the
//! index of the rule in `data/intruder_variants_dh.spthy`, whose 45 `d_exp`
//! rules share one name; on the rules of `rules` and the `rule` of a
//! `node` event, not on a renamed instance)
//! (facts `{"n": name, "p": persistent, "a": [terms]}`).  `kind` is
//! `"proto"` for a protocol rule (`name` is its name in the theory, or the
//! name Tamarin gives a rule it generates, as for a SAPIC process),
//! `"freshRule"` for Tamarin's `Fresh` rule, `"constr:f"` / `"destr:f"`
//! for the construction / deconstruction rule of function symbol `f`
//! (`name` as Tamarin prints the case, `c_f` / `d_f`), and `"coerce"`,
//! `"irecv"`, `"isend"`, `"pub"`, `"fresh"` (the intruder's rules for
//! public names and fresh values) for the other intruder rules
//! (`"unsupported:<rule>"` for an intruder rule outside the fragment).
//!
//! A substitution is a list of `{"v": var, "t": term}`.
//!
//! `eqs` — one unification step: every equation between terms that the
//! solver adds to the system goes through it (premise, action and chain
//! solving, node merges, the equations of an instantiated formula, the
//! conjunction of a source case).
//! - `eqs`: the pairs `[l, r]` as given, without the pairs of equal terms.
//! - `posed`: the same pairs under the substitution of the equation store:
//!   the problem that is unified.
//! - `free`, `residual`: Tamarin unifies in two parts.  `free` is the most
//!   general unifier of `posed` read without AC (it stops at an AC symbol),
//!   `residual` the equations that this leaves (under `free`), which are
//!   unified modulo AC.  `null` when the syntactic part already fails.
//! - `unifiers`: the complete set of AC unifiers of `residual`, as a list
//!   of substitutions, in the order of the store (see "Order" below).  A
//!   variable in the range of a unifier that is not a variable of the
//!   problem is new and local to that unifier.  Without a residual the list
//!   is `[[]]`; when the problem has no unifier it is `[]`.  Unifier `k` of
//!   `posed` is `free` followed by `unifiers[k]`.
//! - `k`: the unifier of this branch (index into `unifiers`).
//! - `armDisj` (a fork: `k` with more than one unifier): the id of the
//!   disjunction of its own that unifier `k` becomes, which the `eqSimp`
//!   events that follow name (the same for every branch of the fork).
//! - `subst`: the whole substitution of the equation store after the step
//!   and after the `eqSimp` events that follow the `eqs` event.
//! - `chosen`: the bindings of `subst` for the variables of `posed`, that
//!   is, unifier `k` with its new variables under the names they have in
//!   the system from here on.  It is an instance of unifier `k`, and a
//!   proper one if the store folded another pending disjunction into its
//!   substitution in the same step (the `eqSimp` events say so).
//! - `later` (instead of `k`): the id of a pending disjunction.  The solver
//!   did not choose: it added `unifiers` to the store as that disjunction
//!   with a split goal.  Rule equations of merged nodes do this.
//! - `permuted`: indices of `unifiers` that the solver drops without a
//!   branch because they differ from another only by exchanging the two
//!   premises of the construction rule of an AC symbol.
//!   `permutes` lists, for each dropped one, `{"k", "of", "by"}`: its index,
//!   the index of the unifier it is a permutation of (kept, or dropped
//!   later itself), and the test that found it: `"swap"` (the images of the
//!   two premise variables exchanged, every other binding the same),
//!   `"swapUpToRenaming"` (the same after a renaming of message variables)
//!   or `"upToRenaming"` (equal up to such a renaming without the
//!   exchange).  `swap` is the pair of premise variables.  An entry by
//!   `"swapUpToRenaming"` or `"upToRenaming"` has `renaming`: the
//!   substitution `[{"v", "t"}]` that the test found, of message variables
//!   of the dropped unifier (in its names) by terms in the names of the
//!   variables of unifier `of`, such that for every key `x` the dropped
//!   unifier's image of `x` under `renaming` is `of`'s image of `x` (of the
//!   other variable of `swap` when `x` is one of them, for
//!   `"swapUpToRenaming"`), modulo AC and C; the other variables of the two
//!   images must be the same.  The test is Tamarin's: a matching of the
//!   dropped unifier's images onto the kept one's, so `renaming` need not
//!   be injective or map variables to variables (the kept unifier is then
//!   an instance of the dropped one, not the same up to renaming).  `null`
//!   if the exporter's matching finds none.
//! - `matcher` (with `chosen`): the substitution `[{"v", "t"}]` of the
//!   local variables of unifier `k` under which it gives `subst` on the
//!   variables of `posed` (modulo AC and C), so `chosen` is unifier `k`
//!   under `matcher`; `null` if the exporter's matching finds none.
//! - `dead: true`: the branch of this event is refuted by the equation
//!   store.  The event has no `subst` and no `chosen`; it has
//!   - `reason`: `"noUnifier"` (`unifiers` is empty, or a pending
//!     disjunction lost its last alternative when it was unified again
//!     under the new substitution), `"nonNormal"` (the last alternative of
//!     a disjunction was dropped because it takes a term of the system out
//!     of normal form), `"emptyDisj"` (a disjunction was empty to begin
//!     with), or the `why` of the last alternative dropped otherwise;
//!   - `disj`: the id of the disjunction that became empty (absent for a
//!     problem without unifier);
//!   - for `nonNormal`: `node`, `place`, `path`, `term`, `instance` of the
//!     `dropped` entry that emptied it (see `eqSimp`).
//!
//!   The `eqSimp` events of the refutation follow the event in the same
//!   log.
//!
//! With one live unifier the step is linear and the log goes on.  With
//! several the system forks: each live unifier gives a branch whose log is
//! the log so far, then its own `eqs` event (same `eqs`, `posed`,
//! `unifiers`; its `k`, `subst`, `chosen`), then what follows.  The
//! branches end up as cases of the proof step or as its `pruned` entries;
//! two branches of one fork have equal logs up to that `eqs` event.  A
//! unifier whose branch the store refutes while another unifier lives is a
//! `pruned` entry with `why` = `"unifier"`, whose log ends with the dead
//! `eqs` event and its `eqSimp` events.  When the store refutes the whole
//! step (no unifier, the only unifier, or every unifier of a fork: then
//! the last one in this log and the others as `"unifier"` entries), the
//! dead `eqs` event and its `eqSimp` events are the end of the log of the
//! branch, which whoever posed the equations then drops (a `pruned` entry,
//! `why` = `"eqStore"` unless the caller has a name for it).
//!
//! `node` has `variantSubsts` and `variantsId`: `null` for a rule without
//! variants (intruder rules), else the variants of the rule as
//! substitutions of the variables of `inst`, and the id of the pending
//! disjunction as which the solver adds them to the store.  The list is in
//! the order of the store and without repeats, so index `k` of the first
//! `eqSimp` event for `variantsId` is index `k` of `variantSubsts`.  `inst`
//! is the rule with variables in place of the subterms that the equations
//! can rewrite; a variant instantiates them.  After the `node` event come
//! the `eqSimp` events of the simplification of the store with the new
//! disjunction: a lone variant is folded into the substitution
//! (`singleton`, or `tautology` for the empty one), and several stay
//! pending until later steps narrow or split them.
//!
//! Where the variants come from.  For a rule with a reducible symbol,
//! Tamarin replaces the subterms that are not variables or irreducible
//! applications by variables (`inst` is that rule), asks the algebra
//! backend for a complete set of variants of the list of the replaced
//! terms (in term order), drops a variant that puts a fresh name of a `Fr`
//! premise into another premise, composes each variant with the
//! abstraction, normalises, restricts it to the variables of the
//! abstracted rule, and simplifies the resulting disjunction as below
//! (`simpDisjunction`): what all variants share is applied to the rule,
//! and `variantSubsts` is what remains, restricted to the rule's variables
//! and renumbered with the rule.  So `variantSubsts` is not the reply of
//! the backend, and can have fewer members (after `minimize`) and other
//! variables.  On the backends `native` and `proved-only` the reply is the
//! family of `tamarin_theory_maude_variants` of tamarin-algebra, called
//! with Maude's ranks of the module and the module's equations so that it
//! lists what Maude lists, in Maude's order (`AlgebraSession::variants`,
//! `lean_unification::proved_maude_variants`); `Api.variants` of the same
//! library calls the same export with the same ranks (`maudeRanks`), on the
//! rules of its own table of the theory.
//!
//! Order.  The store keeps a disjunction as a sorted set of substitutions
//! (Tamarin's `Set`, in the derived order of substitutions).  Every list
//! of alternatives in this format is in that order: `unifiers`,
//! `variantSubsts`, `substs` of `eqDisj`, `eqSimp` and `split`.  An index
//! `k` into a disjunction (`dropped[].k` and `from` of `eqSimp`, `k` of
//! `split`) is an index into the last listing of the disjunction before
//! the event, in the same log or in the logs it continues (see `eqDisj`
//! for how the state carries over): the `substs` of the last `eqSimp` or
//! `eqDisj` that has its id, the `variantSubsts` of the `node` event with
//! that `variantsId`, or the `unifiers` of the `eqs` event with that
//! `later`.  A `rename` event renames the variables of the store; the
//! order after it is given by the next `eqDisj`, which precedes any use.
//! (The source event's `inst` likewise renames the disjunctions of a case
//! that `disjImport` brings in.)
//! The cases of a split are numbered in another order (by the
//! substitutions without the name hints of their variables); the `k` of a
//! `split` event is nevertheless the index in the store's order, and its
//! `arm` the place in the cases' order.
//!
//! `eqDisj` — `{"conj": [{"id": n, "substs": [substitution, ..]}, ..]}`:
//! the pending disjunctions of the equation store (each a set of
//! alternative substitutions whose range variables are local), recorded
//! whenever they are not the ones this log recorded last; a log starts with
//! none.  It is a snapshot: the changes between two snapshots are the
//! `eqSimp` events (and the new disjunctions of `node` and `eqs` with
//! `later`, the arm disjunction of a fork or `split` (`armDisj`), and those
//! of a source case (`disjImport`)) between them.  A snapshot is written when the solver installs a store,
//! which is after the events of the step that changed it: the order in a
//! log is `eqs` (or `split`), its `eqSimp` events, then the `eqDisj` of
//! the result; and `node`, its `eqSimp` events, `eqDisj`.  A snapshot also
//! precedes `solveGoal`, `eqs`, `split` and a `node` with variants when the
//! store changed since the last one.  The state carries over from a proof
//! step to the steps below it (the log of a step continues the logs of the
//! steps above), to the `pruned` entries of a step from the end of that
//! step's log, from a source case's log to `app` of its applications and to
//! the `pruned` entries of phase `"apply"` of that case; a `pruned` log
//! repeats no snapshot.
//! An entry of a disjunction that was listed before (by an earlier
//! snapshot, an `eqSimp`, the `node` or `eqs` that announced it, or,
//! through `disjImport`, by the case it comes from) has `from`: for each
//! alternative, its index in that last listing.  A renaming (`rename`, or
//! the `inst` of the application of a source) renames the keys of the
//! alternatives, not their local variables, and the store re-sorts the
//! set, so the order can change; `from` says how.  An entry without `from`
//! is the first listing of its disjunction.
//!
//! A fork (`eqs` with `k` whose `unifiers` is not `[[]]`) and a `split`
//! make alternative `k` a disjunction of its own under a new id (`armDisj`),
//! which the `eqSimp` events that follow name (the first of them naming it
//! is `minimize` if the alternative is refuted, else `singleton`; events of
//! other disjunctions may come before it); the split disjunction leaves
//! the store.
//!
//! `disjImport` — `{"ids": [[caseId, id], ..]}`: the conjunction of a
//! source case with the system adds each pending disjunction of the case
//! (id `caseId` in the case's log) to the store under the new id `id`.
//! Every disjunction that the store gets is announced: by `eqs` (`later`),
//! `node` (`variantsId`), `armDisj` and `disjImport`.
//!
//! `eqSimp` — one firing of a simplification of the equation store on one
//! disjunction, in the order of the firings:
//! `{"id", "rule", "factor", "dropped", "from", "substs", "new"}` and, for some
//! rules, `"applied"`, `"removed"`, `"kept"`, `"locals"`.
//! - `id`: the disjunction.
//! - `substs`: the disjunction after the firing (`[]` with
//!   `removed: true` when the firing takes it out of the store).
//! - `from`: for each member of `substs` the index of the alternative it
//!   comes from in the disjunction before the firing.
//! - `kept` (unless `removed`): the indices of the alternatives before the
//!   firing that have a member in `substs` (the distinct values of `from`,
//!   ascending); with the indices of `dropped` they are all of them.  An
//!   alternative that `apply` unifies again under the new substitution is
//!   kept if it has a unifier left (one member per unifier); `apply` fires
//!   only on a disjunction that it changes.
//! - `dropped`: `[{"k", "why"}]`, the alternatives (by index before the
//!   firing) that have no member in `substs`; `why` is `"nonNormal"`,
//!   `"duplicate"`, `"tautology"` or `"noUnifier"`.  A `nonNormal` entry
//!   also has `term` (a term of the system under the store's substitution
//!   that the alternative takes out of normal form), `instance` (the term
//!   under the alternative, with the alternative's local variables renamed
//!   away from the term's), `node`, `place` and `path`: `term` is the
//!   store's substitution applied to the subterm at `path` (argument
//!   indices) of the argument at `place` (as in a `nonNormal` witness, see
//!   "Witnesses") of the node (all three `null` if not found).
//! - `factor`: the substitution that the firing composes into the store's
//!   substitution, with the names Tamarin gives the variables it
//!   introduces; `null` if none.
//! - `rule`:
//!   - `"minimize"`: drops repeated alternatives (`duplicate`); if one
//!     alternative is the empty substitution, drops all others
//!     (`tautology`); otherwise drops the alternatives that take a term
//!     out of normal form (`nonNormal`; the check reads the nodes of the
//!     system as they were before the step).
//!   - `"removeRenamings"`: removes from each alternative the bindings
//!     `x -> y` with `y` a variable of the sort of `x` that occurs in no
//!     other binding of the alternative.
//!   - `"emptyDisj"`: the disjunction `id` is empty: the store is false.
//!     No `factor`, `from` or members.
//!   - `"singleton"`: the disjunction has one alternative; it leaves the
//!     store (`removed`) and `factor` is the alternative with new system
//!     variables for its local ones.  `locals` lists the pairs `[local,
//!     new]` of that renaming.
//!   - `"tautology"`: the lone alternative is the empty substitution; the
//!     disjunction leaves the store (`removed`), `factor` is `null`.
//!   - `"abstractSortedVar"`: every alternative maps `v` to a variable of
//!     one sort below the sort of `v`; `factor` is `{v -> y}`, `y` new of
//!     that sort, and each alternative binds `y` instead of `v`.
//!   - `"identify"`: every alternative maps two variables to the same
//!     term; `factor` maps one to the other, and each alternative loses
//!     its binding of the one that is kept.
//!   - `"abstractFun"`: every alternative maps `v` to an application of
//!     one symbol; `factor` is `{v -> f(x1, .., xn)}` with new variables,
//!     and each alternative binds the `xi` to the arguments instead of
//!     `v` (an AC symbol with differing argument counts: two variables,
//!     the first argument and the rest).
//!   - `"abstractName"`: every alternative maps `v` to the same name;
//!     `factor` is that binding and the alternatives lose it.
//!   - `"apply"`: after a substitution is composed into the store's (the
//!     `factor` of the `eqSimp` just before, or the `free` of the `eqs`
//!     event; repeated here as `applied`), each alternative of each
//!     pending disjunction is unified again: its bindings `x -> t` become
//!     the equations `applied(x) = t`, and the alternative is replaced by
//!     their unifiers (none: `noUnifier`; several members of `substs`
//!     with the same `from`).  One event per disjunction that changes.
//!
//! The simplification runs after every change of the store (`eqs`, a
//! `node` with variants, `split`), and repeats its rules in the order
//! above until none fires.
//!
//! `split` — a split goal solved:
//! `{"id", "substs", "k", "arm", "armDisj", "subst"}`: the disjunction (in
//! the order of the store), the alternative of this branch, its place among
//! the arms of the split (the order in which the solver makes and numbers
//! the cases: by the substitutions without the name hints of their
//! variables, then the store's order), the id of the disjunction of its own
//! that the alternative becomes (the same for every arm; the `eqSimp`
//! events that follow name it), the store's substitution after
//! the `eqSimp` events that follow (the first is the `singleton` that
//! makes alternative `k` part of the substitution).  A refuted alternative
//! has `dead: true` with `reason`, `disj` and the fields of `nonNormal` as
//! for `eqs`, followed by its `eqSimp` events, in a `pruned` entry with
//! `why` = `"split"` (in the log of the branch when the disjunction has
//! one alternative).  The goal of the proof step is
//! `{"ev": "splitGoal", "id": n}`.
//!
//! # The fragment
//!
//! Outside the fragment.  A log that holds a term with a built-in AC or C
//! symbol (kind `ac-builtin` or `c-builtin`) other than Diffie-Hellman's
//! `Mult` (exclusive or, natural-number addition, the bilinear `EMap`)
//! makes its certificate one without a proof (`fragment: false`).
//! Diffie-Hellman (`exp`, `inv`, `one`, `DH_neutral`, `Mult`) is inside:
//! its logs are complete.  From the event with that term to
//! the end of the log (of the proof step, of a source case, or of the
//! `pruned` entry) the export records no `eqSimp`, no `eqDisj`, no `reason`
//! of a dead branch, no `unifiers` (`null`) and no `variantSubsts` and
//! `variantsId` (`null` with `variants: true`): the disjunctions of those
//! theories are large, and nothing reads the record.  The reasons of such a
//! certificate are those of the events that are recorded.  Everything the
//! file would hold counts: the proof, `prunedOther`, and the cases and
//! `pruned` entries of the sources it refers to.
//!
//! Contradictions.  A proof node that closes its branch by a contradiction
//! is a leaf `{"method": "contradiction /* <kind> */", "goal": null, "log",
//! "cases": [], "pruned": []}`, `method` as Tamarin prints it.  Every
//! leaf names its kind: a proof read from the theory file may say only
//! `contradiction`; the replay accepts it when the system has a
//! contradiction, and the leaf names the first one the solver finds (the
//! one Tamarin's `contradictorySystem` check would report first).  The
//! checker has the kinds `cyclic`, `non-normal terms`, `from formulas`,
//! `incompatible equalities` (in Tamarin's words), `forbidden KD-fact`,
//! `impossible chain`, `non-injective facts` (`NonInjectiveFactInstance`)
//! and `NodeAfterLast`; a leaf of another kind also has `"unsupported": "contradiction
//! <Kind>"` (the name of the solver's `Contradiction`, e.g.
//! `ForbiddenACConstrChain`), which is a reason of the certificate.  A
//! branch that the precomputation of a source drops by a contradiction (a
//! `pruned` entry with `why` = `"system"`) has the same `method` and
//! `unsupported`, with the same effect.
//!
//! Witnesses.  A contradiction leaf and a `pruned` entry with `why` =
//! `"system"` (in a precomputation or an application) also have `witness`:
//! what the solver's detector of that kind finds, re-run on the system of
//! the leaf or of the dropped branch (`null` when it has none).  Its shape depends on
//! the kind (`method`).  An order step is `{"from", "to", "by"}`: two nodes
//! and the reasons `from < to` holds in the system, a list of
//! `{"less": reason}` (a less atom), `{"edge": [c, p]}` and `{"chain": [c,
//! p]}` (an unsolved chain), `c`/`p` as `[node, index]`.
//! - `cyclic`: `{"cycle": [step]}`, a cycle of the order, each step's `to`
//!   the next one's `from`, the last one's `to` the first one's `from`.
//! - `non-normal terms`: `{"node", "place", "term", "subterm", "rule", "matcher"}`: `term`
//!   is the argument at `place` of the node's rule instance, `{"prem" |
//!   "conc" | "act": fact, "arg": arg}` or `{"newVar": idx}`, and `subterm`
//!   a redex in it: Tamarin's detector finds the first subterm (below
//!   irreducible symbols) that is not in normal form; from there the
//!   exporter descends into the first argument not in normal form while
//!   there is one, so every argument of `subterm` (of an AC symbol: every
//!   flattened argument) is in normal form.  `rule` is `{"lhs", "rhs"}`,
//!   the first rewriting rule of the signature whose left side matches
//!   `subterm` at its root modulo AC (variables renamed away from the
//!   term), and `matcher` the bindings `[{"v", "t"}]` with `subterm` =
//!   `lhs` under them (modulo AC); both `null` if no rule matches.
//! - `forbidden KD-fact`: `{"node", "conc", "term"}`: the conclusion (index)
//!   of the node and its term.
//! - `impossible chain`: `{"c", "p", "start", "end", "trueSubterm"}`: the
//!   unsolved chain and the terms of its start and end that no chain can
//!   join, and Tamarin's `pcTrueSubterm` (every destruction rule is a
//!   subterm rule; false with Diffie-Hellman's `d_exp`): with it the
//!   detector compares the root symbol of `end` with the possible root
//!   symbols of `start`, without it every symbol `end` may have below its
//!   root (`possibleEndSyms`).
//! - `forbidden chain` (`ForbiddenChain`): `{"c", "p", "start", "ku"}`: the
//!   chain, the term at its start and a `KU` node it would need before it.
//! - `ForbiddenExp`: `{"node", "known"}`: the `d_exp` node, and for each
//!   message variable `v` of the base `g` of its conclusion (`KD(g^c)`, or
//!   `KD(g)`) `{"v", "node", "path"}`, a node with the action `KU(v)` and
//!   an order path from it to the `d_exp` node (both `null` if none).
//! - `ForbiddenBP`: `{"node"}`.
//! - `ForbiddenACConstrChain`: `{"nodes": [node]}`, the construction nodes
//!   the detector's fixpoint keeps.
//! - `incompatible equalities`: `{"disj": id}`, an empty disjunction of the
//!   equation store.
//! - `from formulas`: `{"inserted", "after"}`, the event that put the false
//!   formula into the system (an `fdisj` with the empty disjunction) and
//!   the event before it (what made the formula false, often `allInst` or
//!   `evalAtoms`); `null` if the log has no such event (the formula was
//!   false before the log).
//! - `NodeAfterLast`: `{"last", "after", "path": [step], "inTrace"}`, a
//!   path of order steps from `last` to the node `after` it, and why
//!   `after` is in the trace (`inTrace`, see "Induction and the last node").
//! - `NonInjectiveFactInstance`: `{"i", "j", "k", "lastIncompatible",
//!   "edge", "at"}`, the nodes of the contradiction itself, whether the
//!   detector found it by its second test (`j` not before `k`, `k` the last
//!   node and the rules of `j` and `k` not unifiable) instead of by `j <
//!   k`, the edge `[[i, c], [k, p]]` that carries the injective fact and
//!   the place `{"prem" | "conc": idx}` of `j`'s fact with the same tag and
//!   first term (as the detector finds them: the first such edge in the
//!   edge order, the first such premise, else conclusion; the same shapes
//!   as a `lastInjMerge` candidate);
//!   `SuperfluousLearn`: `{"term", "node"}`.
//! - `SubtermCyclic`: always `null` (the subterm store records only that it
//!   is false).
//!
//! # Grounds of derived facts
//!
//! The events that add what the system implies state how the solver
//! derived it.  Places of a term are as in witnesses (`term_place`); order
//! paths are lists of order steps.
//!
//! `less` — `{"i", "j", "why", "witness"?, "fromCase"?}`: the less atom
//! `i < j`, written when its insertion changes the system: a new atom, or
//! a new reason on a stored one (the store keeps one atom per pair, with
//! the reason of the last insertion); an insertion of a stored atom with
//! its reason writes nothing.  `fromCase: true` marks an atom of a source case that its
//! conjunction with the system adds (the case's log derived it, with its
//! witness).  It has no witness, except an atom by `"injective facts"`:
//! its witness is derived again at the application, in the application's
//! names, on the instantiated case together with the nodes of the system
//! that the case lacks (the goal's node among them), so it can name the
//! goal's node, its rule and the edge into the goal's premise; the shape is
//! that of the witness below, and the atom may already be ordered in the
//! case (the witness does not say it was not).  Absent if that derivation
//! finds none.  Otherwise, by `why`:
//! - `"fresh value"`: `{"fresh", "supplier", "at"}`: node `supplier` has
//!   the premise `Fr(fresh)` and `j` holds `fresh` at `at`: `{"place",
//!   "contains"}`, the argument at `place` of `j` contains `contains`
//!   outside a reducible symbol, and `contains` is `fresh` or a term that
//!   the subterm store says contains it (`at` is `null` only if no place
//!   holds it).  The solver also checked that the rules of `supplier` and
//!   `j` are not unifiable.  The ordering of the end of a route:
//!   `{"route", "supplier", "fresh"}`: `i` is the last node of `route`, the
//!   nodes from `supplier` joined by edges from single linear conclusions,
//!   whose tail nodes' rules are not unifiable with `j`'s; `supplier < j` is
//!   the `less` of the same pass, by the premise `Fr(fresh)` of `supplier`.
//! - `"normal form condition"`: `{"term", "kd": [i, conc], "ku": j}`: the
//!   conclusion `conc` of `i` is `KD(term)` and `KU(term)` is an action at
//!   `j` (of the node or an action goal).
//! - `"injective facts"`, from the edges of an injective fact:
//!   `{"case", "edge": [i', c, k], "edgePrem", "j", "place", "jk", "ij"?}`:
//!   the edge from conclusion `c` of `i'` to premise `edgePrem` of `k`
//!   carries an injective fact, and the
//!   premise or conclusion `place` (`{"prem"|"conc": idx}`) of `j` has the
//!   same tag and first term; `jk` is an order path `j < k`.  Case `"jk"`
//!   (the rules of `j` and `i'` are not unifiable) gives `j < i'`; case
//!   `"ij"` (with `ij` an order path `i' < j`, and the rules of `k` and `j`
//!   not unifiable) gives `k < j`.  From the monotonicity of an injective
//!   fact: `{"case", "fact", "first", "pos", "arg", "leaf", "width",
//!   "behaviour", "nodes", "prems", "terms"}`: premise `prems[0]` of node
//!   `nodes[0]` = `a` and premise `prems[1]` of `nodes[1]` = `b`, both with
//!   tag `fact` and first term `first`, have `terms` `[s, t]` at place `pos`
//!   of their trimmed position terms (`trimmedPairTerms`), whose behaviour
//!   is `behaviour` (`Increasing`, `StrictlyIncreasing`, `Decreasing`,
//!   `StrictlyDecreasing`); a decreasing behaviour swaps the nodes and is
//!   read as increasing.  Place `pos` is leaf `leaf` (from 0) of argument
//!   `arg` of the fact (0 is the first term): the behaviour of the tag
//!   gives that argument `width` leaves, the components of the
//!   right-nested pair `<l0, <l1, .., l(width-1)>>`, the last one the rest
//!   (the whole argument when `width` is 1).  Case
//!   `"smaller"`: the subterm store says `s` is a strict subterm of `t`,
//!   giving `a < b`; case `"notSmaller"`: it says `s` is not, and the system
//!   has `¬(s = t)`, giving `b < a`.
//! - Other reasons (a formula's atom, the adversary's ordering, ...) have
//!   no witness: the event that precedes them states them.
//!
//! Formulas from injective facts.  The formula events (`fatom`, `fall`) of
//! the formulas that the monotonicity of an injective fact implies
//! (Tamarin's `simpInjectiveFactEqMon`) have `why` = `"injective facts"`
//! and `witness`, the witness of `less` above (`case`, `fact`, `first`,
//! `pos`, `arg`, `leaf`, `width`, `behaviour`, `nodes`, `prems`, `terms`),
//! by `case`:
//! - `"constant"`: the behaviour is `Constant` and `s`, `t` differ: the
//!   formula is `s = t`;
//! - `"sameTerm"`: the behaviour is strictly monotone and `s` is `t`: the
//!   formula is the equality of the two nodes;
//! - `"comparable"`: the behaviour is strictly monotone, `path` is an order
//!   path between the two nodes (in either direction), and the system has
//!   no `¬(s = t)` yet: the formula is `¬(s = t)` (`fall`).
//! An event of a formula that the system already has is not written, so
//! neither is its ground.
//!
//! `merge` — `{"keep", "remove", "why", "term"?}`: the nodes `remove` are
//! the node `keep` (their ids are equated), by `why`: `"fresh"` (identical
//! instances of the `Fresh` rule), `"ku"` (`KU` actions of one term, `term`:
//! the facts are equated too, by the `eqs` that follows) or `"kd"` (`KD`
//! conclusions of one term, `term`: the rules are equated too).
//!
//! `mergeEdges` — `{"eqs": [[a, b]], "edges": [[[c, p], [c', p']]]}`: the
//! uniqueness of edges (Tamarin's `enforceEdgeUniqueness`) makes the nodes
//! of each pair of `eqs` equal, by the two edges `edges[k]` behind pair `k`
//! (`c`/`p` as `[node, index]`): two edges into one premise (`p` = `p'`,
//! from conclusions of one index of `a` and `b`) or two edges out of one
//! linear conclusion (`c` = `c'`, into premises of one index of `a` and
//! `b`).  On an `edgeIndex` drop the pairs of the clashes follow those, with
//! their edges (see "Dropped branches").
//!
//! `evalAtoms` — `{"f", "f2", "valuation"}`: the stored formula `f`
//! simplified to `f2` by the atoms whose truth value the system decides.
//! `valuation` lists each decided atom, in the order the simplification
//! asked (atoms with bound variables are never asked): `{"atom", "value",
//! "why"}`, `why` an object with `rule`:
//! - `sameNode` (`i < i`: false); `before` (`{"from", "to", "path"}`: an
//!   order path `from < to`; for `i < j` it makes the atom false when it
//!   goes from `j` to `i` and true when it goes from `i` to `j`, and for
//!   `i = j` false); `lastBefore` (`{"inTrace"}`: `i < j` with `i` the last
//!   node and `j` a node, the last node or the time of an unsolved action:
//!   false); `lastNonUnifiable` (`{"inTrace"}`: `i < j` with `j` the last
//!   node, `i` in the trace and their rules not unifiable: true).
//!   `inTrace` says why `j` (`lastBefore`) or `i` (`lastNonUnifiable`) is
//!   in the trace (see "Induction and the last node").
//! - `equal` (`x = x`: true); `notUnifiable` (`x = y` without a unifier
//!   modulo the theory: false); `nodesNonUnifiable` (`i = j` for nodes
//!   whose rules are not unifiable: false).
//! - `actionGoal` (`{"solved"}`: `fa @ i` is an action goal, solved or not:
//!   true); `nodeAction` (`{"act"}`: action `act` of node `i`: true);
//!   `noUnifiableAction` (no action of node `i` unifies with `fa`: false).
//! - `isLast` (true); `after` (`{"node", "path", "inTrace"}`: a node of the
//!   trace after `i`, the order path from `i` to it and why it is in the
//!   trace: false); `lastAtomNonUnifiable` (`{"last"}`: the rules of `i`
//!   and of the last node `last` are not unifiable: false).
//! - `subtermStore` (a subterm atom that the subterm store decides).
//! The non-unifiability grounds (`notUnifiable`, `nodesNonUnifiable`,
//! `lastNonUnifiable`, `noUnifiableAction`, `lastAtomNonUnifiable`) and
//! `subtermStore` state the conclusion of a search the solver ran (a
//! unification modulo the theory, the subterm store's valuation), not a
//! certificate of it.
//!
//! `allInst` — `{"clause", "store", "inst", "guards", "implied",
//! "instance"?}`: an instance of the universal `clause` of `store`
//! (`"formulas"`, or `"lemmas"`: the store of reused lemmas, which holds a
//! lemma by its conjuncts).  `inst` lists the images of the clause's bound
//! variables (in binder order); `guards` lists, per guard of the clause,
//! the system action that the guard matched (`{"node", "act"}` or `{"goal":
//! i}`, an unsolved action goal), `null` for a guard matched by an
//! equation or not matched (a guard other than an action or equation
//! stays a premise of the instance).  `implied` is the instance as the
//! system stores it; `instance` is the instance before that normalisation
//! (`normaliseStoredFormula`: nested disjunctions and conjunctions
//! flattened, repetitions dropped, `true` conjuncts dropped), present when
//! it differs.
//!
//! `fex` — `{"f", "vars", "new", "opened"}`: `opened` is the formula the
//! existential opens to, as the solver inserts it: the conjunction of its
//! atoms and body, flattened (`gconj`), which the `fconj` that follows
//! splits.
//!
//! `formulaNorm` — `{"store", "f", "f2"}`: applying the equation store's
//! substitution to the stored formula `f` of `store` (`"formulas"`,
//! `"solvedFormulas"`, `"lemmas"`) gives a formula that is stored in the
//! normal form `f2` (as for `instance`).  Formulas of a store that become
//! equal are kept once.
//!
//! Forced export (`--cert-force`).  A certificate whose reasons are all
//! of the form `contradiction <Kind>` or `last atom` is written in full
//! anyway, for negative tests of the checker and for developing its
//! builder: the top level has `"fragment": false`,
//! `reasons` as a certificate without a proof, and `"forced":
//! true`, and then `sources`, `proof` and `prunedOther` as for a proof in
//! the fragment.  The leaves and `pruned` entries of the unsupported
//! contradictions are the ones above, with `unsupported`.  Every other
//! reason (an AC or C symbol with rewrite rules, subterm atoms, ...) still gives a certificate without a
//! proof.  Without the option, or for a proof in the fragment, the file is
//! the same as without it (no `forced`).  (A proof by induction needs no
//! forcing: the events below cover the method and the rules of the last
//! node.)
//!
//! # Induction and the last node
//!
//! A proof whose root method is `induction` (Tamarin's `ginduct`) has the
//! header field `restrictions`: `[{"name", "safety"}]`, the theory's
//! restrictions in their order, `safety` true for those that the initial
//! system keeps as lemmas (Tamarin's `isSafetyFormula`: closed, no
//! existential, no `last`; they are not inducted over, and the sources are
//! precomputed with them) and false for those conjoined into the system's
//! formula after the negated lemma (`formulaToSystem`).  No other
//! certificate has the field.
//!
//! `induction` — `{"case", "f", "neg", "ih"?}`: the first event of each of
//! the two cases' logs (after `step`), `case` its name (`"empty_trace"`,
//! `"non_empty_trace"`).  `neg` is the system's one formula, the one
//! inducted over (the negated lemma, conjoined with the non-safety
//! restrictions); `f` the formula that the case's system gets instead, as
//! `ginduct` built it: in `empty_trace` `true` or `false` (whether the empty
//! trace satisfies `neg`), in `non_empty_trace` the conjunction (`gconj`,
//! flattened) of `neg` and the induction hypothesis `ih`
//! (`toInductionHypothesis`: `neg` on the trace without its last position,
//! with `last` atoms).  A `last` atom is `{"last": term}` as in every
//! formula.
//!
//! Reasons.  A `last` atom of the initial system (in the lemma, a
//! restriction or a reused lemma, not one of the induction hypothesis) is
//! the reason `last atom`; a negated subterm atom is the reason `negated
//! subterm atom` (an event `unsupported` with `f`).  The events below
//! record every rule of the solver that reads the last node:
//!
//! `last` — `{"node", "was"}`: the atom `last(node)` is inserted (Tamarin's
//! `insertLast`).  `was` is the last node before (`null` if none: `node`
//! becomes the last node); if `was` is another node, the `eqs` of the node
//! equation `node = was` follow (`solveNodeIdEqs`).
//!
//! `fnegLast` — `{"f", "last", "fresh", "new"}`: the formula `f` =
//! `¬last(i)` is solved by the disjunction `last < i ∨ i < last` (the
//! `fdisj` that follows), `last` the last node.  With `fresh` the system
//! had none, and `last` is drawn for it (`freshLVar "last"`) and becomes
//! the last node (`new` lists it; `[]` otherwise).
//!
//! `lastInjMerge` — `{"cands", "ordered", "eqs"}`: Tamarin's
//! `mergeLastInjectiveFactNodes`.  `cands` lists the candidates `{"i",
//! "j", "k", "edge": [c, p], "at", "ij"}`: `k` is the last node, the edge
//! from conclusion `c` of `i` to premise `p` of `k` carries a fact with an
//! injective tag, `at` (`{"prem"|"conc": idx}`) is the premise or
//! conclusion of `j` with that tag and first term, and `ij` the order path
//! `i < j` (the solver reads `j` off the nodes after `i`).  If some
//! candidate has `j` and `k` ordered, `ordered` is the order path between
//! them (from `j` to `k` or from `k` to `j`) of the first such candidate
//! in the order of `cands`, and the system is contradictory (`eqs` is
//! `null`);
//! otherwise `ordered` is `null` and `eqs` lists the node equations `[j,
//! k]` that are solved, in their order, by the `eqs` events that follow.
//!
//! `inTrace` (in the grounds `lastBefore`, `lastNonUnifiable`, `after`
//! and the witness of `NodeAfterLast`): why a node is in the trace, in
//! the order Tamarin's `isInTrace` asks: `{"node": i}` (a node of the
//! graph), `"last"` (the last node) or `{"action": fact}` (the time of an
//! unsolved action goal of `fact`).
//!
//! # Debug: snapshots of the system
//!
//! With `--cert-snapshots` (off by default; without it the file is byte for
//! byte the same) each proof node, leaves included, and each case of a
//! source has `system`: the constraint system there, in the solver's own
//! names at that point, for comparing a checker's system with the solver's
//! where they first differ.  It is for debugging only, outside the format's
//! stability promise, and no part of the proof (it does not make a
//! certificate leave the fragment).  At a proof node it is the system the
//! node's step starts from, after the node's `log` (so in the names of the
//! step's events); at a source case, the case as the precomputation leaves
//! it (the end of its last pass).  Not at the end of a source case's
//! application (`app`).  The terms, facts, rules, formulas, goals and
//! substitutions are encoded as in events:
//! `{"nodes": [{"id", "rule"}], "edges": [[c, p]], "less": [{"i", "j",
//! "why"}], "goals": [{"goal", "solved", "looping", "nr"}], "formulas",
//! "solvedFormulas", "lemmas", "last", "eqStore": {"false", "subst",
//! "disj": [{"id", "substs"}]}}`.  Nodes are in the order of their ids,
//! edges in the order of the solver's edge set, less atoms by their two
//! nodes, goals by `nr` (the goal's number, its age), formulas in the order
//! of the solver's formula set, `disj` in the order of the store (as
//! `eqDisj`).  The subterm store is left out.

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
pub const CERT_FORMAT_VERSION: u32 = 5;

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
    pub extra: Vec<(&'static str, Value)>,
    /// The application of a source case whose refinement dropped the branch
    /// (the log is that of the refined case).
    pub app: Option<SourceApp>,
}

/// An event as its JSON text: a proof has very many events, each is small,
/// and all the export does with most is to write it out.
pub type Event = Arc<str>;

fn event_text(ev: &Value) -> Event {
    Arc::from(ev.to_string())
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
    pruned: Mutex<Vec<Pruned>>,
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

/// The event log of one constraint system.
#[derive(Debug, Clone)]
pub struct CertLog {
    events: Events,
    sink: Option<Arc<CertSink>>,
    /// Where the cases of a source that do not fit the goal it is applied to
    /// are recorded (the certificate's `prunedOther`); `sink` when `None`.
    other: Option<Arc<CertSink>>,
    /// The branch was already recorded as dropped.
    dead: bool,
    /// The pending disjunctions of the equation store as last recorded
    /// (`eqDisj`); none recorded means none pending.
    disj: Option<Event>,
    /// The substitution of the last `subst` event, as its JSON text.
    subst: Option<Event>,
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
            sink,
            other: None,
            dead: false,
            disj: None,
            subst: None,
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

    pub fn push(&mut self, ev: Value) {
        self.note_listing(&ev);
        let text = event_text(&ev);
        // as `collect_outside` reads a term: `"k"` is the kind of its symbol
        if !self.outside && outside_builtin_in(&text) {
            self.outside = true;
        }
        self.events.push(text);
    }

    /// Whether the log records the simplification of the equation store
    /// (`eqSimp`, `eqDisj`, the reason of a dead branch): not once it holds
    /// a built-in AC or C symbol, whose disjunctions are large and whose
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
        self.events
            .push(event_text(&json!({"ev": "step", "id": step})));
        self.dead = false;
        self.outside = false;
        self.app = None;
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
    pub fn subst_applied(&mut self, s: Value, always: bool) {
        let text = s.to_string();
        if always || self.subst.as_deref() != Some(text.as_str()) {
            self.subst = Some(Arc::from(text));
            self.push(json!({"ev": "subst", "s": s}));
        }
    }

    pub fn set_sink(&mut self, sink: Option<Arc<CertSink>>) {
        self.sink = sink;
    }

    /// Mark the log as that of an application of a source case whose log
    /// is the first `base` events.
    pub fn set_app(&mut self, src: usize, case: usize, base: usize) {
        self.app = Some(SourceApp { src, case, base });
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
            sink.push(Pruned {
                why: why.to_string(),
                log: self.events.clone(),
                extra,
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
    /// `--cert-snapshots`: write the system at each proof node and at the
    /// end of each source case's precomputation (debug only).
    snapshots: bool,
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

/// The name of Diffie-Hellman multiplication as a term writes it (kind
/// `ac-builtin`): inside the fragment, unlike the other built-in AC and C
/// symbols.
const DH_MULT: &str = "Mult";

/// Whether an event's text has a built-in AC or C symbol other than
/// Diffie-Hellman's `Mult` (as `collect_outside` reads a term: `"k"` is the
/// kind of its symbol; keys are written in sorted order, so `"f"` comes
/// right before `"k"`).
fn outside_builtin_in(text: &str) -> bool {
    text.contains("\"k\":\"c-builtin\"")
        || text.matches("\"k\":\"ac-builtin\"").count()
            > text.matches("\"f\":\"Mult\",\"k\":\"ac-builtin\"").count()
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
        Term::Lit(Lit::Var(v)) => json!({"v": var(v)}),
        Term::Lit(Lit::Con(n)) => name(n),
        Term::App(f, args) => {
            let (n, k) = fun_sym(f);
            json!({"f": n, "k": k, "a": args.iter().map(term).collect::<Vec<_>>()})
        }
    }
}

fn bterm(t: &BLNTerm) -> Value {
    match t {
        Term::Lit(Lit::Var(BVar::Bound(k))) => json!({"v": {"b": k}}),
        Term::Lit(Lit::Var(BVar::Free(v))) => json!({"v": var(v)}),
        Term::Lit(Lit::Con(n)) => name(n),
        Term::App(f, args) => {
            let (n, k) = fun_sym(f);
            json!({"f": n, "k": k, "a": args.iter().map(bterm).collect::<Vec<_>>()})
        }
    }
}

fn fact_with<T>(f: &Fact<T>, enc: impl Fn(&T) -> Value) -> Value {
    json!({
        "n": fact_tag_name(&f.tag),
        "p": f.is_persistent(),
        "a": f.terms().iter().map(enc).collect::<Vec<_>>(),
    })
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
    let mut out = json!({
        "name": name,
        "kind": kind,
        "prems": prems,
        "acts": acts,
        "concs": concs,
    });
    if let Some(row) = row {
        out["row"] = json!(row);
    }
    out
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

pub fn subst(s: &tamarin_term::subst::Subst<Name, LVar>) -> Value {
    bindings(s.iter())
}

/// Bindings of variables to terms, `[{"v", "t"}, ..]`, in the order given.
pub fn bindings<'a>(it: impl IntoIterator<Item = (&'a LVar, &'a LNTerm)>) -> Value {
    Value::Array(
        it.into_iter()
            .map(|(v, t)| json!({"v": var(v), "t": term(t)}))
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
            .map(|d| json!({"id": d.split_id.0, "substs": disjunction(&d.substs)}))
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

/// [`collect_outside`] of each event of a log that the walk has not seen.
fn collect_outside_events(log: &Events, out: &mut Outside<'_>) {
    let events: Vec<Event> = log.unseen(&mut out.blocks).into_iter().cloned().collect();
    for e in events {
        collect_outside(&event_value(&e), out);
    }
}

/// [`collect_outside`] of a dropped branch as the file has it.
fn collect_outside_pruned(p: &Pruned, out: &mut Outside<'_>) {
    // (as one object: the entry's own `unsupported` is a reason)
    let extra: serde_json::Map<String, Value> = p
        .extra
        .iter()
        .map(|(k, v)| (k.to_string(), v.clone()))
        .collect();
    collect_outside(&Value::Object(extra), out);
    match p.app {
        Some(app) => {
            for e in p.log.iter().skip(app.base) {
                collect_outside(&event_value(e), out);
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

    fn note_value(&mut self, v: &Value, logs: &[Events]) {
        if let Some(k) = log_ref(v) {
            if let Some(log) = logs.get(k) {
                log.iter().for_each(|e| self.note_text(e));
            }
            return;
        }
        if let Some(k) = single_key(v, SRC_REF) {
            self.note(k);
            return;
        }
        match v {
            Value::Array(xs) => xs.iter().for_each(|x| self.note_value(x, logs)),
            Value::Object(m) => m.values().for_each(|x| self.note_value(x, logs)),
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
    logs: &[Events],
    snaps: &[String],
    ids: &BTreeMap<usize, usize>,
    out: &mut impl TextOut,
) {
    if let Some(snap) = single_key(v, SNAP_REF).and_then(|k| snaps.get(k)) {
        out.push_str(snap);
        return;
    }
    if let Some(log) = log_ref(v).and_then(|k| logs.get(k)) {
        out.push('[');
        for (i, e) in log.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            write_text(e, ids, out);
        }
        out.push(']');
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
                write_expanded(x, logs, snaps, ids, out);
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
                write_expanded(x, logs, snaps, ids, out);
            }
            out.push('}');
        }
        scalar => write_text(&scalar.to_string(), ids, out),
    }
}

/// A dropped branch as JSON text, with references to sources.  The branch
/// of an application of a source case (`app`) holds the events after the
/// case's log; a branch of the precomputation of source `own` all of its
/// log.
fn pruned_text(p: &Pruned, own: Option<usize>) -> String {
    let mut head = json!({ "why": p.why });
    for (k, v) in &p.extra {
        head[*k] = v.clone();
    }
    let skip = match (p.app, own) {
        (Some(app), _) => {
            head["srcId"] = source_ref(app.src);
            head["caseId"] = app.case.into();
            head["phase"] = "apply".into();
            app.base
        }
        (None, Some(own)) => {
            head["srcId"] = source_ref(own);
            head["caseId"] = Value::Null;
            head["phase"] = "precompute".into();
            0
        }
        (None, None) => 0,
    };
    let head = head.to_string();
    let mut out = String::new();
    out.push_str(head.strip_suffix('}').unwrap_or(&head));
    out.push_str(",\"log\":[");
    for (i, e) in p.log.iter().skip(skip).enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(e);
    }
    out.push_str("]}");
    out
}

/// The entry of `sources` for source `k` of the session's table, numbered
/// `id` in the file.
fn write_source(
    id: usize,
    k: usize,
    entry: &SourceEntry,
    ids: &BTreeMap<usize, usize>,
    out: &mut impl TextOut,
) {
    let head = json!({"id": id, "goal": entry.goal, "refined": entry.refined}).to_string();
    out.push_str(head.strip_suffix('}').unwrap_or(&head));
    out.push_str(",\"cases\":[");
    for (c, log) in entry.cases.iter().enumerate() {
        if c > 0 {
            out.push(',');
        }
        out.push_str(&format!("{{\"id\":{c},\"log\":["));
        for (i, e) in log.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            write_text(e, ids, out);
        }
        out.push(']');
        if let Some(Some(system)) = entry.systems.get(c) {
            out.push_str(&format!(",\"{SNAPSHOT_KEY}\":"));
            out.push_str(system);
        }
        out.push('}');
    }
    out.push_str("],\"pruned\":[");
    // in the order of the passes, each entry once (an application's list of
    // cases that do not fit can be recorded in several passes)
    let mut seen = std::collections::BTreeSet::new();
    for p in Derivation::parts(&entry.derivation)
        .into_iter()
        .flat_map(|part| part.pruned.iter())
    {
        let mut text = String::new();
        write_text(&pruned_text(p, Some(k)), ids, &mut text);
        if seen.insert(text.clone()) {
            if seen.len() > 1 {
                out.push(',');
            }
            out.push_str(&text);
        }
    }
    out.push_str("]}");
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
    /// The snapshots of the systems (`--cert-snapshots`), as JSON text, by
    /// the number in their references (`$snap`).
    snapshots: Vec<String>,
    /// The place of each log, by its identity (the events are kept alive by
    /// `logs`, so that names one log).
    by_addr: BTreeMap<(usize, Vec<usize>), usize>,
}

impl ExportLogs {
    /// A reference to a list of events.
    fn share(&mut self, events: &Events) -> Value {
        let id = events.identity();
        let k = match self.by_addr.get(&id) {
            Some(k) => *k,
            None => {
                let k = self.logs.len();
                self.logs.push(events.clone());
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
    let proof = export_node(ctx, sys, root, json!([]), &sink, &mut step, &mut logs)?;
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
    if p.app.is_some() {
        return event_value(&pruned_text(p, None));
    }
    let mut out = json!({ "why": p.why, "log": logs.share(&p.log) });
    for (k, v) in &p.extra {
        out[*k] = v.clone();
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
    let mut out = contradiction_method_fields(kind);
    out.push(("witness", contradiction_witness(ctx, sys, kind)?));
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

/// `known` of a `ForbiddenExp` witness at the `d_exp` node `i`: for each
/// message variable of the base `g` of its conclusion `KD(g^c)` (or
/// `KD(g)`), in the order of `frees`, `{"v", "node", "path"}`: the first node
/// (in Tamarin's `allKUActions` order) with the action `KU(v)` and an order
/// path from it to `i` (Tamarin's `alwaysBefore`); both `null` if none.
pub(crate) fn forbidden_exp_known(sys: &crate::constraint::system::System, i: &NodeId) -> Value {
    let Some(conc) = sys
        .nodes
        .iter()
        .find(|(id, _)| id == i)
        .and_then(|(_, r)| r.conclusions.first())
        .and_then(|f| f.terms().first().cloned())
    else {
        return Value::Null;
    };
    let base = match &conc {
        Term::App(FunSym::NoEq(s), args) if s.is_exp_sym() && args.len() == 2 => args[0].clone(),
        _ => conc.clone(),
    };
    let adj = sys.build_always_before_adj();
    let kus = sys.all_ku_actions();
    let mut out = Vec::new();
    for v in tamarin_term::lterm::frees(&base) {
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
    Value::Array(out)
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

/// The `witness` of a contradiction (see the module documentation).
pub fn contradiction_witness(
    ctx: &crate::constraint::solver::context::ProofContext,
    sys: &crate::constraint::system::System,
    kind: Option<&crate::constraint::solver::contradictions::Contradiction>,
) -> Result<Value, crate::prove::ProveError> {
    use crate::constraint::solver::contradictions::{Contradiction, Witness};
    let Some(kind) = kind else {
        return Ok(Value::Null);
    };
    match kind {
        Contradiction::FormulasFalse => {
            return Ok(sys
                .cert_log()
                .and_then(|l| l.false_formula().cloned())
                .unwrap_or(Value::Null));
        }
        Contradiction::NonInjectiveFactInstance(i, j, k) => {
            // whether the detector's other test (`k` the last node, the
            // rules of `j` and `k` not unifiable) is the one that holds
            let last_incompatible =
                crate::constraint::solver::contradictions::non_injective_by_last(ctx, sys, j, k)?;
            let (edge, at) = injective_edge_at(ctx, sys, &sys.node_rule_map(), i, j, k);
            return Ok(json!({
                "i": var(i), "j": var(j), "k": var(k), "lastIncompatible": last_incompatible,
                "edge": edge, "at": at,
            }));
        }
        Contradiction::SuperfluousLearn(t, i) => {
            return Ok(json!({"term": term(t), "node": var(i)}));
        }
        _ => {}
    }
    let found = crate::constraint::solver::contradictions::witness(ctx, sys, kind)?;
    Ok(match found {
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
            json!({"node": var(&n), "known": forbidden_exp_known(sys, &n)})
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
    })
}

/// `method` and `unsupported` of a contradiction.
fn contradiction_method_fields(
    kind: Option<&crate::constraint::solver::contradictions::Contradiction>,
) -> Vec<(&'static str, Value)> {
    use crate::constraint::solver::proof_method::{ProofMethod, Result as MethodResult};
    let method = ProofMethod::Finished(MethodResult::Contradictory(kind.cloned()));
    let mut out = vec![(
        "method",
        json!(crate::pretty_theory::pretty_proof_method_doc(&method).render()),
    )];
    if let Some(unsupported) = unsupported_contradiction(kind) {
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
            None => json!([]),
        };
        let proof = export_node(ctx, case_sys, child, case_log, sink, step, logs)?;
        out_cases.push(json!({"name": name, "proof": proof}));
    }
    let mut out = json!({
        "method": method,
        "goal": goal_json,
        "srcId": src_id,
        "log": log,
        "cases": out_cases,
        "pruned": pruned,
    });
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
fn snapshots(ctx: &crate::constraint::solver::context::ProofContext) -> bool {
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
    certificate_into(theory, lemma, backend, tree, session, force, &mut out)?;
    Ok(out)
}

/// [`certificate`], written to `w` as it is made (a large certificate is
/// not held in memory as a whole).  `Err` if there is no certificate (as
/// for [`certificate`]); then nothing has been written.  `Ok(Err(e))` if
/// writing failed.
pub fn write_certificate(
    theory: &str,
    lemma: &str,
    backend: &str,
    tree: Result<ExportedProof, ExportError>,
    session: &CertSession,
    force: bool,
    w: &mut dyn std::io::Write,
) -> Result<std::io::Result<()>, String> {
    let mut out = WriteOut { w, err: None };
    certificate_into(theory, lemma, backend, tree, session, force, &mut out)?;
    Ok(match out.err {
        Some(e) => Err(e),
        None => Ok(()),
    })
}

/// The text of [`certificate`] into `out`; `Err` before anything is
/// written.
fn certificate_into(
    theory: &str,
    lemma: &str,
    backend: &str,
    tree: Result<ExportedProof, ExportError>,
    session: &CertSession,
    force: bool,
    out: &mut impl TextOut,
) -> Result<(), String> {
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
    // The sources the file refers to: those of the proof (its `source`
    // events, the sources it applies without a case, the cases that do not
    // fit), then those of their derivations.
    let mut numbering = Numbering::default();
    numbering.note_value(&ex.proof, &ex.logs);
    ex.unfit.iter().for_each(|p| numbering.note_pruned(p));
    ex.used.iter().for_each(|&k| numbering.note(k));
    let mut next = 0;
    while let Some(&k) = numbering.order.get(next) {
        next += 1;
        let Some(entry) = entries.get(k) else {
            return Err(format!(
                "certificate: source {k} is not in the session's table"
            ));
        };
        for log in &entry.cases {
            log.iter().for_each(|e| numbering.note_text(e));
        }
        for part in Derivation::parts(&entry.derivation) {
            part.pruned.iter().for_each(|p| numbering.note_pruned(p));
            part.used.iter().for_each(|&k| numbering.note(k));
        }
    }

    let mut scan = Outside {
        logs: &ex.logs,
        seen: vec![false; ex.logs.len()],
        blocks: SeenBlocks::default(),
        reasons: std::collections::BTreeSet::new(),
    };
    collect_outside(&ex.proof, &mut scan);
    if ex.user_last {
        scan.reasons.insert(USER_LAST_REASON.to_string());
    }
    ex.unfit
        .iter()
        .for_each(|p| collect_outside_pruned(p, &mut scan));
    for &k in &numbering.order {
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
        return Ok(());
    }
    let ids = &numbering.ids;
    let texts: Vec<String> = ex
        .unfit
        .iter()
        .map(|p| {
            let mut text = String::new();
            write_text(&pruned_text(p, None), ids, &mut text);
            text
        })
        .collect();
    // in a fixed order and without repetitions
    let mut other = texts.clone();
    other.sort();
    other.dedup();
    // the entries of each application's list, by their places in `other`
    let places: BTreeMap<usize, Vec<usize>> = ex
        .unfit_lists
        .iter()
        .map(|(list, (start, len))| {
            let at = texts[*start..start + len]
                .iter()
                .filter_map(|t| other.binary_search(t).ok())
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
    // the restrictions of a proof by induction (see "Induction")
    if ex.proof.get("method").and_then(Value::as_str) == Some("induction")
        && !ex.restrictions.is_null()
    {
        head["restrictions"] = std::mem::take(&mut ex.restrictions);
    }
    head["rules"] = std::mem::take(&mut ex.rules);
    let head = head.to_string();
    out.push_str(head.strip_suffix('}').unwrap_or(&head));
    out.push_str(",\"sources\":[");
    for (id, &k) in numbering.order.iter().enumerate() {
        if id > 0 {
            out.push(',');
        }
        write_source(id, k, &entries[k], ids, out);
    }
    out.push_str("],\"proof\":");
    write_expanded(&ex.proof, &ex.logs, &ex.snapshots, ids, out);
    out.push_str(",\"prunedOther\":[");
    for (i, o) in other.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(o);
    }
    out.push_str("]}");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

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
        let mut log = CertLog::new(None);
        log.subst_applied(json!([1]), true);
        // the same substitution again within the application: nothing
        log.subst_applied(json!([1]), false);
        // another one: written
        log.subst_applied(json!([1, 2]), false);
        // the start of an application: always written
        log.subst_applied(json!([1, 2]), true);
        assert_eq!(
            events(&log),
            vec![
                json!({"ev": "subst", "s": [1]}),
                json!({"ev": "subst", "s": [1, 2]}),
                json!({"ev": "subst", "s": [1, 2]}),
            ]
        );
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
        assert_eq!(
            event_value(&pruned_text(&pruned[0], None)),
            json!({"why": "eqStore", "srcId": {"$src": 7}, "caseId": 2, "phase": "apply",
                   "log": [{"ev": "rename"}]})
        );
    }

    #[test]
    fn a_branch_of_a_precomputation_names_its_source_and_no_case() {
        let sink = CertSink::new();
        let mut log = CertLog::new(Some(sink.clone()));
        log.push(json!({"ev": "solveGoal"}));
        log.prune_with(
            "system",
            vec![("method", json!("contradiction /* cyclic */"))],
        );
        let pruned = sink.drain();
        assert_eq!(
            event_value(&pruned_text(&pruned[0], Some(4))),
            json!({"why": "system", "method": "contradiction /* cyclic */", "srcId": {"$src": 4},
                   "caseId": null, "phase": "precompute", "log": [{"ev": "solveGoal"}]})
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
