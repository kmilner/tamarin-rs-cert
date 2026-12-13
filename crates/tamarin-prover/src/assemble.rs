//! Assemble the checked reader's model, trace fragments and compact proof exports.
//! This command never searches. It writes a private candidate, and reports byte
//! and line offsets so the driver can diagnose failures before publication.
use serde::Deserialize;
use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{self, BufReader, BufWriter, Write};
use std::path::Path;

mod evidence;
mod proofs;

#[derive(Deserialize)]
struct Plan {
    ns: String,
    model: String,
    claims: Vec<Claim>,
    theory: Option<String>,
    renames: BTreeMap<String, String>,
    source_formula: String,
    labelled: bool,
    family: Option<Family>,
    variants: bool,
    native_variants: bool,
    bilinear: bool,
    redundant_ku: bool,
    budget: u64,
    fuel: u64,
}

#[derive(Deserialize, PartialEq, Clone, Copy)]
#[serde(rename_all = "lowercase")]
enum Family {
    Fragment,
    Ac,
    Dh,
}

#[derive(Deserialize)]
struct Claim {
    name: String,
    // The reader quotes Lean identifiers, including keywords and numeric prefixes.
    ident: String,
    #[serde(flatten)]
    via: Evidence,
}

#[derive(Deserialize)]
#[serde(tag = "via", rename_all = "snake_case")]
enum Evidence {
    Proof {
        path: String,
        deps: Vec<String>,
        induction: bool,
        kind: ProofKind,
    },
    Trace {
        code: String,
        replay: String,
        origin: String,
        kind: TraceKind,
    },
    Freshness {
        refuted: bool,
    },
    NaturalOrder,
    ActionOrigin,
}

#[derive(Deserialize, PartialEq)]
#[serde(rename_all = "kebab-case")]
enum ProofKind {
    Holds,
    NoTrace,
    Graph,
}

#[derive(Deserialize, PartialEq)]
#[serde(rename_all = "kebab-case")]
enum TraceKind {
    Witness,
    Attack,
    AnnotatedWitness,
}

type Region = (usize, usize, &'static str, String, Option<String>);

struct Module {
    out: BufWriter<File>,
    bytes: usize,
    line: usize,
    regions: Vec<Region>,
}

impl Module {
    // Count the same UTF-8 bytes that go to disk. Even a multi-megabyte
    // raw string passes through without a second formatted copy.
    fn text(&mut self, text: &str) -> io::Result<()> {
        self.out.write_all(text.as_bytes())?;
        self.bytes += text.len();
        self.line += text.bytes().filter(|&b| b == b'\n').count();
        Ok(())
    }

    fn region(&mut self, start: usize, stage: &'static str, label: &str, name: Option<&str>) {
        self.regions.push((
            start,
            self.line - 1,
            stage,
            label.into(),
            name.map(String::from),
        ));
    }

    fn emit(
        &mut self,
        stage: &'static str,
        label: &str,
        name: Option<&str>,
        code: &str,
    ) -> io::Result<()> {
        let start = self.line;
        self.text(code.trim_end_matches('\n'))?;
        self.text("\n")?;
        self.region(start, stage, label, name);
        Ok(())
    }

    fn export(&mut self, ns: &str, key: &str, path: &str, name: Option<&str>) -> io::Result<()> {
        let start = self.line;
        let data = fs::read_to_string(path)?;
        let longest = data
            .split('"')
            .skip(1)
            .map(|s| s.bytes().take_while(|&b| b == b'#').count())
            .max()
            .unwrap_or(0);
        let hashes = "#".repeat(longest + 1);
        self.text(&format!(
            "\nnamespace {ns}\n\ndef {key} : String := r{hashes}\""
        ))?;
        self.text(&data)?;
        self.text(&format!("\"{hashes}\n\nend {ns}\n"))?;
        self.region(start, "certificate", key, name);
        Ok(())
    }
}

pub(super) fn run(plan: &str) -> io::Result<()> {
    let p: Plan = serde_json::from_reader(BufReader::new(File::open(plan)?))?;
    if p.claims.is_empty() || (p.family == Some(Family::Dh) && (p.labelled || !p.variants)) {
        return Err(io::Error::other("invalid certificate plan"));
    }
    let output = Path::new(plan).with_extension("lean");
    let file = File::create_new(&output)?;
    let result = assemble(&p, file);
    if result.is_err() {
        // Only the new private candidate belongs to this invocation.
        let _ = fs::remove_file(output);
    }
    result
}

fn assemble(p: &Plan, file: File) -> io::Result<()> {
    let mut m = Module {
        out: BufWriter::new(file),
        bytes: 0,
        line: 1,
        regions: Vec::new(),
    };
    let prefix = p.write(&mut m)?;
    m.out.flush()?;
    serde_json::to_writer(io::stdout().lock(), &(prefix, m.regions))?;
    Ok(())
}

const AUTO: &str = "AUTO_typing";
const BASE: &str = "{FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]";

impl Plan {
    fn auto(&self) -> bool {
        !self.source_formula.is_empty()
    }

    fn binders(&self) -> String {
        if self.family == Some(Family::Fragment) {
            BASE.into()
        } else {
            format!("{BASE} [Nonempty FN]")
        }
    }

    fn nd(&self) -> &'static str {
        if self.family == Some(Family::Dh) {
            " NDSpec.dh"
        } else {
            ""
        }
    }

    fn deduction(&self) -> &'static str {
        if self.nd().is_empty() {
            "NDSpec.std"
        } else {
            "NDSpec.dh"
        }
    }

    fn target(&self, c: &Claim) -> String {
        let ns = &self.ns;
        if self.auto() && c.name == AUTO {
            format!("{ns}.Certified.GeneratedSources.{AUTO}.deep")
        } else {
            format!("{ns}.{}.deep", c.ident)
        }
    }

    fn write(&self, m: &mut Module) -> io::Result<usize> {
        let ns = &self.ns;
        let mut imports = String::new();
        let mut proofs = Vec::new();
        let mut replay = false;
        let mut annotated = false;
        let mut fresh = false;
        let mut origin = false;
        let mut order = false;
        for c in &self.claims {
            match &c.via {
                Evidence::Proof { .. } => proofs.push(c),
                Evidence::Trace { kind, .. } => {
                    replay = true;
                    annotated |= *kind == TraceKind::AnnotatedWitness;
                }
                Evidence::NaturalOrder => order = true,
                Evidence::ActionOrigin => origin = true,
                Evidence::Freshness { .. } => fresh = true,
            }
        }
        for (needed, module) in [
            (fresh, "Cert.FreshSubterm"),
            (origin, "Cert.ActionOrigin"),
            (self.labelled, "Cert.SourceLabels"),
            (replay || origin, "Replay.Semantics"),
            (replay || origin, "Cert.Annotated"),
            (order, "Cert.NatOrder"),
        ] {
            if needed {
                imports.push_str(&format!("import TamarinDyLean.{module}\n"));
            }
        }
        let dsl = "import Tamarin.DSL\n";
        let (head, rest) = self
            .model
            .split_once(dsl)
            .ok_or_else(|| io::Error::other("missing model header"))?;
        m.text(head)?;
        m.text(dsl)?;
        m.text(&imports)?;
        m.text(rest.trim_end_matches('\n'))?;
        m.text("\n\n")?;
        if self.auto() {
            m.emit(
                "certificate",
                "the generated source formula",
                None,
                &format!(
                    r#"
namespace {ns}.Certified
theory GeneratedSources
begin
lemma AUTO_typing [sources]:
  all-traces "{}"
end
#end_spthy
end {ns}.Certified"#,
                    self.source_formula
                ),
            )?;
        }
        if !proofs.is_empty() || annotated {
            self.evidence(m)?;
        }
        if !proofs.is_empty() {
            self.theory(m)?;
        }
        // Diagnosis with automatic labels needs exactly this theory and its variants.
        let prefix = m.bytes;
        let graphs = self.proofs(m, &proofs)?;
        if replay || order || origin {
            m.emit(
                "trace",
                "the trace model and correspondence",
                None,
                &format!(
                    r#"
#tamarin_dylean {ns}.deep as {ns}.Replay

namespace {ns}.Replay
#tamarin_model_correspondence
theorem theoryData_eq : theoryData = {ns}.deep := rfl
end {ns}.Replay"#
                ),
            )?;
        }
        for c in &self.claims {
            if let Some(proof) = graphs.get(c.name.as_str()) {
                self.graph(m, proof)?;
            } else {
                self.direct(m, c)?;
            }
        }
        Ok(prefix)
    }

    fn direct(&self, m: &mut Module, c: &Claim) -> io::Result<()> {
        let ns = &self.ns;
        let name = &c.name;
        let target = self.target(c);
        let (suffix, proof) = match &c.via {
            Evidence::NaturalOrder => (
                "certified",
                format!(" by\n  certify_nat_order {ns}.deep {target}"),
            ),
            Evidence::ActionOrigin => (
                "noTrace",
                format!(" by\n  certify_origin_no_trace {ns}.deep {target}"),
            ),
            Evidence::Freshness { refuted } => {
                let checked = if *refuted {
                    format!("(Tamarin.Cert.universalNegation {target})")
                } else {
                    target.clone()
                };
                let proof = format!(
                    "Tamarin.Cert.FreshSubterm.direct (L := {checked}) rfl (by native_decide)"
                );
                if *refuted {
                    ("noTrace", format!("\n  Tamarin.Cert.noTrace_of_negation (L := {target}) rfl\n    ({proof})"))
                } else {
                    ("certified", format!("\n  {proof}"))
                }
            }
            Evidence::Trace {
                code,
                origin,
                replay,
                kind,
            } => {
                let start = m.line;
                m.text(&format!("\n-- Execution supplied by {origin}.\n"))?;
                m.text(code.trim_end_matches('\n'))?;
                m.text("\n")?;
                m.region(start, "trace", "the replayed execution", Some(name));
                let sub = format!("{ns}.Replay.{replay}");
                match kind {
                    TraceKind::Witness => ("certified", format!("\n  {sub}.proof")),
                    TraceKind::Attack => ("attack", format!("\n  {sub}.refutation")),
                    TraceKind::AnnotatedWitness => {
                        let nd = self.deduction();
                        let graph = format!("{ns}.Certified.{}", c.ident);
                        return m.emit(
                            "trace",
                            "the annotated witness",
                            Some(name),
                            &format!(
                                r#"
namespace {graph}
open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.NormalForm
open {ns}.Certified

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem supplied : annotatedKnowledge {nd} (T.withRules V) := by native_decide

set_option maxHeartbeats 0 in
theorem annotated : WitnessOnAnnotations FV PV T V {nd} {target} :=
  (E (FN := FV) (PN := PV) (fun _ _ h => String.toByteArray_inj.1 h)).coverage.witness
    (L := {target}) supplied rfl (by decide +kernel) (by decide +kernel) {sub}.sent

end {graph}
#print axioms {graph}.annotated"#
                            ),
                        );
                    }
                }
            }
            Evidence::Proof { .. } => unreachable!(),
        };
        let public = format!("{ns}.{}.{suffix}", c.ident);
        let neg = if suffix == "certified" { "" } else { "¬ " };
        let (scope, root, end) = match c.via {
            Evidence::NaturalOrder | Evidence::ActionOrigin => {
                let option = if matches!(c.via, Evidence::ActionOrigin) {
                    "set_option maxHeartbeats 1000000 in\n"
                } else {
                    ""
                };
                (
                    format!("namespace {ns}.Replay\n{option}"),
                    "_root_.",
                    format!("\nend {ns}.Replay"),
                )
            }
            _ => (String::new(), "", String::new()),
        };
        let text = format!(
            r#"
{scope}theorem {root}{public} :
    {neg}Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV {ns}.deep {target} :={proof}

#print axioms {public}{end}"#
        );
        m.emit("trace", "the public theorem", Some(name), &text)
    }
}
