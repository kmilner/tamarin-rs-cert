//! Checked graph exclusions. All claims use one shared build and evaluation.
use super::{Claim, Evidence, Family, Module, Plan, ProofKind, AUTO, BASE};
use std::collections::BTreeMap;
use std::io;

/// The same dependencies supply the guarded assumptions and the proofs
/// of their validity. Resolve them once, before emitting either declaration.
pub(super) struct Graph<'a> {
    claim: &'a Claim,
    index: usize,
    kind: &'a ProofKind,
    induction: bool,
    sub: String,
    terms: String,
    chain: String,
    check: String,
}

impl Plan {
    fn renamer(&self) -> String {
        let pairs = self
            .renames
            .iter()
            .map(|(k, v)| format!("({k:?}, {v:?})"))
            .collect::<Vec<_>>();
        format!("(CertReport.renamer [{}])", pairs.join(", "))
    }

    pub(super) fn theory(&self, m: &mut Module) -> io::Result<()> {
        let ns = &self.ns;
        let path = self
            .theory
            .as_deref()
            .ok_or_else(|| io::Error::other("missing theory file"))?;
        m.export(&format!("{ns}.Certified"), "theoryExport", path, None)?;
        if self.labelled {
            let renamer = self.renamer();
            m.emit(
                "certificate",
                "the automatically labelled variants",
                None,
                &format!(
                    r#"
namespace {ns}.Certified
open Tamarin.Cert.Builder

def W : List Tamarin.Semantics.Rule :=
  (sourceVariants T V theoryExport {renamer}).toOption.getD V
def T' : Tamarin.Semantics.Theory := T.withRules W
end {ns}.Certified"#
                ),
            )?;
        }
        Ok(())
    }

    fn check(&self, sub: &str, induction: bool) -> String {
        let u = if self.family == Some(Family::Fragment) {
            "synUnifier"
        } else {
            "(hybridUnifier T.sig)"
        };
        let t = format!("{}.Certified.T'", self.ns);
        let b = format!("{sub}.built");
        let x = format!("{sub}.extra");
        let nd = self.nd();
        if induction {
            format!("checkSI {u} {t} formulaFuel {x} {b}.2.1 {b}.2.2.1 {sub}.g {x} {b}.2.2.2{nd}")
        } else {
            format!("checkS {u} {t} {x} {b}.2.1 {b}.2.2 (.ofGFs ({sub}.g :: {x})){nd}")
        }
    }

    pub(super) fn proofs<'a>(
        &self,
        m: &mut Module,
        claims: &[&'a Claim],
    ) -> io::Result<BTreeMap<&'a str, Graph<'a>>> {
        let mut graphs: BTreeMap<&str, Graph> = BTreeMap::new();
        if claims.is_empty() {
            return Ok(graphs);
        }
        let ns = &self.ns;
        let mut items = Vec::new();

        for (k, c) in claims.iter().enumerate() {
            let Evidence::Proof {
                path,
                deps,
                induction,
                kind,
            } = &c.via
            else {
                unreachable!()
            };
            let name = &c.name;
            let own = (!self.auto() || name != AUTO).then_some(name.as_str());
            let sub = format!("{ns}.Certified.{}", c.ident);
            let mut target = self.target(c);
            if *kind == ProofKind::NoTrace {
                target = format!("universalNegation {target}");
            }
            let mut terms = Vec::new();
            let mut chain = String::new();
            for d in deps {
                let dep = graphs.get(d.as_str()).ok_or_else(|| {
                    io::Error::other(format!("missing prior proof of {d} for {name}"))
                })?;
                terms.push(self.target(dep.claim));
                chain.push_str(&format!("List.forall_mem_cons.2 ⟨{}.no hci, ", dep.sub));
            }
            chain.push_str("fun _ h => nomatch h");
            chain.push_str(&"⟩".repeat(deps.len()));
            let terms = terms.join(", ");
            m.emit(
                if own.is_some() { "lean" } else { "certificate" },
                "the guarded statement",
                own,
                &format!(
                    r#"
namespace {sub}
open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.Builder
open {ns}.Certified

def L : Tamarin.Semantics.Lemma := {target}
def g : GF := (convert formulaFuel true L.formula).getD gfalse
theorem conv : convert formulaFuel true L.formula = some g := rfl

def extra : List GF := validExtra T' [{terms}]
end {sub}"#
                ),
            )?;
            m.export(&sub, "exportJson", path, own)?;
            items.push(format!("({sub}.L, {sub}.exportJson, {sub}.extra)"));
            let check = self.check(&sub, *induction);
            graphs.insert(
                name.as_str(),
                Graph {
                    claim: c,
                    index: k,
                    kind,
                    induction: *induction,
                    sub,
                    terms,
                    chain,
                    check,
                },
            );
        }
        let items = items.join(",\n    ");
        let renamer = self.renamer();
        m.emit(
            "certificate",
            "the shared certificate build",
            None,
            &format!(
                r#"
namespace {ns}.Certified
open Tamarin.Cert.Builder

/-- Share sources only between lemmas with the same assumptions. -/
def builtAll : List (Except String Built) :=
  buildFile T' theoryExport [
    {items}]
    {renamer}
end {ns}.Certified"#
            ),
        )?;
        for (k, c) in claims.iter().enumerate() {
            let graph = &graphs[c.name.as_str()];
            let sub = &graph.sub;
            let (ty, ctor, method) = if graph.induction {
                (
                    "LCert × Tamarin.Semantics.TimepointVar",
                    "certOfI",
                    "induction",
                )
            } else {
                ("Cert", "certOf", "notInduction")
            };
            let own = (!self.auto() || c.name != AUTO).then_some(c.name.as_str());
            m.emit(
                "certificate",
                "the built certificate",
                own,
                &format!(
                    r#"
namespace {sub}
open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.Builder
open {ns}.Certified

def built : GF × List SrcCert × {ty} :=
  {ctor} ((builtAll.getD {k} (.error "")) >>= Built.{method})
end {sub}"#
                ),
            )?;
        }

        // Give each tail a name, so extracting the kth check needs only one
        // projection. The generated declarations grow linearly in the batch.
        let mut code = format!("\nnamespace {ns}.Certified\nopen Tamarin.Cert Tamarin.Cert.Builder Tamarin.Cert.Algebra\n\n");
        let mut next = String::from("true");
        for (k, c) in claims.iter().enumerate().rev() {
            let term = &graphs[c.name.as_str()].check;
            code.push_str(&format!("def batch{k} : Bool := ({term}) && {next}\n"));
            next = format!("batch{k}");
        }
        code.push_str("\ntheorem checks0 : batch0 = true := by native_decide\n");
        for k in 1..claims.len() {
            code.push_str(&format!(
                "theorem checks{k} : batch{k} = true := (Bool.and_eq_true_iff.1 checks{}).2\n",
                k - 1
            ));
        }
        code.push_str(&format!("end {ns}.Certified"));
        m.emit("certificate", "the certificate checks", None, &code)?;
        Ok(graphs)
    }

    pub(super) fn graph(&self, m: &mut Module, g: &Graph<'_>) -> io::Result<()> {
        let Graph {
            claim: c,
            sub,
            index: k,
            terms,
            chain,
            check,
            ..
        } = g;
        let ns = &self.ns;
        let name = &c.name;
        let induction = g.induction;
        let binders = self.binders();
        let (valid_binders, arg) = if terms.is_empty() {
            (BASE, "_hci")
        } else {
            (binders.as_str(), "hci")
        };
        let nd = self.nd();
        let suffix = if induction { "I" } else { "" };
        let checker = if self.labelled {
            let closed = if induction {
                " (NDSpec.std_dropLastClosed _)"
            } else {
                ""
            };
            format!("noCounterexampleMod_of_certS{suffix} (T := T') (E hci).eqFacts (E hci).sound{closed}")
        } else {
            format!("(E hci).no_of_checkS{suffix}")
        };
        let mut text = format!(
            r#"
namespace {sub}
open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.Builder Tamarin.Cert.Algebra Tamarin.Cert.NormalForm
open {ns}.Certified

theorem check : {check} = true :=
  (Bool.and_eq_true_iff.1 {ns}.Certified.checks{k}).1

theorem valid {valid_binders} ({arg} : ConstInj PN) : ∀ e ∈ extra, ValidMod FN PN T' e{nd} :=
  validExtra_validMod (Ls := [{terms}]) ({chain})

theorem no {binders} (hci : ConstInj PN) :
    NoCounterexampleMod FN PN T' (.not L.formula){nd} :=
  {checker} conv (valid hci) (valid hci) _ _ check
"#
        );
        let mut original = "no";
        if self.labelled {
            if self.auto() && name == AUTO {
                text.push_str(&format!("\nend {sub}\n#print axioms {sub}.no"));
                return m.emit("certificate", "the generated source proof", None, &text);
            }
            text.push_str(&format!(
                r#"
theorem original {binders} (hci : ConstInj PN) :
    NoCounterexampleMod FN PN (T.withRules V) (.not L.formula) :=
  noCounterexample_of_autoSources (T := T) (W := W) (by native_decide) (no hci)
"#
            ));
            original = "original";
        }
        if *g.kind == ProofKind::Graph {
            let nd = self.deduction();
            text.push_str(&format!(
                r#"
theorem annotated {binders} (hci : ConstInj PN) :
    HoldsOnAnnotations FN PN T V {nd} L :=
  (E hci).annotated (L := L) rfl ({original} hci)
end {sub}

#print axioms {sub}.no
#print axioms {sub}.annotated"#
            ));
        } else {
            let mut proof = format!("{sub}.holds (fun _ _ h => String.toByteArray_inj.1 h)");
            let target = self.target(c);
            let (neg, suffix) = if *g.kind == ProofKind::NoTrace {
                proof = format!("Tamarin.Cert.noTrace_of_negation (L := {target}) rfl ({proof})");
                ("¬ ", "noTrace")
            } else {
                ("", "certified")
            };
            let public = format!("{ns}.{}.{suffix}", c.ident);
            text.push_str(&format!(
                r#"
theorem quant : L.traceQuantifier = .allTraces := rfl
set_option maxRecDepth 100000 in
theorem noKU_L : noKU L.formula = true := by decide +kernel

theorem holds {binders} (hci : ConstInj PN) : Tamarin.Semantics.Holds FN PN T L :=
  (E hci).holds quant noKU_L ({original} hci)
end {sub}

theorem {public} :
    {neg}Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV {ns}.deep {target} :=
  {proof}

#print axioms {public}"#
            ));
        }
        m.emit("lean", "the certificate theorem", Some(name), &text)
    }
}
