//! One proof of the theory-wide algebra and normal-form hypotheses.
use super::{Family, Module, Plan, BASE};
use std::io;

impl Plan {
    pub(super) fn evidence(&self, m: &mut Module) -> io::Result<()> {
        let ns = &self.ns;
        let family = self
            .family
            .ok_or_else(|| io::Error::other("missing evidence family"))?;
        let dh = family == Family::Dh;
        let frag = family == Family::Fragment;
        let budget = self.budget;
        let fuel = self.fuel;
        m.emit("lean", "the theory", None, &format!(r#"
namespace {ns}.Certified
open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.Builder Tamarin.Cert.Algebra Tamarin.Cert.NormalForm

def T : Tamarin.Semantics.Theory := {ns}.deep"#))?;
        if self.redundant_ku {
            m.emit(
                "theory",
                "redundancy of KU restrictions",
                None,
                r#"
-- Only the normal representation uses S. Each claim retains the original restrictions.
def S : Tamarin.Semantics.Theory := T.bookRestrictions
theorem redundant : T.redundantKU = true := by decide +kernel"#,
            )?;
        }
        let theory = if self.redundant_ku { "S" } else { "T" };
        if dh || (!frag && !self.variants) {
            let (scope, proof) = if dh {
                (
                    "open scoped Tamarin.Cert.Algebra.DHBuiltins in\n",
                    "certify_dh_signature",
                )
            } else {
                ("", "decide +kernel")
            };
            m.emit(
                "theory",
                "the signature",
                None,
                &format!(
                    r#"
{scope}set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk : sigChecks T.sig {budget} = true := by {proof}"#
                ),
            )?;
        }
        if self.variants {
            let success = format!("(checkVariants T {budget} {fuel} fams).isSome = true");
            let proof = if self.native_variants {
                "  native_decide"
            } else if dh {
                "  unfold V\n  rw [← checkVariantsK_eq]\n  simp only [checkVariantsK, chk, ite_true]\n  decide +kernel"
            } else {
                "  rw [← checkVariantsK_eq]\n  decide +kernel"
            };
            let checks = if dh {
                let factors = if self.bilinear {
                    "DH.factorRestricted V T.sig.bp"
                } else {
                    "DH.factorRestricted V"
                };
                format!(
                    r#"theorem variantChecks : {success} ∧ {factors} = true := by
{proof}

theorem V_some : {success} := variantChecks.1
theorem facOk : {factors} = true := variantChecks.2"#
                )
            } else {
                format!("theorem V_some : {success} := by\n{proof}")
            };
            m.emit(
                "lean",
                "the rule variants",
                None,
                &format!(
                    r#"
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fams : List (List TamarinAlgebra.Api.Subst) := eval_lit% (variantFamilies T {fuel}).getD []

def V : List Tamarin.Semantics.Rule := (checkVariants T {budget} {fuel} fams).getD []

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
{checks}

theorem V_eq : checkVariants T {budget} {fuel} fams = some V := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp V_some
  simp [V, hv]"#
                ),
            )?;
        } else {
            m.emit(
                "lean",
                "trivialVariants",
                None,
                r#"
def V : List Tamarin.Semantics.Rule := T.rules
set_option maxRecDepth 100000 in
theorem triv : trivialVariants T = true := by decide +kernel"#,
            )?;
        }
        if !self.labelled {
            m.emit(
                "lean",
                "the theory over the variants",
                None,
                "\ndef T' : Tamarin.Semantics.Theory := T.withRules V",
            )?;
        }
        let sig = match family {
            Family::Fragment => {
                format!("theorem frag : certFragment {theory} = true := by native_decide")
            }
            Family::Ac => "theorem sigOk : sigCertBOk T.sig = true := by native_decide".into(),
            Family::Dh => "theorem dhOk : DH.sigDHB T.sig = true := by native_decide".into(),
        };
        m.emit(
            "theory",
            "the signature hypotheses",
            None,
            &format!("\n{sig}"),
        )?;
        if !frag {
            m.emit(
                "theory",
                "the rules and restrictions",
                None,
                &format!(
                    r#"set_option maxRecDepth 100000 in
theorem rulesOk : T.rules.all (Tamarin.Semantics.Rule.inFragment T.sig) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem resOk : {theory}.restrictions.all noKU = true := by decide +kernel"#
                ),
            )?;
        }
        m.emit(
            "theory",
            "pairing and ground equations",
            None,
            r#"set_option maxRecDepth 100000 in
theorem pair : pairingOk T.sig = true := by decide +kernel
theorem ground : groundRhsOk T.sig = true := by native_decide"#,
        )?;
        if frag {
            m.emit(
                "theory",
                "the fragment hypotheses",
                None,
                r#"set_option maxRecDepth 100000 in
theorem confC : Tamarin.equationsCheckC T.sig.rules = true := by decide +kernel
theorem sigB : SigCertB T.sig := (SigCert.of_theory frag).toB"#,
            )?;
        } else if !dh {
            m.emit(
                "theory",
                "the AC signature",
                None,
                "theorem sigB : SigCertB T.sig := sigCertB_of_ok sigOk",
            )?;
            if self.variants {
                m.emit(
                    "theory",
                    "the signature check in checkVariants",
                    None,
                    &format!(
                        r#"
theorem chk : sigChecks T.sig {budget} = true := by
  have h := V_some
  unfold checkVariants at h
  split at h
  · assumption
  · contradiction"#
                    ),
                )?;
            }
        }
        let nat = if dh {
            "(DH.SigDH.of_check dhOk).alg.nat"
        } else {
            "sigB.nat"
        };
        let (arg, complete) = if self.variants {
            ("hci", format!("variantsComplete_of_check {nat} hci V_eq"))
        } else {
            ("_hci", "sigB.variantsComplete_of_trivial triv".into())
        };
        let proof = match family {
            Family::Fragment => "Evidence.of_fragment frag (hvc hci) pair ground confC hci",
            Family::Ac => "Evidence.of_ac sigOk chk rulesOk resOk (hvc hci) pair ground hci",
            Family::Dh => "Evidence.of_dh dhOk chk rulesOk resOk (hvc hci) facOk pair ground hci",
        };
        let proof = if self.redundant_ku {
            format!("Evidence.of_redundant redundant ({proof})")
        } else {
            proof.into()
        };
        let binders = self.binders();
        let nd = self.nd();
        let unifier = if frag {
            "synUnifier"
        } else {
            "hybridUnifier T.sig"
        };
        m.emit(
            "theory",
            "the theory-wide evidence",
            None,
            &format!(
                r#"
theorem hvc {BASE} ({arg} : ConstInj PN) : VariantsComplete FN PN T V :=
  {complete}

/-- Equational theory, unifier contract and normal-form theorem for the variants. -/
theorem E {binders} (hci : ConstInj PN) :
    Evidence FN PN T V ({unifier}){nd} :=
  {proof}

end {ns}.Certified"#
            ),
        )
    }
}
