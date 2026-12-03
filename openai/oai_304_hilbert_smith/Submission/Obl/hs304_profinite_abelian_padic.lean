import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_profinite_abelian_padic.GraphExtension
set_option linter.unusedVariables false

/-!
# `Submission.hs304_profinite_abelian_padic`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_profinite_abelian_padic`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_profinite_abelian_padic/`
belong to this obligation.
-/

theorem Submission.hs304_profinite_abelian_padic : ∀ {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K] [TotallyDisconnectedSpace K], (∀ a b : K, a * b = b * a) → Nontrivial K → (∀ x : K, IsOfFinOrder x → x = 1) → ∃ (p : ℕ) (_ : Fact p.Prime) (φ : Multiplicative (PadicInt p) →* K), Continuous φ ∧ φ ≠ 1 := by
  intro K _ _ _ _ _ _ _ _ hnontrivial _
  let : Nontrivial K := hnontrivial
  exact Submission.Obl.hs304_profinite_abelian_padic.exists_nontrivial_padic_hom
