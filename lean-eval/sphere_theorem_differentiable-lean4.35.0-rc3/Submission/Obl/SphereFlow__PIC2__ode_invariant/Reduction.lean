import Submission.Obl.SphereFlow__PIC2__ode_invariant.PIC2Cone

namespace Submission.Obl.SphereFlow__PIC2__ode_invariant

open Set

/-- The remaining algebraic boundary inequality, with all analytic hypotheses removed. -/
def PIC2NullCondition (n : ℕ) : Prop :=
  ∀ R : Tensor n, Algebraic R → PIC2 R →
    ∀ e : Frame n, OrthonormalFrame e → ∀ a b : ℝ,
      a ∈ Icc (-1 : ℝ) 1 → b ∈ Icc (-1 : ℝ) 1 →
      pic2Value R e a b = 0 → 0 ≤ pic2Value (Q R) e a b

/-- Reduction of the curvature ODE theorem to the static PIC2 boundary inequality. -/
lemma pic2_ode_invariant_of_null {n : ℕ} (hnull : PIC2NullCondition n)
    (R : ℝ → Tensor n) (T : ℝ) (hR0 : Algebraic (R 0) ∧ PIC2 (R 0))
    (hR : ∀ t ∈ Icc 0 T, HasDerivWithinAt R (Q (R t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, Algebraic (R t) ∧ PIC2 (R t) := by
  have halg := algebraic_ode_invariant R T hR0.1 hR
  have hnull' : ∀ x ∈ algebraicSubmodule n,
      (∀ f ∈ pic2Forms n, 0 ≤ f x) →
      ∀ f ∈ pic2Forms n, f x = 0 → 0 ≤ f (Q x) := by
    intro x hx hpos
    rintro f ⟨⟨e, a, b⟩, ⟨he, ha, hb⟩, rfl⟩ hz
    simp only [pic2L_apply] at hz ⊢
    exact hnull x hx ((pic2_iff_forms x).mpr hpos) e he a b ha hb hz
  have hcone := ode_cone_invariant (pic2Forms n) (isCompact_pic2Forms n)
    (algebraicSubmodule n) (roundTensor n) (algebraic_roundTensor n)
    (roundTensor_interior n) Q (contDiff_Q n).locallyLipschitz hnull' R T halg
    ((pic2_iff_forms _).mp hR0.2) hR
  intro t ht
  exact ⟨halg t ht, (pic2_iff_forms _).mpr (hcone t ht)⟩

end Submission.Obl.SphereFlow__PIC2__ode_invariant
