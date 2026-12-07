import Submission.Obl.SphereFlow__pic2_rounding.Schur
import Submission.Obl.SphereFlow__pic2_rounding.Interpolation

/-!
Combine scalar interpolation with the differential Bianchi identity.  The test
functions are intended to be curvature-defect evaluations along unit-speed
geodesics with parallel test vectors.  Constructing those functions and proving
their derivative bounds remains a geometric hypothesis here.
-/

namespace Submission.Obl.SphereFlow__pic2_rounding

open Set

/-- A dimension-independent smallness threshold for the derivative of a round
curvature factor, given scalar curve tests for the derivative of its defect. -/
theorem quantitative_schur_of_curve_tests {n : ℕ} (hn : 3 ≤ n)
    {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (D : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) (s : Fin n → ℝ),
        (∀ a i j k l, D a i j k l + D i j a k l + D j a i k l = 0) →
        (∀ a i j k l, ∃ f : ℝ → ℝ,
          ContDiff ℝ 2 f ∧
          (∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ η) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv 2 f t| ≤ B) ∧
          deriv f 0 = D a i j k l - s a * schurRound i j k l) →
        ∀ a, |s a| ≤ δ := by
  obtain ⟨η, hη, hder⟩ :=
    exists_small_value_bound_for_deriv hB (div_pos hδ (by norm_num : (0 : ℝ) < 3))
  refine ⟨η, hη, ?_⟩
  intro D s hbianchi hcurve a
  have hdefect : ∀ a i j k l,
      |D a i j k l - s a * schurRound i j k l| ≤ δ / 3 := by
    intro a i j k l
    obtain ⟨f, hf, hv, hd, heq⟩ := hcurve a i j k l
    have h := hder f hf
      (fun t ht => by simpa only [Real.norm_eq_abs] using hv t ht)
      (fun t ht => by simpa only [Real.norm_eq_abs] using hd t ht)
    simpa only [Real.norm_eq_abs, heq] using h
  have h := schur_defect_bound_of_bianchi hn D s hbianchi hdefect a
  linarith

end Submission.Obl.SphereFlow__pic2_rounding
