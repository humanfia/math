import Mathlib
import ChallengeDeps

set_option autoImplicit false

namespace Submission.Obl.Forrelation__gaussian_chain_energy

open MeasureTheory

theorem energy_transfer {I : Type*} [Fintype I] [DecidableEq I]
    (F : (I → ℝ) → ℝ) (S : (I → ℝ) → ℝ)
    (γ : Measure (I → ℝ)) (C : ℝ)
    (hF : ContDiff ℝ 1 F)
    (hdom : ∀ G, (∑ i : I, (fderiv ℝ F G (Pi.single i 1)) ^ 2) ≤ 4 * S G)
    (hS : Integrable S γ) (hbound : (∫ G, S G ∂γ) ≤ C) :
    Integrable (fun G => ∑ i : I, (fderiv ℝ F G (Pi.single i 1)) ^ 2) γ ∧
      (∫ G, (∑ i : I, (fderiv ℝ F G (Pi.single i 1)) ^ 2) ∂γ) ≤ 4 * C := by
  have hcont : Continuous (fun G => ∑ i : I,
      (fderiv ℝ F G (Pi.single i 1)) ^ 2) := by
    apply continuous_finsetSum
    intro i _
    exact ((hF.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
  have hnonneg : ∀ G, 0 ≤ ∑ i : I, (fderiv ℝ F G (Pi.single i 1)) ^ 2 := by
    intro G
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hint := (hS.const_mul 4).mono_nonneg hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall hnonneg) (Filter.Eventually.of_forall hdom)
  refine ⟨hint, ?_⟩
  calc
    (∫ G, (∑ i : I, (fderiv ℝ F G (Pi.single i 1)) ^ 2) ∂γ)
        ≤ ∫ G, 4 * S G ∂γ := integral_mono hint (hS.const_mul 4) hdom
    _ = 4 * ∫ G, S G ∂γ := integral_const_mul 4 S
    _ ≤ 4 * C := mul_le_mul_of_nonneg_left hbound (by norm_num)

end Submission.Obl.Forrelation__gaussian_chain_energy
