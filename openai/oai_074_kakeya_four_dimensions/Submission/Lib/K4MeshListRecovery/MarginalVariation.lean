/-
Adapted from: here:o064
Original proofs by session x0217 in this workspace. Uses the accepted
K4OriginalLists and K4ModelReduction APIs for paper Lemma a03:actual-lists.
-/

import Mathlib

/-!
Marginalizing unobserved trajectory coefficients contracts the joint tagged
`L¹` error.  This is the marginalization step of paper Lemma `a03:actual-lists`.
-/

namespace Submission.Lib.K4MeshListRecovery

open Finset MeasureTheory

/-- Integrating out arbitrary hidden variables does not increase joint tagged variation. -/
theorem lintegral_marginal_vector_difference_le
    {X Y β : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype β]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (f g : X → Y → β → ℝ)
    (hf : ∀ a, Integrable (fun q : X × Y => f q.1 q.2 a) (μ.prod ν))
    (hg : ∀ a, Integrable (fun q : X × Y => g q.1 q.2 a) (μ.prod ν)) :
    (∫⁻ x, ENNReal.ofReal (∑ a, |(∫ y, f x y a ∂ν) - ∫ y, g x y a ∂ν|) ∂μ) ≤
      ∫⁻ q : X × Y, ENNReal.ofReal (∑ a, |f q.1 q.2 a - g q.1 q.2 a|) ∂μ.prod ν := by
  classical
  have hprod : Integrable (fun q : X × Y => ∑ a, |f q.1 q.2 a - g q.1 q.2 a|) (μ.prod ν) :=
    integrable_finsetSum _ (fun a _ => ((hf a).sub (hg a)).abs)
  rw [lintegral_prod _ hprod.aemeasurable.ennreal_ofReal]
  apply lintegral_mono_ae
  filter_upwards [ae_all_iff.2 (fun a => (hf a).prod_right_ae),
    ae_all_iff.2 (fun a => (hg a).prod_right_ae)] with x hfx hgx
  have herr : Integrable (fun y => ∑ a, |f x y a - g x y a|) ν :=
    integrable_finsetSum _ (fun a _ => ((hfx a).sub (hgx a)).abs)
  calc
    _ ≤ ENNReal.ofReal (∫ y, ∑ a, |f x y a - g x y a| ∂ν) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ ∑ a, ∫ y, |f x y a - g x y a| ∂ν := by
          apply sum_le_sum
          intro a _
          rw [← integral_sub (hfx a) (hgx a)]
          exact abs_integral_le_integral_abs
        _ = _ := (integral_finsetSum _ (fun a _ => ((hfx a).sub (hgx a)).abs)).symm
    _ = _ := ofReal_integral_eq_lintegral_ofReal herr
      (Filter.Eventually.of_forall (fun _ => sum_nonneg (fun _ _ => abs_nonneg _)))

end Submission.Lib.K4MeshListRecovery
