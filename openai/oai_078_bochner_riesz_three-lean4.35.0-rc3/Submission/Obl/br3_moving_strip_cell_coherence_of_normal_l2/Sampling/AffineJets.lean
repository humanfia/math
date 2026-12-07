import Mathlib

namespace Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling

open scoped ContDiff

theorem norm_iteratedFDeriv_affine_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : G → F) (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] G) (b : G)
    (k : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ k (fun y => f (b + L y)) z‖ ≤
      ‖iteratedFDeriv ℝ k f (b + L z)‖ * ‖L‖ ^ k := by
  have hcomp : (fun y => f (b + L y)) = (fun w => f (b + w)) ∘ L := rfl
  have ht : ContDiff ℝ ∞ (fun w : G => f (b + w)) :=
    hf.comp (contDiff_const.add contDiff_id)
  rw [hcomp, L.iteratedFDeriv_comp_right ht z (by simp)]
  simpa only [iteratedFDeriv_comp_add_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ k (fun w => f (b + w)) (L z)) (fun _ => L)

end Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling
