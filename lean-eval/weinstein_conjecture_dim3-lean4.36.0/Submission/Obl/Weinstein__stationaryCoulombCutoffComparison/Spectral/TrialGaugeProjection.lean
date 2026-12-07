-- Adapted from this LOT tree, o060 at f6e9829, TrialGaugeProjection.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.GaugeCutoffComparison

/-! # Graph estimates with the dependence on the raw connection confined to the cutoff -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

open Filter Module
open scoped Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (D : Reference V)
  (A : End ℝ V) {M : ℝ} (hM : 0 ≤ M) (bounded : ∀ v, ‖A v-D.op v‖ ≤ M*‖v‖)

include hM bounded in
/-- The cutoff error is arbitrarily small in the graph norm of the actual
endpoint, uniformly over the whole reference window. -/
theorem physical_graph_tail {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ v : space D n,
      ‖A v - (space D n).starProjection (A v)‖ ≤ ε*(‖(v:V)‖+‖A v‖) := by
  let d := ε/(1+M)
  have pos : 0 < 1+M := by positivity
  have hd : 0 < d := div_pos he pos
  filter_upwards [graph_tail D (A-D.op) hM hd bounded] with n ht v
  have err := ht (v:V)
  simp only [LinearMap.sub_apply,map_sub] at err
  rw [show (space D n).starProjection (D.op v) = D.op v from compress_reference D n v,
    sub_sub_sub_cancel_right] at err
  have dif := norm_le_norm_sub_add (D.op v) (A v)
  rw [norm_sub_rev] at dif
  have dv : ‖(v:V)‖+‖D.op v‖ ≤ (1+M)*(‖(v:V)‖+‖A v‖) := by
    nlinarith only [dif,bounded (v:V),mul_nonneg hM (norm_nonneg (A v))]
  apply err.trans
  rw [← div_mul_cancel₀ ε pos.ne']
  exact mul_le_mul_of_nonneg_left dv hd.le |>.trans_eq (mul_assoc _ _ _).symm

include hM bounded in
/-- A universal factor compares the physical graph norm with the full Galerkin
graph norm. Only the threshold depends on the raw reference perturbation. -/
theorem comparable_graph_norms :
    ∀ᶠ n : ℕ in atTop, ∀ v : space D n,
      ‖(v:V)‖+‖A v‖ ≤ 2*(‖v‖+‖compress D n A v‖) := by
  filter_upwards [physical_graph_tail D A hM bounded (ε := 1/3) (by norm_num)] with n ht v
  have diff := norm_le_norm_sub_add (A v) ((space D n).starProjection (A v))
  change ‖(v:V)‖+‖A v‖ ≤ 2*(‖(v:V)‖+‖(space D n).starProjection (A v)‖)
  linarith only [ht v,diff,norm_nonneg (v:V),norm_nonneg ((space D n).starProjection (A v))]

include hM bounded in
/-- The lower bound at a fixed spectral cut loses at most a universal factor
on every sufficiently large window, regardless of the raw connection size. -/
theorem gap_on_large_cutoffs (s : ℝ) {b : ℝ} (hb : 0 < b) (gap : ∀ v, b*‖v‖ ≤ ‖A v-s • v‖) :
    ∀ᶠ n : ℕ in atTop, ∀ v : space D n, (b/2)*‖v‖ ≤ ‖compress D n A v-s • v‖ := by
  filter_upwards [lift_residual D hM bounded s (b/2) (ε := b/2) (half_pos hb)] with n ht v
  by_contra! small
  have upper := ht v small.le
  have lower := gap (v:V)
  change b*‖v‖ ≤ _ at lower
  linarith only [small,upper,lower]

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex
