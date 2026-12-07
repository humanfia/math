import Submission.Lib.IHarmRescaling
import Submission.Obl.iharm_normalized_physical_fits.Geometry
import Submission.Lib.IHarmRescaling.Scales

namespace Submission.Obl.iharm_normalized_physical_fits

open Submission.Lib.IHarmRescaling

open Submission.Lib.IHarmRescaling

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- All sufficiently small nearby fits have slopes in the same compact interval. -/
lemma eventually_physical_slope_bounds {U : ℕ → E → ℝ} {z : ℕ → E}
    {r l : ℕ → ℝ} {e : E} {L : ℝ}
    (he : ‖e‖ = 1) (hz : ∀ i, ‖z i‖ < 3 / 4) (hr : ∀ i, 0 < r i)
    (hl : ∀ i, 0 < l i) (hrlim : Tendsto r atTop (𝓝 0))
    (hllim : Tendsto l atTop (𝓝 0))
    (hinc : ∀ i Z s, U i (Z + s • e) = U i Z + s)
    (hlip : ∀ i, ∀ Z ∈ Metric.closedBall (0 : E) (7 / 8),
      ∀ W ∈ Metric.closedBall (0 : E) (7 / 8), |U i Z - U i W| ≤ L * ‖Z - W‖)
    (M : ℝ) (hM : 0 ≤ M) :
    ∀ᶠ i in atTop, ∀ (w N : E) (H c : ℝ),
      ‖w - z i‖ ≤ M * r i → 0 < H → H ≤ M * r i → ‖N‖ = 1 → 0 ≤ c →
      CylFit (U i) w H (32 * l i) N c → 1 / 2 ≤ c ∧ c ≤ L + 1 := by
  have hsmall : ∀ᶠ i in atTop, 32 * l i ≤ 1 / 4 := by
    have hlim : Tendsto (fun i => 32 * l i) atTop (𝓝 0) := by
      simpa using hllim.const_mul 32
    exact hlim.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [eventually_nearby_ball_subset hz hrlim M, hsmall] with i hi hη
  intro w N H c hw hH hHM hN hc hf
  apply cylFit_slope_bounds hN he hH (mul_pos (by norm_num) (hl i)) hη hc hf (hinc i w)
  intro h hh
  obtain ⟨hwball, hwhball⟩ := hi w h hw (hh.trans hHM)
  have h := hlip i (w + h) hwhball w hwball
  simpa only [add_sub_cancel_left] using h

end Submission.Obl.iharm_normalized_physical_fits
