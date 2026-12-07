import Mathlib

open Set Function Filter Topology
open scoped ContDiff Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A scalar differential annihilating the kernel of a coordinate is a
multiple of that coordinate, with factor read in its unit direction. -/
theorem scalar_form_factor (L M : E →L[ℝ] ℝ) {v : E} (hv : L v = 1)
    (sub : L.ker ≤ M.ker) (w : E) : M w = L w * M v := by
  have hk : w - L w • v ∈ L.ker := by
    change L (w - L w • v) = 0
    simp [hv]
  have hz : M (w - L w • v) = 0 := sub hk
  simpa [sub_eq_zero,smul_eq_mul] using hz

private theorem sign_of_half_error {u a : ℝ} (err : |u-a| ≤ |a|/2) :
    (u = 0 ↔ a = 0) ∧ (u ≤ 0 ↔ a ≤ 0) := by
  obtain ⟨lo,hi⟩ := abs_le.mp err
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [abs_of_neg h] at hi
    have hu : u < 0 := by linarith
    simp [hu.ne,h.ne,hu.le,h.le]
  · simp at err
    simp [err]
  · rw [abs_of_pos h] at lo
    have hu : 0 < u := by linarith
    simp [h.ne',hu.ne',not_le.mpr hu,not_le.mpr h]

/-- A regular transverse scalar has definite sign relative to its value
at the point projected along the transverse line. This also holds when
the zero planar sheet is known only on a half-plane. -/
theorem strict_derivative_normal_sign {f : E → ℝ} {L : E →L[ℝ] ℝ} {c v : E}
    (df : HasStrictFDerivAt f L c) (unit : ‖v‖ = 1) (ne : L v ≠ 0)
    (a : E →L[ℝ] ℝ) (ac : a c = 0) :
    ∀ᶠ y in 𝓝 c, (f y = f (y - a y • v) ↔ a y = 0) ∧
      (f y ≤ f (y - a y • v) ↔ a y * L v ≤ 0) := by
  have p : Continuous (fun y : E => (y,y-a y • v)) :=
    continuous_id.prodMk (continuous_id.sub (a.continuous.smul continuous_const))
  have atc : Tendsto (fun y : E => (y,y-a y • v)) (𝓝 c) (𝓝 (c,c)) := by
    simpa only [ContinuousAt,ac,zero_smul,sub_zero] using p.continuousAt (x := c)
  filter_upwards [atc (df.isLittleO.bound (half_pos (abs_pos.mpr ne)))] with y hy
  change ‖f y - f (y-a y • v) - L (y-(y-a y • v))‖ ≤ |L v|/2 * ‖y-(y-a y • v)‖ at hy
  simp only [sub_sub_cancel,map_smul,smul_eq_mul,norm_smul,unit,mul_one,Real.norm_eq_abs] at hy
  have h := sign_of_half_error (u := f y-f (y-a y • v)) (a := a y*L v) (by
    rw [abs_mul]
    linarith)
  simpa only [sub_eq_zero,mul_eq_zero,or_iff_left ne,sub_nonpos] using h

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
