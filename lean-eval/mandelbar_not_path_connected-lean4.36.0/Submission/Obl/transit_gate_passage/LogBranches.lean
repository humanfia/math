import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.OneStep

/-!
# Logarithm increments on a slit domain

The geometric hypothesis is explicit: the step disc around each rotated root
coordinate avoids the principal logarithm's cut. This ensures that no multiple
of `2 π i` is lost in the one-step formula.
-/

open Complex Metric

namespace Submission.Obl.transit_gate_passage

/-- A small step in a disc avoiding the cut has the expected logarithmic increment. -/
theorem log_increment_of_disc {v h : ℂ}
    (hball : ∀ y : ℂ, ‖y - v‖ ≤ ‖h‖ → y ∈ Complex.slitPlane)
    (hsmall : 2 * ‖h‖ ≤ ‖v‖) :
    Complex.log (v + h) - Complex.log v = Complex.log (1 + h / v) := by
  have hv : v ∈ Complex.slitPlane := hball v (by simp)
  have hv0 : v ≠ 0 := Complex.slitPlane_ne_zero hv
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hd : ∀ x ∈ closedBall (0 : ℂ) ‖h‖,
      HasDerivAt (fun x : ℂ => Complex.log (v + x) - Complex.log (1 + x / v)) 0 x := by
    intro x hx
    have hxn : ‖x‖ ≤ ‖h‖ := by simpa using hx
    have hvx : v + x ∈ Complex.slitPlane := hball (v + x) (by simpa using hxn)
    have hrel : ‖x / v‖ ≤ 1 / 2 := by
      rw [norm_div, div_le_iff₀ hvpos]
      linarith
    have hrel' := slitPlane_one_add_of_norm_le_half hrel
    have hvx0 := Complex.slitPlane_ne_zero hvx
    have hrel0 := Complex.slitPlane_ne_zero hrel'
    convert (((hasDerivAt_id' x).const_add v).clog hvx).sub
      ((((hasDerivAt_id' x).div_const v).const_add 1).clog hrel') using 1
    field_simp
    ring
  have he := (convex_closedBall (0 : ℂ) ‖h‖).norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℂ) (fun x hx => (hd x hx).differentiableAt)
    (fun x hx => by rw [(hd x hx).deriv])
    (mem_closedBall_self (norm_nonneg _)) (by simp : h ∈ closedBall (0 : ℂ) ‖h‖)
  have hz : (Complex.log (v + h) - Complex.log (1 + h / v)) -
      (Complex.log (v + 0) - Complex.log (1 + 0 / v)) = 0 := by
    apply norm_eq_zero.mp
    exact le_antisymm (by simpa using he) (norm_nonneg _)
  simp only [add_zero, zero_div, Complex.log_one, sub_zero] at hz
  linear_combination hz

/-- Rotation allows the two cuts to point away from the passage. -/
theorem rotated_log_increment {v h rot : ℂ} (hrot : rot ≠ 0) (hv : v ≠ 0)
    (hball : ∀ y : ℂ, ‖y - rot * v‖ ≤ ‖rot * h‖ → y ∈ Complex.slitPlane)
    (hsmall : ‖h / v‖ ≤ 1 / 2) :
    Complex.log (rot * (v + h)) - Complex.log (rot * v) = Complex.log (1 + h / v) := by
  have hn : 0 < ‖rot * v‖ := norm_pos_iff.mpr (mul_ne_zero hrot hv)
  have hratio : rot * h / (rot * v) = h / v := by field_simp
  have hs : 2 * ‖rot * h‖ ≤ ‖rot * v‖ := by
    have hh : ‖rot * h‖ / ‖rot * v‖ ≤ 1 / 2 := by
      rw [← norm_div, hratio]
      exact hsmall
    have := (div_le_iff₀ hn).mp hh
    linarith
  simpa only [← mul_add, hratio] using log_increment_of_disc hball hs

/-- The left-root increment for a map factored at two fixed points. -/
theorem log_left_root_increment {Q : ℂ → ℂ} {s t w rot : ℂ}
    (hrot : rot ≠ 0) (hws : w ≠ s)
    (hsmall : ‖(w - t) * Q w‖ ≤ 1 / 2)
    (hball : ∀ y : ℂ, ‖y - rot * (w - s)‖ ≤
      ‖rot * (splitMap Q s t w - w)‖ → y ∈ Complex.slitPlane) :
    Complex.log (rot * (splitMap Q s t w - s)) - Complex.log (rot * (w - s)) =
      Complex.log (1 + (w - t) * Q w) := by
  have hratio : (splitMap Q s t w - w) / (w - s) = (w - t) * Q w := by
    have hn := sub_ne_zero.mpr hws
    unfold splitMap
    field_simp
    ring
  have he := rotated_log_increment hrot (sub_ne_zero.mpr hws) hball (by rwa [hratio])
  convert he using 1
  · congr 3
    ring
  · rw [hratio]

/-- The right-root increment for a map factored at two fixed points. -/
theorem log_right_root_increment {Q : ℂ → ℂ} {s t w rot : ℂ}
    (hrot : rot ≠ 0) (hwt : w ≠ t)
    (hsmall : ‖(w - s) * Q w‖ ≤ 1 / 2)
    (hball : ∀ y : ℂ, ‖y - rot * (w - t)‖ ≤
      ‖rot * (splitMap Q s t w - w)‖ → y ∈ Complex.slitPlane) :
    Complex.log (rot * (splitMap Q s t w - t)) - Complex.log (rot * (w - t)) =
      Complex.log (1 + (w - s) * Q w) := by
  have hratio : (splitMap Q s t w - w) / (w - t) = (w - s) * Q w := by
    have hn := sub_ne_zero.mpr hwt
    unfold splitMap
    field_simp
    ring
  have he := rotated_log_increment hrot (sub_ne_zero.mpr hwt) hball (by rwa [hratio])
  convert he using 1
  · congr 3
    ring
  · rw [hratio]

end Submission.Obl.transit_gate_passage
