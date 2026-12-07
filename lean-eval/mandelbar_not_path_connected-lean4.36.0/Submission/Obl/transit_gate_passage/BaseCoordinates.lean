import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.ModelEndpoints

/-! Approximate coordinates and their elementary continuity properties. -/

open Complex Filter Topology Metric

namespace Submission.Obl.transit_gate_passage

noncomputable def baseIncoming (β : ℝ) (v : ℂ) : ℂ := -1 / v - (β : ℂ) * Complex.log (-1 / v)
noncomputable def baseOutgoing (β : ℝ) (v : ℂ) : ℂ := -1 / v - (β : ℂ) * Complex.log (1 / v)

theorem continuousAt_baseIncoming (β : ℝ) {v : ℂ} (hv : v.re < 0) :
    ContinuousAt (baseIncoming β) v := by
  have hv0 : v ≠ 0 := by intro he; simp [he] at hv
  have hs : -1 / v ∈ Complex.slitPlane := by
    have hh := slitPlane_inv_of_re_pos (v := -v) (by simpa using hv)
    simpa [div_eq_mul_inv] using hh
  have hu : ContinuousAt (fun v : ℂ => -1 / v) v := continuousAt_const.div continuousAt_id hv0
  exact hu.sub (continuousAt_const.mul ((Complex.hasDerivAt_log hs).continuousAt.comp hu))

theorem continuousAt_baseOutgoing (β : ℝ) {v : ℂ} (hv : 0 < v.re) :
    ContinuousAt (baseOutgoing β) v := by
  have hv0 : v ≠ 0 := by intro he; simp [he] at hv
  have hs : 1 / v ∈ Complex.slitPlane := by simpa using slitPlane_inv_of_re_pos hv
  have hu : ContinuousAt (fun v : ℂ => 1 / v) v := continuousAt_const.div continuousAt_id hv0
  have hneg : ContinuousAt (fun v : ℂ => -1 / v) v := continuousAt_const.div continuousAt_id hv0
  exact hneg.sub (continuousAt_const.mul ((Complex.hasDerivAt_log hs).continuousAt.comp hu))

/-- Jointly continuous errors vanishing at the limiting parameter vanish uniformly on compact sets. -/
theorem eventually_uniform_small_of_compact {f : ℂ → ℂ → ℂ} {c : ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hc : ∀ w ∈ K, ContinuousAt (fun p : ℂ × ℂ => f p.1 p.2) (c, w))
    (hz : ∀ w ∈ K, f c w = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 c, ∀ w ∈ K, ‖f a w‖ < ε := by
  apply hK.eventually_forall_of_forall_eventually
  intro w hw
  have he := (hc w hw).eventually (ball_mem_nhds (f c w) hε)
  simpa only [mem_ball, hz w hw, dist_zero_right] using he

end Submission.Obl.transit_gate_passage
