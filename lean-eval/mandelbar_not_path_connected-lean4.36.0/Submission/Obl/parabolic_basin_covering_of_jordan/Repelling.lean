import Submission.Port.RealIrreducible
import Mathlib

open Set Filter Topology Function Metric

namespace Submission.Obl.parabolic_basin_covering_of_jordan

/-- Near a repelling fixed point, distance to the point cannot decrease. -/
lemma eventually_dist_le_dist_image {F : ℂ → ℂ} {p : ℂ}
    (hF : DifferentiableAt ℂ F p) (hfix : F p = p) (hd : 1 < ‖deriv F p‖) :
    ∀ᶠ w in 𝓝 p, dist w p ≤ dist (F w) p := by
  have hs : ∀ᶠ w in 𝓝[≠] p, 1 < ‖slope F p w‖ :=
    hF.hasDerivAt.tendsto_slope.norm.eventually (eventually_gt_nhds hd)
  rw [eventually_nhdsWithin_iff] at hs
  filter_upwards [hs] with w hw
  by_cases hwp : w = p
  · simp [hwp, hfix]
  · have hn := hw hwp
    rw [slope_def_field, norm_div, hfix] at hn
    have hp : 0 < ‖w - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwp)
    rw [lt_div_iff₀ hp, one_mul] at hn
    simpa only [dist_eq_norm] using hn.le

/-- An orbit converging to a repelling point reaches it in finitely many steps. -/
lemma eventually_fixed_of_tendsto_repelling {F : ℂ → ℂ} {p w : ℂ}
    (hF : DifferentiableAt ℂ F p) (hfix : F p = p) (hd : 1 < ‖deriv F p‖)
    (ht : Tendsto (fun n : ℕ => F^[n] w) atTop (𝓝 p)) :
    ∃ N : ℕ, F^[N] w = p := by
  have he := ht.eventually (eventually_dist_le_dist_image hF hfix hd)
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  have hbound (n : ℕ) : dist (F^[N] w) p ≤ dist (F^[N + n] w) p := by
    induction n with
    | zero => simp
    | succ n ih =>
        apply ih.trans
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
        exact hN (N + n) (by omega)
  have hlim : Tendsto (fun n : ℕ => dist (F^[N + n] w) p) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => dist (F^[n] w) p) atTop (𝓝 0) := by
      simpa only [dist_self] using ht.dist (tendsto_const_nhds (x := p))
    simpa only [Function.comp_def, Nat.add_comm] using hh.comp (tendsto_add_atTop_nat N)
  have hz : dist (F^[N] w) p ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hbound)
  exact ⟨N, dist_le_zero.mp hz⟩

end Submission.Obl.parabolic_basin_covering_of_jordan
