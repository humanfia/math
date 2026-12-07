import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Operator.LinearIsometry

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set Metric Filter
open scoped Topology Pointwise

/-- Truncating a unit ball on one side of a transverse plane preserves the
entire axial line and the germs at both poles. The radial chart is exactly
the identity on every ray whose unit point misses the cut. -/
theorem truncated_ball_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (k : E →L[ℝ] ℝ) {s : ℝ} (pos : 0 < s) :
    ∃ e : E ≃ₜ E, e '' ball (0:E) 1 = ball 0 1 ∩ {x | k x < s} ∧
      (∀ x : E, k x = 0 → e x = x) ∧
      ∀ x : E, k x < s * ‖x‖ → ⇑e =ᶠ[𝓝 x] id := by
  let B := ball (0:E) 1
  let S := {x : E | k x < s}
  let T := B ∩ S
  have cb : Convex ℝ B := convex_ball _ _
  have ob : IsOpen B := isOpen_ball
  have nb : B ∈ 𝓝 0 := ball_mem_nhds 0 zero_lt_one
  have bb : Bornology.IsVonNBounded ℝ B := NormedSpace.isVonNBounded_of_isBounded ℝ isBounded_ball
  have cs : Convex ℝ S := convex_halfSpace_lt k.toLinearMap.isLinear s
  have os : IsOpen S := isOpen_lt k.continuous continuous_const
  have ct : Convex ℝ T := cb.inter cs
  have ot : IsOpen T := ob.inter os
  have nt : T ∈ 𝓝 0 := inter_mem nb (os.mem_nhds (by change k 0 < s; simpa using pos))
  have bt : Bornology.IsVonNBounded ℝ T := bb.subset inter_subset_left
  let e := gaugeRescaleHomeomorph B T cb nb bb ct nt bt
  have eq : e '' B = T := by
    calc
      e '' B = e '' interior B := congrArg (Set.image e) ob.interior_eq.symm
      _ = interior T := image_gaugeRescaleHomeomorph_interior cb nb bb ct nt bt
      _ = T := ot.interior_eq
  have fixed (x : E) (hx : k x < s * ‖x‖) : e x = x := by
    have xn : x ≠ 0 := by rintro rfl; simp at hx
    have n := norm_pos_iff.mpr xn
    let u := ‖x‖⁻¹ • x
    have unit : ‖u‖ = 1 := by
      rw [show u = ‖x‖⁻¹ • x from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr n),
        inv_mul_cancel₀ n.ne']
    have half : u ∈ S := by
      change k (‖x‖⁻¹ • x) < s
      rw [map_smul,smul_eq_mul,← div_eq_inv_mul]
      exact (div_lt_iff₀ n).mpr hx
    have front : u ∈ frontier B := by
      change u ∈ frontier (ball (0:E) 1)
      rw [frontier_ball (0:E) one_ne_zero,mem_sphere_zero_iff_norm]
      exact unit
    have tf : u ∈ frontier T :=
      (show u ∈ frontier (B ∩ S) ∩ S from (frontier_inter_open_inter os).symm.subset ⟨front,half⟩).1
    have fu : gaugeRescale B T u = u := by
      rw [gaugeRescale_def,(gauge_eq_one_iff_mem_frontier cb nb).mpr front,
        (gauge_eq_one_iff_mem_frontier ct nt).mpr tf,div_one,one_smul]
    have back : ‖x‖ • u = x := by
      rw [show u = ‖x‖⁻¹ • x from rfl,smul_smul,mul_inv_cancel₀ n.ne',one_smul]
    change gaugeRescale B T x = x
    exact (congrArg (gaugeRescale B T) back.symm).trans
      ((gaugeRescale_smul B T n.le u).trans ((congrArg (‖x‖ • ·) fu).trans back))
  refine ⟨e,eq,fun x hx => ?_,fun x hx => ?_⟩
  · by_cases h0 : x = 0
    · subst x
      exact gaugeRescale_zero B T
    · exact fixed x (hx ▸ mul_pos pos (norm_pos_iff.mpr h0))
  · have o : IsOpen {z : E | k z < s * ‖z‖} :=
      isOpen_lt k.continuous (continuous_const.mul continuous_norm)
    filter_upwards [o.mem_nhds hx] with z hz
    exact fixed z hz

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
