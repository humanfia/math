-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/Spindle.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.CircleLine

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric LeanEval.KnotTheory
open scoped Topology ContDiff

noncomputable def closedAxis : Set R3 := closedBall 0 1 ∩ range axialPoint
noncomputable def openAxis : Set R3 := ball 0 1 ∩ range axialPoint

theorem closed_axis_compact : IsCompact closedAxis := by
  have h : range axialPoint = {x : R3 | x 0 = 0} ∩ {x | x 2 = 0} := Set.ext fun _ => axial_mem
  exact (isCompact_closedBall (0:R3) 1).inter_right (h ▸ (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) continuous_const))

private def squeeze (s : ℝ) (x : R3) : R3 := !₂[s*x 0,x 1,s*x 2]

private noncomputable def squeezeEquiv {s : ℝ} (hs : s ≠ 0) : R3 ≃L[ℝ] R3 :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := squeeze s
    invFun := squeeze s⁻¹
    map_add' x y := by ext i; fin_cases i <;> simp [squeeze,mul_add]
    map_smul' r x := by ext i; fin_cases i <;> simp [squeeze,smul_eq_mul] <;> ring
    left_inv x := by ext i; fin_cases i <;> simp [squeeze,hs]
    right_inv x := by ext i; fin_cases i <;> simp [squeeze,hs] }

private theorem norm_coords (x : R3) : ‖x‖^2=(x 0)^2+(x 1)^2+(x 2)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]

private theorem squeeze_bounds {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) {x : R3} (hx : ‖x‖ < 1) :
    ‖squeeze s x‖ < 1 ∧ ‖axialPoint (x 1)‖ < 1 ∧ dist (squeeze s x) (axialPoint (x 1)) ≤ s := by
  have sqx := norm_coords x
  have pos : 0 ≤ (x 0)^2 + (x 2)^2 := by positivity
  have hs2 : s^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) (show 0 ≤ 1+s by linarith)]
  have less := mul_le_mul_of_nonneg_right hs2 pos
  have bounds : ‖x‖^2 < 1 := by nlinarith [norm_nonneg x]
  have small : (x 0)^2+(x 2)^2 ≤ 1 := by nlinarith [sq_nonneg (x 1)]
  have hn := norm_coords (squeeze s x)
  change ‖squeeze s x‖^2 = (s*x 0)^2+(x 1)^2+(s*x 2)^2 at hn
  have hax := norm_coords (axialPoint (x 1))
  change ‖axialPoint (x 1)‖^2=0^2+(x 1)^2+0^2 at hax
  rw [dist_eq_norm]
  have hv := norm_coords (squeeze s x-axialPoint (x 1))
  change ‖squeeze s x-axialPoint (x 1)‖^2=(s*x 0-0)^2+(x 1-x 1)^2+(s*x 2-0)^2 at hv
  exact ⟨by nlinarith,by nlinarith,by nlinarith [mul_le_mul_of_nonneg_left small (sq_nonneg s)]⟩

private theorem ball_axis_image :
    (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph R3 R3) '' range axialPoint = openAxis := by
  let e : OpenPartialHomeomorph R3 R3 := OpenPartialHomeomorph.univUnitBall
  have sc (a : ℝ) {x : R3} (hx : x ∈ range axialPoint) : a • x ∈ range axialPoint := by
    obtain ⟨hz,ht⟩ := axial_mem.mp hx
    refine axial_mem.mpr ⟨?_,?_⟩
    · change a*x 0=0; rw [hz,mul_zero]
    · change a*x 2=0; rw [ht,mul_zero]
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨e.map_source (mem_univ _),sc _ hx⟩
  · intro x hx
    exact ⟨e.symm x,sc _ hx.2,e.right_inv hx.1⟩

/-- A smooth global coordinate cylinder can approach the two poles inside
the unit ball while lying in an arbitrarily thin neighborhood of its closed
diameter. -/
theorem thin_axis_chart {W : Set R3} (oW : IsOpen W) (sub : closedAxis ⊆ W) :
    ∃ e : OpenPartialHomeomorph R3 R3, e.source = univ ∧ e.target ⊆ ball 0 1 ∩ W ∧
      e '' range axialPoint = openAxis ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨d,hd,room⟩ := closed_axis_compact.exists_cthickening_subset_open oW sub
  let s := min d 1
  have hs : 0 < s := lt_min hd one_pos
  let a : R3 ≃L[ℝ] R3 := squeezeEquiv hs.ne'
  let b : OpenPartialHomeomorph R3 R3 := OpenPartialHomeomorph.univUnitBall
  let e := b.transHomeomorph a.toHomeomorph
  have bound {x : R3} (hx : x ∈ b.target) := squeeze_bounds hs (min_le_right d 1) (mem_ball_zero_iff.mp hx)
  have fixed (x : R3) (hx : x ∈ range axialPoint) : a x = x := by
    obtain ⟨hz,ht⟩ := axial_mem.mp hx
    ext i
    fin_cases i
    · change s*x 0=x 0; rw [hz,mul_zero]
    · rfl
    · change s*x 2=x 2; rw [ht,mul_zero]
  refine ⟨e,rfl,?_,?_,(a.contDiff.comp OpenPartialHomeomorph.contDiff_univUnitBall).contDiffOn,?_⟩
  · intro y hy
    let x := a.symm y
    have hx : x ∈ b.target := hy
    have eq : squeeze s x = y := a.apply_symm_apply y
    have h := bound hx
    rw [← eq]
    refine ⟨mem_ball_zero_iff.mpr h.1,room (mem_cthickening_of_dist_le _ (axialPoint (x 1)) d _ ?_
      (h.2.2.trans (min_le_left _ _)))⟩
    exact ⟨mem_closedBall_zero_iff.mpr h.2.1.le,mem_range_self _⟩
  · change (a ∘ b) '' range axialPoint = _
    rw [image_comp,show b '' range axialPoint = openAxis from ball_axis_image]
    exact (show EqOn a id openAxis from fun x hx => fixed x hx.2).image_eq.trans (image_id _)
  · exact OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.comp
      a.symm.contDiff.contDiffOn (fun _ hx => hx)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
