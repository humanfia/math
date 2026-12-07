import Submission.Obl.Surgery__stationaryMeridianMoment.Flatten
import Submission.Obl.Surgery__stationaryMeridianMoment.End

/-! Contract the marked clock with the two flattened tunnel fields fixed.
Their product vanishes on both height faces. -/

namespace Submission.Obl.Surgery__stationaryMeridianMoment.Release

open Submission.Lib.SurgeryVertex Submission.Lib.StaticSurgeryCoordinates
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.Prism
open Coordinates Excursion Readouts Area.StaticVertexFields MeridianForm PrismFaces Flatten Set Filter MeasureTheory
open scoped ContDiff Topology unitInterval
noncomputable section

variable (S : Stationary) (F : S.Flags)

def time (c : Leaf) (z : Local 5) : ℝ :=
  match c with
  | .mark => (1-clock (z 0))*level (input z).1
  | _ => level (input z).1

theorem smooth_time (c : Leaf) : ContDiff ℝ ∞ (time c) := by
  have h := smooth_level.comp smooth_input.fst
  cases c
  · exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp (projection 0).contDiff)).mul h
  · exact h
  · exact h

theorem time_mem (c : Leaf) (z : Local 5) : time c z ∈ Icc 0 1 := by
  cases c
  · exact ⟨mul_nonneg (sub_nonneg.mpr (clock_mem _).2) (level_mem _).1,
      mul_le_one₀ (by linarith [(clock_mem (z 0)).1]) (level_mem _).1 (level_mem _).2⟩
  · exact level_mem _
  · exact level_mem _

def sample (c : Leaf) (z : Local 5) := trajectory S F c (time c z) (input z)

theorem smooth_sample (c : Leaf) : ContDiff ℝ ∞ (sample S F c) := by
  change ContDiff ℝ ∞ ((fun u : ℝ × Page ↦ trajectory S F c u.1 u.2) ∘
    (fun z ↦ (time c z,input z)))
  exact (trajectory_smooth S F c).comp ((smooth_time c).prodMk smooth_input)

def family (z : Local 5) := eval S F 1 (sample S F .tunnel z) (sample S F .peg z) (sample S F .mark z)

theorem smooth_family : ContDiff ℝ ∞ (family S F) :=
  smooth_eval S F contDiff_const (smooth_sample S F _) (smooth_sample S F _) (smooth_sample S F _)

theorem agreement {z : Local 5} (ht : (input z).1 ∈ Icc 0 1)
    (hp : input z ∉ body false S.push.r S.push.R) :
    ∀ᶠ y in 𝓝 z, ∀ c, sample S F c y = (input y).2 := by
  filter_upwards [smooth_input.continuous.continuousAt.eventually (off_germ S F ht hp)] with y hy c
  exact hy c ⟨_,time_mem c y⟩

theorem closed {z : Local 5} (ht : (input z).1 ∈ Icc 0 1) : extDeriv (pull (family S F) form) z = 0 := by
  by_cases hp : input z ∈ body false S.push.r S.push.R
  · have h c := safe S F hp c ⟨_,time_mem c z⟩
    exact unit_closed (smooth_family S F).contDiffAt
      (unit_germ S F (smooth_sample S F _).continuous.continuousAt (smooth_sample S F _).continuous.continuousAt
        (smooth_sample S F _).continuous.continuousAt (h _) (h _) (h _))
  · apply Box.closed_through (smooth_family S F).contDiffAt (Y := V) (by rw [dimV]; decide)
      (g := fun y ↦ (input y).2) (smooth_input.snd.differentiable (by simp) _)
      ((smooth_eval S F (u := fun _ : V ↦ 1) contDiff_const contDiff_id contDiff_id contDiff_id).differentiable (by simp) _)
    filter_upwards [agreement S F ht hp] with y hy
    simp only [family,hy,Function.comp_apply,id_eq]

theorem hole_zero (u : ℝ) {x : Local 4} (ht : (pagePoint x).1 ∈ Icc 0 1) (hp : x ∉ domain S) :
    Box.value (Box.slice (family S F) 0 u) x = 0 := by
  apply Box.value_zero (Y := V) (by rw [dimV]; decide) (g := fun y ↦ (pagePoint y).2)
    (smooth_page.snd.differentiable (by simp) _)
    ((smooth_eval S F (u := fun _ : V ↦ 1) contDiff_const contDiff_id contDiff_id contDiff_id).differentiable (by simp) _)
  have he := agreement S F (z := Box.face 0 u x) (by rwa [face_input]) (by rwa [face_input])
  filter_upwards [(Box.smooth_face 0 u).continuous.continuousAt.eventually he] with y hy
  simp only [Box.slice,Function.comp_apply,family,hy,face_input,id_eq]

theorem flat_value {f : Local 4 → Target} (hf : ContDiff ℝ ∞ f) {x : Local 4}
    (he : ((fun y ↦ (f y).1) =ᶠ[𝓝 x] fun _ ↦ circle 1) ∨
      ((fun y ↦ (f y).2.1) =ᶠ[𝓝 x] fun _ ↦ circle 1)) : Box.value f x = 0 := by
  let a := fun y ↦ (f y).1
  let b := fun y ↦ (f y).2.1
  let v := fun y ↦ (f y).2.2
  change (pull (read a b v) form x) _ = 0
  rw [pull_rows (a := a) (b := b) (v := v) (hf.fst.differentiable (by simp) _)
    (hf.snd.fst.differentiable (by simp) _) (hf.snd.snd.differentiable (by simp) _), wedge_apply]
  have h {g : Local 4 → Plane} (hg : g =ᶠ[𝓝 x] fun _ ↦ circle 1) : pullCircle g x = 0 := by
    rw [pullCircle,hg.fderiv_eq,(hasFDerivAt_const (circle 1) x).fderiv]
    exact ContinuousLinearMap.comp_zero _
  cases he with
  | inl ha =>
    rw [h (g := a) ha]
    exact Matrix.det_eq_zero_of_row_eq_zero 0 fun _ ↦ rfl
  | inr hb =>
    rw [h (g := b) hb]
    exact Matrix.det_eq_zero_of_row_eq_zero 1 fun _ ↦ rfl

theorem height_zero {h : ℝ} (hh : h = 0 ∨ h = 1) (lo hi : Local 4) :
    Box.integral lo hi (Box.slice (family S F) 4 h) = 0 := by
  let j := Box.face (4 : Fin 5) h
  let g := sample S F .tunnel ∘ j
  have hc : Continuous g := ((smooth_sample S F _).comp (Box.smooth_face _ _)).continuous
  have hsame (y) : sample S F .peg (j y) = g y := by
    have ht : (input (j y)).1 = h := rfl
    change trajectory S F .peg (level _) _ = trajectory S F .tunnel (level _) _
    rcases hh with rfl | rfl
    · rw [ht,level_left (by norm_num),trajectory_zero,trajectory_zero]
    · rw [ht,level_right (by norm_num),trajectory_one,trajectory_one]
  have hz (y) : Box.value (Box.slice (family S F) 4 h) y = 0 := by
    apply flat_value ((smooth_family S F).comp (Box.smooth_face _ _))
    have hre : Continuous (fun x ↦ (g x).fst.re) :=
      Complex.continuous_re.comp ((WithLp.continuous_fst 2 ℂ ℝ).comp hc)
    by_cases hr : (g y).fst.re < 1/4
    · right
      filter_upwards [hre.continuousAt.eventually (gt_mem_nhds hr)] with q hq
      change right S F (1,sample S F .peg (j q)) = _
      rw [hsame]
      exact right_flat S F hq.le
    · left
      have hlt : -(g y).fst.re < 1/4 := by linarith
      filter_upwards [hre.neg.continuousAt.eventually (gt_mem_nhds hlt)] with q hq
      exact left_flat S F hq.le
  simp only [Box.integral, hz, integral_zero]

theorem released : Box.integral (baseLow S) (baseHigh S 1) (Box.slice (family S F) 0 1) =
    Box.integral (baseLow S) (baseHigh S 1) (Box.slice (family S F) 0 0) := by
  apply PrismFaces.transport zero_le_one (smooth_family S F)
    (fun z hz ↦ closed S F ⟨hz.1 4,hz.2 4⟩) (fun _ v ↦ eval S F 1 v v v)
  · intro z hz
    have he c : sample S F c z = (input z).2 := trajectory_far S F c ⟨_,time_mem c z⟩ _
      (by dsimp [bound] at hz; linarith [S.push.positive])
    simp only [family,he]
  · intro lo hi
    rw [height_zero S F (Or.inr rfl),height_zero S F (Or.inl rfl)]

set_option maxHeartbeats 700000 in
theorem endpoint_germ (u : ℝ) {x : Local 4} (hx : x ∈ domain S) :
    Box.slice (family S F) 0 u =ᶠ[𝓝 x] fun y ↦
      (leftRaw (1,physical S F (pagePoint y) .tunnel),rightRaw (1,physical S F (pagePoint y) .peg),
      pointRaw S (1,trajectory S F .mark ((1-clock u)*level (pagePoint y).1) (pagePoint y))) := by
  let j := Box.face (0 : Fin 5) u
  have hp : input (j x) ∈ body false S.push.r S.push.R := by rwa [face_input]
  let v c := sample S F c ∘ j
  have hc c : ContinuousAt (v c) x :=
    ((smooth_sample S F c).continuous.comp (Box.smooth_face (0 : Fin 5) u).continuous).continuousAt
  have hs c : 2*epsilon S F c < clearance false c (v c x) :=
    safe S F hp c ⟨_,time_mem c (j x)⟩
  have h := eq_germ S F (u := fun _ ↦ 1) (hc .tunnel) (hc .peg) (hc .mark)
    (hs .tunnel) (hs .peg) (hs .mark)
  filter_upwards [h] with y hy
  change eval S F 1 (v .tunnel y) (v .peg y) (v .mark y) = _
  rw [hy]
  dsimp only [v,j,Function.comp_apply,sample,time,face_input,face_zero]
  rfl

theorem endpoint {x : Local 4} (hx : x ∈ domain S) :
    Box.slice (family S F) 0 1 =ᶠ[𝓝 x] End.fields S F := by
  filter_upwards [endpoint_germ S F 1 hx] with y hy
  rw [hy]
  simp only [clock,Real.smoothTransition.one,sub_self,zero_mul,trajectory_zero]
  apply Prod.ext
  · simp [leftRaw,clock,End.fields,End.a,MeridianForm.read,tunnels,physical]
  · apply Prod.ext
    · simp [rightRaw,clock,End.fields,End.b,MeridianForm.read,tunnels,physical]
    · change pointRaw S (1,(pagePoint y).2) = End.v S y
      simp only [pointRaw,clock,Real.smoothTransition.one,sub_self,zero_smul,one_smul,zero_add]
      exact sphere_eq_vec (Cap.norm_direction _ _)

theorem initial {x : Local 4} (hx : x ∈ domain S) :
    Box.slice (family S F) 0 0 =ᶠ[𝓝 x] selected S F 1 := by
  filter_upwards [endpoint_germ S F 0 hx] with y hy
  rw [hy]
  simp only [clock,Real.smoothTransition.zero,sub_zero,one_mul]
  rfl

end
end Submission.Obl.Surgery__stationaryMeridianMoment.Release
