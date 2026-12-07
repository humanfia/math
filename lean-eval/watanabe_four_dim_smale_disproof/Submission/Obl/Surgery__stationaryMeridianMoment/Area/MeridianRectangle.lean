-- Adapted from o050/x0157, eeb84c5, Submission/Lib/StationaryMeridianArea/MeridianRectangle.lean.
-- Adapted from: here:o050
import Submission.Obl.Surgery__stationaryMeridianMoment.Area.GreenRectangle
import Submission.Obl.Surgery__stationaryMeridianMoment.Area.TurnCoordinate

/-! # The normalized area of a meridian filling

A smooth rectangle of complex pairs with three constant edges is
evaluated from the based homotopy class of its remaining edge in the axes.
The differential is written with the circle rows of the frozen moment. -/

namespace Submission.Obl.Surgery__stationaryMeridianMoment.Area.MeridianRectangle

open Submission.Lib.SurgeryVertex
open TunnelAxes TunnelTurns TurnGrid GreenRectangle TurnCoordinate Set Filter Topology MeasureTheory
open scoped unitInterval ContDiff
noncomputable section

def angular (f : Q → ℂ) (x : Q) : Q →L[ℝ] ℝ :=
  (circleRow (circle (f x))).comp (fderiv ℝ (fun y ↦ circle (f y)) x)

def density (f : Q → ℂ × ℂ) (x : Q) : ℝ :=
  let a := angular (fun y ↦ (f y).1) x
  let b := angular (fun y ↦ (f y).2) x
  a dx * b dy - a dy * b dx

theorem area (f : Q → ℂ × ℂ) (hf : ∀ x ∈ box, ContDiffAt ℝ ∞ f x)
    (W : C(Q,Torus)) (hw : ∀ x ∈ box,
      (fun y ↦ ((W y).1.val,(W y).2.val)) =ᶠ[𝓝 x] f)
    (p : Path based based) (hp : p.Homotopic boundary.symm)
    (bottom : ∀ t : I, W (0,t) = based.val)
    (outer : ∀ s : I, W (s,0) = based.val)
    (inner : ∀ s : I, W (s,1) = based.val)
    (top : ∀ t : I, W (1,t) = (p t).val) :
    (∫ x in box, density f x) = -1 := by
  obtain ⟨L,hL,hproj⟩ := exists_pair (phase.comp W) (0,0) (p := (0,0)) (by
    change projectTurns (0,0) = phase (W (0,0))
    rw [show W (0,0) = based.val from bottom 0,based_phase]
    exact Prod.ext (by simp [projectTurns]) (by simp [projectTurns]))
  let a (x : Q) := (L x).1
  let b (x : Q) := (L x).2
  have he (x : Q) (hx : x ∈ box) :
      ((fun y ↦ (a y:C₁)) =ᶠ[𝓝 x] fun y ↦ angle (f y).1) ∧
      ((fun y ↦ (b y:C₁)) =ᶠ[𝓝 x] fun y ↦ angle (f y).2) := by
    constructor
    · filter_upwards [hw x hx] with y hy
      exact (congrArg Prod.fst (hproj y)).trans ((angle_eq (W y).1).symm.trans
        (congrArg angle (congrArg Prod.fst hy)))
    · filter_upwards [hw x hx] with y hy
      exact (congrArg Prod.snd (hproj y)).trans ((angle_eq (W y).2).symm.trans
        (congrArg angle (congrArg Prod.snd hy)))
  have ne (x : Q) (hx : x ∈ box) : (f x).1 ≠ 0 ∧ (f x).2 ≠ 0 := by
    rw [← (hw x hx).eq_of_nhds]; exact ⟨(W x).1.prop,(W x).2.prop⟩
  have ha (x : Q) (hx : x ∈ box) : ContDiffAt ℝ ∞ a x :=
    lift_smooth (hf x hx).fst (ne _ hx).1 L.continuous.fst.continuousAt (he _ hx).1
  have hb (x : Q) (hx : x ∈ box) : ContDiffAt ℝ ∞ b x :=
    lift_smooth (hf x hx).snd (ne _ hx).2 L.continuous.snd.continuousAt (he _ hx).2
  have hj (x : Q) (hx : x ∈ box) : density f x = jacobian a b x := by
    have h₁ : angular (fun y ↦ (f y).1) x = fderiv ℝ a x :=
      circle_row (f := fun y ↦ (f y).1) (a := a) (x := x) (hf x hx).fst (ne _ hx).1 L.continuous.fst.continuousAt (he _ hx).1
    have h₂ : angular (fun y ↦ (f y).2) x = fderiv ℝ b x :=
      circle_row (f := fun y ↦ (f y).2) (a := b) (x := x) (hf x hx).snd (ne _ hx).2 L.continuous.snd.continuousAt (he _ hx).2
    simp only [density,h₁,h₂,jacobian,directional]
  have side (c : I → Q) (hc : Continuous c) (hc0 : L (c 0) = (0,0))
      (hs : ∀ t, W (c t) = based.val) (t : I) : L (c t) = (0,0) := by
    have hh : (fun u ↦ L (c u)) = fun _ ↦ (0,0) := by
      apply unique_pair (L.continuous.comp hc) continuous_const (x := (0:I)) _ hc0
      intro u
      exact (hproj _).trans (by
        change phase (W (c u)) = _
        rw [hs,based_phase]; exact Prod.ext (by simp [projectTurns]) (by simp [projectTurns]))
    exact congrFun hh t
  have hB := side (fun u ↦ (0,(u:ℝ))) (continuous_const.prodMk continuous_subtype_val) hL bottom
  have hO := side (fun u ↦ ((u:ℝ),0)) (continuous_subtype_val.prodMk continuous_const) hL outer
  have hI := side (fun u ↦ ((u:ℝ),1)) (continuous_subtype_val.prodMk continuous_const) (hB 1) inner
  have hp' (t : I) : projectTurns (L (1,t)) = phase (p t).val := by
    exact (hproj _).trans (congrArg phase (top t))
  have hg (t : I) : ((L (1,t)).1:C₁) = 0 ∨ ((L (1,t)).2:C₁) = 0 := by
    rcases first_or_second (p t) with h | h
    · exact Or.inl ((congrArg Prod.fst (hp' t)).trans h)
    · exact Or.inr ((congrArg Prod.snd (hp' t)).trans h)
  let P : Path TurnGrid.zero TurnGrid.zero :=
    { toFun t := ⟨L (1,t),hg t⟩
      continuous_toFun := (L.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk hg
      source' := Subtype.ext (hO 1)
      target' := Subtype.ext (hI 1) }
  have hwind := winding_inverse_boundary (P := P) hp hp'
  rw [setIntegral_congr_fun (show MeasurableSet box from isClosed_Icc.measurableSet) hj,
    area_winding a b ha hb (fun t ↦ ⟨congrArg Prod.fst (hB t),congrArg Prod.fst (hO t),
      congrArg Prod.fst (hI t)⟩) P (fun _ ↦ rfl),hwind]
  norm_num

end
end Submission.Obl.Surgery__stationaryMeridianMoment.Area.MeridianRectangle
