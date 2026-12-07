import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Submission.Obl.Configuration__poweredAngularComparison.PairModel

/-!
# A closed form with the interpolated boundary angles

For distances below five the local framed secant follows the whole
interpolation. At distances above six the exterior chord follows it.
Between them the two directions meet at an intermediate cylinder time.
-/

namespace Submission.Obl.Configuration__poweredAngularComparison

open Submission.Lib TetrahedronIntegral TetrahedronDegree DiskAngular
open Submission.Obl.Configuration__existsClutchingPropagator
open Set Filter Topology NormedSpace
open scoped ContDiff

noncomputable section

def localVector (p : SmoothLoop) (z : Model) : E := polarVector p (modelPolar z)
def exteriorVector (p : SmoothLoop) (z : Model) : E := exteriorDifference p (modelPair z)

def midTime (z : Cylinder) := modelClock z * (1 - Real.smoothTransition (z.1.2.2.1 - 5))

theorem smooth_midTime : ContDiff ℝ ∞ midTime :=
  smooth_modelClock.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop)))

theorem midTime_short {z : Cylinder} (hr : z.1.2.2.1 < 5) : midTime =ᶠ[𝓝 z] modelClock := by
  have h : Continuous (fun z : Cylinder ↦ z.1.2.2.1) := by fun_prop
  filter_upwards [h.continuousAt.eventually_lt_const hr] with w hw
  simp [midTime,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hw.le)]

theorem midTime_long {z : Cylinder} (hr : 6 < z.1.2.2.1) : midTime =ᶠ[𝓝 z] fun _ ↦ 0 := by
  have h : Continuous (fun z : Cylinder ↦ z.1.2.2.1) := by fun_prop
  filter_upwards [h.continuousAt.eventually_const_lt hr] with w hw
  simp [midTime,Real.smoothTransition.one_of_one_le (show 1 ≤ w.1.2.2.1 - 5 by linarith)]

theorem localVector_valid (p : SmoothLoop) {z : Model} (hz : valid z.1) :
    ContDiffAt ℝ ∞ (localVector p) z ∧ localVector p z ≠ 0 :=
  ⟨(smoothAt_polarVector p (z := modelPolar z) hz.1).comp z (smooth_modelPolar hz.2.2),
    polarVector_ne_zero p (z := modelPolar z) hz.1 ((normalize_eq_zero_iff _).not.mpr hz.2.2)⟩

theorem exteriorVector_smooth (p : SmoothLoop) {z : Model} (hn : z.1.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (exteriorVector p) z := (smooth_exteriorDifference p).contDiffAt.comp z (smooth_modelPair hn)

theorem exteriorVector_long (p : SmoothLoop) {z : Model} (hz : valid z.1) (hr : 4 < z.1.2.1) :
    exteriorVector p z ≠ 0 :=
  exterior_ne_of_long p (z := modelPair z) hz.1 ((modelPair_length hz).symm ▸ hr)

private theorem exterior_or_short (p : SmoothLoop) {z : Cylinder} (hz : valid z.1.2) :
    (ContDiffAt ℝ ∞ (exteriorVector p ∘ forgetTime) z ∧ exteriorVector p (forgetTime z) ≠ 0) ∨
      modelClock =ᶠ[𝓝 z] midTime := by
  by_cases h : 4 < z.1.2.2.1
  · exact Or.inl ⟨(exteriorVector_smooth p hz.2.2).comp z smooth_forgetTime.contDiffAt,
      exteriorVector_long p (z := forgetTime z) hz h⟩
  · exact Or.inr (midTime_short (by linarith)).symm

def modelAngular {p : SmoothLoop} (G : DirectionMap p) := pull modelPolar (angularPullback G)

theorem modelAngular_regular {p : SmoothLoop} (G : DirectionMap p) {z : Model} (hz : valid z.1) :
    ContDiffAt ℝ ∞ (modelAngular G) z ∧ extDeriv (modelAngular G) z = 0 := by
  let u := modelPolar z
  have h1 : ‖u.2.2.2‖ = 1 := norm_normalize hz.2.2
  have hG : G.toFun u ≠ 0 := by intro he; simpa [he] using G.unit u hz.1 hz.2.1 h1
  have hs := smooth_angularPullback G (z := u) hz.1 hz.2.1 h1
  exact ⟨smoothAt_pull hs (smooth_modelPolar hz.2.2),
    closed_pull (smooth_modelPolar hz.2.2) hs (closed_pull (G.smooth u hz.1 hz.2.1 h1)
      (smooth_normalizedAngular hG) (extDeriv_normalizedAngular hG))⟩

def reference {p : SmoothLoop} (G : DirectionMap p) : ThreeForm Cylinder :=
  pull forgetTime (modelAngular G) + changeOfAngle G.degree modelClock midTime
    (localVector p ∘ forgetTime) (exteriorVector p ∘ forgetTime)

theorem reference_regular {p : SmoothLoop} (G : DirectionMap p) {z : Cylinder} (hz : valid z.1.2) :
    ContDiffAt ℝ ∞ (reference G) z ∧ extDeriv (reference G) z = 0 := by
  obtain ⟨hs,hc⟩ := modelAngular_regular G (z := forgetTime z) hz
  obtain ⟨hv,hn⟩ := localVector_valid p (z := forgetTime z) hz
  obtain ⟨hs',hc'⟩ := changeOfAngle_regular G.degree smooth_modelClock.contDiffAt smooth_midTime.contDiffAt
    (hv.comp z smooth_forgetTime.contDiffAt) hn (exterior_or_short p hz)
  have ha := smoothAt_pull hs smooth_forgetTime.contDiffAt
  exact ⟨ha.add hs',(extDeriv_add (ha.differentiableAt (by simp)) (hs'.differentiableAt (by simp))).trans
    (by rw [closed_pull smooth_forgetTime.contDiffAt hs hc,hc',add_zero])⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem pull_reference {p : SmoothLoop} (G : DirectionMap p) {f : X → Cylinder} {x : X}
    (hf : DifferentiableAt ℝ f x) (hz : valid (f x).1.2) :
    pull f (reference G) x = pull (forgetTime ∘ f) (modelAngular G) x +
      changeOfAngle G.degree (modelClock ∘ f) (midTime ∘ f)
        (localVector p ∘ forgetTime ∘ f) (exteriorVector p ∘ forgetTime ∘ f) x := by
  change pull f (fun y ↦ pull forgetTime (modelAngular G) y + _) x = _
  obtain ⟨hv,hn⟩ := localVector_valid p (z := forgetTime (f x)) hz
  rw [pull_add, pull_compose _ hf (smooth_forgetTime.differentiable (by simp) _),
    pull_changeOfAngle G.degree hf smooth_modelClock.contDiffAt smooth_midTime.contDiffAt
      (hv.comp (f x) smooth_forgetTime.contDiffAt) hn (exterior_or_short p hz)]
  rfl

theorem reference_start {p : SmoothLoop} (G : DirectionMap p) {z : Model} (hz : valid z.1) :
    pull (modelTime 0) (reference G) z = modelAngular G z := by
  rw [pull_reference G ((smooth_modelTime 0).differentiable (by simp) _) hz]
  have he : midTime ∘ modelTime 0 = fun _ ↦ 0 := by funext w; simp [midTime,modelClock,modelTime]
  have hf : forgetTime ∘ modelTime 0 = id := rfl
  rw [he,hf]
  change pull id (modelAngular G) z + changeOfAngle G.degree (fun _ ↦ 0) (fun _ ↦ 0) _ _ z = _
  simp only [changeOfAngle,timeDifference,Pi.add_apply,Pi.sub_apply,sub_self,Pi.zero_apply,add_zero]
  unfold pull
  rw [fderiv_id]
  rfl

end
end Submission.Obl.Configuration__poweredAngularComparison
