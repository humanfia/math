import Submission.Obl.Configuration__poweredAngularComparison.PairModel
import Submission.Obl.Configuration__existsClutchingPropagator.Transport
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Extending a compactly supported endpoint difference

Keep the shape fixed and apply the translation average in its four free
coordinates. The scale is zero near the first end, and the scale and
shift give the identity near the last end.
-/

namespace Submission.Obl.Configuration__poweredAngularComparison

open Submission.Lib TetrahedronIntegral
open Submission.Obl.Configuration__existsClutchingPropagator
open Filter Topology Metric Set
open scoped ContDiff

noncomputable section

private def scale (z : Cylinder) := Real.smoothTransition (4 * modelClock z - 1)
private def shift (z : Cylinder) := 1 - Real.smoothTransition (4 * modelClock z - 2)

private theorem scale_smooth : ContDiff ℝ ∞ scale := by
  apply Real.smoothTransition.contDiff.comp
  exact ((contDiff_const (c := (4:ℝ))).mul smooth_modelClock).sub contDiff_const

private theorem shift_smooth : ContDiff ℝ ∞ shift := contDiff_const.sub
  (Real.smoothTransition.contDiff.comp (((contDiff_const (c := (4:ℝ))).mul smooth_modelClock).sub contDiff_const))

private theorem shift_near_one {z : Cylinder} (hz : scale z = 0) : shift =ᶠ[𝓝 z] fun _ ↦ 1 := by
  have h := Real.smoothTransition.zero_iff_nonpos.mp hz
  have h' : modelClock z < 1/2 := by linarith
  filter_upwards [smooth_modelClock.continuous.continuousAt.eventually_lt_const h'] with y hy
  simp [shift,Real.smoothTransition.zero_of_nonpos (show 4 * modelClock y - 2 ≤ 0 by linarith)]

private theorem end_flat (m : Model) :
    shift =ᶠ[𝓝 (modelTime 1 m)] (fun _ ↦ 0) ∧ scale =ᶠ[𝓝 (modelTime 1 m)] fun _ ↦ 1 := by
  have ht : (3/4 : ℝ) < modelClock (modelTime 1 m) := by norm_num [modelClock,modelTime]
  have h := smooth_modelClock.continuous.continuousAt.eventually_const_lt ht
  constructor
  · filter_upwards [h] with y hy
    simp [shift,Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * modelClock y - 2 by linarith)]
  · filter_upwards [h] with y hy
    exact Real.smoothTransition.one_of_one_le (by linarith)

private def cutoff (R : ℝ) (hR : 0 ≤ R) : ContDiffBump (0 : E) :=
  ⟨R+1,R+2,by linarith,by linarith⟩

private def boundedSource (b : ContDiffBump (0 : E)) (δ : ThreeForm Model) (z : Model) :=
  b z.2 • δ z

private theorem boundedSource_far (b : ContDiffBump (0 : E)) (δ : ThreeForm Model)
    (q : Shape) (x : E) (hx : b.rOut < ‖x‖) : boundedSource b δ (q,x) = 0 := by
  have he : b x = 0 := b.zero_of_le_dist (by simpa using hx.le)
  simp [boundedSource,he]

private theorem source_eq {R : ℝ} (hR : 0 ≤ R) {δ : ThreeForm Model} {m : Model}
    (hb : ∀ x : E, R < ‖x‖ → δ (m.1,x) = 0) :
    boundedSource (cutoff R hR) δ m = δ m := by
  rcases le_or_gt ‖m.2‖ R with h | h
  · have he : cutoff R hR m.2 = 1 := (cutoff R hR).one_of_mem_closedBall
      (by simpa [cutoff] using (show ‖m.2‖ ≤ R+1 by linarith))
    simp [boundedSource,he]
  · simp [boundedSource,show δ m = 0 from hb _ h]

private theorem source_regular {R : ℝ} (hR : 0 ≤ R) {δ : ThreeForm Model} {m : Model}
    (hs : ContDiffAt ℝ ∞ δ m) (hd : extDeriv δ m = 0)
    (hb : ∀ x : E, R < ‖x‖ → δ (m.1,x) = 0) :
    ContDiffAt ℝ ∞ (boundedSource (cutoff R hR) δ) m ∧ extDeriv (boundedSource (cutoff R hR) δ) m = 0 := by
  let b := cutoff R hR
  have hb' : ContDiff ℝ ∞ (fun z : Model ↦ b z.2) := b.contDiff.comp contDiff_snd
  refine ⟨hb'.contDiffAt.smul hs,?_⟩
  by_cases h : ‖m.2‖ < b.rIn
  · have he := (b.eventuallyEq_one_of_mem_ball (by simpa using h)).comp_tendsto (continuous_snd.continuousAt (x := m))
    have he' : boundedSource b δ =ᶠ[𝓝 m] δ := by
      filter_upwards [he] with y hy
      simp [boundedSource,show b y.2 = 1 from hy]
    exact he'.extDeriv_eq.trans hd
  · have hz : δ m = 0 := hb _ (lt_of_lt_of_le (by change R < R+1; linarith) (le_of_not_gt h))
    let A := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 3) ℝ Model ℝ
    change A (fderiv ℝ (fun z : Model ↦ b z.2 • δ z) m) = 0
    rw [fderiv_fun_smul (hb'.differentiable (by simp) m) (hs.differentiableAt (by simp)),hz]
    simp [show A (fderiv ℝ δ m) = 0 from hd]

private def liftedSource (R : ℝ) (hR : 0 ≤ R) (δ : ThreeForm Model) :=
  pull forgetTime (boundedSource (cutoff R hR) δ)

def endCorrection (R : ℝ) (hR : 0 ≤ R) (δ : ThreeForm Model) : ThreeForm Cylinder :=
  transport shift scale (liftedSource R hR δ)

theorem endCorrection_regular {R : ℝ} (hR : 0 ≤ R) {δ : ThreeForm Model} {z : Cylinder}
    (hs : ∀ x : E, ContDiffAt ℝ ∞ δ (z.1.2,x) ∧ extDeriv δ (z.1.2,x) = 0)
    (hb : ∀ x : E, R < ‖x‖ → δ (z.1.2,x) = 0) :
    ContDiffAt ℝ ∞ (endCorrection R hR δ) z ∧ extDeriv (endCorrection R hR δ) z = 0 := by
  have hh (x : E) := source_regular hR (m := (z.1.2,x)) (hs x).1 (hs x).2 hb
  apply transport_smooth_closed shift_smooth scale_smooth (fun _ ↦ Real.smoothTransition.nonneg _) shift_near_one
    (fun x ↦ smoothAt_pull (hh x).1 smooth_forgetTime.contDiffAt)
    (fun x ↦ closed_pull smooth_forgetTime.contDiffAt (hh x).1 (hh x).2) (R := R+2)
  intro q x hx
  change (boundedSource _ _ (q.2,x)).compContinuousLinearMap _ = _
  rw [boundedSource_far _ _ _ _ hx]
  ext1; rfl

theorem endCorrection_start (R : ℝ) (hR : 0 ≤ R) (δ : ThreeForm Model) (m : Model) :
    pull (modelTime 0) (endCorrection R hR δ) m = 0 := by
  have h : scale (modelTime 0 m) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num [modelClock,modelTime])
  unfold pull endCorrection transport
  rw [if_pos h]
  ext1; rfl

theorem endCorrection_finish {R : ℝ} (hR : 0 ≤ R) {δ : ThreeForm Model} {m : Model}
    (hb : ∀ x : E, R < ‖x‖ → δ (m.1,x) = 0) :
    pull (modelTime 1) (endCorrection R hR δ) m = δ m := by
  have h := transport_identity (end_flat m).1 (end_flat m).2 (liftedSource R hR δ)
  change (transport shift scale _ (modelTime 1 m)).compContinuousLinearMap _ = _
  rw [h]
  change pull (modelTime 1) (pull forgetTime _) m = _
  rw [pull_compose _ ((smooth_modelTime 1).differentiable (by simp) _) (smooth_forgetTime.differentiable (by simp) _),
    show forgetTime ∘ modelTime 1 = id from rfl]
  unfold pull
  rw [fderiv_id]
  exact source_eq hR hb

theorem endCorrection_outside {R : ℝ} (hR : 0 ≤ R) (δ : ThreeForm Model) {z : Cylinder}
    (h : R + 4 < ‖z.2‖) : endCorrection R hR δ z = 0 := by
  have hl : |shift z| ≤ 1 := by rw [abs_le]; unfold shift; constructor <;>
    linarith [Real.smoothTransition.nonneg (4*modelClock z-2),Real.smoothTransition.le_one (4*modelClock z-2)]
  have hk : |scale z| ≤ 1 := by rw [scale,abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  apply transport_zero_far hl hk (R := R+2) _ (by linarith)
  intro x hx
  change (boundedSource _ _ (z.1.2,x)).compContinuousLinearMap _ = _
  rw [boundedSource_far _ _ _ _ hx]
  ext1; rfl

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- All samples have the same shape. Thus an endpoint difference which
vanishes tangentially for arbitrary translations also vanishes after transport. -/
theorem endCorrection_zero_trace {R : ℝ} (hR : 0 ≤ R) {δ : ThreeForm Model} {f : Y → Cylinder} {y : Y}
    (hf : DifferentiableAt ℝ f y) (hs : ∀ b : E, ContDiffAt ℝ ∞ δ ((f y).1.2,b))
    (hzero : ∀ b : Y → E, DifferentiableAt ℝ b y → pull (fun v ↦ ((f v).1.2,b v)) δ y = 0) :
    pull f (endCorrection R hR δ) y = 0 := by
  apply pull_transport_zero shift_smooth scale_smooth
  · intro b
    have hS := ((cutoff R hR).contDiff.comp (contDiff_snd (E := Shape))).contDiffAt.smul (hs b)
    exact smoothAt_pull hS smooth_forgetTime.contDiffAt
  · intro a hk
    let F := sample shift scale a
    have hF : DifferentiableAt ℝ F (f y) :=
      ((smoothAt_sample shift_smooth.contDiffAt scale_smooth.contDiffAt hk a).comp
        (f y) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    rw [pull_compose _ hf hF]
    change pull (F ∘ f) (pull forgetTime _) y = 0
    rw [pull_compose _ (hF.comp y hf) (smooth_forgetTime.differentiable (by simp) _)]
    change pull (forgetTime ∘ F ∘ f) (fun z : Model ↦ cutoff R hR z.2 • δ z) y = 0
    rw [pull_smul, show pull (forgetTime ∘ F ∘ f) δ y = 0 from
      hzero (fun v ↦ (F (f v)).2) (hF.comp y hf).snd, smul_zero]

end
end Submission.Obl.Configuration__poweredAngularComparison
