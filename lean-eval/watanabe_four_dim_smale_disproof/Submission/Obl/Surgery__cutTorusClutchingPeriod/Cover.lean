import Submission.Lib.TetrahedronTorus
import Submission.Obl.Configuration__existsClutchingPropagator.Geometry

/-!
# Pullback to a cover of the cutting circle

Multiply the periodic coordinate by a natural number. To use the cut-torus
hypotheses on a fundamental square, subtract a fixed integer from this
coordinate near the point of evaluation. This gives exactly the same form,
including its parameter slots.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod

open Submission.Lib TetrahedronIntegral TetrahedronTorus NormedSpace Set Filter Topology
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff

noncomputable section

set_option maxHeartbeats 800000

section Affine

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def onTime (a b : ℝ) (z : Base × Y) : Base × Y := ((z.1.1, a * z.1.2 - b), z.2)

def timeLinear (a : ℝ) : Base × Y →L[ℝ] Base × Y :=
  (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Base Y)).prod
    (a • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Base Y))).prod
    (ContinuousLinearMap.snd ℝ Base Y)

theorem onTime_hasFDerivAt (a b : ℝ) (z : Base × Y) :
    HasFDerivAt (onTime a b) (timeLinear a) z := by
  have h := (timeLinear (Y := Y) a).hasFDerivAt (x := z) |>.sub_const ((0,b),0)
  convert h using 1
  ext1 w
  simp [onTime, timeLinear]

theorem smooth_onTime (a b : ℝ) : ContDiff ℝ ∞ (onTime (Y := Y) a b) := by
  unfold onTime
  fun_prop

theorem pull_onTime (a b : ℝ) (η : ThreeForm (Base × Y)) (z : Base × Y) :
    pull (onTime a b) η z = (η (onTime a b z)).compContinuousLinearMap (timeLinear a) := by
  rw [pull, (onTime_hasFDerivAt a b z).fderiv]

end Affine

section Naturality

variable {X Y Z W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem pull_commute (η : ThreeForm W) {f : X → Y} {g : Z → W} {A : X → Z} {B : Y → W}
    {x : X} (h : B ∘ f = g ∘ A) (hf : DifferentiableAt ℝ f x)
    (hB : DifferentiableAt ℝ B (f x)) (hA : DifferentiableAt ℝ A x)
    (hg : DifferentiableAt ℝ g (A x)) :
    pull f (pull B η) x = pull A (pull g η) x := by
  rw [pull_compose η hf hB, pull_compose η hA hg, h]

theorem pull_eq_at (f : X → Y) {α β : ThreeForm Y} {x : X} (h : α (f x) = β (f x)) :
    pull f α x = pull f β x := by
  simp only [pull, h]

end Naturality

def coverForm (T : CutTorus) (n : ℕ) : ThreeForm PolarChart := pull (onTime n 0) T.form

theorem time_period {A : Type*} {f : ℝ → A} (h : Function.Periodic f 1)
    (a t : ℝ) (k : ℤ) : f (a * t - k) = f (a * t) := by
  simpa using h.sub_int_mul_eq (x := a * t) k

theorem coverForm_shift (T : CutTorus) (n : ℕ) (k : ℤ) :
    coverForm T n = pull (onTime n k) T.form := by
  funext z
  simp only [coverForm, pull_onTime]
  exact congrArg (fun α : PolarChart [⋀^Fin 3]→L[ℝ] ℝ ↦ α.compContinuousLinearMap _)
    (by simpa only [onTime, sub_zero] using
      (time_period (T.periodic_form z.1.1 z.2.1 z.2.2.1 z.2.2.2) n z.1.2 k).symm)

private theorem in_square (n : ℕ) {q : Base} (hq : q ∈ square) :
    (q.1, n * q.2 - (⌊(n : ℝ) * q.2⌋ : ℝ)) ∈ square :=
  ⟨hq.1, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

theorem interior_time (a b : ℝ) (η : ThreeForm PolarChart) {z : PairChart}
    (hn : z.2.1 ≠ z.2.2) :
    interior (pull (onTime a b) η) z = pull (onTime a b) (interior η) z :=
  pull_commute η (f := pairPolar) (g := pairPolar) rfl
    ((smoothAt_pairPolar hn).differentiableAt (by simp))
    (onTime_hasFDerivAt ..).differentiableAt (onTime_hasFDerivAt ..).differentiableAt
    ((smoothAt_pairPolar (z := onTime a b z) hn).differentiableAt (by simp))

theorem cover_interior (T : CutTorus) (n : ℕ) (k : ℤ) {z : PairChart} (hn : z.2.1 ≠ z.2.2) :
    interior (coverForm T n) z = pull (onTime n k) (interior T.form) z := by
  rw [coverForm_shift T n k, interior_time _ _ _ hn]

private theorem cover_smooth (T : CutTorus) (n : ℕ) (z : PolarChart) (hq : z.1 ∈ square)
    (hr : 0 ≤ z.2.2.1) (hu : ‖z.2.2.2‖ = 1) : ContDiffAt ℝ ∞ (coverForm T n) z := by
  rw [coverForm_shift T n ⌊(n : ℝ) * z.1.2⌋]
  exact smoothAt_pull (T.smooth _ (in_square n hq) hr hu) (smooth_onTime ..).contDiffAt

private theorem cover_closed (T : CutTorus) (n : ℕ) (z : PairChart) (hq : z.1 ∈ square)
    (hn : z.2.1 ≠ z.2.2) : extDeriv (interior (coverForm T n)) z = 0 := by
  let k := ⌊(n : ℝ) * z.1.2⌋
  have h : IsOpen {w : PairChart | w.2.1 ≠ w.2.2} :=
    isOpen_ne_fun (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
  have he : interior (coverForm T n) =ᶠ[𝓝 z] pull (onTime n k) (interior T.form) := by
    filter_upwards [h.mem_nhds hn] with y hy using cover_interior T n k hy
  rw [he.extDeriv_eq]
  apply closed_pull (smooth_onTime ..).contDiffAt _ (T.closed _ (in_square n hq) hn)
  apply smoothAt_pull (f := pairPolar) _ (smoothAt_pairPolar (z := onTime n k z) hn)
  exact T.smooth _ (in_square n hq) (norm_nonneg _)
    (norm_normalize_eq_one_iff.mpr (sub_ne_zero.mpr hn.symm))

private def swapPair (z : PairChart) : PairChart := (z.1,z.2.swap)

private theorem smooth_swapPair : ContDiff ℝ ∞ swapPair := by
  unfold swapPair Prod.swap
  fun_prop

private theorem cover_symmetric (T : CutTorus) (n : ℕ) (z : PairChart) (hq : z.1 ∈ square)
    (hn : z.2.1 ≠ z.2.2) :
    pull swapPair (interior (coverForm T n)) z = interior (coverForm T n) z := by
  let k := ⌊(n : ℝ) * z.1.2⌋
  rw [pull_eq_at swapPair (cover_interior T n k (z := swapPair z) hn.symm),
    cover_interior T n k hn, pull_commute (f := swapPair) (g := swapPair) (A := onTime n k) (B := onTime n k) (interior T.form) rfl
      (smooth_swapPair.differentiable (by simp) _) (onTime_hasFDerivAt ..).differentiableAt
      (onTime_hasFDerivAt ..).differentiableAt (smooth_swapPair.differentiable (by simp) _)]
  exact pull_eq_at _ (T.symmetric _ (in_square n hq) hn)

private def collisionMap (z : PairChart) : PolarChart := (z.1,z.2.1,0,normalize z.2.2)

private theorem smoothAt_collisionMap {z : PairChart} (hu : z.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ collisionMap z := by
  have ds : ContDiffAt ℝ ∞ (fun w : PairChart ↦ w.2.2) z := by fun_prop
  exact contDiffAt_fst.prodMk ((contDiffAt_fst.comp _ contDiffAt_snd).prodMk
    (contDiffAt_const.prodMk ((smooth_normalize hu).comp (f := fun w : PairChart ↦ w.2.2) z ds)))

private def coverFrame (T : CutTorus) (n : ℕ) (z : Base × E) := T.frame ((z.1.1,n*z.1.2),z.2)

private def frameVector (T : CutTorus) (z : PairChart) := T.frame (z.1,z.2.1) z.2.2

private theorem cover_collision (T : CutTorus) (n : ℕ) (z : PairChart) (hq : z.1 ∈ square)
    (hu : z.2.2 ≠ 0) :
    pull collisionMap (coverForm T n) z =
      pull (fun w : PairChart ↦ coverFrame T n (w.1,w.2.1) w.2.2) DiskAngular.normalizedAngular z := by
  let k := ⌊(n : ℝ) * z.1.2⌋
  have he : frameVector T ∘ onTime n k =
      fun w : PairChart ↦ coverFrame T n (w.1,w.2.1) w.2.2 := by
    funext w
    exact DFunLike.congr_fun (time_period (T.periodic_frame _ _) n w.1.2 k) _
  have hF : ContDiff ℝ ∞ (frameVector T) := by
    unfold frameVector
    have := T.smooth_frame
    fun_prop
  have hc : pull collisionMap T.form (onTime n k z) =
      pull (frameVector T) DiskAngular.normalizedAngular (onTime n k z) :=
    T.collision (onTime n k z) (in_square n hq) hu
  rw [coverForm_shift T n k, pull_commute (f := collisionMap) (g := collisionMap) (A := onTime n k) (B := onTime n k) T.form rfl
    ((smoothAt_collisionMap hu).differentiableAt (by simp)) (onTime_hasFDerivAt ..).differentiableAt
    (onTime_hasFDerivAt ..).differentiableAt ((smoothAt_collisionMap (z := onTime n k z) hu).differentiableAt (by simp)),
    pull_eq_at (onTime n k) (x := z) hc,
    pull_compose _ (onTime_hasFDerivAt ..).differentiableAt (hF.differentiable (by simp) _), he]

private def coveredClutch (T : CutTorus) (n : ℕ) (t : ℝ) := T.clutch (n*t)

private theorem smooth_exteriorChord (T : CutTorus) : ContDiff ℝ ∞ (exteriorChord T.clutch) := by
  unfold exteriorChord
  have := T.smooth_clutch
  dsimp only
  fun_prop

private theorem cover_exterior (T : CutTorus) (n : ℕ) :
    ∃ R > (1 : ℝ), ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
      R < max ‖z.2.1‖ ‖z.2.2‖ →
      interior (coverForm T n) z = pull (exteriorChord (coveredClutch T n)) DiskAngular.normalizedAngular z := by
  obtain ⟨R,hR,h⟩ := T.exterior
  refine ⟨R,hR,?_⟩
  intro z hq hn hz
  let k := ⌊(n : ℝ) * z.1.2⌋
  have he : exteriorChord T.clutch ∘ onTime n k = exteriorChord (coveredClutch T n) := by
    funext w
    simp only [Function.comp_apply, exteriorChord, onTime, coveredClutch,
      time_period T.periodic_clutch n w.1.2 k]
  exact (cover_interior T n k hn).trans <|
    (pull_eq_at (onTime n k) (x := z) (h (onTime n k z) (in_square n hq) hn hz)).trans <|
      (pull_compose DiskAngular.normalizedAngular (onTime_hasFDerivAt n k z).differentiableAt
        ((smooth_exteriorChord T).differentiable (by simp) _)).trans (congrArg (fun f ↦ pull f DiskAngular.normalizedAngular z) he)

private def upper (w : ℝ × E × E) : PairChart := ((1,w.1), w.2)

private def lower (g : ℝ → E → E) (w : ℝ × E × E) : PairChart := ((0,w.1),g w.1 w.2.1,g w.1 w.2.2)

private theorem cover_seam (T : CutTorus) (n : ℕ) (z : ℝ × E × E) (hn : z.2.1 ≠ z.2.2) :
    pull upper (interior (coverForm T n)) z =
      pull (lower (fun t ↦ coveredClutch T n t)) (interior (coverForm T n)) z := by
  let h (w : ℝ × E × E) := ((n : ℝ)*w.1,w.2)
  have dh : Differentiable ℝ h := by dsimp [h]; fun_prop
  have du : Differentiable ℝ upper := by unfold upper; fun_prop
  have dl : Differentiable ℝ (lower (fun t ↦ T.clutch t)) := by
    apply ContDiff.differentiable (n := ∞) _ (by simp)
    unfold lower
    have := T.smooth_clutch
    fun_prop
  have dl' : Differentiable ℝ (lower (fun t ↦ coveredClutch T n t)) := by
    apply ContDiff.differentiable (n := ∞) _ (by simp)
    unfold lower coveredClutch
    have := T.smooth_clutch
    fun_prop
  have up : onTime (Y := E × E) n 0 ∘ upper = upper ∘ h := by
    funext w
    simp [onTime, upper, h]
  have lo : onTime n 0 ∘ lower (fun t ↦ coveredClutch T n t) =
      lower (fun t ↦ T.clutch t) ∘ h := by
    funext w
    simp [onTime, lower, h, coveredClutch]
  unfold coverForm
  rw [pull_eq_at upper (interior_time n 0 T.form (z := upper z) hn),
    pull_eq_at (lower _) (interior_time n 0 T.form (z := lower (fun t ↦ coveredClutch T n t) z)
      ((T.clutch _).injective.ne hn)),
    pull_commute _ up (du _) (onTime_hasFDerivAt ..).differentiableAt (dh _) (du _),
    pull_commute _ lo (dl' _) (onTime_hasFDerivAt ..).differentiableAt (dh _) (dl _)]
  exact pull_eq_at h (T.seam _ hn)

/-- The pullback of all framed torus data under the circle map of degree `n`. -/
def timeCover (T : CutTorus) (n : ℕ) : CutTorus where
  clutch := coveredClutch T n
  periodic_clutch t := by
    simpa [coveredClutch, mul_add] using (T.periodic_clutch.nat_mul n) (n*t)
  smooth_clutch := T.smooth_clutch.comp (by
    exact ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd :
      ContDiff ℝ ∞ (fun z : ℝ × E ↦ ((n:ℝ) * z.1,z.2))))
  frame := coverFrame T n
  smooth_frame := T.smooth_frame.comp (by fun_prop)
  periodic_frame s x t := by
    simpa [coverFrame, mul_add] using ((T.periodic_frame s x).nat_mul n) (n*t)
  frame_bijective q hq x := by
    simpa only [coverFrame, time_period (T.periodic_frame q.1 x)] using
      T.frame_bijective _ (in_square n hq) x
  marked x := by simpa [coverFrame] using T.marked x
  frame_seam t x := T.frame_seam _ x
  collar := by
    obtain ⟨r,hr,h⟩ := T.collar
    refine ⟨r,hr,fun q hq x hx ↦ ?_⟩
    simpa only [coveredClutch, coverFrame, time_period T.periodic_clutch,
      time_period (T.periodic_frame q.1 x)] using h _ (in_square n hq) x hx
  form := coverForm T n
  periodic_form s x r u t := by
    simp only [coverForm,pull_onTime,onTime,sub_zero,mul_add,mul_one]
    exact congrArg (fun α : PolarChart [⋀^Fin 3]→L[ℝ] ℝ ↦ α.compContinuousLinearMap _)
      (by simpa using ((T.periodic_form s x r u).nat_mul n) (n*t))
  smooth := cover_smooth T n
  closed := cover_closed T n
  symmetric := cover_symmetric T n
  collision := cover_collision T n
  exterior := cover_exterior T n
  seam := cover_seam T n

theorem timeCover_frame (T : CutTorus) (n : ℕ) (s t : ℝ) (x : E) :
    (timeCover T n).frame ((s,t),x) = T.frame ((s,n*t),x) := rfl

end
end Submission.Obl.Surgery__cutTorusClutchingPeriod
