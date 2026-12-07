-- Adapted from o003/x0014, ef1cc5c, Submission/Obl/Disk__nontrivialFundamentalGroup/FamilyInterpolation.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyDirections

/-!
# Closed interpolation along a homotopy of framed loops

Use the homotopy time itself to splice the two angular variations. For short
chords the exterior contribution is identically zero. On long chords only
the change of the exterior angular form survives. Every summand is a pullback
of a closed form on the part of the chart where it is used.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyInterpolation

open Set Filter Topology NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderExchange (Polars Pairs)
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyDirections
open Submission.Obl.Configuration__existsClutchingPropagator (joinBump closed_pull pull_add pull_sub pull_eq_of_value)
open scoped ContDiff

noncomputable section

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def Regular (a : ThreeForm X) (x : X) : Prop := ContDiffAt ℝ ∞ a x ∧ extDeriv a x = 0

theorem Regular.sum {a b : ThreeForm X} {x : X} (ha : Regular a x) (hb : Regular b x) :
    Regular (a+b) x := ⟨ha.1.add hb.1,by
  rw [extDeriv_add (ha.1.differentiableAt (by simp)) (hb.1.differentiableAt (by simp)),ha.2,hb.2,add_zero]⟩

theorem Regular.diff {a b : ThreeForm X} {x : X} (ha : Regular a x) (hb : Regular b x) :
    Regular (a-b) x := ⟨ha.1.sub hb.1,by
  rw [IntervalPrimitive.extDeriv_sub (ha.1.differentiableAt (by simp)) (hb.1.differentiableAt (by simp)),ha.2,hb.2,sub_zero]⟩

theorem Regular.pullback {a : ThreeForm Y} {f : X → Y} {x : X} (ha : Regular a (f x))
    (hf : ContDiffAt ℝ ∞ f x) : Regular (pull f a) x :=
  ⟨AngularPullback.contDiffAt_pull hf ha.1, closed_pull hf ha.1 ha.2⟩

theorem regular_of_zero {a : ThreeForm X} {x : X} (h : a =ᶠ[𝓝 x] 0) : Regular a x :=
  ⟨contDiffAt_const.congr_of_eventuallyEq h,h.extDeriv_eq.trans (by
    simp [extDeriv,← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply])⟩

def angular (v : X → E) := pull v DiskAngular.normalizedAngular

theorem regular_angular {v : X → E} {x : X} (hv : ContDiffAt ℝ ∞ v x) (hn : v x ≠ 0) :
    Regular (angular v) x :=
  ⟨AngularPullback.contDiffAt_pull hv (AngularPullback.smoothAt_normalizedAngular hn),
    AngularPullback.extDeriv_pull_angular hv hn⟩

theorem angular_congr {v w : X → E} {x : X} (h : v =ᶠ[𝓝 x] w) : angular v =ᶠ[𝓝 x] angular w := by
  filter_upwards [h.eventually_nhds] with y hy
  exact CanonicalPolar.pull_congr_eventually hy _

def atTime (v : ℝ × Y → E) (k : X → ℝ) (f : X → Y) (x : X) := v (k x,f x)

theorem atTime_smooth {v : ℝ × Y → E} {k : X → ℝ} {f : X → Y} {x : X}
    (hv : ContDiffAt ℝ ∞ v (k x,f x)) (hk : ContDiffAt ℝ ∞ k x) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (atTime v k f) x := hv.comp x (hk.prodMk hf)

theorem pull_atTime {v : ℝ × Y → E} {k : X → ℝ} {f : X → Y} {j : Z → X} {z : Z}
    (hj : ContDiffAt ℝ ∞ j z) (hv : ContDiffAt ℝ ∞ v (k (j z),f (j z)))
    (hk : ContDiffAt ℝ ∞ k (j z)) (hf : ContDiffAt ℝ ∞ f (j z)) :
    pull j (angular (atTime v k f)) z = angular (atTime v (k ∘ j) (f ∘ j)) z :=
  AngularPullback.pull_comp _ (hj.differentiableAt (by simp)) ((atTime_smooth hv hk hf).differentiableAt (by simp))

def variation (v e : ℝ × Y → E) (t k : X → ℝ) (f : X → Y) : ThreeForm X :=
  (angular (atTime v t f) - angular (atTime v k f)) +
  (angular (atTime e k f) - angular (atTime e 0 f))

theorem pull_variation {v e : ℝ × Y → E} {t k : X → ℝ} {f : X → Y} {j : Z → X} {z : Z}
    (hj : ContDiffAt ℝ ∞ j z) (hv : ∀ a, ContDiffAt ℝ ∞ v (a,f (j z)))
    (he : ∀ a, ContDiffAt ℝ ∞ e (a,f (j z))) (ht : ContDiffAt ℝ ∞ t (j z))
    (hk : ContDiffAt ℝ ∞ k (j z)) (hf : ContDiffAt ℝ ∞ f (j z)) :
    pull j (variation v e t k f) z = variation v e (t ∘ j) (k ∘ j) (f ∘ j) z := by
  change pull j (fun x ↦ (_ - _) + (_ - _)) z = _
  rw [pull_add,pull_sub,pull_sub,pull_atTime hj (hv _) ht hf,pull_atTime hj (hv _) hk hf,
    pull_atTime hj (he _) hk hf,pull_atTime (k := (0 : X → ℝ)) hj (he _) contDiffAt_const hf]
  rfl

def chord (w : PolarChart) := w.2.2.1 • w.2.2.2

def cutTime (w : Polars) : ℝ := w.1 * (1 - joinBump (chord w.2))

def pairCut (w : Pairs) : ℝ := w.1 * (1 - joinBump (w.2.2.2-w.2.2.1))

theorem smooth_chord : ContDiff ℝ ∞ chord := by unfold chord; fun_prop
theorem smooth_cutTime : ContDiff ℝ ∞ cutTime :=
  contDiff_fst.mul (contDiff_const.sub (joinBump.contDiff.comp (smooth_chord.comp contDiff_snd)))

theorem smooth_pairCut : ContDiff ℝ ∞ pairCut :=
  contDiff_fst.mul (contDiff_const.sub (joinBump.contDiff.comp (by fun_prop)))

theorem cut_coordinates : cutTime ∘ CylinderExchange.coordinates = pairCut := by
  funext w
  simp [cutTime,pairCut,chord,CylinderExchange.coordinates,LocalPropagator.polarCoords,norm_smul_normalize]

theorem cut_small {w : Polars} (h : ‖chord w.2‖ < 5) : cutTime =ᶠ[𝓝 w] 0 := by
  have hu := (joinBump.eventuallyEq_one_of_mem_ball (x := chord w.2) (by simpa [joinBump] using h)).comp_tendsto
    (smooth_chord.continuous.comp continuous_snd).continuousAt
  filter_upwards [hu] with z hz
  simp [cutTime,show joinBump (chord z.2) = 1 from hz]

theorem pairCut_large {w : Pairs} (h : 6 < ExteriorModel.length w.2) : pairCut =ᶠ[𝓝 w] Prod.fst := by
  filter_upwards [((ExteriorModel.continuous_length.comp continuous_snd).continuousAt).eventually_const_lt h] with z hz
  have he := joinBump.zero_of_le_dist (x := z.2.2.2-z.2.2.1) (by simpa [joinBump,ExteriorModel.length] using hz.le)
  simp [pairCut,he]

variable {p q : SmoothLoop} (H : ClutchingCylinder.SmoothFamily p q) (u : Propagator (H.slice 0))

def form : ThreeForm Polars := pull Prod.snd (CanonicalPolar.canonical u.form) +
  variation (innerVector H) (outerVector H) Prod.fst cutTime Prod.snd

theorem regular_form {z : Polars} (hz : CanonicalPolar.Valid z.2) : Regular (form H u) z := by
  have near (k : Polars → ℝ) (hk : ContDiff ℝ ∞ k) :
      Regular (angular (atTime (innerVector H) k Prod.snd)) z :=
    regular_angular (atTime_smooth (smooth_innerVector H (z := (k z,z.2)) hz.1.2) hk.contDiffAt contDiffAt_snd)
      (inner_ne H (z := (k z,z.2)) hz.1 hz.2.2)
  have fixed : Regular (CanonicalPolar.canonical u.form) z.2 :=
    ⟨CanonicalPolar.smooth_canonical u hz,CanonicalPolar.closed_canonical u hz⟩
  apply (fixed.pullback (f := Prod.snd) contDiffAt_snd).sum
  apply ((near _ contDiff_fst).diff (near _ smooth_cutTime)).sum
  by_cases hh : ‖chord z.2‖ < 5
  · apply regular_of_zero
    have hk := cut_small hh
    have he : atTime (outerVector H) cutTime Prod.snd =ᶠ[𝓝 z] atTime (outerVector H) 0 Prod.snd := by
      filter_upwards [hk] with w hw
      unfold atTime
      rw [hw]
    filter_upwards [angular_congr he] with w hw
    exact sub_eq_zero.mpr hw
  · have hr : 4 < ‖chord z.2‖ := by linarith
    have far (k : Polars → ℝ) (hk : ContDiff ℝ ∞ k) :
        Regular (angular (atTime (outerVector H) k Prod.snd)) z :=
      regular_angular (atTime_smooth (smooth_outerVector H).contDiffAt hk.contDiffAt contDiffAt_snd)
        (outer_ne H (z := (k z,z.2)) hz.1 hr)
    exact (far _ smooth_cutTime).diff (far _ contDiff_const)

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyInterpolation
