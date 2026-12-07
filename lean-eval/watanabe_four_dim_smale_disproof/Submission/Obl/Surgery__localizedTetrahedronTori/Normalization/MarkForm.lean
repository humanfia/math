-- Adapted from LOT o069/x0162, 9ead201, Submission/Obl/Surgery__normalizeFramedTorusPeriod/MarkForm.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.MarkNaturality

namespace Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.Mark

open Submission.Lib TetrahedronIntegral FramedTorusCharts ClutchingCylinder
open Surgery__cutTorusClutchingPeriod Surgery__cutTorusClutchingPeriod.Panels
open Configuration__tetrahedronIntegralProduct.Comparison
open Set Function Filter Topology
open scoped ContDiff

noncomputable section

/-- Change the collision frame in two stages. Each singleton difference uses
one coordinate system, and its two terms agree at the opposite seam. -/
def form (C : Chart) : ThreeForm Polars :=
  (angular C initialCoord (halfTime C) - angular C initialCoord zeroTime) +
  (angular C (finalCoord C) (fullTime C) - angular C (finalCoord C) (halfTime C))

theorem pair_sub (A B : ThreeForm Polars) : pairForm (A-B) = pairForm A - pairForm B :=
  pull_diff CylinderExchange.coordinates _ _

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem evaluate (C : Chart) {f : X → Pairs} {x : X} (hf : DifferentiableAt ℝ f x) (hd : Good (f x)) :
    pull f (pairForm (form C)) x =
      (ang (pairVector C initialCoord (halfTime C) ∘ f) x - ang (pairVector C initialCoord zeroTime ∘ f) x) +
      (ang (pairVector C (finalCoord C) (fullTime C) ∘ f) x - ang (pairVector C (finalCoord C) (halfTime C) ∘ f) x) := by
  have h₀ : ContDiff ℝ ∞ zeroTime := contDiff_const
  simp only [form,pair_add,pair_sub,pull_sum,pull_diff,Pi.add_apply,Pi.sub_apply,
    test C _ (smooth_halfTime C) hf hd,test C _ (smooth_fullTime C) hf hd,test C _ h₀ hf hd]

theorem laws (C : Chart) : Laws C (form C) := by
  have h₀ : ContDiff ℝ ∞ zeroTime := contDiff_const
  apply Laws.ofPolar
  · intro z
    have hi : Periodic initialCoord.map 1 := fun _ ↦ rfl
    have hh : Periodic (finalCoord C).map 1 := C.periodic_clutch
    simp only [form,Pi.add_apply,Pi.sub_apply,polar_periodic C hi (halfTime_periodic C),
      polar_periodic C hi (k := zeroTime) (fun _ ↦ rfl),polar_periodic C hh (fullTime_periodic C),
      polar_periodic C hh (halfTime_periodic C)]
  · intro z hd
    rw [evaluate C ((smooth_sFace 1).differentiable (by simp) _) hd,
      evaluate C ((smooth_seamRight C).differentiable (by simp) _) ((C.clutch _).injective.ne hd)]
    rw [pair_congr C initialCoord (l := zeroTime) (halfTime_top C),
      pair_congr C (finalCoord C) (l := zeroTime) (halfTime_top C),
      pair_congr C initialCoord (halfTime_bottom C),pair_congr C (finalCoord C) (halfTime_bottom C),
      pair_seam C (fullTime_seam C),pair_seam C (k := zeroTime) (l := zeroTime) (fun _ ↦ rfl)]
    abel
  · intro z _ hq _ hu
    have hn : z.2.2.2.2 ≠ 0 := by intro h; simp [h] at hu
    exact ((regular C initialCoord (smooth_halfTime C) hq hn).diff (regular C initialCoord h₀ hq hn)).sum
      ((regular C (finalCoord C) (smooth_fullTime C) hq hn).diff (regular C (finalCoord C) (smooth_halfTime C) hq hn))
  · intro z ha hq hd
    simp only [form,pair_add,pair_sub,pull_sum,pull_diff,Pi.add_apply,Pi.sub_apply,
      symmetric C _ (smooth_halfTime C) (halfTime_flip C) z ha hq hd,symmetric C _ h₀ (fun _ ↦ rfl) z ha hq hd,
      symmetric C _ (smooth_fullTime C) (fullTime_flip C) z ha hq hd]

theorem collision_form (C : Chart) {z : Pairs} (hu : z.2.2.2 ≠ 0) :
    pull CylinderExchange.collisionMap (form C) z =
      ang (applied (frame C)) z - ang (applied (C.frame ∘ Prod.snd)) z := by
  have h₀ : ContDiff ℝ ∞ zeroTime := contDiff_const
  simp only [form,pull_sum,pull_diff,Pi.add_apply,Pi.sub_apply,
    collision C _ (smooth_halfTime C) hu,collision C _ (smooth_fullTime C) hu,collision C _ h₀ hu,frame_zero]
  abel

theorem start (C : Chart) {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    pull (endMap 0) (pairForm (form C)) z = 0 := by
  have h (w : PairChart) : fullTime C (endMap 0 w) = zeroTime (endMap 0 w) := by simp [fullTime,endMap,zeroTime]
  have j (w : PairChart) : halfTime C (endMap 0 w) = zeroTime (endMap 0 w) := by simp [halfTime,h,zeroTime]
  rw [evaluate C (f := endMap 0) ((differentiableAt_const _).prodMk differentiableAt_id) hd,
    pair_congr C initialCoord j,pair_congr C (finalCoord C) h,pair_congr C (finalCoord C) j]
  abel

theorem far (C : Chart) {z : Pairs} (hq : z.2.1 ∈ square) (hd : Good z) (hr : 2 < max ‖z.2.2.1‖ ‖z.2.2.2‖) :
    pairForm (form C) z = 0 := by
  let X₁ (w : Pairs) := frozen C (w.2.1,w.2.2.1)
  let X₂ (w : Pairs) := frozen C (w.2.1,w.2.2.2)
  have h₁ : Continuous X₁ := (smooth_frozen C).continuous.comp (by fun_prop)
  have h₂ : Continuous X₂ := (smooth_frozen C).continuous.comp (by fun_prop)
  have hm : 2 < max ‖X₁ z‖ ‖X₂ z‖ := by
    rcases lt_max_iff.mp hr with h|h
    · apply lt_max_of_lt_left
      simpa [X₁,(frozen_fixed C hq (show 1 < ‖z.2.2.1‖ by linarith)).1] using h
    · apply lt_max_of_lt_right
      simpa [X₂,(frozen_fixed C hq (show 1 < ‖z.2.2.2‖ by linarith)).1] using h
  have hf : fullTime C =ᶠ[𝓝 z] zeroTime := by
    filter_upwards [(h₁.norm.max h₂.norm).continuousAt.eventually_const_lt hm] with w hw
    rcases lt_max_iff.mp hw with h|h
    · simp [fullTime,zeroTime,bump_zero (x := X₁ w) h,X₁] at *
    · simp [fullTime,zeroTime,bump_zero (x := X₂ w) h,X₂] at *
  have hh : halfTime C =ᶠ[𝓝 z] zeroTime := hf.mono fun w hw ↦ by simp [halfTime,hw,zeroTime]
  have he (e : DiskCoordinates ℝ) {k : Pairs → ℝ} (h : k =ᶠ[𝓝 z] zeroTime) :
      ang (pairVector C e k) z = ang (pairVector C e zeroTime) z :=
    (FamilyInterpolation.angular_congr (h.mono fun w hw ↦ by simp only [pairVector,linear,hw])).self_of_nhds
  have h₀ : ContDiff ℝ ∞ zeroTime := contDiff_const
  simp only [form,pair_add,pair_sub,Pi.add_apply,Pi.sub_apply,on_pair C _ (smooth_halfTime C) hd,
    on_pair C _ (smooth_fullTime C) hd,on_pair C _ h₀ hd,he _ hh,he _ hf,sub_self,add_zero]

end
end Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.Mark
