-- Adapted from o003/x0014, 9c5a29f, Submission/Obl/Disk__nontrivialFundamentalGroup/FamilyCollision.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyBoundary

/-! # The collision trace over the homotopy cylinder -/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyCollision

open Set NormedSpace Filter Topology
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderExchange
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyDirections
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyInterpolation
open Submission.Obl.Configuration__existsClutchingPropagator (pull_add pull_eq_of_value joinBump)
open scoped ContDiff unitInterval

noncomputable section

variable {p q : SmoothLoop} (H : ClutchingCylinder.SmoothFamily p q) (u : Propagator (H.slice 0))

def frameVector (z : Pairs) := (H.slice z.1).frame (z.2.1,z.2.2.1) z.2.2.2

theorem smooth_frameVector : ContDiff ℝ ∞ (frameVector H) :=
  (H.smooth_frame.comp (f := fun w : Pairs ↦ (w.1,w.2.1,w.2.2.1)) (by fun_prop)).clm_apply (by fun_prop)

def normalizedCollision (z : PairChart) : PolarChart := (z.1,z.2.1,0,normalize z.2.2)

theorem smooth_normalizedCollision {z : PairChart} (hu : z.2.2 ≠ 0) : ContDiffAt ℝ ∞ normalizedCollision z :=
  contDiffAt_snd.comp z ((smooth_collisionMap (z := (0,z)) hu).comp z (contDiffAt_const.prodMk contDiffAt_id))

theorem cut_collision : cutTime ∘ collisionMap = 0 := by
  have hb : joinBump 0 = 1 := joinBump.one_of_mem_closedBall (by simp [joinBump])
  funext z
  simp [cutTime,collisionMap,chord,hb]

theorem at_collision {k : Pairs → ℝ} {z : Pairs} (hk : ContDiffAt ℝ ∞ k z) (hq : z.2.1 ∈ square)
    (hu : z.2.2.2 ≠ 0) :
    angular (atTime (innerVector H) k (Prod.snd ∘ collisionMap)) z =
      angular (atTime (frameVector H) k Prod.snd) z := by
  let S : Set Pairs := univ ×ˢ (square ×ˢ univ)
  have hz : z ∈ S := ⟨trivial,hq,trivial⟩
  have hi := atTime_smooth (smooth_innerVector H (z := (k z,(collisionMap z).2)) hq.2)
    hk (contDiffAt_snd.comp z (smooth_collisionMap hu))
  have hf := atTime_smooth (smooth_frameVector H).contDiffAt hk (contDiffAt_snd (p := z))
  apply AngularPullback.pull_angular_eq_of_eqOn (s := S)
    ((uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one).prod uniqueDiffOn_univ)) z hz)
    hz (hi.differentiableAt (by simp)) (hf.differentiableAt (by simp))
  · exact inner_ne H (z := (k z,(collisionMap z).2)) hq ((normalize_eq_zero_iff _).not.mpr hu)
  · exact fun h ↦ hu ((SmoothDirections.frame_bijective (H.slice (k z)) hq z.2.2.1).1
      (h.trans ((H.slice (k z)).frame (z.2.1,z.2.2.1)).map_zero.symm))
  · intro w hw
    change normalize (SmoothDirections.directionVector (H.slice (k w)) w.2.1.1 w.2.1.2
      (w.2.2.1 + ((0:ℝ)/2) • normalize w.2.2.2) 0 (normalize w.2.2.2)) = _
    rw [zero_div,zero_smul,add_zero,SmoothDirections.directionVector_collision _ hw.2.1,
      LocalPropagator.normalize_apply_normalize]
    rfl

theorem static_collision {z : Pairs} (hq : z.2.1 ∈ square) (hu : z.2.2.2 ≠ 0) :
    pull (Prod.snd ∘ collisionMap) (CanonicalPolar.canonical u.form) z =
      angular (atTime (frameVector H) 0 Prod.snd) z := by
  let f (y : PairChart) := (H.slice 0).frame (y.1,y.2.1) y.2.2
  have hf : ContDiff ℝ ∞ f := (smooth_frameVector H).comp (contDiff_const.prodMk contDiff_id)
  have hn : CanonicalPolar.normalizePolar ∘ normalizedCollision = normalizedCollision := by
    funext w
    simp [CanonicalPolar.normalizePolar,normalizedCollision,normalize_normalize]
  have hs := smooth_normalizedCollision (z := z.2) hu
  have hv := CanonicalPolar.smooth_normalizePolar (z := normalizedCollision z.2) ((normalize_eq_zero_iff _).not.mpr hu)
  have he : pull normalizedCollision (CanonicalPolar.canonical u.form) z.2 = angular f z.2 := by
    unfold CanonicalPolar.canonical
    rw [AngularPullback.pull_comp _ (hs.differentiableAt (by simp)) (hv.differentiableAt (by simp)),hn]
    exact u.collision z.2 hq hu
  change pull (normalizedCollision ∘ Prod.snd) _ z = _
  rw [← AngularPullback.pull_comp _ differentiableAt_snd (hs.differentiableAt (by simp)),
    pull_eq_of_value Prod.snd he]
  exact AngularPullback.pull_comp _ differentiableAt_snd (hf.differentiable (by simp) _)

theorem collision {z : Pairs} (hq : z.2.1 ∈ square) (hu : z.2.2.2 ≠ 0) :
    pull collisionMap (form H u) z = angular (frameVector H) z := by
  change pull collisionMap (fun w ↦ _ + _) z = _
  rw [pull_add,AngularPullback.pull_comp _ ((smooth_collisionMap hu).differentiableAt (by simp)) differentiableAt_snd,
    static_collision H u hq hu,pull_variation (smooth_collisionMap hu)
      (fun a ↦ smooth_innerVector H (z := (a,(collisionMap z).2)) hq.2) (fun _ ↦ (smooth_outerVector H).contDiffAt)
      contDiffAt_fst smooth_cutTime.contDiffAt contDiffAt_snd,cut_collision]
  change _ + variation _ _ Prod.fst 0 _ z = _
  simp only [variation,Pi.add_apply,Pi.sub_apply,at_collision H (k := Prod.fst) contDiffAt_fst hq hu,
    at_collision H (k := 0) contDiffAt_const hq hu,sub_self,Pi.zero_apply,add_zero]
  change _ = angular (atTime (frameVector H) Prod.fst Prod.snd) z
  abel

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyCollision
