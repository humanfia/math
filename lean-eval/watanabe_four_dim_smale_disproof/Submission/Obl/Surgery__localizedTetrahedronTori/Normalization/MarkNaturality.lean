-- Adapted from LOT o069/x0162, 9ead201, Submission/Obl/Surgery__normalizeFramedTorusPeriod/MarkNaturality.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.MarkVector

namespace Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.Mark

open Submission.Lib TetrahedronIntegral FramedTorusCharts ClutchingCylinder
open Surgery__cutTorusClutchingPeriod Surgery__cutTorusClutchingPeriod.Panels
open Configuration__tetrahedronIntegralProduct.Comparison
open Set Function
open scoped ContDiff Manifold

noncomputable section

theorem fullTime_periodic (C : Chart) (w : Pairs) : fullTime C (tShift w) = fullTime C w := by
  simp only [fullTime,tShift,frozen,C.periodic_clutch w.2.1.2]
theorem halfTime_periodic (C : Chart) (w : Pairs) : halfTime C (tShift w) = halfTime C w := by
  simp only [halfTime,fullTime_periodic]; rfl

theorem polar_periodic (C : Chart) {e : DiskCoordinates ℝ} (he : Periodic e.map 1)
    {k : Pairs → ℝ} (hk : ∀ w, k (tShift w) = k w) (z : Polars) :
    angular C e k (tShift z) = angular C e k z := by
  apply periodic_pull (polarVector C e k) _ DiskAngular.normalizedAngular
  intro w
  have h (z : Pairs) : linear C e k (tShift z) = linear C e k z := by
    unfold linear
    rw [hk]
    simp only [center,back,mid,tShift,he z.2.1.2,adjusted_periodic]
  change linear C e k (tShift (realize w)) (sec e (tShift w)) = linear C e k (realize w) (sec e w)
  rw [h]
  simp only [sec,tShift,he w.2.1.2]

theorem fullTime_flip (C : Chart) (w : Pairs) : fullTime C (flip w) = fullTime C w := by
  unfold fullTime; congr 1; exact mul_comm _ _
theorem halfTime_flip (C : Chart) (w : Pairs) : halfTime C (flip w) = halfTime C w := by
  rw [halfTime,fullTime_flip]; rfl

theorem pair_neg (C : Chart) (e : DiskCoordinates ℝ) {k : Pairs → ℝ} (hk : ∀ w, k (flip w) = k w) :
    pairVector C e k ∘ flip = fun w ↦ -pairVector C e k w := by
  funext w
  have hm : mid e (flip w) = mid e w := midpoint_comm _ _
  have hL : linear C e k (flip w) = linear C e k w := by simp only [linear,center,back,hm,hk]; rfl
  have hd : diff e (flip w) = -diff e w := (neg_sub _ _).symm
  simp only [comp_apply,pairVector,hL,hd,map_neg]
theorem symmetric (C : Chart) (e : DiskCoordinates ℝ) {k : Pairs → ℝ} (hk : ContDiff ℝ ∞ k)
    (hs : ∀ w, k (flip w) = k w) : PairFormSymmetric (angular C e k) := by
  intro z _ _ hd
  change pull flip _ _ = _
  rw [test C e hk (CylinderExchange.smooth_exchangePair.differentiable (by simp) _) hd.symm,
    on_pair C e hk hd,pair_neg C e hs,ang_neg]

theorem fullTime_seam (C : Chart) (z : PairChart) : fullTime C (sFace 1 z) = fullTime C (seamRight C z) := by
  simp [fullTime,sFace,seamRight,seamMap,pairMap,liftBase,Face.base,frozen]
theorem halfTime_top (C : Chart) (z : PairChart) : halfTime C (sFace 1 z) = 0 := by
  simp [halfTime,sFace,liftBase,Face.base]
theorem halfTime_bottom (C : Chart) (z : PairChart) : halfTime C (seamRight C z) = fullTime C (seamRight C z) := by
  simp [halfTime,seamRight,sFace,seamMap,pairMap,liftBase,Face.base]

theorem back_initial (z : Pairs) : back initialCoord z = ContinuousLinearMap.id ℝ E := by
  unfold back
  rw [DiskCoordinates.d_coe]
  exact fderiv_id

theorem pair_seam (C : Chart) {k l : Pairs → ℝ} (hk : ∀ z, k (sFace 1 z) = l (seamRight C z)) :
    pairVector C (finalCoord C) k ∘ sFace 1 = pairVector C initialCoord l ∘ seamRight C := by
  funext z
  let t := z.1.2
  let d := C.clutch t z.2.2 - C.clutch t z.2.1
  let m := midpoint ℝ (C.clutch t z.2.1) (C.clutch t z.2.2)
  change adjusted C (k (sFace 1 z),(1,t),(C.clutch t).symm m) (back (finalCoord C) (sFace 1 z) d) =
    adjusted C (l (seamRight C z),(0,t),m) (back initialCoord (seamRight C z) d)
  rw [back_initial,ContinuousLinearMap.id_apply,hk,adjusted_seam]
  simp only [Diffeomorph.apply_symm_apply,ContinuousLinearMap.comp_apply]
  exact congrArg _ (forward_back (C.clutch t) m d)

theorem pair_congr {X : Type*} (C : Chart) (e : DiskCoordinates ℝ) {k l : Pairs → ℝ} {f : X → Pairs}
    (h : ∀ x, k (f x) = l (f x)) : pairVector C e k ∘ f = pairVector C e l ∘ f := by
  funext x; simp only [comp_apply,pairVector,linear,h]

end
end Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.Mark
