import Submission.Obl.Configuration__poweredAngularComparison.FacePin

namespace Submission.Obl.Configuration__poweredAngularComparison.GapSector

open Set Filter Topology NormedSpace
open Submission.Lib TetrahedronIntegral AngularPairBoundary DiskGraphCalculus CubicalGraphStokes
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff

noncomputable section

def upperPair (O : Order) (k : Fin 16) (i j : Fin 4) (z : Z) : MovingPair :=
  (pinnedTime k z,pinnedBase k z,upperVertex O k i z,upperVertex O k j z)

def polarCollisionArg (O : Order) (k : Fin 16) (i j : Fin 4) (z : Z) : MovingPair :=
  (pinnedTime k z,pinnedBase k z,upperVertex O k i z,unitVector O i.succ j.succ (scales (pin k z)))

def framedLower (p : SmoothLoop) (O : Order) (k : Fin 16) (i j : Fin 4) (z : Z) :=
  p.frame (pinnedBase k z,upperVertex O k i z) (lowerVertex O k j z - lowerVertex O k i z)

theorem smooth_upperPair (O : Order) {k : Fin 16} {z : Z} (hs : Simple k (scales z)) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (upperPair O k i j) z :=
  (smooth_clock.comp (smooth_pin k)).contDiffAt.prodMk ((smooth_base.comp (smooth_pin k)).contDiffAt.prodMk
    ((smooth_upperVertex O hs i).prodMk (smooth_upperVertex O hs j)))

theorem smooth_collisionArg (O : Order) {k : Fin 16} {z : Z} (hs : Simple k (scales z)) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (polarCollisionArg O k i j) z :=
  (smooth_clock.comp (smooth_pin k)).contDiffAt.prodMk ((smooth_base.comp (smooth_pin k)).contDiffAt.prodMk
    ((smooth_upperVertex O hs i).prodMk ((smooth_unitVector O i.succ j.succ).comp (smooth_scales.comp (smooth_pin k))).contDiffAt))

theorem smooth_collisionLift {y : MovingPair} (hn : y.2.2.2 ≠ 0) : ContDiffAt ℝ ∞ collisionLift y := by
  have hv := (smooth_normalize hn).comp (f := fun x : MovingPair ↦ x.2.2.2) y (by fun_prop)
  unfold collisionLift
  fun_prop

theorem smooth_frameDirection (p : SmoothLoop) : ContDiff ℝ ∞ (frameDirection p) :=
  (p.smooth_frame.comp (by fun_prop : ContDiff ℝ ∞ (fun y : MovingPair ↦ (y.2.1,y.2.2.1)))).clm_apply (by fun_prop)

variable {p : SmoothLoop} {A : ThreeForm (ℝ × PolarChart)} {K : ThreeForm (ℝ × E)} {O : Order}
    (F : EdgeExtensions O A)

private theorem finite_pinned (H : SmoothExterior p A K) {k : Fin 16} {z : Z} (hz : z ∈ closedBox 3)
    (hs : Simple k (scales z)) (hk : k.val < (O.rank none).val) (e : Fin 6) :
    pull (pin k) (F.edge e) z = pull (polarSector O (edgeLeft e).succ (edgeRight e).succ ∘ pin k) A z := by
  have hp (i : Fin 5) : ¬pole O i z := fun h ↦ (not_le.mpr hk) ((denominator_face O hs 0 i).mp h).1
  have hn := source_ne_target (.inl e)
  have hsm := smooth_polarSector O hn hz (hp _) (hp _)
  have he : F.edge e (pin k z) = pull (polarSector O (edgeLeft e).succ (edgeRight e).succ) A (pin k z) := by
    rw [pin_fixed hs.1]
    exact F.finite H hz e (hp _) (hp _)
  rw [pull_eq_of_value (pin k) he]
  apply pull_compose _ ((smooth_pin k).differentiable (by simp) _)
  rw [pin_fixed hs.1]
  exact hsm.differentiableAt (by simp)

theorem finite_outer_edge (H : SmoothExterior p A K) {k : Fin 16} {z : Z} (hz : z ∈ closedBox 3)
    (hs : Simple k (scales z)) (hk : k.val < (O.rank none).val) (e : Fin 6)
    (he : ¬small O k (edgeLeft e).succ (edgeRight e).succ) :
    pull (pin k) (F.edge e) z = pull (upperPair O k (edgeLeft e) (edgeRight e)) (ClutchingCylinder.pairForm A) z := by
  let i := edgeLeft e
  let j := edgeRight e
  have hn : i ≠ j := fun h ↦ source_ne_target (Sum.inl e) (congrArg Fin.succ h)
  have hne := (upperVertex_ne O hn he hs).symm
  rw [finite_pinned F H hz hs hk e]
  change _ = pull (upperPair O k i j) (pull pairLift A) z
  rw [pull_compose _ ((smooth_upperPair O hs i j).differentiableAt (by simp))
    ((smooth_pairLift (y := upperPair O k i j z) hne).differentiableAt (by simp))]
  apply pull_germ
  filter_upwards [simple_near hs] with y hy
  dsimp only [Function.comp_apply,polarSector,upperPair,upperVertex,pinnedTime,pinnedBase,pairLift,pairPolar]
  rw [finite_rationalPoint O hy hk,highPos_sub O hy he,norm_smul,Real.norm_eq_abs,abs_of_pos (cutScale_pos O hy _ _),
    normalize_smul_of_pos (cutScale_pos O hy _ _),radius,level_cutScale O hy (Or.inl ⟨hk,he⟩)]

theorem finite_inner_edge (H : Traces p A K) {k : Fin 16} {z : Z} (hz : z ∈ closedBox 3)
    (hs : Simple k (scales z)) (hk : k.val < (O.rank none).val) (e : Fin 6)
    (he : small O k (edgeLeft e).succ (edgeRight e).succ) :
    pull (pin k) (F.edge e) z = angular K (pinnedTime k) (framedLower p O k (edgeLeft e) (edgeRight e)) z := by
  let i := edgeLeft e
  let j := edgeRight e
  let f := polarCollisionArg O k i j
  have hf := (smooth_collisionArg O hs i j).differentiableAt (by simp)
  have hv : (f z).2.2.2 ≠ 0 := by
    change unitVector O i.succ j.succ (scales (pin k z)) ≠ 0
    rw [pin_fixed hs.1]
    exact unitVector_ne O (source_ne_target (.inl e)) (simple_nonneg hs)
  have hb : (f z).2.1 ∈ square := by
    change base (pin k z) ∈ square
    rw [pin_fixed hs.1]
    exact base_mem hz
  have ht : (f z).1 ∈ Icc 0 1 := by
    change clock (pin k z) ∈ Icc 0 1
    rw [pin_fixed hs.1]
    exact (closedBox_mem hz).1 0
  have hmap : polarSector O i.succ j.succ ∘ pin k =ᶠ[𝓝 z] collisionLift ∘ f := by
    filter_upwards [simple_near hs] with y hy
    dsimp only [Function.comp_apply,polarSector,collisionLift,f,polarCollisionArg,pinnedTime,pinnedBase,upperVertex]
    rw [finite_rationalPoint O hy hk,small_radius_zero O hy hk he]
  have hcoll : pull collisionLift A (f z) = angular K Prod.fst (frameDirection p) (f z) := H.collision _ ht hb hv
  have hnon : frameDirection p (f z) ≠ 0 := fun hh ↦ hv (frame_injective p hb _ (hh.trans (map_zero _).symm))
  rw [finite_pinned F H.toSmoothExterior hz hs hk e,pull_germ hmap A,
    ← pull_compose _ hf ((smooth_collisionLift hv).differentiableAt (by simp)),pull_eq_of_value f hcoll,
    pull_movingAngle K hf contDiffAt_fst (smooth_frameDirection p).contDiffAt hnon]
  apply movingAngle_eq
  filter_upwards [simple_near hs] with y hy
  change NormedSpace.normalize (p.frame (pinnedBase k y,upperVertex O k i y) (unitVector O i.succ j.succ (scales (pin k y)))) =
    NormedSpace.normalize (p.frame _ (lowPos O k j.succ (scales (pin k y)) - lowPos O k i.succ (scales (pin k y))))
  rw [lowPos_sub O hy he,map_smul,normalize_smul_of_pos (cutScale_pos O hy _ _)]

end
end Submission.Obl.Configuration__poweredAngularComparison.GapSector
