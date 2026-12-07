-- Adapted from o003/x0014, ef1cc5c, Submission/Obl/Disk__nontrivialFundamentalGroup/FamilyDirections.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderExchange

/-!
# Angular directions over an arbitrary smooth family

Both the corrected secant and the exterior chord are smooth jointly in the
homotopy parameter. The pointwise radial identities on the four clutching
sides hold even when the family time varies with the pair configuration.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyDirections

open Set Filter Topology NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderExchange (Polars Pairs coordinates)
open scoped ContDiff unitInterval

noncomputable section

variable {p q : SmoothLoop} (H : ClutchingCylinder.SmoothFamily p q)

def innerVector (z : Polars) : E := LocalPropagator.polarVector (H.slice z.1) z.2

def outerPair (z : Pairs) : E := exteriorDifference (H.slice z.1) z.2

def realize (z : PolarChart) : PairChart := (z.1,z.2.1,z.2.1 + z.2.2.1 • z.2.2.2)

def outerVector (z : Polars) : E := outerPair H (z.1,realize z.2)

theorem smooth_realize : ContDiff ℝ ∞ realize := by unfold realize; fun_prop

theorem realize_coords (z : PairChart) : realize (LocalPropagator.polarCoords z) = z := by
  simp [realize,LocalPropagator.polarCoords,norm_smul_normalize]

theorem smooth_outerPair : ContDiff ℝ ∞ (outerPair H) := by
  let m (w : ℝ × ℝ × E) := (H.slice w.1).motion w.2
  have hm : ContDiff ℝ ∞ m := H.smooth_motion
  change ContDiff ℝ ∞ (fun z : Pairs ↦
    (z.2.2.2 + z.2.1.1 • (m (z.1,z.2.1.2,z.2.2.2)-z.2.2.2)) -
    (z.2.2.1 + z.2.1.1 • (m (z.1,z.2.1.2,z.2.2.1)-z.2.2.1)))
  fun_prop

theorem smooth_outerVector : ContDiff ℝ ∞ (outerVector H) :=
  (smooth_outerPair H).comp (contDiff_fst.prodMk (smooth_realize.comp contDiff_snd))

theorem smooth_innerVector {z : Polars} (ht : z.2.1.2 ∈ Icc 0 1) : ContDiffAt ℝ ∞ (innerVector H) z := by
  let f (k : ℝ × ℝ) (x : E) := (H.slice k.1).motion (k.2,x)
  have hf : ContDiff ℝ ∞ f.uncurry :=
    H.smooth_motion.comp (by fun_prop : ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × E ↦ (w.1.1,w.1.2,w.2)))
  let par (w : Polars) : ℝ × ℝ := (w.1,w.2.1.2)
  let m (w : Polars) := w.2.2.1 + (w.2.2.2.1 / 2) • w.2.2.2.2
  let r (w : Polars) := w.2.1.1 * w.2.2.2.1
  let u (w : Polars) := w.2.2.2.2
  have hp : ContDiff ℝ ∞ par := by unfold par; fun_prop
  have hm : ContDiff ℝ ∞ m := by unfold m; fun_prop
  have hr : ContDiff ℝ ∞ r := by unfold r; fun_prop
  have hu : ContDiff ℝ ∞ u := by unfold u; fun_prop
  have hsec := (PairCollision.contDiff_secant hf).comp (f := fun w : Polars ↦
    (par w,m w - (r w/2) • u w,r w,u w)) (by fun_prop)
  have hD : ContDiff ℝ ∞ (fun w : Polars ↦ fderiv ℝ (f (par w)) (m w)) := by
    apply ContDiff.fderiv (f := fun w : Polars ↦ f (par w)) (m := ∞)
    · exact hf.comp ((hp.comp contDiff_fst).prodMk contDiff_snd)
    · exact hm
    · simp
  have hI := (SmoothDirections.spatial_invertible (H.slice z.1) ht (m z)).contDiffAt_map_inverse (n := ∞)
  have hD' : ContDiffAt ℝ ∞ (fun w : Polars ↦ (fderiv ℝ (f (par w)) (m w)).inverse) z :=
    ContDiffAt.comp (g := ContinuousLinearMap.inverse) (f := fun w : Polars ↦ fderiv ℝ (f (par w)) (m w)) z hI hD.contDiffAt
  have hframe := H.smooth_frame.comp (f := fun w : Polars ↦ (w.1,w.2.1,m w)) (by fun_prop)
  exact hframe.contDiffAt.clm_apply (hD'.clm_apply hsec.contDiffAt)

theorem inner_ne {z : Polars} (hq : z.2.1 ∈ square) (hu : z.2.2.2.2 ≠ 0) :
    innerVector H z ≠ 0 := LocalPropagator.polarVector_ne_zero (H.slice z.1) hq hu

theorem outer_ne {z : Polars} (hq : z.2.1 ∈ square) (hd : 4 < ‖z.2.2.2.1 • z.2.2.2.2‖) :
    outerVector H z ≠ 0 :=
  ExteriorModel.exterior_ne (H.slice z.1) hq (by simpa [realize,ExteriorModel.length] using hd)

theorem smooth_collisionMap {z : Pairs} (hu : z.2.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ CylinderExchange.collisionMap z := by
  have hn := (AngularPullback.smooth_normalize hu).comp z (f := fun w : Pairs ↦ w.2.2.2) (by fun_prop)
  unfold CylinderExchange.collisionMap
  fun_prop

theorem side_direction (l : SmoothLoop) (i : Fin 4) (t : I) (x y : E) :
    normalize (LocalPropagator.pairVector l (PairFormRegion.side i (t,x,y))) =
      normalize (exteriorDifference l (PairFormRegion.side i (t,x,y))) := by
  have he := congrFun (ExteriorModel.exterior_side l i) (t,x,y)
  rw [Function.comp_apply] at he
  rw [he]
  fin_cases i
  · change normalize (LocalPropagator.pairVector l ((0,t),x,y)) = normalize (y-x)
    simp only [LocalPropagator.pairVector_eq,SmoothDirections.directionVector_bottom,normalize_normalize]
  · exact LocalPropagator.normalize_top l t x y
  · change normalize (LocalPropagator.pairVector l ((t,0),x,y)) = normalize (y-x)
    rw [LocalPropagator.pairVector_eq]
    exact (congrArg NormedSpace.normalize (SmoothDirections.directionVector_ends l t 0 (Or.inl rfl) _ _ _)).trans (normalize_normalize _)
  · change normalize (LocalPropagator.pairVector l ((t,1),x,y)) = normalize (y-x)
    rw [LocalPropagator.pairVector_eq]
    exact (congrArg NormedSpace.normalize (SmoothDirections.directionVector_ends l t 1 (Or.inr rfl) _ _ _)).trans (normalize_normalize _)

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyDirections
