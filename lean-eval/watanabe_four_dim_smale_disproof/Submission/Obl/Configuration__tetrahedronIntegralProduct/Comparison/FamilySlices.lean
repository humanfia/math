-- Adapted from o003/x0014, 9c5a29f, Submission/Obl/Disk__nontrivialFundamentalGroup/FamilySlices.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyCollision

/-!
# Restriction of the interpolated form to each parameter slice

A constant-time pullback commutes with the pair coordinates, collision,
exchange and seam maps. Each such restriction is therefore a propagator
for the corresponding smooth loop.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilySlices

open Set NormedSpace Filter Topology
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderExchange
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyDirections
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyInterpolation
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyCollision
open Submission.Obl.Configuration__existsClutchingPropagator (pull_eq_of_value closed_pull exchange smooth_exchange)
open scoped ContDiff unitInterval

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem insert_smooth (a : ℝ) : ContDiff ℝ ∞ (Prod.mk a : X → ℝ × X) :=
  contDiff_const.prodMk contDiff_id

def sliceForm (a : ℝ) (v : ThreeForm Polars) : ThreeForm PolarChart := pull (Prod.mk a) v

theorem slice_pair (a : ℝ) (v : ThreeForm Polars) {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    interior (sliceForm a v) z = pull (Prod.mk a) (ClutchingCylinder.pairForm v) z :=
  pull_commute v (f := LocalPropagator.polarCoords) (g := Prod.mk a) (j := Prod.mk a) (l := coordinates)
    rfl (LocalPropagator.smooth_polarCoords hd) (insert_smooth a).contDiffAt (insert_smooth a).contDiffAt
    (smooth_coords (z := (a,z)) hd)

variable {p q : SmoothLoop} (H : ClutchingCylinder.SmoothFamily p q) (u : Propagator (H.slice 0)) (a : ℝ)

theorem slice_closed {z : PairChart} (hq : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2) :
    extDeriv (interior (sliceForm a (form H u))) z = 0 := by
  have he : interior (sliceForm a (form H u)) =ᶠ[𝓝 z] pull (Prod.mk a) (ClutchingCylinder.pairForm (form H u)) := by
    filter_upwards [(isOpen_ne_fun (f := fun w : PairChart ↦ w.2.1) (g := fun w ↦ w.2.2)
      (by fun_prop) (by fun_prop)).mem_nhds hd] with w hw
    exact slice_pair a _ hw
  rw [he.extDeriv_eq]
  exact ((FamilyPairs.pair_regular H u (w := (a,z)) hq hd).pullback (insert_smooth a).contDiffAt).2

theorem slice_symmetric {z : PairChart} (hq : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2) :
    pull exchange (interior (sliceForm a (form H u))) z = interior (sliceForm a (form H u)) z := by
  rw [pull_eq_of_value exchange (slice_pair a _ (z := exchange z) hd.symm),slice_pair a _ hd,
    pull_commute _ (w := z) (f := exchange) (g := Prod.mk a) (j := Prod.mk a) (l := exchangePair) rfl
      smooth_exchange.contDiffAt (insert_smooth a).contDiffAt (insert_smooth a).contDiffAt smooth_exchangePair.contDiffAt]
  exact pull_eq_of_value _ (FamilyPairs.symmetric H u (w := (a,z)) hq hd)

theorem slice_collision {z : PairChart} (hq : z.1 ∈ square) (hu : z.2.2 ≠ 0) :
    pull normalizedCollision (sliceForm a (form H u)) z =
      pull (fun y : PairChart ↦ (H.slice a).frame (y.1,y.2.1) y.2.2) DiskAngular.normalizedAngular z := by
  change pull normalizedCollision (pull (Prod.mk a) _) z = _
  rw [pull_commute _ (w := z) (f := normalizedCollision) (g := Prod.mk a) (j := Prod.mk a) (l := collisionMap)
    rfl (smooth_normalizedCollision hu) (insert_smooth a).contDiffAt (insert_smooth a).contDiffAt
      (smooth_collisionMap (z := (a,z)) hu),
    pull_eq_of_value (Prod.mk a) (collision H u (z := (a,z)) hq hu)]
  exact AngularPullback.pull_comp _ ((insert_smooth a).differentiable (by simp) _) ((smooth_frameVector H).differentiable (by simp) _)

theorem slice_exterior : ∃ R > (1:ℝ), ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
    R < max ‖z.2.1‖ ‖z.2.2‖ →
      interior (sliceForm a (form H u)) z = pull (exteriorDifference (H.slice a)) DiskAngular.normalizedAngular z := by
  obtain ⟨R,hR,h⟩ := FamilyBoundary.exterior H u
  refine ⟨R,hR,?_⟩
  intro z hq hd hmax
  rw [slice_pair a _ hd,pull_eq_of_value (Prod.mk a) (h (a,z) hq hd hmax)]
  exact AngularPullback.pull_comp _ ((insert_smooth a).differentiable (by simp) _) ((smooth_outerPair H).differentiable (by simp) _)

theorem smooth_sideMotion (i : Fin 4) : ContDiff ℝ ∞ (FamilyBoundary.sideMotion H i) := by
  by_cases hi : i = 1
  · subst i
    exact H.smooth_motion
  · have he : FamilyBoundary.sideMotion H i = fun z : ℝ × ℝ × E ↦ z.2.2 := by
      funext z
      simp [FamilyBoundary.sideMotion,ExteriorModel.sideMotion,hi]
    rw [he]
    fun_prop

def sideDifference (i : Fin 4) (z : FamilyBoundary.SideDomain) :=
  FamilyBoundary.sideMotion H i (z.1,z.2.1,z.2.2.2) - FamilyBoundary.sideMotion H i (z.1,z.2.1,z.2.2.1)

theorem smooth_sideDifference (i : Fin 4) : ContDiff ℝ ∞ (sideDifference H i) := by
  have h := smooth_sideMotion H i
  unfold sideDifference
  fun_prop

theorem slice_side (i : Fin 4) : SideTrace (sliceForm a (form H u)) (ExteriorModel.sideCurve i)
    (ExteriorModel.sideMotion (H.slice a) i) := by
  intro z ht hd
  change pull (PairFormRegion.side i) _ z = _
  rw [pull_eq_of_value (PairFormRegion.side i) (slice_pair a _ (z := PairFormRegion.side i z) hd),
    pull_commute _ (w := z) (f := PairFormRegion.side i) (g := Prod.mk a) (j := Prod.mk a) (l := sideMap i)
      rfl (PairPrimitives.smooth_side i).contDiffAt (insert_smooth a).contDiffAt (insert_smooth a).contDiffAt
      (smooth_sideMap i).contDiffAt]
  have trace : pull (sideMap i) (ClutchingCylinder.pairForm (form H u)) (a,z) =
      angular (sideDifference H i) (a,z) := FamilyBoundary.side_value H u i (z := (a,z)) ht hd
  rw [pull_eq_of_value (Prod.mk a) trace]
  exact AngularPullback.pull_comp _ ((insert_smooth a).differentiable (by simp) _) ((smooth_sideDifference H i).differentiable (by simp) _)

/-- Restrict the closed family form to any time, retaining every normalization. -/
def propagator : Propagator (H.slice a) where
  form := sliceForm a (form H u)
  smooth := by
    intro z hq hr hu
    have hz : CanonicalPolar.Valid z := ⟨hq,hr,norm_ne_zero_iff.mp (hu ▸ one_ne_zero)⟩
    exact ((regular_form H u (z := (a,z)) hz).pullback (insert_smooth a).contDiffAt).1
  closed := fun _ hq hd ↦ slice_closed H u a hq hd
  symmetric := fun _ hq hd ↦ slice_symmetric H u a hq hd
  collision := fun _ hq hu ↦ slice_collision H u a hq hu
  exterior := slice_exterior H u a
  bottom := slice_side H u a 0
  top := slice_side H u a 1
  left := slice_side H u a 2
  right := slice_side H u a 3

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilySlices
