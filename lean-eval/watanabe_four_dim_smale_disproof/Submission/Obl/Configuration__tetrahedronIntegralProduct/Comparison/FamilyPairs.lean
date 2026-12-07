-- Adapted from o003/x0014, a774fa4, Submission/Obl/Disk__nontrivialFundamentalGroup/FamilyPairs.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyInterpolation

/-!
# Pair restrictions of the homotopy interpolation

The formula applies after any differentiable test map into the space of
distinct pairs. Exchange symmetry, the exterior prescription and the seam
values can therefore be checked on angular directions.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyPairs

open Set NormedSpace Filter Topology
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderExchange
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyDirections
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyInterpolation
open Submission.Obl.Configuration__existsClutchingPropagator (pull_add pull_eq_of_value exchange joinBump)
open scoped ContDiff unitInterval

noncomputable section

variable {p q : SmoothLoop} (H : ClutchingCylinder.SmoothFamily p q) (u : Propagator (H.slice 0))

def innerPair (w : Pairs) := LocalPropagator.pairVector (H.slice w.1) w.2

theorem smooth_innerPair {w : Pairs} (ht : w.2.1.2 ∈ Icc 0 1) (hd : w.2.2.1 ≠ w.2.2.2) :
    ContDiffAt ℝ ∞ (innerPair H) w :=
  (smooth_innerVector H (z := coordinates w) ht).comp w (smooth_coords hd)

theorem pair_regular {w : Pairs} (hq : w.2.1 ∈ square) (hd : w.2.2.1 ≠ w.2.2.2) :
    Regular (ClutchingCylinder.pairForm (form H u)) w :=
  (regular_form H u (z := coordinates w) (coords_valid hq hd)).pullback (smooth_coords hd)

theorem pair_formula {w : Pairs} (hq : w.2.1 ∈ square) (hd : w.2.2.1 ≠ w.2.2.2) :
    ClutchingCylinder.pairForm (form H u) w =
    (pull Prod.snd (interior u.form) + variation (innerPair H) (outerPair H) Prod.fst pairCut Prod.snd : ThreeForm Pairs) w := by
  change pull coordinates (fun z ↦ _ + _) w = _
  rw [pull_add,pull_commute _ (w := w) (f := coordinates) (g := Prod.snd)
    (j := Prod.snd) (l := LocalPropagator.polarCoords) rfl
    (smooth_coords hd) contDiffAt_snd contDiffAt_snd (LocalPropagator.smooth_polarCoords hd),
    show pull Prod.snd (pull LocalPropagator.polarCoords (CanonicalPolar.canonical u.form)) w =
       pull Prod.snd (interior u.form) w from pull_eq_of_value Prod.snd (CanonicalPolar.interior_canonical u.form hd),
    pull_variation (smooth_coords hd) (fun a ↦ smooth_innerVector H (z := (a,(coordinates w).2)) hq.2)
      (fun _ ↦ (smooth_outerVector H).contDiffAt) contDiffAt_fst smooth_cutTime.contDiffAt contDiffAt_snd,
    cut_coordinates]
  have he (k : Pairs → ℝ) : atTime (outerVector H) k (Prod.snd ∘ coordinates) =
      atTime (outerPair H) k Prod.snd := by
    funext x
    change outerPair H (k x,realize (LocalPropagator.polarCoords x.2)) = _
    rw [realize_coords]
    rfl
  simp only [variation,he]
  rfl

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem pair_test {j : X → Pairs} {x : X} (hj : ContDiffAt ℝ ∞ j x)
    (hq : (j x).2.1 ∈ square) (hd : (j x).2.2.1 ≠ (j x).2.2.2) :
    pull j (ClutchingCylinder.pairForm (form H u)) x =
      pull (Prod.snd ∘ j) (interior u.form) x +
      variation (innerPair H) (outerPair H) (Prod.fst ∘ j) (pairCut ∘ j) (Prod.snd ∘ j) x := by
  rw [pull_eq_of_value j (pair_formula H u hq hd)]
  change pull j (fun w ↦ _ + _) x = _
  rw [pull_add,
    AngularPullback.pull_comp _ (hj.differentiableAt (by simp)) differentiableAt_snd,
    pull_variation hj (fun a ↦ smooth_innerPair H (w := (a,(j x).2)) hq.2 hd)
      (fun _ ↦ (smooth_outerPair H).contDiffAt) contDiffAt_fst smooth_pairCut.contDiffAt contDiffAt_snd]

theorem ext_zero : DiskAngular.normalizedAngular 0 = 0 := by
  ext v
  simp [DiskAngular.normalizedAngular,DiskAngular.angular]

theorem angular_neg (v : X → E) (x : X) : angular (fun w ↦ -v w) x = angular v x := by
  by_cases h : v x = 0
  · simp [angular,pull,h,ext_zero]
    ext1
    rfl
  · exact AngularPullback.pull_angular_neg h

theorem pairCut_exchange : pairCut ∘ exchangePair = pairCut := by
  funext w
  change w.1 * (1-joinBump (w.2.2.1-w.2.2.2)) = w.1 * (1-joinBump (w.2.2.2-w.2.2.1))
  rw [← neg_sub w.2.2.2 w.2.2.1,joinBump.neg]

theorem symmetric {w : Pairs} (hq : w.2.1 ∈ square) (hd : w.2.2.1 ≠ w.2.2.2) :
    pull exchangePair (ClutchingCylinder.pairForm (form H u)) w = ClutchingCylinder.pairForm (form H u) w := by
  rw [pair_test H u smooth_exchangePair.contDiffAt (x := w) (by exact hq) (by exact hd.symm),
    pair_formula H u hq hd,pairCut_exchange]
  have hbase : pull (Prod.snd ∘ exchangePair) (interior u.form) w = pull Prod.snd (interior u.form) w := by
    change pull (exchange ∘ Prod.snd) _ w = _
    rw [← AngularPullback.pull_comp _ differentiableAt_snd
      (Submission.Obl.Configuration__existsClutchingPropagator.smooth_exchange.differentiable (by simp) _)]
    exact pull_eq_of_value _ (u.symmetric w.2 hq hd)
  have hi (k : Pairs → ℝ) : atTime (innerPair H) k (Prod.snd ∘ exchangePair) =
      fun y ↦ -atTime (innerPair H) k Prod.snd y := funext fun y ↦ LocalPropagator.pairVector_swap (H.slice (k y)) y.2
  have he (k : Pairs → ℝ) : atTime (outerPair H) k (Prod.snd ∘ exchangePair) =
      fun y ↦ -atTime (outerPair H) k Prod.snd y := by
    funext y
    simp [atTime,outerPair,exteriorDifference,exchangePair,exchange]
  simp only [hbase,variation,hi,he,angular_neg,Pi.add_apply,Pi.sub_apply]
  rfl

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyPairs
