-- Adapted from o003/x0014, 9c5a29f, Submission/Obl/Disk__nontrivialFundamentalGroup/FamilyBoundary.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyPairs

/-!
# Exterior and seam values of the homotopy interpolation

On a seam the normalized local and exterior directions agree for every
homotopy time. The same equality holds for short chords wholly outside
the disk. Both observations apply to a time depending on the test point.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyBoundary

open Set NormedSpace Filter Topology
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderExchange
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyDirections
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyInterpolation
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyPairs
open Submission.Obl.Configuration__existsClutchingPropagator (pull_eq_of_value)
open scoped ContDiff unitInterval

noncomputable section

variable {p q : SmoothLoop} (H : ClutchingCylinder.SmoothFamily p q) (u : Propagator (H.slice 0))

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem agree_directions {f : X → PairChart} {k : X → ℝ} {x : X} {S : Set X}
    (hx : x ∈ S) (hs : UniqueDiffWithinAt ℝ S x) (hk : ContDiffAt ℝ ∞ k x) (hf : ContDiffAt ℝ ∞ f x)
    (hq : (f x).1 ∈ square) (hd : (f x).2.1 ≠ (f x).2.2)
    (he : ∀ y ∈ S, ∀ l : SmoothLoop, normalize (LocalPropagator.pairVector l (f y)) = normalize (exteriorDifference l (f y))) :
    angular (atTime (innerPair H) k f) x = angular (atTime (outerPair H) k f) x := by
  have hi := atTime_smooth (smooth_innerPair H (w := (k x,f x)) hq.2 hd) hk hf
  have ho := atTime_smooth (smooth_outerPair H (p := p) (q := q)).contDiffAt hk hf
  have hn := LocalPropagator.pairVector_ne_zero (H.slice (k x)) hq hd
  apply AngularPullback.pull_angular_eq_of_eqOn hs hx (hi.differentiableAt (by simp))
    (ho.differentiableAt (by simp)) hn
  · intro h
    exact hn ((normalize_eq_zero_iff _).mp ((he x hx (H.slice (k x))).trans ((normalize_eq_zero_iff _).mpr h)))
  · intro y hy
    exact he y hy (H.slice (k y))

abbrev SideDomain := ℝ × ℝ × E × E

def onSide (i : Fin 4) : SideDomain → PairChart := Prod.snd ∘ sideMap i

theorem smooth_onSide (i : Fin 4) : ContDiff ℝ ∞ (onSide i) := contDiff_snd.comp (smooth_sideMap i)

theorem at_side (i : Fin 4) {k : SideDomain → ℝ} {z : SideDomain} (hk : ContDiffAt ℝ ∞ k z)
    (ht : z.2.1 ∈ Icc 0 1) (hd : z.2.2.1 ≠ z.2.2.2) :
    angular (atTime (innerPair H) k (onSide i)) z = angular (atTime (outerPair H) k (onSide i)) z := by
  let S : Set SideDomain := univ ×ˢ (Icc 0 1 ×ˢ univ)
  have hz : z ∈ S := ⟨trivial,ht,trivial⟩
  apply agree_directions H hz ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ)) z hz)
    hk (smooth_onSide i).contDiffAt (CanonicalPolar.side_mem i ht) hd
  intro y hy l
  exact side_direction l i ⟨y.2.1,hy.2.1⟩ _ _

theorem static_side (i : Fin 4) {z : SideDomain} (ht : z.2.1 ∈ Icc 0 1) (hd : z.2.2.1 ≠ z.2.2.2) :
    pull (onSide i) (interior u.form) z = angular (atTime (outerPair H) 0 (onSide i)) z := by
  let l := H.slice 0
  let d := exteriorDifference l ∘ PairFormRegion.side i
  have hd' : ContDiff ℝ ∞ d := (ExteriorModel.smooth_exteriorDifference l).comp (PairPrimitives.smooth_side i)
  have h0 : pull (PairFormRegion.side i) (interior u.form) z.2 = angular d z.2 := by
    change _ = pull (exteriorDifference l ∘ PairFormRegion.side i) _ z.2
    rw [ExteriorModel.exterior_side]
    exact CanonicalPolar.given_side u i z.2 ht hd
  change pull (PairFormRegion.side i ∘ Prod.snd) _ z = _
  rw [← AngularPullback.pull_comp _ differentiableAt_snd ((PairPrimitives.smooth_side i).differentiable (by simp) _),
    pull_eq_of_value Prod.snd h0]
  exact AngularPullback.pull_comp _ differentiableAt_snd (hd'.differentiable (by simp) _)

def sideMotion (i : Fin 4) (z : ℝ × ℝ × E) := ExteriorModel.sideMotion (H.slice z.1) i z.2

theorem side_value (i : Fin 4) {z : SideDomain} (ht : z.2.1 ∈ Icc 0 1) (hd : z.2.2.1 ≠ z.2.2.2) :
    pull (sideMap i) (ClutchingCylinder.pairForm (form H u)) z =
    pull (fun y : SideDomain ↦ sideMotion H i (y.1,y.2.1,y.2.2.2) - sideMotion H i (y.1,y.2.1,y.2.2.1))
      DiskAngular.normalizedAngular z := by
  rw [pair_test H u (smooth_sideMap i).contDiffAt (CanonicalPolar.side_mem i ht) hd]
  change pull (onSide i) _ z + variation _ _ Prod.fst (pairCut ∘ sideMap i) (onSide i) z = _
  have h := at_side H i (z := z) (k := Prod.fst) contDiffAt_fst ht hd
  have hk := at_side H i (z := z) (smooth_pairCut.comp (smooth_sideMap i)).contDiffAt ht hd
  simp only [variation,Pi.add_apply,Pi.sub_apply,static_side H u i ht hd,h,hk]
  have he : atTime (outerPair H) Prod.fst (onSide i) =
      fun y : SideDomain ↦ sideMotion H i (y.1,y.2.1,y.2.2.2) - sideMotion H i (y.1,y.2.1,y.2.2.1) :=
    funext fun y ↦ congrFun (ExteriorModel.exterior_side (H.slice y.1) i) y.2
  rw [← he]
  change _ = angular (atTime (outerPair H) Prod.fst (onSide i)) z
  abel

theorem side (i : Fin 4) :
    ClutchingCylinder.SideTrace (form H u) (ExteriorModel.sideCurve i) (sideMotion H i) :=
  fun _ _ ht hd ↦ side_value H u i ht hd

theorem at_far {k : Pairs → ℝ} {z : Pairs} (hk : ContDiffAt ℝ ∞ k z)
    (hq : z.2.1 ∈ square) (hd : z.2.2.1 ≠ z.2.2.2) (hf : z.2.2 ∈ ExteriorModel.far) :
    angular (atTime (innerPair H) k Prod.snd) z = angular (atTime (outerPair H) k Prod.snd) z := by
  let S : Set Pairs := univ ×ˢ (square ×ˢ ExteriorModel.far)
  have hz : z ∈ S := ⟨trivial,hq,hf⟩
  apply agree_directions H hz ((uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one).prod
      ExteriorModel.open_far.uniqueDiffOn)) z hz) hk contDiffAt_snd hq hd
  intro y hy l
  obtain ⟨hi,ho⟩ := ExteriorModel.far_values l (z := y.2) hy.2.1 hy.2.2
  simp only [hi,ho,normalize_normalize]

theorem at_long (v : Pairs → E) {z : Pairs} (h : 6 < ExteriorModel.length z.2) :
    angular (atTime v pairCut Prod.snd) z = angular (atTime v Prod.fst Prod.snd) z := by
  apply CanonicalPolar.pull_congr_eventually
  filter_upwards [pairCut_large h] with w hw
  unfold atTime
  rw [hw]

theorem exterior : ∃ R > (1:ℝ), ∀ z : Pairs, z.2.1 ∈ square → z.2.2.1 ≠ z.2.2.2 →
    R < ExteriorModel.extent z.2 → ClutchingCylinder.pairForm (form H u) z = angular (outerPair H) z := by
  obtain ⟨R,hR,hu⟩ := u.exterior
  refine ⟨max R 14,hR.trans_le (le_max_left ..),?_⟩
  intro z hq hd hmax
  have hstat : pull Prod.snd (interior u.form) z = angular (atTime (outerPair H) 0 Prod.snd) z := by
    rw [pull_eq_of_value Prod.snd (hu z.2 hq hd ((le_max_left ..).trans_lt hmax))]
    exact AngularPullback.pull_comp _ differentiableAt_snd
      ((ExteriorModel.smooth_exteriorDifference _).differentiable (by simp) _)
  rw [pair_formula H u hq hd]
  simp only [variation,Pi.add_apply,Pi.sub_apply,hstat]
  change _ = angular (atTime (outerPair H) Prod.fst Prod.snd) z
  by_cases hl : 6 < ExteriorModel.length z.2
  · rw [at_long (innerPair H) hl,at_long (outerPair H) hl]
    abel
  · have hf : z.2.2 ∈ ExteriorModel.far := by
      have h14 := (le_max_right R 14).trans_lt hmax
      change 1 + 2 * ‖z.2.2.2-z.2.2.1‖ < max ‖z.2.2.1‖ ‖z.2.2.2‖
      change 14 < max ‖z.2.2.1‖ ‖z.2.2.2‖ at h14
      change ¬ 6 < ‖z.2.2.2-z.2.2.1‖ at hl
      linarith
    rw [at_far H (k := Prod.fst) contDiffAt_fst hq hd hf,at_far H smooth_pairCut.contDiffAt hq hd hf]
    abel

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyBoundary
