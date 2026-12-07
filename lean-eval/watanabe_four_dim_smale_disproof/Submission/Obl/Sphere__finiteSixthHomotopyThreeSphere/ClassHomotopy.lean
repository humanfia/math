module

public import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.ClassValues
import all Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.ClassValues
import all Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.SubcomplexHurewicz
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.SimplexCoordinates
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.Representatives
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris

/-! # Recovering a homotopy of based simplices from equality of their cubical classes

The cumulative-coordinate embedding takes the simplex onto one chamber of the
cube. Stretching the chamber makes its boundary land on the boundary of the
cube. The resulting map of pairs is a right homotopy inverse to the quotient
from the cube to the simplex. -/

open CategoryTheory Opposite SSet
open scoped Simplicial unitInterval
open Submission.Obl.Hurewicz__finiteFirstGroupThroughSix
open Mathoverflow1973 FirstHurewicz SecondHurewicz.SimplyConnected
open HigherHurewicz.SimplexGeometry HigherHurewicz.CubeTriangulation

namespace Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere

noncomputable section

private abbrev chamber (n : ℕ) := cubeSimplex (Equiv.refl (Fin (n+1)))

private theorem chamber_injective (n : ℕ) : Function.Injective (chamber n) := by
  intro s t h
  apply SimplexSet.ext
  funext i
  cases i using Fin.cases with
  | zero =>
    have hs := cubeSimplex_coordinate_zero (Equiv.refl _) s
    have ht := cubeSimplex_coordinate_zero (Equiv.refl _) t
    change chamber n s = chamber n t at h
    rw [show cubeSimplex (Equiv.refl _) s = _ from h] at hs
    linarith
  | succ i =>
    cases i using Fin.lastCases with
    | last =>
      simpa only [Fin.succ_last] using (cubeSimplex_coordinate_last (Equiv.refl _) s).symm.trans
        ((congrArg (fun u : Fin (n+1) → I ↦ (u (Fin.last n) : ℝ)) h).trans
          (cubeSimplex_coordinate_last (Equiv.refl _) t))
    | cast i =>
      exact (cubeSimplex_adjacent_difference (Equiv.refl _) s i).symm.trans
        ((congrArg (fun u : Fin (n+1) → I ↦ (u i.castSucc : ℝ) - (u i.succ : ℝ)) h).trans
          (cubeSimplex_adjacent_difference (Equiv.refl _) t i))

private theorem quotient_chamber {n : ℕ} (s : Simplex (n+1)) :
    simplexQuotient (n+1) (chamber n s) = s :=
  chamber_injective n (cubeSimplex_quotient_of_antitone _ (cubeSimplex_antitone (Equiv.refl _) s))

private def interpolate (n : ℕ) : C(I × Simplex (n+1), Fin (n+1) → I) where
  toFun z i := Set.Icc.convexComb (chamber n z.2 i) (stretchCube (n+1) (chamber n z.2) i) z.1
  continuous_toFun := by
    apply continuous_pi
    intro i
    exact Set.Icc.continuous_convexComb_prod.comp
      (((continuous_apply i).comp ((chamber n).continuous.comp continuous_snd)).prodMk
        (((continuous_apply i).comp ((stretchCube (n+1)).continuous.comp
          ((chamber n).continuous.comp continuous_snd))).prodMk continuous_fst))

private theorem interpolate_boundary {n : ℕ} (t : I) (s : Simplex (n+1))
    (hs : s ∈ simplexBoundary (n+1)) :
    simplexQuotient (n+1) (interpolate n (t,s)) ∈ simplexBoundary (n+1) := by
  let u := chamber n s
  rcases cubeSimplex_simplexBoundary (Equiv.refl _) s hs with h | ⟨i,j,hij,htie⟩
  · apply simplexQuotient_boundary
    obtain ⟨i,hi | hi⟩ := h
    · exact ⟨i, Or.inl (show Set.Icc.convexComb (u i) (stretch i (u i)) t = 0 by
        change u i = 0 at hi
        rw [hi, stretch_zero, Set.Icc.convexComb_eq])⟩
    · exact ⟨i, Or.inr (show Set.Icc.convexComb (u i) (stretch i (u i)) t = 1 by
        change u i = 1 at hi
        rw [hi, stretch_one, Set.Icc.convexComb_eq])⟩
  · have tied {i j : Fin (n+1)} (hlt : i < j) (he : u i = u j) :
        simplexQuotient (n+1) (interpolate n (t,s)) ∈ simplexBoundary (n+1) := by
      apply simplexQuotient_boundary_of_coordinate_le _ i j hlt
      have hor : stretch i (u j) ≤ stretch j (u j) := by
        apply Set.monotone_projIcc
        have : (i.val : ℝ) ≤ j.val := by exact_mod_cast hlt.le
        linarith
      change (Set.Icc.convexComb (u i) (stretch i (u i)) t : ℝ) ≤
        (Set.Icc.convexComb (u j) (stretch j (u j)) t : ℝ)
      rw [he, Set.Icc.coe_convexComb, Set.Icc.coe_convexComb]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (show (stretch i (u j) : ℝ) ≤ stretch j (u j) from hor) t.property.1) _
    exact (lt_or_gt_of_ne hij).elim (fun h ↦ tied h htie) (fun h ↦ tied h htie.symm)

variable {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}

private def compressSimplex (a : BasedSimplex (n+1) x) :
    a.val.HomotopyRel (representativeSimplex (basedSimplexLoop a)).val (simplexBoundary _) where
  toFun z := a.val (simplexQuotient _ (interpolate n z))
  continuous_toFun := a.val.continuous.comp ((simplexQuotient _).continuous.comp
    (interpolate n).continuous)
  map_zero_left s := by
    have h : interpolate n (0,s) = chamber n s := funext fun i ↦ Set.Icc.convexComb_zero _ _
    rw [h, quotient_chamber]
  map_one_left s := congrArg (fun u ↦ a.val (simplexQuotient _ u))
    (funext fun i ↦ Set.Icc.convexComb_one _ _)
  prop' t s hs := (a.property _ (interpolate_boundary t s hs)).trans (a.property _ hs).symm

private theorem stretch_chamber_boundary (s : Simplex (n+1)) (hs : s ∈ simplexBoundary (n+1)) :
    stretchCube (n+1) (chamber n s) ∈ Cube.boundary (Fin (n+1)) := by
  rcases cubeSimplex_simplexBoundary (Equiv.refl _) s hs with h | ⟨i,j,hij,htie⟩
  · exact stretchCube_boundary _ h
  · by_contra hh
    exact hij ((strictAnti_of_stretch_interior _ hh).injective htie)

private theorem basedSimplexHomotopy_of_class_eq (a b : BasedSimplex (n+1) x)
    (h : basedSimplexClass a = basedSimplexClass b) :
    a.val.HomotopicRel b.val (simplexBoundary _) := by
  obtain ⟨H⟩ : GenLoop.Homotopic (basedSimplexLoop a) (basedSimplexLoop b) := Quotient.exact h
  let e := (stretchCube (n+1)).comp (chamber n)
  let H' : (representativeSimplex (basedSimplexLoop a)).val.HomotopyRel
      (representativeSimplex (basedSimplexLoop b)).val (simplexBoundary _) := {
    toHomotopy := H.toHomotopy.comp (.refl e)
    prop' t s hs := H.prop t (e s) (stretch_chamber_boundary s hs) }
  exact ⟨((compressSimplex a).trans H').trans (compressSimplex b).symm⟩

/-- Equality of values gives a homotopy of the original singular simplices
fixing their entire topological boundary. -/
public theorem simplexValue_homotopicRel (K : (sing (X := X)).Subcomplex)
    (hc : ∀ s : K.toSSet _⦋n+1⦌, s.val = base x (n+1))
    (s t : K.toSSet _⦋n+2⦌) (h : simplexValue x K n hc s = simplexValue x K n hc t) :
    ((TopCat.of X).toSSetObjEquiv _ s.val).HomotopicRel ((TopCat.of X).toSSetObjEquiv _ t.val)
      {w | ∃ j, w.weights j = 0} := by
  obtain ⟨H⟩ := basedSimplexHomotopy_of_class_eq (asBased x K hc s) (asBased x K hc t) h
  let H' : ((asBased x K hc s).val.comp (toSimplex (n+2))).HomotopyRel
      ((asBased x K hc t).val.comp (toSimplex (n+2))) {w | ∃ j, w.weights j = 0} := {
    toHomotopy := H.toHomotopy.comp (.refl _)
    prop' t w hw := H.prop t (toSimplex _ w) hw }
  refine ⟨H'.cast ?_ ?_⟩
  · ext w
    exact congrArg ((TopCat.of X).toSSetObjEquiv _ s.val) (ofSimplex_toSimplex _ w)
  · ext w
    exact congrArg ((TopCat.of X).toSSetObjEquiv _ t.val) (ofSimplex_toSimplex _ w)

end

end Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere
