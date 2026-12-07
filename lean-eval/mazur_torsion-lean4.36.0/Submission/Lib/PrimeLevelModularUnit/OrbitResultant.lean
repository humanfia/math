-- Adapted from: here:root
import Submission.Lib.PrimeModularPolynomial
namespace Submission.Lib.PrimeLevelModularUnit
open Polynomial
noncomputable section
variable {R K : Type*} [CommRing R] [CommRing K] [Nontrivial K]
/-- Eliminate the variable of a monic cover from a rational function N/D.
The resultant keeps the variable in which D·T−N is linear. -/
def orbitNumerator (P N D : R[X]) (d : ℕ) : R[X] :=
  let L : R[X][X] := C X * D.map C - N.map C
  (P.map C).resultant L d L.natDegree
/-- On any fiber split into linear factors the resultant is the product of
the corresponding linear numerators, including at ramified fibers. -/
theorem orbitNumerator_map {I : Type*} [Fintype I]
    (P N D : R[X]) (e : R →+* K) (y : I → K) (hP : P.map e = ∏ i, (X - C (y i))) :
    (orbitNumerator P N D (Fintype.card I)).map e =
      ∏ i, (C (D.eval₂ e (y i))*X - C (N.eval₂ e (y i))) := by
  classical
  let m := mapRingHom e
  let L : R[X][X] := C X * D.map C - N.map C
  let G := L.map m
  have hmap (A : R[X]) : (A.map (C : R →+* R[X])).map m = (A.map e).map C := by
    simp only [m,map_map,mapRingHom_comp_C]
  have hsplit : (P.map (C : R →+* R[X])).map m = ∏ i, (X - C (C (y i))) := by
    rw [hmap,hP,Polynomial.map_prod]
    simp only [Polynomial.map_sub,map_X,map_C]
  have hdeg : (∏ i, (X - C (C (y i)) : K[X][X])).natDegree = Fintype.card I := by
    rw [natDegree_finsetProd_X_sub_C_eq_card,Finset.card_univ]
  change m ((P.map C).resultant L (Fintype.card I) L.natDegree) = _
  rw [← resultant_map_map,hsplit,← hdeg,resultant_prod_left]
  · apply Finset.prod_congr rfl
    intro i _
    rw [natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ natDegree_map_le]
    change ((C X * D.map (C : R →+* R[X]) - N.map C).map m).eval (C (y i)) = _
    rw [Polynomial.map_sub,Polynomial.map_mul,map_C,hmap,hmap]
    simp only [m,coe_mapRingHom,map_X,eval_sub,eval_mul,eval_C,eval_map,eval₂_at_apply]
    rw [mul_comm]
  · simp
  · exact natDegree_map_le
end
end Submission.Lib.PrimeLevelModularUnit
