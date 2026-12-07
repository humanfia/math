-- Adapted from: here:root
import Submission.Lib.PrimeLevelModularUnit.CuspidalBranches
namespace Submission.Lib.PrimeLevelModularUnit
open Polynomial
open Lib.ModularCuspChart
noncomputable section
scoped instance functionFieldCharZero (n : ℕ) : CharZero (functionField n) := by
  let := (PowerSeries.constantCoeff (R := BaseRing)).charZero
  let := IsFractionRing.charZero (PowerSeries BaseRing)
  exact (functionField n).subtype.charZero
variable (p : ℕ) [Fact p.Prime]
/-- The rational affine j-line inside the modular function field. -/
def finiteJLine : Subalgebra ℚ (functionField p) := Algebra.adjoin ℚ {jBase p}
omit [Fact p.Prime] in
private theorem integral_of_analytic_equation {x : functionField p} {a : holomorphicRing}
    (e : functionField p →+* analyticField) (he : e (jBase p) = holInclusion analyticJ)
    (hx : e x = holInclusion a) (h : ∃ A : ℚ[X][X], A.Monic ∧ (A.map holJLine).eval a = 0) :
    IsIntegral (finiteJLine p) x := by
  obtain ⟨A,hA,hval⟩ := h
  let F : ℚ[X] →+* functionField p := (aeval (jBase p)).toRingHom
  have hF : e.comp F = holInclusion.comp holJLine := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    change e (aeval (jBase p) (X : ℚ[X])) = holInclusion (holJLine X)
    rw [aeval_X,holJLine,coe_eval₂RingHom,eval₂_X]
    exact he
  have hzero : A.eval₂ F x = 0 := by
    apply (map_eq_zero_iff _ e.injective).mp
    rw [hom_eval₂,hF,hx,← hom_eval₂,← eval_map,hval,map_zero]
  let j₀ : finiteJLine p := ⟨jBase p,Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let f : ℚ[X] →+* finiteJLine p := (aeval j₀).toRingHom
  have heval : (algebraMap (finiteJLine p) (functionField p)).comp f = F := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    change (algebraMap (finiteJLine p) (functionField p)) (aeval j₀ (X : ℚ[X])) = aeval (jBase p) X
    rw [aeval_X,aeval_X]
    rfl
  refine ⟨A.map f,hA.map _,?_⟩
  rwa [eval₂_map,heval]
/-- The cuspidal discriminant ratio and its inverse are integral on the
finite-j locus of the exact rational modular curve. -/
theorem discriminant_ratio_integral :
    IsIntegral (finiteJLine p) (fieldUnit p) ∧ IsIntegral (finiteJLine p) (fieldUnit p)⁻¹ := by
  obtain ⟨e,he,_,hU⟩ := exists_analytic_embedding p
  obtain ⟨hA,hB⟩ := monic_unit_branches p
  refine ⟨integral_of_analytic_equation p e he hU hA,integral_of_analytic_equation p e he ?_ hB⟩
  rw [map_inv₀,hU]
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul,show ((holomorphicDiscriminantUnit p)⁻¹).val * analyticUnit p = 1 from
    (holomorphicDiscriminantUnit p).inv_val,map_one]
/-- The modular unit is invertible in every valuation ring containing the
coordinate ring of the finite j-line. -/
theorem discriminant_ratio_unit_at_finite_j (V : ValuationSubring (functionField p))
    (hV : (finiteJLine p).toSubring ≤ V.toSubring) :
    fieldUnit p ∈ V ∧ (fieldUnit p)⁻¹ ∈ V := by
  have go {x : functionField p} (hi : IsIntegral (finiteJLine p) x) : x ∈ V := by
    let f : finiteJLine p →+* V := Subring.inclusion hV
    obtain ⟨P,hP,he⟩ := hi
    have hI : IsIntegral V x := by
      refine ⟨P.map f,hP.map _,?_⟩
      have heval : (algebraMap V (functionField p)).comp f = algebraMap (finiteJLine p) (functionField p) := by
        ext r
        rfl
      rwa [eval₂_map,heval]
    exact (isIntegrallyClosed_iff (functionField p)).mp (inferInstance : IsIntegrallyClosed V) hI |>.elim
      (fun v hv => hv ▸ v.property)
  exact ⟨go (discriminant_ratio_integral p).1,go (discriminant_ratio_integral p).2⟩
/-- The finite-j unit property persists after arbitrary field extension, in
particular at geometric points on the smooth compactified generic fiber. -/
theorem discriminant_ratio_unit_after_base_change {L : Type*} [Field L]
    (e : functionField p →+* L) (V : ValuationSubring L)
    (hc : ∀ r : ℚ, e (r : functionField p) ∈ V) (hj : e (jBase p) ∈ V) :
    e (fieldUnit p) ∈ V ∧ e ((fieldUnit p)⁻¹) ∈ V := by
  let W := V.comap e
  let A : Subalgebra ℚ (functionField p) := { W.toSubring with algebraMap_mem' := hc }
  have hA : finiteJLine p ≤ A := Algebra.adjoin_le (Set.singleton_subset_iff.mpr (show jBase p ∈ A from hj))
  exact discriminant_ratio_unit_at_finite_j p W hA
end
end Submission.Lib.PrimeLevelModularUnit
