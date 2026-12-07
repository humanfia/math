import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.BasisLocus
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.GlobalDivisorChart
import Mathlib.RingTheory.TensorProduct.Quotient
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
open AlgebraicGeometry CategoryTheory MonoidalCategory Module
open Submission.Lib.CurvePicardDiagonal
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {R T U A : Type u} [CommRing R] [CommRing T] [CommRing U] [CommRing A]
    [Algebra R A] [Algebra R T] [Algebra R U] {n : ℕ}
theorem AffineOpen.restriction_baseChange {C : Over (Spec (.of R))} (W : AffineOpen C A)
    (I : (C ⊗ affineTest R T).left.IdealSheafData) (h : T →ₐ[R] U) :
    W.restriction (I.comap (C ◁ testMap h).left) = (W.restriction I).map (scalarMap h).toRingHom := by
  rw [AffineOpen.restriction, ← Scheme.IdealSheafData.comap_comp, (W.baseChange_square h).w,
    Scheme.IdealSheafData.comap_comp, specIdeal_comap]
  rfl
variable [Algebra T U] [IsScalarTower R T U]
private abbrev cancel := Algebra.TensorProduct.cancelBaseChange R T U U A
private theorem cancel_right (z : T ⊗[R] A) :
    cancel (R := R) (T := T) (U := U) (1 ⊗ₜ[T] z) = scalarMap (IsScalarTower.toAlgHom R T U) z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp [TensorProduct.tmul_add,hx,hy]
  | tmul t a => simp [cancel,scalarMap,Algebra.smul_def]
def quotientScalarEquiv (I : Ideal (T ⊗[R] A)) :
    (U ⊗[T] ((T ⊗[R] A) ⧸ I)) ≃ₐ[U] ((U ⊗[R] A) ⧸ I.map (scalarMap (IsScalarTower.toAlgHom R T U)).toRingHom) := by
  let c := cancel (R := R) (T := T) (U := U) (A := A)
  let i := Algebra.TensorProduct.includeRight (R := T) (A := U) (B := T ⊗[R] A)
  refine (Algebra.TensorProduct.tensorQuotientEquiv U _ U I).trans (Ideal.quotientEquivAlg _ _ c ?_)
  change _ = (I.map i.toRingHom).map c.toRingEquiv.toRingHom
  rw [Ideal.map_map]
  congr 1
  exact RingHom.ext fun z => (cancel_right z).symm
theorem quotientScalarEquiv_column (b : Fin n → A) (I : Ideal (T ⊗[R] A)) (j : Fin n) :
    quotientScalarEquiv (U := U) I (1 ⊗ₜ[T] quotientColumns b I j) =
      quotientColumns b (I.map (scalarMap (IsScalarTower.toAlgHom R T U)).toRingHom) j := by
  change Ideal.Quotient.mk (I.map (scalarMap (IsScalarTower.toAlgHom R T U)).toRingHom) (cancel (R := R) (T := T) (U := U) (1 ⊗ₜ[T] ((1:T) ⊗ₜ[R] b j))) = _
  simp [cancel,quotientColumns]
theorem bijective_columns_change {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module T M] [Module U N]
    (E : (U ⊗[T] M) ≃ₗ[U] N) (v : Fin n → M) (w : Fin n → N) (hv : ∀ i, E (1 ⊗ₜ[T] v i) = w i) :
    Function.Bijective ((columns (R := T) v).baseChange U) ↔ Function.Bijective (columns (R := U) w) := by
  let i := (Algebra.linearMap T U).compLeft (Fin n)
  have hi : IsBaseChange U i := IsBaseChange.finitePow _ (IsBaseChange.linearMap T U)
  let j := hi.equiv
  have h : E.toLinearMap.comp ((columns v).baseChange U) = (columns w).comp j.toLinearMap := by
    let := Module.compHom N (algebraMap T U)
    have : IsScalarTower T U N := IsScalarTower.of_compHom ..
    let d := TensorProduct.mk T U (Fin n → T) 1
    apply (TensorProduct.isBaseChange T (Fin n → T) U).algHom_ext
    suffices he : (((E.toLinearMap.comp ((columns v).baseChange U)).restrictScalars T).comp d) =
        ((((columns w).comp j.toLinearMap).restrictScalars T).comp d) from DFunLike.congr_fun he
    apply (Pi.basisFun T (Fin n)).ext
    intro k
    change E (((columns v).baseChange U) (1 ⊗ₜ[T] _)) = columns w (j (1 ⊗ₜ[T] _))
    rw [LinearMap.baseChange_tmul,columns,Basis.constr_basis,hv]
    have h₁ : j (1 ⊗ₜ[T] (Pi.basisFun T (Fin n) k)) = Pi.single k 1 := by
      rw [show j = hi.equiv from rfl,IsBaseChange.equiv_tmul,one_smul]
      ext l
      by_cases h : l = k <;> simp [i,Pi.basisFun_apply,h]
    rw [h₁, columns_single]
  have hfun := congrArg DFunLike.coe h
  change E ∘ (columns v).baseChange U = (columns w) ∘ j at hfun
  rw [← E.bijective.of_comp_iff', hfun]
  exact j.bijective.of_comp_iff _
theorem based_after_extension (b : Fin n → A) (I : Ideal (T ⊗[R] A)) :
    (∃ K : BasedIdeal R U b, K.val = I.map (scalarMap (IsScalarTower.toAlgHom R T U)).toRingHom) ↔
      Function.Bijective ((columns (R := T) (quotientColumns b I)).baseChange U) := by
  rw [based_iff_columns]
  exact (bijective_columns_change (quotientScalarEquiv I).toLinearEquiv _ _ (quotientScalarEquiv_column b I)).symm
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
