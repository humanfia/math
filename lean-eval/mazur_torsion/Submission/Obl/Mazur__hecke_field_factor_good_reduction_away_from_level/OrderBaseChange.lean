import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedModularOrders
import Mathlib.RingTheory.Localization.BaseChange
namespace Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level
namespace OrderBaseChange
open Polynomial
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedModularOrders
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] Algebra.toModule Ring.toIntAlgebra
variable {S : Type*} [CommRing S] {F : Type*} [Field F] (c : S →+* F) (t : F)
/-- The normalization of the affine line with coordinate t and coefficients in S. -/
abbrev localOrder := letI := (eval₂RingHom c t).toAlgebra; integralClosure S[X] F
abbrev localStructure : S →+* localOrder c t :=
  letI := (eval₂RingHom c t).toAlgebra
  (algebraMap S[X] (localOrder c t)).comp C
private def localizedTensor (M : Submonoid ℤ) (S A B : Type*) [CommRing S] [CommRing A]
    [CommRing B] [IsLocalization M S] [Algebra A B] [Algebra S B]
    [IsLocalization (Algebra.algebraMapSubmonoid A M) B] : (S ⊗[ℤ] A) ≃ₐ[S] B := by
  have : IsScalarTower ℤ A B := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := A) (A := B) (RingHom.ext_int _ _)
  have : IsScalarTower ℤ S B := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := S) (A := B) (RingHom.ext_int _ _)
  have : Algebra.IsPushout ℤ A S B := Algebra.isPushout_of_isLocalization M S A B
  have : Algebra.IsPushout ℤ S A B := (Algebra.IsPushout.comm ℤ A S B).mp this
  exact Algebra.IsPushout.equiv ℤ S A B
/-- Localizing the integer coefficients of a marked polynomial line commutes with
forming its integral closure in the marked field. -/
def equiv (M : Submonoid ℤ) [IsLocalization M S] :
    letI := (localStructure c t).toAlgebra
    (S ⊗[ℤ] order t) ≃ₐ[S] localOrder c t := by
  let := (lineMap t).toAlgebra
  let := (eval₂RingHom c t).toAlgebra
  let := Polynomial.algebra ℤ S
  have : IsScalarTower ℤ[X] S[X] F := by
    apply IsScalarTower.of_algebraMap_eq'
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    change eval₂ _ _ X = eval₂ c t (X.map _)
    rw [map_X,eval₂_X,eval₂_X]
  let A : Type _ := order t
  let B : Type _ := localOrder c t
  let := (localStructure c t).toAlgebra
  let i : A →+* B := (order t).val.toRingHom.codRestrict (localOrder c t)
    fun a ↦ a.property.tower_top
  let := i.toAlgebra
  have hi : Function.Injective i := fun x y h ↦ Subtype.ext (congrArg (fun a : B ↦ a.val) h)
  have : IsLocalization (Algebra.algebraMapSubmonoid A M) B := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨_,m,hm,rfl⟩
      change IsUnit (i (m : A))
      rw [map_intCast]
      have hu : IsUnit (m : S) := IsLocalization.map_units S (⟨m,hm⟩ : M)
      simpa only [map_intCast] using hu.map (algebraMap S B)
    · intro b
      have := Polynomial.isLocalization M S
      obtain ⟨d,hd⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (M.map (C : ℤ →+* ℤ[X])) b.val b.property
      obtain ⟨m,hm,eq⟩ := d.property
      have hd' : d • b.val = (m : F) * b.val := by
        rw [Submonoid.smul_def, Algebra.smul_def, ← eq]
        change eval₂ _ _ (C m) * _ = _
        rw [eval₂_C,Int.coe_castRingHom]
      refine ⟨⟨⟨d • b.val,hd⟩, ⟨(m : A),m,hm,rfl⟩⟩,?_⟩
      apply Subtype.ext
      change b.val * (m : F) = d • b.val
      rw [hd',mul_comm]
    · intro a b h
      exact ⟨1,by rw [show a = b from hi h]⟩
  exact localizedTensor M S A B
end
end OrderBaseChange
end Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level
