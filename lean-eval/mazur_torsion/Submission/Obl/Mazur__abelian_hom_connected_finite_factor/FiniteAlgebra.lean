import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.FiniteStability
namespace Submission.Obl.Mazur__abelian_hom_connected_finite_factor
open scoped TensorProduct
/-- A closed point of the generic fiber specializes the integral closure into the
integral closure in a finite separable field extension. -/
theorem finite_integralClosure_over_normal (P B : Type*) [CommRing P] [IsDomain P]
    [IsIntegrallyClosed P] [IsNoetherianRing P] [CharZero P]
    [CommRing B] [IsDomain B] [Algebra P B] [Algebra.FiniteType P B]
    (hinj : Function.Injective (algebraMap P B)) : Module.Finite P (integralClosure P B) := by
  let F := FractionRing P
  let T := F ⊗[P] B
  have hi : Function.Injective (Algebra.TensorProduct.includeLeft : F →ₐ[P] T) :=
    Algebra.TensorProduct.includeLeft_injective hinj
  have : Nontrivial T := hi.nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T
  let L := T ⧸ m
  let : Field L := Ideal.Quotient.field m
  have : Module.Finite F L := finite_of_finite_type_of_isJacobsonRing F L
  let θ : B →ₐ[P] L := (Ideal.Quotient.mkₐ P m).comp Algebra.TensorProduct.includeRight
  let ψ := θ.mapIntegralClosure
  let := ψ.toRingHom.toAlgebra
  have : IsScalarTower P (integralClosure P B) (integralClosure P L) :=
    IsScalarTower.of_algebraMap_eq' ψ.comp_algebraMap.symm
  have hPL : Function.Injective (algebraMap P L) := by
    rw [IsScalarTower.algebraMap_eq P F L]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective P F)
  have hPc : Function.Injective (algebraMap P (integralClosure P L)) :=
    fun _ _ e ↦ hPL (congrArg Subtype.val e)
  have : IsNoetherian P (integralClosure P L) := IsIntegralClosure.isNoetherian P F L _
  exact Module.Finite.of_injective ψ.toLinearMap
    (Algebra.IsAlgebraic.injective_tower_top (integralClosure P B) hPc)
/-- Integral base extension preserves the subset of integral elements. -/
theorem integralClosure_eq_restrictScalars (R S B : Type*) [CommRing R] [CommRing S]
    [CommRing B] [Algebra R S] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
    [Algebra.IsIntegral R S] : integralClosure R B = (integralClosure S B).restrictScalars R := by
  ext x
  change IsIntegral R x ↔ IsIntegral S x
  exact ⟨fun hx ↦ hx.tower_top, fun hx ↦ isIntegral_trans _ hx⟩
/-- Finiteness of relative integral closure for a domain of finite type over a
finite-type algebra over a field of characteristic zero. -/
theorem finite_integralClosure_of_finiteType_field (k R B : Type*) [Field k] [CharZero k]
    [CommRing R] [CommRing B] [Algebra k R] [Algebra R B]
    [Algebra.FiniteType k R] [Algebra.FiniteType R B] [IsDomain B] :
    Module.Finite R (integralClosure R B) := by
  let R' := R ⧸ RingHom.ker (algebraMap R B)
  let i := RingHom.kerLift (algebraMap R B)
  let := i.toAlgebra
  have hi : Function.Injective (algebraMap R' B) := RingHom.kerLift_injective _
  have : Nontrivial R' := i.domain_nontrivial
  have : IsScalarTower R R' B := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FiniteType R' B := Algebra.FiniteType.of_restrictScalars_finiteType R R' B
  obtain ⟨n, φ, hφ, hfin⟩ := exists_finite_inj_algHom_of_fg k R'
  let P := MvPolynomial (Fin n) k
  let := φ.toRingHom.toAlgebra
  let := ((algebraMap R' B).comp φ.toRingHom).toAlgebra
  have : IsScalarTower P R' B := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite P R' := hfin
  have : Algebra.FiniteType P B := Algebra.FiniteType.trans (S := R') inferInstance inferInstance
  have hc := finite_integralClosure_over_normal P B (hi.comp hφ)
  rw [integralClosure_eq_restrictScalars P R' B] at hc
  have : Module.Finite P (integralClosure R' B) := hc
  have : Module.Finite R' (integralClosure R' B) :=
    Module.Finite.of_restrictScalars_finite P R' _
  rw [integralClosure_eq_restrictScalars R R' B]
  exact Module.Finite.trans (R := R) R' (integralClosure R' B)
end Submission.Obl.Mazur__abelian_hom_connected_finite_factor
