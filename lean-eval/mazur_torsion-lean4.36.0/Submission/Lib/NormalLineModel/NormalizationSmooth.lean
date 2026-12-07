import Submission.Lib.NormalLineModel.FiniteJFiber
/-! Adapted from: here:o024 (eb3308a). -/
namespace Submission.Lib.NormalLineModel
open Algebra Polynomial IsLocalRing
open scoped Polynomial TensorProduct nonZeroDivisors
noncomputable section
variable (R N : Type*) [CommRing R] [CommRing N] [Algebra R N]
/-- The generic fiber of a finite cover of the line by a normal domain is smooth
when the fraction field of the coefficient ring is perfect. -/
theorem normal_finite_line_generic_smooth [IsDomain R] [IsDomain N] [IsIntegrallyClosed N]
    [FaithfulSMul R N] [Algebra R[X] N] [IsScalarTower R R[X] N] [Module.Finite R[X] N]
    (k : Type*) [Field k] [PerfectField k] [Algebra R k] [IsFractionRing R k] :
    Algebra.Smooth k (k ⊗[R] N) := by
  let B := k ⊗[R] N
  let f := Algebra.TensorProduct.map (AlgHom.id R k) (IsScalarTower.toAlgHom R R[X] N)
  let e := polyEquivTensor' R k
  let φ : k[X] →ₐ[k] B := {
    __ := f.toRingHom.comp e.toRingHom
    commutes' x := by
      change f (e (algebraMap k k[X] x)) = _
      rw [e.commutes]
      change f (x ⊗ₜ[R] (1 : R[X])) = x ⊗ₜ[R] (1 : N)
      simp [f] }
  let : Algebra k[X] B := φ.toRingHom.toAlgebra
  have : IsScalarTower k k[X] B := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have : Module.Finite k[X] B := by
    apply RingHom.finite_algebraMap.mp
    change (f.toRingHom.comp e.toRingHom).Finite
    exact (RingHom.Finite.tensorProductMap (f := AlgHom.id R k)
      (g := IsScalarTower.toAlgHom R R[X] N) (RingEquiv.refl k).finite
      (RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite R[X] N))).comp e.toRingEquiv.finite
  let M := algebraMapSubmonoid N R⁰
  let : Algebra N B := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization M B := IsLocalization.tensorRight k R⁰
  have hm : M ≤ N⁰ := algebraMapSubmonoid_le_nonZeroDivisors_of_faithfulSMul N le_rfl
  have : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B hm
  have : IsIntegrallyClosed B := isIntegrallyClosed_of_isLocalization B M hm
  have : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have : IsDedekindDomain B := { ‹IsNoetherianRing B›, ‹IsIntegrallyClosed B›,
    Ring.DimensionLEOne.of_isIntegral k[X] B with }
  exact smooth_of_dedekind k B
/-- The two scalar identifications of corresponding fibers of an affine algebra
preserve formal smoothness. -/
theorem fiber_formallySmooth_of_scalar_equiv (k k' : Type*) [CommRing k] [CommRing k']
    [Algebra R k] [Algebra R k'] (e : k ≃ₐ[R] k')
    [Algebra.FormallySmooth k (k ⊗[R] N)] : Algebra.FormallySmooth k' (k' ⊗[R] N) := by
  let E := Algebra.TensorProduct.congr e (AlgEquiv.refl (R := R) (A₁ := N))
  have h : algebraMap k' (k' ⊗[R] N) =
      E.toRingHom.comp ((algebraMap k (k ⊗[R] N)).comp e.symm.toRingHom) := by
    ext x
    change x ⊗ₜ[R] (1 : N) = E (e.symm x ⊗ₜ[R] (1 : N))
    simp [E]
  apply RingHom.formallySmooth_algebraMap.mp
  rw [h]
  exact ((RingHom.FormallySmooth.of_bijective e.symm.bijective).comp
    (RingHom.formallySmooth_algebraMap.mpr inferInstance)).comp
    (RingHom.FormallySmooth.of_bijective E.bijective)
/-- Smoothness of the closed fiber suffices for a normal finite cover of the
affine line over a DVR with perfect fraction field. -/
theorem normal_finite_line_smooth_of_special [IsDomain R] [IsDiscreteValuationRing R]
    [PerfectField (FractionRing R)] [IsDomain N] [IsIntegrallyClosed N] [FaithfulSMul R N]
    [Algebra R[X] N] [IsScalarTower R R[X] N] [Module.Finite R[X] N]
    [Algebra.FormallySmooth (ResidueField R) (ResidueField R ⊗[R] N)] : Algebra.Smooth R N := by
  have : Algebra.FiniteType R N := Algebra.FiniteType.trans (S := R[X]) inferInstance inferInstance
  have : Algebra.FinitePresentation R N := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Module.IsTorsionFree R N := Module.isTorsionFree_iff_faithfulSMul.mpr inferInstance
  apply Algebra.Smooth.of_formallySmooth_fiber
  intro I hI
  by_cases hi : I = ⊥
  · subst I
    let k := (⊥ : Ideal R).ResidueField
    have : PerfectField k := PerfectField.of_ringEquiv
      (IsLocalization.algEquiv R⁰ (FractionRing R) k).toRingEquiv
    exact (normal_finite_line_generic_smooth R N k).formallySmooth
  · have hm : I.IsMaximal := hI.isMaximal hi
    obtain rfl : I = maximalIdeal R := IsLocalRing.eq_maximalIdeal hm
    let e : ResidueField R ≃ₐ[R] (maximalIdeal R).ResidueField :=
      AlgEquiv.ofBijective (IsScalarTower.toAlgHom R _ _)
        (maximalIdeal R).bijective_algebraMap_quotient_residueField
    exact fiber_formallySmooth_of_scalar_equiv R N _ _ e
/-- A finite normalization of the affine line over a DVR with perfect fraction
and residue fields is smooth if its closed fiber is reduced and integrally closed. -/
theorem normalization_smooth_of_closed_fiber (K L : Type*) [IsDomain R] [IsDiscreteValuationRing R]
    [PerfectField (FractionRing R)] [PerfectField (ResidueField R)]
    [Algebra R[X] N] [IsScalarTower R R[X] N] [Module.Finite R[X] N]
    [Field K] [Field L] [Algebra R[X] K] [IsFractionRing R[X] K] [Algebra R[X] L] [Algebra K L]
    [IsScalarTower R[X] K L] [Algebra.IsAlgebraic K L] [Algebra N L] [IsScalarTower R[X] N L]
    [IsIntegralClosure N R[X] L] [IsReduced (ResidueField R ⊗[R] N)]
    [IsIntegrallyClosed (ResidueField R ⊗[R] N)] : Algebra.Smooth R N := by
  have : IsDomain N := Function.Injective.isDomain _ (IsIntegralClosure.algebraMap_injective N R[X] L)
  have : IsIntegrallyClosedIn N L := IsIntegrallyClosedIn.of_isIntegralClosure R[X]
  have : FaithfulSMul N L := (faithfulSMul_iff_algebraMap_injective N L).mpr
    (IsIntegralClosure.algebraMap_injective N R[X] L)
  have : IsIntegrallyClosed N := IsIntegrallyClosed.of_isIntegrallyClosedIn N L
  have h : Function.Injective (algebraMap R[X] L) := by
    rw [IsScalarTower.algebraMap_eq R[X] K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R[X] K)
  rw [IsScalarTower.algebraMap_eq R[X] N L] at h
  have hN : Function.Injective (algebraMap R[X] N) := fun a b e => h (congrArg (algebraMap N L) e)
  have : FaithfulSMul R N := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq R R[X] N]
    exact hN.comp Polynomial.C_injective
  have := normalization_fiber_smooth R N K L
  exact normal_finite_line_smooth_of_special R N
end
end Submission.Lib.NormalLineModel
