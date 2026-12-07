import Submission.DescendedRepresentation
import Submission.OrdinaryCharacters

namespace Submission

noncomputable section

set_option synthInstance.maxHeartbeats 200000

attribute [local instance] Fintype.ofFinite

local instance {α : Type*} : DecidableEq α := Classical.decEq α

noncomputable def transportedMatrix
    {A B G V ι : Type*} [Field A] [Field B] [Group G]
    [AddCommGroup V] [Module B V] [Finite ι]
    (equiv : A ≃+* B) (ρ : G →* (V ≃ₗ[B] V))
    (basis : Module.Basis ι B V) (g : G) : Matrix ι ι A :=
  (LinearMap.toMatrix basis basis (ρ g).toLinearMap).map equiv.symm

noncomputable def transportedMatrixHom
    {A B G V ι : Type*} [Field A] [Field B] [Group G]
    [AddCommGroup V] [Module B V] [Finite ι]
    (equiv : A ≃+* B) (ρ : G →* (V ≃ₗ[B] V))
    (basis : Module.Basis ι B V) : G →* Matrix ι ι A where
  toFun := transportedMatrix equiv ρ basis
  map_one' := by
    change (LinearMap.toMatrix basis basis (ρ 1).toLinearMap).map
      equiv.symm = 1
    rw [show ρ 1 = 1 by exact map_one ρ]
    change (LinearMap.toMatrix basis basis LinearMap.id).map equiv.symm = 1
    rw [LinearMap.toMatrix_id]
    exact Matrix.map_one _ (map_zero equiv.symm) (map_one equiv.symm)
  map_mul' := by
    intro g h
    change (LinearMap.toMatrix basis basis (ρ (g * h)).toLinearMap).map
      equiv.symm =
        (LinearMap.toMatrix basis basis (ρ g).toLinearMap).map equiv.symm *
          (LinearMap.toMatrix basis basis (ρ h).toLinearMap).map equiv.symm
    rw [show ρ (g * h) = ρ g * ρ h by exact map_mul ρ g h]
    change (LinearMap.toMatrix basis basis
      ((ρ g).toLinearMap * (ρ h).toLinearMap)).map equiv.symm = _
    rw [LinearMap.toMatrix_mul]
    exact Matrix.map_mul

noncomputable def transportedEndHom
    {A B G V ι : Type*} [Field A] [Field B] [Group G]
    [AddCommGroup V] [Module B V] [Finite ι]
    (equiv : A ≃+* B) (ρ : G →* (V ≃ₗ[B] V))
    (basis : Module.Basis ι B V) :
    G →* Module.End A (ι → A) :=
  (LinearMap.toMatrixAlgEquiv (Pi.basisFun A ι)).symm.toMonoidHom.comp
    (transportedMatrixHom equiv ρ basis)

noncomputable def transportedRepresentation
    {A B G V ι : Type*} [Field A] [Field B] [Group G]
    [AddCommGroup V] [Module B V] [Finite ι]
    (equiv : A ≃+* B) (ρ : G →* (V ≃ₗ[B] V))
    (basis : Module.Basis ι B V) : G →* ((ι → A) ≃ₗ[A] (ι → A)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv A (ι → A)).toMonoidHom.comp
    (transportedEndHom equiv ρ basis).toHomUnits

theorem transportedRepresentation_toMatrix
    {A B G V ι : Type*} [Field A] [Field B] [Group G]
    [AddCommGroup V] [Module B V] [Finite ι]
    (equiv : A ≃+* B) (ρ : G →* (V ≃ₗ[B] V))
    (basis : Module.Basis ι B V) (g : G) :
    LinearMap.toMatrix (Pi.basisFun A ι) (Pi.basisFun A ι)
        (transportedRepresentation equiv ρ basis g).toLinearMap =
      transportedMatrix equiv ρ basis g := by
  change (LinearMap.toMatrixAlgEquiv (Pi.basisFun A ι))
      ((LinearMap.toMatrixAlgEquiv (Pi.basisFun A ι)).symm
        (transportedMatrix equiv ρ basis g)) = _
  exact (LinearMap.toMatrixAlgEquiv
    (Pi.basisFun A ι)).apply_symm_apply _

theorem transportedRepresentation_toMatrix_map
    {A B G V ι : Type*} [Field A] [Field B] [Group G]
    [AddCommGroup V] [Module B V] [Finite ι]
    (equiv : A ≃+* B) (ρ : G →* (V ≃ₗ[B] V))
    (basis : Module.Basis ι B V) (g : G) :
    (LinearMap.toMatrix (Pi.basisFun A ι) (Pi.basisFun A ι)
      (transportedRepresentation equiv ρ basis g).toLinearMap).map equiv =
        LinearMap.toMatrix basis basis (ρ g).toLinearMap := by
  rw [transportedRepresentation_toMatrix]
  ext i j
  exact equiv.apply_symm_apply _

def HasDescendedStableLattice
    {G V ι : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module BrauerWittAlgebraicClosure V]
    [Finite ι]
    (ρ : G →* (V ≃ₗ[BrauerWittAlgebraicClosure] V))
    (basis : Module.Basis ι BrauerWittAlgebraicClosure V) : Prop :=
  let E := representationField (K := BrauerWittFractionField) ρ basis
  letI : FiniteDimensional BrauerWittFractionField E :=
    representationField_finiteDimensional ρ basis
  letI : Algebra (BrauerRamifiedRing E) E :=
    brauerRamifiedRing_algebra E
  letI : IsPrincipalIdealRing (BrauerRamifiedRing E) :=
    brauerRamifiedRing_isPrincipalIdealRing E
  letI : IsFractionRing (BrauerRamifiedRing E) E :=
    brauerRamifiedRing_isFractionRing E
  letI : Module (BrauerRamifiedRing E) (ι → E) :=
    Module.compHom (ι → E) (algebraMap (BrauerRamifiedRing E) E)
  letI : IsScalarTower (BrauerRamifiedRing E) E (ι → E) := by
    infer_instance
  Nonempty (StableLattice (BrauerRamifiedRing E) E G (ι → E)
    (descendedRepresentation ρ basis))

theorem hasDescendedStableLattice
    {G V ι : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module BrauerWittAlgebraicClosure V]
    [Finite ι]
    (ρ : G →* (V ≃ₗ[BrauerWittAlgebraicClosure] V))
    (basis : Module.Basis ι BrauerWittAlgebraicClosure V) :
    HasDescendedStableLattice ρ basis :=
  exists_descendedRepresentation_stableLattice ρ basis

noncomputable def representationLinearEquiv
    {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (ρ : G →* Module.End K V) : G →* (V ≃ₗ[K] V) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv K V).toMonoidHom.comp
    ρ.toHomUnits

@[simp]
theorem representationLinearEquiv_toLinearMap
    {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (ρ : G →* Module.End K V) (g : G) :
    (representationLinearEquiv ρ g).toLinearMap = ρ g :=
  rfl

noncomputable def ordinaryComplexBasis
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Module.Basis (Module.Free.ChooseBasisIndex ℂ χ.rep) ℂ χ.rep :=
  Module.Free.chooseBasis ℂ χ.rep

noncomputable instance ordinaryComplexBasisIndex_finite
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Finite (Module.Free.ChooseBasisIndex ℂ χ.rep) :=
  Module.Finite.finite_basis (ordinaryComplexBasis χ)

noncomputable def ordinaryWittRepresentation
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    G →* ((Module.Free.ChooseBasisIndex ℂ χ.rep →
      BrauerWittAlgebraicClosure) ≃ₗ[BrauerWittAlgebraicClosure]
        (Module.Free.ChooseBasisIndex ℂ χ.rep →
          BrauerWittAlgebraicClosure)) :=
  transportedRepresentation brauerWittAlgebraicClosureEquivComplex
    (representationLinearEquiv (FDRep.ρ χ.rep)) (ordinaryComplexBasis χ)

theorem ordinaryWittRepresentation_matrix_compatible
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) (g : G) :
    (LinearMap.toMatrix
      (Pi.basisFun BrauerWittAlgebraicClosure
        (Module.Free.ChooseBasisIndex ℂ χ.rep))
      (Pi.basisFun BrauerWittAlgebraicClosure
        (Module.Free.ChooseBasisIndex ℂ χ.rep))
      (ordinaryWittRepresentation χ g).toLinearMap).map
        brauerWittAlgebraicClosureEquivComplex =
      LinearMap.toMatrix (ordinaryComplexBasis χ) (ordinaryComplexBasis χ)
        (FDRep.ρ χ.rep g) :=
  by
    simpa only [ordinaryWittRepresentation,
      representationLinearEquiv_toLinearMap] using
      transportedRepresentation_toMatrix_map
      brauerWittAlgebraicClosureEquivComplex
      (representationLinearEquiv (FDRep.ρ χ.rep))
        (ordinaryComplexBasis χ) g

theorem ordinaryIrrep_hasStableLattice
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    HasDescendedStableLattice (ordinaryWittRepresentation χ)
      (Pi.basisFun BrauerWittAlgebraicClosure
        (Module.Free.ChooseBasisIndex ℂ χ.rep)) :=
  hasDescendedStableLattice _ _

end

end Submission
