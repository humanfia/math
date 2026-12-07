import Submission.RamifiedCoefficientRing

namespace Submission

noncomputable section

set_option synthInstance.maxHeartbeats 200000

attribute [local instance] Fintype.ofFinite

local instance {α : Type*} : DecidableEq α := Classical.decEq α

noncomputable def representationFieldMatrix
    {K A G V ι : Type*} [Field K] [Field A] [Algebra K A]
    [Group G] [AddCommGroup V] [Module A V] [Finite ι]
    (ρ : G →* (V ≃ₗ[A] V)) (basis : Module.Basis ι A V) (g : G) :
    Matrix ι ι (representationField (K := K) ρ basis) :=
  fun i j ↦
    ⟨representationMatrixCoefficient ρ basis (g, i, j),
      representationMatrixCoefficient_mem_field (K := K)
        ρ basis (g, i, j)⟩

@[simp]
theorem representationFieldMatrix_coe
    {K A G V ι : Type*} [Field K] [Field A] [Algebra K A]
    [Group G] [AddCommGroup V] [Module A V] [Finite ι]
    (ρ : G →* (V ≃ₗ[A] V)) (basis : Module.Basis ι A V)
    (g : G) (i j : ι) :
    ((representationFieldMatrix (K := K) ρ basis g i j :
      representationField (K := K) ρ basis) : A) =
      LinearMap.toMatrix basis basis (ρ g).toLinearMap i j :=
  rfl

noncomputable def representationFieldMatrixHom
    {K A G V ι : Type*} [Field K] [Field A] [Algebra K A]
    [Group G] [AddCommGroup V] [Module A V] [Finite ι]
    (ρ : G →* (V ≃ₗ[A] V)) (basis : Module.Basis ι A V) :
    G →* Matrix ι ι (representationField (K := K) ρ basis) where
  toFun := representationFieldMatrix ρ basis
  map_one' := by
    ext i j
    change LinearMap.toMatrix basis basis (ρ 1).toLinearMap i j =
      (((1 : Matrix ι ι (representationField (K := K) ρ basis)) i j :
        representationField (K := K) ρ basis) : A)
    rw [map_one]
    calc
      LinearMap.toMatrix basis basis (1 : V ≃ₗ[A] V).toLinearMap i j =
          (1 : Matrix ι ι A) i j := by
        exact congrArg (fun matrix : Matrix ι ι A ↦ matrix i j)
          (LinearMap.toMatrix_id basis)
      _ = (((1 : Matrix ι ι (representationField (K := K) ρ basis)) i j :
          representationField (K := K) ρ basis) : A) := by
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  map_mul' := by
    intro g h
    ext i j
    change LinearMap.toMatrix basis basis (ρ (g * h)).toLinearMap i j =
      (((representationFieldMatrix (K := K) ρ basis g *
        representationFieldMatrix (K := K) ρ basis h) i j :
          representationField (K := K) ρ basis) : A)
    rw [map_mul]
    calc
      LinearMap.toMatrix basis basis (ρ g * ρ h).toLinearMap i j =
          (LinearMap.toMatrix basis basis (ρ g).toLinearMap *
            LinearMap.toMatrix basis basis (ρ h).toLinearMap) i j := by
        exact congrArg (fun matrix : Matrix ι ι A ↦ matrix i j)
          (LinearMap.toMatrix_mul basis (ρ g).toLinearMap
            (ρ h).toLinearMap)
      _ = (((representationFieldMatrix (K := K) ρ basis g *
          representationFieldMatrix (K := K) ρ basis h) i j :
            representationField (K := K) ρ basis) : A) := by
        simp [Matrix.mul_apply]

noncomputable def representationFieldEndHom
    {K A G V ι : Type*} [Field K] [Field A] [Algebra K A]
    [Group G] [AddCommGroup V] [Module A V] [Finite ι]
    (ρ : G →* (V ≃ₗ[A] V)) (basis : Module.Basis ι A V) :
    G →* Module.End (representationField (K := K) ρ basis)
      (ι → representationField (K := K) ρ basis) :=
  (LinearMap.toMatrixAlgEquiv
      (Pi.basisFun (representationField (K := K) ρ basis) ι)).symm.toMonoidHom.comp
    (representationFieldMatrixHom ρ basis)

noncomputable def descendedRepresentation
    {K A G V ι : Type*} [Field K] [Field A] [Algebra K A]
    [Group G] [AddCommGroup V] [Module A V] [Finite ι]
    (ρ : G →* (V ≃ₗ[A] V)) (basis : Module.Basis ι A V) :
    G →* ((ι → representationField (K := K) ρ basis) ≃ₗ[
      representationField (K := K) ρ basis]
        (ι → representationField (K := K) ρ basis)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv
      (representationField (K := K) ρ basis)
      (ι → representationField (K := K) ρ basis)).toMonoidHom.comp
    (representationFieldEndHom ρ basis).toHomUnits

theorem exists_descendedRepresentation_stableLattice
    {G V ι : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module BrauerWittAlgebraicClosure V]
    [Finite ι]
    (ρ : G →* (V ≃ₗ[BrauerWittAlgebraicClosure] V))
    (basis : Module.Basis ι BrauerWittAlgebraicClosure V) :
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
      (descendedRepresentation ρ basis)) := by
  dsimp only
  let E := representationField (K := BrauerWittFractionField) ρ basis
  let hfinite : FiniteDimensional BrauerWittFractionField E :=
    representationField_finiteDimensional ρ basis
  letI : FiniteDimensional BrauerWittFractionField E := hfinite
  let hAlgebra : Algebra (BrauerRamifiedRing E) E :=
    brauerRamifiedRing_algebra E
  letI : Algebra (BrauerRamifiedRing E) E := hAlgebra
  let hPrincipal : IsPrincipalIdealRing (BrauerRamifiedRing E) :=
    brauerRamifiedRing_isPrincipalIdealRing E
  let hFraction : IsFractionRing (BrauerRamifiedRing E) E :=
    brauerRamifiedRing_isFractionRing E
  let hModule : Module (BrauerRamifiedRing E) (ι → E) :=
    Module.compHom (ι → E) (algebraMap (BrauerRamifiedRing E) E)
  letI : Module (BrauerRamifiedRing E) (ι → E) := hModule
  let hTower : IsScalarTower (BrauerRamifiedRing E) E (ι → E) := by
    infer_instance
  exact @exists_stableLattice (BrauerRamifiedRing E) E G (ι → E)
    inferInstance inferInstance hPrincipal inferInstance hAlgebra hFraction
    inferInstance inferInstance inferInstance inferInstance hModule hTower
    inferInstance (descendedRepresentation ρ basis)

end

end Submission
