import Submission.StableLatticeScalarExtension

namespace Submission

noncomputable section

set_option synthInstance.maxHeartbeats 200000

attribute [local instance] Fintype.ofFinite

local instance {α : Type*} : DecidableEq α := Classical.decEq α

theorem descendedRepresentation_toMatrix
    {K A G V ι : Type*} [Field K] [Field A] [Algebra K A]
    [Group G] [AddCommGroup V] [Module A V] [Finite ι]
    (ρ : G →* (V ≃ₗ[A] V)) (basis : Module.Basis ι A V) (g : G) :
    LinearMap.toMatrix
        (Pi.basisFun (representationField (K := K) ρ basis) ι)
        (Pi.basisFun (representationField (K := K) ρ basis) ι)
        (descendedRepresentation ρ basis g).toLinearMap =
      representationFieldMatrix ρ basis g := by
  change (LinearMap.toMatrixAlgEquiv
      (Pi.basisFun (representationField (K := K) ρ basis) ι))
    ((LinearMap.toMatrixAlgEquiv
      (Pi.basisFun (representationField (K := K) ρ basis) ι)).symm
        (representationFieldMatrix ρ basis g)) = _
  exact (LinearMap.toMatrixAlgEquiv
    (Pi.basisFun (representationField (K := K) ρ basis) ι)).apply_symm_apply _

theorem descendedRepresentation_toMatrix_map
    {K A G V ι : Type*} [Field K] [Field A] [Algebra K A]
    [Group G] [AddCommGroup V] [Module A V] [Finite ι]
    (ρ : G →* (V ≃ₗ[A] V)) (basis : Module.Basis ι A V) (g : G) :
    (LinearMap.toMatrix
      (Pi.basisFun (representationField (K := K) ρ basis) ι)
      (Pi.basisFun (representationField (K := K) ρ basis) ι)
      (descendedRepresentation ρ basis g).toLinearMap).map
        (algebraMap (representationField (K := K) ρ basis) A) =
      LinearMap.toMatrix basis basis (ρ g).toLinearMap := by
  rw [descendedRepresentation_toMatrix]
  ext i j
  exact representationFieldMatrix_coe (K := K) ρ basis g i j

theorem descendedRepresentation_charpoly_map
    {K A G V ι : Type*} [Field K] [Field A] [Algebra K A]
    [Group G] [AddCommGroup V] [Module A V] [Module.Finite A V] [Finite ι]
    (ρ : G →* (V ≃ₗ[A] V)) (basis : Module.Basis ι A V) (g : G) :
    (LinearMap.charpoly (descendedRepresentation ρ basis g).toLinearMap).map
        (algebraMap (representationField (K := K) ρ basis) A) =
      LinearMap.charpoly (ρ g).toLinearMap := by
  rw [← LinearMap.charpoly_toMatrix
      (descendedRepresentation ρ basis g).toLinearMap
      (Pi.basisFun (representationField (K := K) ρ basis) ι),
    ← LinearMap.charpoly_toMatrix (ρ g).toLinearMap basis,
    ← Matrix.charpoly_map,
    descendedRepresentation_toMatrix_map]

theorem transportedRepresentation_charpoly_map
    {A B G V ι : Type*} [Field A] [Field B] [Group G]
    [AddCommGroup V] [Module B V] [Module.Finite B V] [Finite ι]
    (equiv : A ≃+* B) (ρ : G →* (V ≃ₗ[B] V))
    (basis : Module.Basis ι B V) (g : G) :
    (LinearMap.charpoly
      (transportedRepresentation equiv ρ basis g).toLinearMap).map
        equiv.toRingHom =
      LinearMap.charpoly (ρ g).toLinearMap := by
  rw [← LinearMap.charpoly_toMatrix
      (transportedRepresentation equiv ρ basis g).toLinearMap
      (Pi.basisFun A ι),
    ← LinearMap.charpoly_toMatrix (ρ g).toLinearMap basis,
    ← Matrix.charpoly_map]
  change ((LinearMap.toMatrix (Pi.basisFun A ι) (Pi.basisFun A ι)
    (transportedRepresentation equiv ρ basis g).toLinearMap).map equiv).charpoly = _
  rw [transportedRepresentation_toMatrix_map]

theorem ordinaryWittRepresentation_charpoly_map_complex
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) (g : G) :
    (LinearMap.charpoly (ordinaryWittRepresentation χ g).toLinearMap).map
        brauerWittAlgebraicClosureEquivComplex.toRingHom =
      LinearMap.charpoly (FDRep.ρ χ.rep g) :=
  transportedRepresentation_charpoly_map
    brauerWittAlgebraicClosureEquivComplex
    (representationLinearEquiv (FDRep.ρ χ.rep))
    (ordinaryComplexBasis χ) g

theorem ordinaryDescendedRepresentation_charpoly_map_complex
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) (g : G) :
    (LinearMap.charpoly (ordinaryDescendedRepresentation χ g).toLinearMap).map
        (brauerWittAlgebraicClosureEquivComplex.toRingHom.comp
          (algebraMap (OrdinaryRepresentationField χ)
            BrauerWittAlgebraicClosure)) =
      LinearMap.charpoly (FDRep.ρ χ.rep g) := by
  rw [← Polynomial.map_map]
  rw [descendedRepresentation_charpoly_map
    (ordinaryWittRepresentation χ)
    (Pi.basisFun BrauerWittAlgebraicClosure (OrdinaryWittIndex χ)) g]
  exact ordinaryWittRepresentation_charpoly_map_complex χ g

theorem ordinaryStableLattice_charpoly_map_complex
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) (g : G) :
    (stableLatticeIntegralCharpoly (ordinaryDescendedRepresentation χ)
      (ordinaryStableLattice χ) g).map
        ((brauerWittAlgebraicClosureEquivComplex.toRingHom.comp
          (algebraMap (OrdinaryRepresentationField χ)
            BrauerWittAlgebraicClosure)).comp
          (algebraMap (OrdinaryCoefficientRing χ)
            (OrdinaryRepresentationField χ))) =
      LinearMap.charpoly (FDRep.ρ χ.rep g) := by
  rw [← Polynomial.map_map]
  erw [← stableLatticeFieldCharpoly_eq_map (k := OrdinaryRepresentationField χ)
    (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ) g]
  rw [stableLatticeFieldCharpoly_eq_ambient]
  exact ordinaryDescendedRepresentation_charpoly_map_complex χ g

end

end Submission
