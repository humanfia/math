import Submission.GroupAlgebraActionTransport

namespace Submission

noncomputable section

set_option synthInstance.maxHeartbeats 200000

attribute [local instance] Fintype.ofFinite
local instance {α : Type*} : DecidableEq α := Classical.decEq α

universe u v

theorem monoidAlgebra_mapRingHom_central
    {R S : Type u} {G : Type v} [CommSemiring R] [CommSemiring S] [Group G]
    (f : R →+* S) (e : MonoidAlgebra R G)
    (hecentral : ∀ z, e * z = z * e) :
    ∀ z : MonoidAlgebra S G,
      MonoidAlgebra.mapRingHom G f e * z =
        z * MonoidAlgebra.mapRingHom G f e := by
  intro z
  induction z using MonoidAlgebra.induction_on with
  | of g =>
      have hcommute := congrArg (MonoidAlgebra.mapRingHom G f)
        (hecentral (MonoidAlgebra.of R G g))
      simpa only [map_mul, MonoidAlgebra.of_apply,
        MonoidAlgebra.mapRingHom_single, map_one] using hcommute
  | add left right hleft hright =>
      rw [mul_add, add_mul, hleft, hright]
  | smul r element helement =>
      rw [mul_smul_comm, smul_mul_assoc, helement]

noncomputable def ordinaryCoefficientRingWittBlockIdempotent
    {G : Type*} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    MonoidAlgebra (OrdinaryCoefficientRing χ) G :=
  MonoidAlgebra.mapRingHom G
    (algebraMap BrauerWittRing (OrdinaryCoefficientRing χ))
    (brauerIrrepWittBlockIdempotent φ)

theorem ordinaryStableLattice_wittBlockIdempotent_action_eq_zero_or_one
    {G : Type*} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    stableLatticeGroupAlgebraAction
        (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ)
        (ordinaryCoefficientRingWittBlockIdempotent χ φ) = 0 ∨
      stableLatticeGroupAlgebraAction
        (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ)
        (ordinaryCoefficientRingWittBlockIdempotent χ φ) = 1 := by
  let E := OrdinaryRepresentationField χ
  let A := BrauerWittAlgebraicClosure
  let aR := ordinaryCoefficientRingWittBlockIdempotent χ φ
  let aE : MonoidAlgebra E G := MonoidAlgebra.mapRingHom G
    (algebraMap (OrdinaryCoefficientRing χ) E) aR
  let aA : MonoidAlgebra A G := MonoidAlgebra.mapRingHom G
    (algebraMap E A) aE
  let aC : MonoidAlgebra ℂ G := MonoidAlgebra.mapRingHom G
    brauerWittAlgebraicClosureEquivComplex.toRingHom aA
  have hRidem : IsIdempotentElem aR :=
    (brauerIrrepWittBlockIdempotent_isIdempotent φ).map
      (MonoidAlgebra.mapRingHom G
        (algebraMap BrauerWittRing (OrdinaryCoefficientRing χ)))
  have hEidem : IsIdempotentElem aE := hRidem.map
    (MonoidAlgebra.mapRingHom G
      (algebraMap (OrdinaryCoefficientRing χ) E))
  have hAidem : IsIdempotentElem aA := hEidem.map
    (MonoidAlgebra.mapRingHom G (algebraMap E A))
  have hCidem : IsIdempotentElem aC := hAidem.map
    (MonoidAlgebra.mapRingHom G
      brauerWittAlgebraicClosureEquivComplex.toRingHom)
  have hRcentral : ∀ z, aR * z = z * aR :=
    monoidAlgebra_mapRingHom_central
      (algebraMap BrauerWittRing (OrdinaryCoefficientRing χ)) _
      (brauerIrrepWittBlockIdempotent_central φ)
  have hEcentral : ∀ z, aE * z = z * aE :=
    monoidAlgebra_mapRingHom_central _ _ hRcentral
  have hAcentral : ∀ z, aA * z = z * aA :=
    monoidAlgebra_mapRingHom_central _ _ hEcentral
  have hCcentral : ∀ z, aC * z = z * aC :=
    monoidAlgebra_mapRingHom_central _ _ hAcentral
  letI : Representation.IsIrreducible (FDRep.ρ χ.rep) :=
    IrrepIndex.rep_isIrreducible χ
  have hCaction := irreducible_groupAlgebraAction_eq_zero_or_one
    (FDRep.ρ χ.rep) aC hCidem hCcentral
  have hAaction :=
    representationGroupAlgebraActionOf_eq_zero_or_one_of_toMatrix_map
      brauerWittAlgebraicClosureEquivComplex.toRingHom
      brauerWittAlgebraicClosureEquivComplex.injective
      (linearEquivRepresentation (ordinaryWittRepresentation χ))
      (FDRep.ρ χ.rep)
      (Pi.basisFun A (OrdinaryWittIndex χ))
      (ordinaryComplexBasis χ)
      (fun g ↦ by
        change (LinearMap.toMatrix
            (Pi.basisFun A (OrdinaryWittIndex χ))
            (Pi.basisFun A (OrdinaryWittIndex χ))
            (ordinaryWittRepresentation χ g).toLinearMap).map
              brauerWittAlgebraicClosureEquivComplex.toRingHom =
          LinearMap.toMatrix (ordinaryComplexBasis χ)
            (ordinaryComplexBasis χ) (FDRep.ρ χ.rep g)
        exact ordinaryWittRepresentation_matrix_compatible χ g)
      aA hCaction
  have hEaction :=
    representationGroupAlgebraActionOf_eq_zero_or_one_of_toMatrix_map
      (algebraMap E A) (algebraMap E A).injective
      (linearEquivRepresentation (ordinaryDescendedRepresentation χ))
      (linearEquivRepresentation (ordinaryWittRepresentation χ))
      (Pi.basisFun E (OrdinaryWittIndex χ))
      (Pi.basisFun A (OrdinaryWittIndex χ))
      (fun g ↦ by
        change (LinearMap.toMatrix
            (Pi.basisFun E (OrdinaryWittIndex χ))
            (Pi.basisFun E (OrdinaryWittIndex χ))
            (ordinaryDescendedRepresentation χ g).toLinearMap).map
              (algebraMap E A) =
          LinearMap.toMatrix (Pi.basisFun A (OrdinaryWittIndex χ))
            (Pi.basisFun A (OrdinaryWittIndex χ))
            (ordinaryWittRepresentation χ g).toLinearMap
        exact descendedRepresentation_toMatrix_map
          (ordinaryWittRepresentation χ)
          (Pi.basisFun A (OrdinaryWittIndex χ)) g)
      aE hAaction
  exact stableLatticeGroupAlgebraAction_eq_zero_or_one_of_ambient
    (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ) aR hEaction

end

end Submission
