import Submission.StableLatticeGroupAlgebra
import Submission.RamifiedRootCompatibility

namespace Submission

noncomputable section

set_option synthInstance.maxHeartbeats 200000

attribute [local instance] Fintype.ofFinite

theorem brauerRamifiedGroupAlgebraReduction_map_witt
    {G : Type*} [Group G]
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure)
    [FiniteDimensional BrauerWittFractionField E]
    (a : MonoidAlgebra BrauerWittRing G) :
    MonoidAlgebra.mapRingHom G
        (algebraMap (BrauerRamifiedRing E) BrauerField)
        (MonoidAlgebra.mapRingHom G
          (algebraMap BrauerWittRing (BrauerRamifiedRing E)) a) =
      brauerWittGroupAlgebraReduction G a := by
  ext g
  simp only [MonoidAlgebra.coeff_mapRingHom]
  exact brauerRamifiedReduction_algebraMap_witt E (a.coeff g)

theorem ordinaryCoefficientRing_blockIdempotent_reduction
    {G : Type*} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    MonoidAlgebra.mapRingHom G
        (algebraMap (OrdinaryCoefficientRing χ) BrauerField)
        (MonoidAlgebra.mapRingHom G
          (algebraMap BrauerWittRing (OrdinaryCoefficientRing χ))
          (brauerIrrepWittBlockIdempotent φ)) =
      brauerIrrepBlockIdempotent φ := by
  rw [brauerRamifiedGroupAlgebraReduction_map_witt]
  exact brauerIrrepWittBlockIdempotent_reduction φ

theorem ordinaryReducedRepresentation_blockIdempotent_action_eq_one
    {G : Type*} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G)
    (haction :
      stableLatticeGroupAlgebraAction
          (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ)
          (MonoidAlgebra.mapRingHom G
            (algebraMap BrauerWittRing (OrdinaryCoefficientRing χ))
            (brauerIrrepWittBlockIdempotent φ)) = 1) :
    representationGroupAlgebraAction (ordinaryReducedRepresentation χ)
        (brauerIrrepBlockIdempotent φ) = 1 := by
  rw [← ordinaryCoefficientRing_blockIdempotent_reduction χ φ]
  exact stableLatticeReductionFDRep_groupAlgebraAction_eq_one
    (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ)
    (MonoidAlgebra.mapRingHom G
      (algebraMap BrauerWittRing (OrdinaryCoefficientRing χ))
      (brauerIrrepWittBlockIdempotent φ)) haction

end

end Submission
