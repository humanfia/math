import Submission.OrdinaryStableLattice
import Submission.StableLatticeReduction

namespace Submission

noncomputable section

set_option synthInstance.maxHeartbeats 200000

attribute [local instance] Fintype.ofFinite

abbrev OrdinaryWittIndex
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :=
  Module.Free.ChooseBasisIndex ℂ χ.rep

abbrev OrdinaryRepresentationField
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :=
  representationField (K := BrauerWittFractionField)
    (ordinaryWittRepresentation χ)
    (Pi.basisFun BrauerWittAlgebraicClosure (OrdinaryWittIndex χ))

noncomputable instance ordinaryRepresentationField_finiteDimensional
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    FiniteDimensional BrauerWittFractionField
      (OrdinaryRepresentationField χ) :=
  representationField_finiteDimensional
    (ordinaryWittRepresentation χ)
    (Pi.basisFun BrauerWittAlgebraicClosure (OrdinaryWittIndex χ))

abbrev OrdinaryCoefficientRing
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :=
  BrauerRamifiedRing (OrdinaryRepresentationField χ)

abbrev OrdinaryDescendedSpace
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :=
  OrdinaryWittIndex χ → OrdinaryRepresentationField χ

abbrev ordinaryDescendedRepresentation
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    G →* (OrdinaryDescendedSpace χ ≃ₗ[OrdinaryRepresentationField χ]
      OrdinaryDescendedSpace χ) :=
  descendedRepresentation (ordinaryWittRepresentation χ)
    (Pi.basisFun BrauerWittAlgebraicClosure (OrdinaryWittIndex χ))

noncomputable instance ordinaryDescendedSpace_module
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Module (OrdinaryCoefficientRing χ) (OrdinaryDescendedSpace χ) :=
  Module.compHom (OrdinaryDescendedSpace χ)
    (algebraMap (OrdinaryCoefficientRing χ)
      (OrdinaryRepresentationField χ))

noncomputable instance ordinaryDescendedSpace_scalarTower
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    IsScalarTower (OrdinaryCoefficientRing χ)
      (OrdinaryRepresentationField χ) (OrdinaryDescendedSpace χ) := by
  infer_instance

noncomputable def ordinaryStableLattice
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    StableLattice (OrdinaryCoefficientRing χ)
      (OrdinaryRepresentationField χ) G (OrdinaryDescendedSpace χ)
      (ordinaryDescendedRepresentation χ) := by
  exact Classical.choice (ordinaryIrrep_hasStableLattice χ)

noncomputable instance brauerRamifiedRing_brauerField_algebra
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) :
    Algebra (BrauerRamifiedRing E) BrauerField :=
  ((brauerRamifiedResidueEquiv E).symm.toRingHom.comp
    (IsLocalRing.residue (BrauerRamifiedRing E))).toAlgebra

@[simp]
theorem brauerRamifiedRing_brauerField_algebraMap
    (E : IntermediateField BrauerWittFractionField
      BrauerWittAlgebraicClosure) (x : BrauerRamifiedRing E) :
    algebraMap (BrauerRamifiedRing E) BrauerField x =
      (brauerRamifiedResidueEquiv E).symm
        (IsLocalRing.residue (BrauerRamifiedRing E) x) :=
  rfl

noncomputable def ordinaryReducedRepresentation
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    FDRep BrauerField G :=
  stableLatticeReductionFDRep (k := BrauerField)
    (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ)

theorem ordinaryReducedRepresentation_rho
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    FDRep.ρ (ordinaryReducedRepresentation χ) =
      stableLatticeReductionEndRepresentation (k := BrauerField)
        (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ) :=
  stableLatticeReductionFDRep_rho _ _

end

end Submission
