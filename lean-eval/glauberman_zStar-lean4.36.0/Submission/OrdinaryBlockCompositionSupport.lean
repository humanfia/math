import Submission.OrdinaryWittBlockAction

namespace Submission

noncomputable section

set_option synthInstance.maxHeartbeats 200000

attribute [local instance] Fintype.ofFinite

universe u v

private theorem brauerIrrep_rep_nontrivial'
    {G : Type*} [Group G] (φ : BrauerIrrep G) : Nontrivial φ.rep := by
  letI : Representation.IsIrreducible (FDRep.ρ φ.rep) :=
    IrrepIndex.rep_isIrreducible φ
  apply not_subsingleton_iff_nontrivial.mp
  intro hsub
  letI : Subsingleton φ.rep := hsub
  apply bot_ne_top (α := Subrepresentation (FDRep.ρ φ.rep))
  apply le_antisymm bot_le
  intro v _
  change v = 0
  exact Subsingleton.elim _ _

theorem stableLatticeReductionFDRep_groupAlgebraAction_eq_zero
    {R K k V : Type u} {G : Type v} [CommRing R] [Nontrivial R]
    [Field K] [Field k] [Algebra R K] [Algebra R k] [Group G]
    [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (a : MonoidAlgebra R G)
    (haction : stableLatticeGroupAlgebraAction ρ L a = 0) :
    representationGroupAlgebraAction
        (stableLatticeReductionFDRep (k := k) ρ L)
        (MonoidAlgebra.mapRingHom G (algebraMap R k) a) = 0 := by
  apply LinearMap.ext
  intro tensor
  change representationGroupAlgebraActionOf
      (stableLatticeReductionEndRepresentation (k := k) ρ L)
      (MonoidAlgebra.mapRingHom G (algebraMap R k) a) tensor = 0
  induction tensor using TensorProduct.induction_on with
  | zero => simp
  | tmul b x =>
      rw [stableLatticeReduction_groupAlgebraAction_tmul]
      have hpoint := LinearMap.congr_fun haction x
      simpa using congrArg (fun y : L.carrier => b ⊗ₜ[R] y) hpoint
  | add left right hleft hright =>
      rw [map_add, hleft, hright, add_zero]

theorem ordinaryStableLattice_wittBlockIdempotent_action_eq_one_of_decompositionNumber_ne_zero
    {G : Type*} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G)
    (hdecomposition : decompositionNumberAtOne χ φ ≠ 0) :
    stableLatticeGroupAlgebraAction
        (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ)
        (ordinaryCoefficientRingWittBlockIdempotent χ φ) = 1 := by
  rcases ordinaryStableLattice_wittBlockIdempotent_action_eq_zero_or_one χ φ with
    hzero | hone
  · exfalso
    let aR := ordinaryCoefficientRingWittBlockIdempotent χ φ
    have hreduced :=
      stableLatticeReductionFDRep_groupAlgebraAction_eq_zero
        (k := BrauerField)
        (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ)
        aR hzero
    have hblockReduction :
        MonoidAlgebra.mapRingHom G
            (algebraMap (OrdinaryCoefficientRing χ) BrauerField) aR =
          brauerIrrepBlockIdempotent φ := by
      simpa only [aR, ordinaryCoefficientRingWittBlockIdempotent] using
        ordinaryCoefficientRing_blockIdempotent_reduction χ φ
    have hreducedZero :
        modularRepresentationAction (ordinaryReducedRepresentation χ)
            (brauerIrrepBlockIdempotent φ) = 0 := by
      change representationGroupAlgebraAction (ordinaryReducedRepresentation χ)
          (brauerIrrepBlockIdempotent φ) = 0
      rw [← hblockReduction]
      exact hreduced
    have hreducedComplement :
        modularRepresentationAction (ordinaryReducedRepresentation χ)
            (1 - brauerIrrepBlockIdempotent φ) = 1 := by
      rw [map_sub, map_one, hreducedZero, sub_zero]
    have hmultiplicity :
        brauerCompositionMultiplicity (ordinaryReducedRepresentation χ) φ ≠ 0 := by
      intro hzeroMultiplicity
      apply hdecomposition
      rw [decompositionNumberAtOne_eq_compositionMultiplicity,
        hzeroMultiplicity]
      norm_num
    have hfactorComplement :
        modularGroupAlgebraAction φ
            (1 - brauerIrrepBlockIdempotent φ) = 1 :=
      modularGroupAlgebraAction_eq_one_of_compositionMultiplicity_ne_zero
        (ordinaryReducedRepresentation χ)
        (1 - brauerIrrepBlockIdempotent φ) hreducedComplement φ hmultiplicity
    have hfactorZero :
        modularGroupAlgebraAction φ
            (1 - brauerIrrepBlockIdempotent φ) = 0 := by
      rw [map_sub, map_one, brauerIrrepBlockIdempotent_action, sub_self]
    letI : Nontrivial φ.rep := brauerIrrep_rep_nontrivial' φ
    exact zero_ne_one (hfactorZero.symm.trans hfactorComplement)
  · exact hone

end

end Submission
