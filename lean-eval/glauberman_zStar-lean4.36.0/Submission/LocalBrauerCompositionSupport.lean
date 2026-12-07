import Submission.LocalBrauerStableFilter

namespace Submission

noncomputable section

set_option synthInstance.maxHeartbeats 200000

attribute [local instance] Fintype.ofFinite

theorem localOrdinaryCoefficientRingBlockFilter_reduction
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (ψ : OrdinaryIrrep (Subgroup.centralizer (Q : Set G))) :
    MonoidAlgebra.mapRingHom (Subgroup.centralizer (Q : Set G))
        (algebraMap (OrdinaryCoefficientRing ψ) BrauerField)
        (localOrdinaryCoefficientRingBlockFilter Q hQ B ψ) =
      brauerHomomorphism Q hQ (blockIdempotentFixed Q B) := by
  rw [localOrdinaryCoefficientRingBlockFilter,
    brauerRamifiedGroupAlgebraReduction_map_witt,
    localBrauerWittBlockFilter_reduction]

private theorem localBrauerIrrep_rep_nontrivial
    {H : Type*} [Group H] (φ : BrauerIrrep H) : Nontrivial φ.rep := by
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

theorem localBrauerTwoAdicBlockFilter_action_eq_one_of_compositionSupport
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (ψ : OrdinaryIrrep (Subgroup.centralizer (Q : Set G)))
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (hdecomposition : decompositionNumberAtOne ψ φ ≠ 0)
    (hlocal : modularGroupAlgebraAction φ
      (brauerHomomorphism Q hQ (blockIdempotentFixed Q B)) ≠ 0) :
    ordinaryTwoAdicGroupAlgebraAction ψ
        (localBrauerTwoAdicBlockFilter Q hQ B) = 1 := by
  have hφone : modularGroupAlgebraAction φ
      (brauerHomomorphism Q hQ (blockIdempotentFixed Q B)) = 1 := by
    rcases brauerHomomorphism_blockIdempotent_action_eq_zero_or_one
      Q hQ B φ with hzero | hone
    · exact (hlocal hzero).elim
    · exact hone
  rcases localBrauerTwoAdicBlockFilter_action_eq_zero_or_one
      Q hQ B ψ with hzero | hone
  · exfalso
    have hstableZero :=
      (localBrauerTwoAdicBlockFilter_action_eq_zero_iff_stable
        Q hQ B ψ).mp hzero
    let aR := localOrdinaryCoefficientRingBlockFilter Q hQ B ψ
    have hreduced :=
      stableLatticeReductionFDRep_groupAlgebraAction_eq_zero
        (k := BrauerField)
        (ordinaryDescendedRepresentation ψ) (ordinaryStableLattice ψ)
        aR hstableZero
    have hreducedZero :
        modularRepresentationAction (ordinaryReducedRepresentation ψ)
            (brauerHomomorphism Q hQ (blockIdempotentFixed Q B)) = 0 := by
      change representationGroupAlgebraAction (ordinaryReducedRepresentation ψ)
          (brauerHomomorphism Q hQ (blockIdempotentFixed Q B)) = 0
      rw [← localOrdinaryCoefficientRingBlockFilter_reduction Q hQ B ψ]
      exact hreduced
    have hreducedComplement :
        modularRepresentationAction (ordinaryReducedRepresentation ψ)
            (1 - brauerHomomorphism Q hQ (blockIdempotentFixed Q B)) = 1 := by
      rw [map_sub, map_one, hreducedZero, sub_zero]
    have hmultiplicity :
        brauerCompositionMultiplicity (ordinaryReducedRepresentation ψ) φ ≠ 0 := by
      intro hzeroMultiplicity
      apply hdecomposition
      rw [decompositionNumberAtOne_eq_compositionMultiplicity,
        hzeroMultiplicity]
      norm_num
    have hfactorComplement : modularGroupAlgebraAction φ
        (1 - brauerHomomorphism Q hQ (blockIdempotentFixed Q B)) = 1 :=
      modularGroupAlgebraAction_eq_one_of_compositionMultiplicity_ne_zero
        (ordinaryReducedRepresentation ψ)
        (1 - brauerHomomorphism Q hQ (blockIdempotentFixed Q B))
        hreducedComplement φ hmultiplicity
    have hfactorZero : modularGroupAlgebraAction φ
        (1 - brauerHomomorphism Q hQ (blockIdempotentFixed Q B)) = 0 := by
      rw [map_sub, map_one, hφone, sub_self]
    letI : Nontrivial φ.rep := localBrauerIrrep_rep_nontrivial φ
    exact zero_ne_one (hfactorZero.symm.trans hfactorComplement)
  · exact hone

theorem decompositionNumberAtOne_eq_zero_of_localFilter_and_brauerAction_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (ψ : OrdinaryIrrep (Subgroup.centralizer (Q : Set G)))
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (hordinary : ordinaryTwoAdicGroupAlgebraAction ψ
      (localBrauerTwoAdicBlockFilter Q hQ B) = 1)
    (hbrauer : modularGroupAlgebraAction φ
      (brauerHomomorphism Q hQ (blockIdempotentFixed Q B)) = 0) :
    decompositionNumberAtOne ψ φ = 0 := by
  by_contra hdecomposition
  have hstable :=
    (localBrauerTwoAdicBlockFilter_action_eq_one_iff_stable
      Q hQ B ψ).mp hordinary
  let aR := localOrdinaryCoefficientRingBlockFilter Q hQ B ψ
  have hreduced :=
    stableLatticeReductionFDRep_groupAlgebraAction_eq_one
      (k := BrauerField)
      (ordinaryDescendedRepresentation ψ) (ordinaryStableLattice ψ)
      aR hstable
  have hreducedOne :
      modularRepresentationAction (ordinaryReducedRepresentation ψ)
          (brauerHomomorphism Q hQ (blockIdempotentFixed Q B)) = 1 := by
    change representationGroupAlgebraAction (ordinaryReducedRepresentation ψ)
        (brauerHomomorphism Q hQ (blockIdempotentFixed Q B)) = 1
    rw [← localOrdinaryCoefficientRingBlockFilter_reduction Q hQ B ψ]
    exact hreduced
  have hmultiplicity :
      brauerCompositionMultiplicity (ordinaryReducedRepresentation ψ) φ ≠ 0 := by
    intro hzeroMultiplicity
    apply hdecomposition
    rw [decompositionNumberAtOne_eq_compositionMultiplicity,
      hzeroMultiplicity]
    norm_num
  have hfactorOne : modularGroupAlgebraAction φ
      (brauerHomomorphism Q hQ (blockIdempotentFixed Q B)) = 1 :=
    modularGroupAlgebraAction_eq_one_of_compositionMultiplicity_ne_zero
      (ordinaryReducedRepresentation ψ)
      (brauerHomomorphism Q hQ (blockIdempotentFixed Q B))
      hreducedOne φ hmultiplicity
  letI : Nontrivial φ.rep := localBrauerIrrep_rep_nontrivial φ
  exact zero_ne_one (hbrauer.symm.trans hfactorOne)

end

end Submission
