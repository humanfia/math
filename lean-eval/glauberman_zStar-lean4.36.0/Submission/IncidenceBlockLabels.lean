import Submission.IncidenceBlockForward

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

private theorem ordinaryIrrep_rep_nontrivial''
    {G : Type*} [Group G] (χ : OrdinaryIrrep G) : Nontrivial χ.rep := by
  letI : Representation.IsIrreducible (FDRep.ρ χ.rep) :=
    IrrepIndex.rep_isIrreducible χ
  apply not_subsingleton_iff_nontrivial.mp
  intro hsub
  letI : Subsingleton χ.rep := hsub
  apply bot_ne_top (α := Subrepresentation (FDRep.ρ χ.rep))
  apply le_antisymm bot_le
  intro v _
  change v = 0
  exact Subsingleton.elim _ _

theorem exists_decompositionNumberAtOne_ne_zero
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    ∃ φ : BrauerIrrep G, decompositionNumberAtOne χ φ ≠ 0 := by
  classical
  letI : Nontrivial χ.rep := ordinaryIrrep_rep_nontrivial'' χ
  by_contra hnone
  push Not at hnone
  have hzero : ordinaryTwoRegularClassFunction χ = 0 := by
    apply (brauerCharacterBasis G).repr.injective
    ext φ
    simpa [decompositionNumberAtOne] using hnone φ
  have hone := congrArg
    (fun f : BrauerClassFunctions G =>
      f.1 (⟨1, isTwoRegular_one⟩ : TwoRegularElements G)) hzero
  have hdegree : χ.character 1 ≠ 0 := by
    rw [OrdinaryIrrep.character, FDRep.char_one]
    exact_mod_cast (ne_of_gt (Module.finrank_pos :
      0 < Module.finrank ℂ χ.rep))
  exact hdegree (by simpa [ordinaryTwoRegularClassFunction] using hone)

noncomputable def ordinaryIrrepBrauerNeighbor
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    BrauerIrrep G :=
  Classical.choose (exists_decompositionNumberAtOne_ne_zero χ)

theorem ordinaryIrrepBrauerNeighbor_decompositionNumber_ne_zero
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    decompositionNumberAtOne χ (ordinaryIrrepBrauerNeighbor χ) ≠ 0 :=
  Classical.choose_spec (exists_decompositionNumberAtOne_ne_zero χ)

noncomputable def ordinaryIrrepBlockIdempotent
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    MonoidAlgebra BrauerField G :=
  brauerIrrepBlockIdempotent (ordinaryIrrepBrauerNeighbor χ)

noncomputable def blockVertexIdempotent
    {G : Type*} [Group G] [Finite G] :
    BlockVertex G → MonoidAlgebra BrauerField G
  | Sum.inl χ => ordinaryIrrepBlockIdempotent χ
  | Sum.inr φ => brauerIrrepBlockIdempotent φ

theorem blockAdjacent_idempotent_eq
    {G : Type*} [Group G] [Finite G]
    {x y : BlockVertex G} (hxy : BlockAdjacent x y) :
    blockVertexIdempotent x = blockVertexIdempotent y := by
  rcases x with χ | φ <;> rcases y with ψ | ξ
  · exact hxy.elim
  · exact brauerIrrepBlockIdempotent_eq_of_decompositionNumbers_ne_zero
      χ (ordinaryIrrepBrauerNeighbor χ) ξ
      (ordinaryIrrepBrauerNeighbor_decompositionNumber_ne_zero χ) hxy
  · exact (brauerIrrepBlockIdempotent_eq_of_decompositionNumbers_ne_zero
      ψ (ordinaryIrrepBrauerNeighbor ψ) φ
      (ordinaryIrrepBrauerNeighbor_decompositionNumber_ne_zero ψ) hxy).symm
  · exact hxy.elim

theorem blockRelated_idempotent_eq
    {G : Type*} [Group G] [Finite G]
    {x y : BlockVertex G} (hxy : BlockRelated x y) :
    blockVertexIdempotent x = blockVertexIdempotent y := by
  induction hxy with
  | rel x y h => exact blockAdjacent_idempotent_eq h
  | refl x => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

theorem brauerIrrepBlockIdempotent_eq_of_blockRelated
    {G : Type*} [Group G] [Finite G]
    (φ ψ : BrauerIrrep G)
    (hrelated : BlockRelated
      (Sum.inr φ : BlockVertex G) (Sum.inr ψ : BlockVertex G)) :
    brauerIrrepBlockIdempotent φ = brauerIrrepBlockIdempotent ψ := by
  exact blockRelated_idempotent_eq hrelated

end

end Submission
