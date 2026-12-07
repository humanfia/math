import Submission.PrincipalDefectGroup

namespace Submission

noncomputable section

private theorem brauerIrrep_rep_nontrivial
    {G : Type*} [Group G] (φ : BrauerIrrep G) : Nontrivial φ.rep := by
  letI : Representation.IsIrreducible (FDRep.ρ φ.rep) :=
    IrrepIndex.rep_isIrreducible φ
  apply not_subsingleton_iff_nontrivial.mp
  intro hsub
  letI : Subsingleton φ.rep := hsub
  apply bot_ne_top (α := Subrepresentation (FDRep.ρ φ.rep))
  apply le_antisymm bot_le
  intro v _
  exact Subsingleton.elim v 0

theorem principalBlock_local_brauerPair
    {G : Type} [Group G] [Finite G]
    (u : G) (hu : IsPGroup 2 (Subgroup.zpowers u)) :
    IsBrauerPair (Subgroup.zpowers u)
      (principalBlock
        (Subgroup.centralizer (Subgroup.zpowers u : Set G)))
      (principalBlock G) := by
  let Q := Subgroup.zpowers u
  let H := Subgroup.centralizer (Q : Set G)
  let φ := ordinaryIrrepBrauerNeighbor (trivialOrdinaryIrrep H)
  have hdecomposition : decompositionNumberAtOne
      (trivialOrdinaryIrrep H) φ ≠ 0 :=
    ordinaryIrrepBrauerNeighbor_decompositionNumber_ne_zero
      (trivialOrdinaryIrrep H)
  have hlabel : Quotient.mk' (Sum.inr φ : BlockVertex H) = principalBlock H :=
    (Quotient.sound (show BlockRelated
      (Sum.inl (trivialOrdinaryIrrep H) : BlockVertex H)
      (Sum.inr φ : BlockVertex H) from
        Relation.EqvGen.rel _ _ hdecomposition)).symm
  letI : Nontrivial φ.rep := brauerIrrep_rep_nontrivial φ
  refine ⟨hu, ?_⟩
  rw [← hlabel]
  apply brauerProduct_ne_zero_of_action_ne_zero Q hu (principalBlock G) φ
  have hone := principalBlock_brauerImage_trivial_neighbor_action_eq_one
    (G := G) Q hu
  intro hzero
  exact zero_ne_one (hzero.symm.trans hone)

end

end Submission
