import Submission.ModularCentralCharacter

namespace Submission

noncomputable section

noncomputable def blockIdempotentCenter
    {G : Type} [Group G] [Finite G] (B : BrauerBlock G) :
    ModularGroupAlgebraCenter G :=
  ⟨blockIdempotent B, by
    rw [Subalgebra.mem_center_iff]
    intro z
    exact (blockIdempotent_mem_center B z).symm⟩

private theorem brauerIrrep_rep_nontrivial_for_blockCharacter
    {G : Type} [Group G] (φ : BrauerIrrep G) : Nontrivial φ.rep := by
  letI : Representation.IsIrreducible (FDRep.ρ φ.rep) :=
    IrrepIndex.rep_isIrreducible φ
  apply not_subsingleton_iff_nontrivial.mp
  intro hsub
  letI : Subsingleton φ.rep := hsub
  apply bot_ne_top (α := Subrepresentation (FDRep.ρ φ.rep))
  apply le_antisymm bot_le
  intro v _
  exact Subsingleton.elim v 0

theorem modularCentralCharacter_eq_one_iff_action_eq_one
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G)
    (z : ModularGroupAlgebraCenter G) :
    modularCentralCharacter φ z = 1 ↔
      modularGroupAlgebraAction φ z.1 = 1 := by
  letI : Nontrivial φ.rep :=
    brauerIrrep_rep_nontrivial_for_blockCharacter φ
  rw [modularGroupAlgebraAction_center_eq_smul_one]
  constructor
  · intro h
    simp [h]
  · intro h
    apply (smul_left_injective BrauerField
      (M := Module.End BrauerField φ.rep) one_ne_zero)
    simpa using h

theorem modularCentralCharacter_blockIdempotent_eq_one_iff
    {G : Type} [Group G] [Finite G]
    (φ : BrauerIrrep G) (B : BrauerBlock G) :
    modularCentralCharacter φ (blockIdempotentCenter B) = 1 ↔
      Quotient.mk' (Sum.inr φ : BlockVertex G) = B := by
  letI : Nontrivial φ.rep :=
    brauerIrrep_rep_nontrivial_for_blockCharacter φ
  rw [modularCentralCharacter_eq_one_iff_action_eq_one]
  rw [show (blockIdempotentCenter B).1 = blockIdempotent B by rfl]
  rw [blockIdempotent_action]
  split_ifs with h
  · constructor
    · intro _
      exact h
    · intro _
      rfl
  · constructor
    · intro hzeroOne
      exact ((zero_ne_one :
        (0 : Module.End BrauerField φ.rep) ≠ 1) hzeroOne).elim
    · intro hmem
      exact (h hmem).elim

end

end Submission
