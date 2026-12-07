import Submission.Obl.FreeSlack__classify.Coincide
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# The pair analysis of the slot set

Case analysis over the three kinds of slot cells, assembling the separations proved above into
the two conclusions of the statement.
-/

namespace Submission.Obl.FreeSlack__classify

open Imo2025P6

open Submission.Lib.Fooling (BetweenBox)
open Submission.Lib.FoolingSlots (crossRow crossFlag crossFlags)
open Submission.Lib.TightStructure (chainRows)

variable {n : ℕ} [NeZero n]
variable {B : Finset (Point n)} {σ : Fin n → Fin n}
variable {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
variable {x : Point n} {k cst : Fin n}

namespace Ctx

/-- **The classification, without the coincidence hypothesis.** -/
theorem pair_sep_or_exc (C : Ctx B σ L D row col row2 col2 x k cst) {z z' : Point n}
    (hz : SlotF k cst B z) (hz' : SlotF k cst B z') (hne : z ≠ z') :
    (∃ bb ∈ B, BetweenBox z z' bb) ∨ ExcF k cst B x z ∨ ExcF k cst B x z' := by
  rcases hz with ⟨hzk, q, hq, hqB⟩ | ⟨hzk, c, hcB, hcs⟩ | ⟨hz1, hzc⟩
  · -- `z` is a cross flag
    rcases hz' with ⟨hz'k, q', hq', hq'B⟩ | ⟨hz'k, c', hc'B, hcs'⟩ | ⟨hz'1, hzc'⟩
    · exact Or.inl (C.sep_cross_cross ⟨hzk, q, hq, hqB⟩ ⟨hz'k, q', hq', hq'B⟩ hne)
    · rcases C.own_cross_core (z := z') (z' := z) rfl hc'B hz'k hcs' rfl hzk hq hqB hne.symm
        with h | h | h
      · obtain ⟨bb, hb, hbox⟩ := h
        exact Or.inl ⟨bb, hb, Submission.Lib.Fooling.betweenBox_comm hbox⟩
      · exact Or.inr (Or.inr (C.exc_own ⟨hz'k, c', hc'B, hcs'⟩ h))
      · exact Or.inr (Or.inl (C.exc_cross hzk hq hqB h))
    · obtain ⟨bb, hb, hbox⟩ :=
        C.sep_rowk_cross ⟨hz'1, hzc'⟩ ⟨hzk, q, hq, hqB⟩ hne.symm
      exact Or.inl ⟨bb, hb, Submission.Lib.Fooling.betweenBox_comm hbox⟩
  · -- `z` is an own flag
    rcases hz' with ⟨hz'k, q', hq', hq'B⟩ | ⟨hz'k, c', hc'B, hcs'⟩ | ⟨hz'1, hzc'⟩
    · rcases C.own_cross_core rfl hcB hzk hcs rfl hz'k hq' hq'B hne with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (C.exc_own ⟨hzk, c, hcB, hcs⟩ h))
      · exact Or.inr (Or.inr (C.exc_cross hz'k hq' hq'B h))
    · exact Or.inl (C.sep_own_ownS ⟨hzk, c, hcB, hcs⟩ ⟨hz'k, c', hc'B, hcs'⟩ hne)
    · obtain ⟨bb, hb, hbox⟩ :=
        C.sep_rowk_own ⟨hz'1, hzc'⟩ ⟨hzk, c, hcB, hcs⟩ hne.symm
      exact Or.inl ⟨bb, hb, Submission.Lib.Fooling.betweenBox_comm hbox⟩
  · -- `z` is a cell of the cross row
    rcases hz' with ⟨hz'k, q', hq', hq'B⟩ | ⟨hz'k, c', hc'B, hcs'⟩ | ⟨hz'1, hzc'⟩
    · exact Or.inl (C.sep_rowk_cross ⟨hz1, hzc⟩ ⟨hz'k, q', hq', hq'B⟩ hne)
    · exact Or.inl (C.sep_rowk_own ⟨hz1, hzc⟩ ⟨hz'k, c', hc'B, hcs'⟩ hne)
    · exact Or.inl (C.sep_rowk_rowk ⟨hz1, hzc⟩ ⟨hz'1, hzc'⟩ hne)

/-- **The classification under a coincidence: every pair is separated.** -/
theorem pair_sep_of_coincide (C : Ctx B σ L D row col row2 col2 x k cst)
    (hco : ∃ w, CrossFlagF k B w ∧ OwnFlagF k cst B w) {z z' : Point n}
    (hz : SlotF k cst B z) (hz' : SlotF k cst B z') (hne : z ≠ z') :
    ∃ bb ∈ B, BetweenBox z z' bb := by
  rcases hz with ⟨hzk, q, hq, hqB⟩ | ⟨hzk, c, hcB, hcs⟩ | ⟨hz1, hzc⟩
  · rcases hz' with ⟨hz'k, q', hq', hq'B⟩ | ⟨hz'k, c', hc'B, hcs'⟩ | ⟨hz'1, hzc'⟩
    · exact C.sep_cross_cross ⟨hzk, q, hq, hqB⟩ ⟨hz'k, q', hq', hq'B⟩ hne
    · obtain ⟨bb, hb, hbox⟩ := C.own_cross_coincide hco (z := z') (z' := z)
        rfl hc'B hz'k hcs' rfl hzk hq hqB hne.symm
      exact ⟨bb, hb, Submission.Lib.Fooling.betweenBox_comm hbox⟩
    · obtain ⟨bb, hb, hbox⟩ :=
        C.sep_rowk_cross ⟨hz'1, hzc'⟩ ⟨hzk, q, hq, hqB⟩ hne.symm
      exact ⟨bb, hb, Submission.Lib.Fooling.betweenBox_comm hbox⟩
  · rcases hz' with ⟨hz'k, q', hq', hq'B⟩ | ⟨hz'k, c', hc'B, hcs'⟩ | ⟨hz'1, hzc'⟩
    · exact C.own_cross_coincide hco rfl hcB hzk hcs rfl hz'k hq' hq'B hne
    · exact C.sep_own_ownS ⟨hzk, c, hcB, hcs⟩ ⟨hz'k, c', hc'B, hcs'⟩ hne
    · obtain ⟨bb, hb, hbox⟩ :=
        C.sep_rowk_own ⟨hz'1, hzc'⟩ ⟨hzk, c, hcB, hcs⟩ hne.symm
      exact ⟨bb, hb, Submission.Lib.Fooling.betweenBox_comm hbox⟩
  · rcases hz' with ⟨hz'k, q', hq', hq'B⟩ | ⟨hz'k, c', hc'B, hcs'⟩ | ⟨hz'1, hzc'⟩
    · exact C.sep_rowk_cross ⟨hz1, hzc⟩ ⟨hz'k, q', hq', hq'B⟩ hne
    · exact C.sep_rowk_own ⟨hz1, hzc⟩ ⟨hz'k, c', hc'B, hcs'⟩ hne
    · exact C.sep_rowk_rowk ⟨hz1, hzc⟩ ⟨hz'1, hzc'⟩ hne

end Ctx

end Submission.Obl.FreeSlack__classify
