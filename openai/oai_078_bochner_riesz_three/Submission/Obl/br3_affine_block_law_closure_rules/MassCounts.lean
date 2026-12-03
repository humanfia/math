import Submission.Obl.br3_affine_block_law_closure_rules.GroupProducts
import Submission.Lib.BR3CellCollision.LabelCover

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

/-- Count retained fine cells from their original lower masses and the
original upper mass of the containing coarse cell. -/
theorem nested_mass_count {Ω C E : Type*} [Fintype Ω] [DecidableEq C] [DecidableEq E]
    (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (Y : Ω → C) (Z : Ω → E)
    (hnest : ∀ a b, Z a = Z b → Y a = Y b) (S : Finset Ω) {L U : ℝ}
    (hL : 0 < L) (hU : 0 ≤ U)
    (hlower : ∀ a ∈ S, L ≤ fiberIn p univ Z (Z a))
    (hupper : ∀ a ∈ S, fiberIn p univ Y (Y a) ≤ U) :
    ((S.image Z).card : ℝ) ≤ ((S.image Y).card : ℝ) * (U / L) := by
  classical
  have hcell (c : C) : (((S.filter (fun a => Y a = c)).image Z).card : ℝ) ≤ U / L := by
    let T := S.filter (fun a => Y a = c)
    let B := T.image Z
    by_cases hne : T.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hne
      have ha₀S := (mem_filter.mp ha₀).1
      have hYa₀ := (mem_filter.mp ha₀).2
      have hmass : ∑ z ∈ B, fiberIn p univ Z z ≤ U := by
        rw [sum_fiberIn_values]
        apply le_trans _ (by simpa only [hYa₀] using hupper a₀ ha₀S)
        apply sum_le_sum_of_subset_of_nonneg
        · intro a ha
          obtain ⟨a', ha', heq⟩ := mem_image.mp (mem_filter.mp ha).2
          have hy := hnest a a' heq.symm
          exact mem_filter.mpr ⟨mem_univ a, hy.trans (mem_filter.mp ha').2⟩
        · intro a _ _
          exact hp a
      have hlow : (B.card : ℝ) * L ≤ ∑ z ∈ B, fiberIn p univ Z z := by
        calc
          _ = ∑ _z ∈ B, L := by simp
          _ ≤ _ := by
            apply sum_le_sum
            intro z hz
            obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
            exact hlower a (mem_filter.mp ha).1
      exact (le_div_iff₀ hL).mpr (hlow.trans hmass)
    · have hz : T = ∅ := not_nonempty_iff_eq_empty.mp hne
      change ((T.image Z).card : ℝ) ≤ _
      simp only [hz, image_empty, card_empty, Nat.cast_zero]
      exact div_nonneg hU hL.le
  have h := Submission.Lib.BR3CellCollision.Cover.image_card_le_of_fibers S Z Y hcell
  simpa only [mul_comm] using h

end Submission.Obl.br3_affine_block_law_closure_rules
