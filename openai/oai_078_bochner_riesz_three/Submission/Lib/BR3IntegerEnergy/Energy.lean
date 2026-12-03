import Mathlib

namespace Submission.Lib.BR3IntegerEnergy

open Finset

/-- The energy normalization in the frozen theorem is the usual additive energy. -/
theorem collision_count_eq_addEnergy (A B : Finset ℤ) :
    ((((A.product B).product (A.product B)).filter
      (fun p => p.1.1 + p.1.2 = p.2.1 + p.2.2)).card) = A.addEnergy B := by
  exact (addEnergy_eq_card_filter A B).symm

/-- Fixing three entries leaves at most one possible fourth entry. -/
theorem addEnergy_le_card_mul_sq (A B : Finset ℤ) :
    A.addEnergy B ≤ A.card * B.card ^ 2 := by
  rw [addEnergy_eq_card_filter]
  calc
    _ ≤ ((A.product B).product B).card := by
      apply card_le_card_of_injOn (fun p : (ℤ × ℤ) × (ℤ × ℤ) => (p.1, p.2.2))
      · intro p hp
        obtain ⟨hmem, heq⟩ := mem_filter.mp hp
        obtain ⟨hp₁, hp₂⟩ := mem_product.mp hmem
        exact mem_product.mpr ⟨hp₁, (mem_product.mp hp₂).2⟩
      · rintro ⟨⟨a, b⟩, a', b'⟩ hp ⟨⟨c, d⟩, c', d'⟩ ht h
        simp only [Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        have hp' := (mem_filter.mp hp).2
        have ht' := (mem_filter.mp ht).2
        have ha' : a' = c' := by dsimp at hp' ht'; omega
        subst c'
        rfl
    _ = (A.product B).card * B.card := Finset.card_product _ _
    _ = (A.card * B.card) * B.card := congrArg (fun z => z * B.card) (Finset.card_product A B)
    _ = _ := by ring

/-- The symmetric upper bound controls the relative sizes of the two sets. -/
theorem addEnergy_le_sq_mul_card (A B : Finset ℤ) :
    A.addEnergy B ≤ A.card ^ 2 * B.card := by
  rw [addEnergy_comm]
  simpa only [mul_comm] using addEnergy_le_card_mul_sq B A

/-- Large normalized energy forces the first set to be almost as large as the second. -/
theorem cardinal_balance_of_energy {A B : Finset ℤ} (hA : A.Nonempty) (hB : B.Nonempty)
    {L : ℝ} (henergy : (2 : ℝ) ^ (-L) * A.card * (B.card : ℝ) ^ 2 ≤
      (A.addEnergy B : ℝ)) :
    (2 : ℝ) ^ (-L) * B.card ≤ (A.card : ℝ) := by
  have hbound : (A.addEnergy B : ℝ) ≤ (A.card : ℝ) ^ 2 * B.card := by
    exact_mod_cast addEnergy_le_sq_mul_card A B
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have h : ((2 : ℝ) ^ (-L) * B.card) * (A.card * B.card) ≤
      (A.card : ℝ) * (A.card * B.card) := by
    nlinarith [henergy.trans hbound]
  exact (mul_le_mul_iff_left₀ (mul_pos hApos hBpos)).mp h

end Submission.Lib.BR3IntegerEnergy
