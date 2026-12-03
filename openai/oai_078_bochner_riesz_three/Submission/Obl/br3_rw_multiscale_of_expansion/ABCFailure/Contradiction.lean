import Submission.Obl.br3_rw_multiscale_of_expansion.ABCFailure.Parameters

namespace Submission.Obl.br3_rw_multiscale_of_expansion.ABCFailure

open Finset

/-- Exactly the ABC antecedent in the frozen multiscale implication. -/
def ABC : Prop := ∀ a b g k : ℝ, 0 < b → b ≤ a → a < 1 → a - b < g → g ≤ 1 → 0 < k →
  ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D →
    ∀ A B C : Finset ℝ, A.Nonempty → C.Nonempty →
      (∀ S ∈ ({A, B, C} : Finset (Finset ℝ)),
        (∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) 1) ∧
          ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) →
      (A.card : ℝ) ≤ δ ^ (-a) → δ ^ (-b) ≤ (B.card : ℝ) →
      (∀ (S : Finset ℝ) (u : ℝ), (S = B ∧ u = k ∨ S = C ∧ u = g) →
        ∀ x r : ℝ, δ ≤ r → r ≤ 1 →
          ((S.filter (fun y => |y - x| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ u * S.card) →
      ∃ c ∈ C, ∀ G : Finset (ℝ × ℝ), G ⊆ A.product B →
        δ ^ e * A.card * B.card ≤ (G.card : ℝ) →
        δ ^ (-e) * A.card ≤ ((G.image (fun p => ⌊(p.1 + c * p.2) / δ⌋)).card : ℝ)

/-- The stated ABC principle is false: its independent positive exponent on
`B` is too weak for the asserted cardinality-based expansion. -/
theorem not_ABC : ¬ ABC := by
  classical
  intro habc
  obtain ⟨e, h, D, he, hh, hD, hexpand⟩ :=
    habc (3 / 4) (1 / 2) (1 / 3) (1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨M, hM, hδD, hδ1, hC, hbig⟩ := exists_parameters he hh hD
  have hδ : 0 < delta M := delta_pos hM
  have hsets : ∀ S ∈ ({A M, B M, B M} : Finset (Finset ℝ)),
      (∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → delta M ≤ |x - y| := by
    intro S hS
    have hS' : S = A M ∨ S = B M := by
      simpa only [mem_insert, mem_singleton, or_self] using hS
    rcases hS' with rfl | rfl
    · exact ⟨fun x hx => A_unit hM hx, A_separated hM⟩
    · exact ⟨fun x hx => B_unit hM hx, B_separated hM⟩
  have hAc : ((A M).card : ℝ) ≤ (delta M) ^ (-(3 / 4 : ℝ)) := by
    rw [A_card hM, Nat.cast_pow, delta_rpow_a]
  have hBc : (delta M) ^ (-(1 / 2 : ℝ)) ≤ ((B M).card : ℝ) := by
    rw [B_card hM, Nat.cast_pow, delta_rpow_b]
  have hbnc : ∀ x r : ℝ, delta M ≤ r → r ≤ 1 →
      (((B M).filter (fun y => |y - x| ≤ r)).card : ℝ) ≤
        (delta M) ^ (-h) * r ^ (1 / 3 : ℝ) * (B M).card := by
    intro x r hδr hr
    apply (blockSet_frostman hM x r hδr hr).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (hδ.trans_le hδr).le _))
      (Nat.cast_nonneg _)
  have hnc : ∀ (S : Finset ℝ) (u : ℝ),
      (S = B M ∧ u = 1 / 3 ∨ S = B M ∧ u = 1 / 3) →
        ∀ x r : ℝ, delta M ≤ r → r ≤ 1 →
          ((S.filter (fun y => |y - x| ≤ r)).card : ℝ) ≤
            (delta M) ^ (-h) * r ^ u * S.card := by
    intro S u hcase
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hbnc
  obtain ⟨c, hc, hgood⟩ := hexpand (delta M) hδ hδD (A M) (B M) (B M)
    (A_nonempty hM) (B_nonempty hM) hsets hAc hBc hnc
  have hp : (delta M) ^ e ≤ 1 := Real.rpow_le_one hδ.le hδ1.le he.le
  have hmass : (delta M) ^ e * (A M).card * (B M).card ≤
      (((A M).product (B M)).card : ℝ) := by
    rw [product_eq_sprod, card_product, Nat.cast_mul]
    calc
      _ ≤ 1 * ((A M).card : ℝ) * ((B M).card : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hlower := hgood ((A M).product (B M)) (by intro p hp; exact hp) hmass
  have hupper : ((((A M).product (B M)).image
      (fun p => ⌊(p.1 + c * p.2) / delta M⌋)).card : ℝ) ≤ 6 * (M : ℝ) ^ 3 := by
    exact_mod_cast projection_card_le hM hc
  rw [A_card hM, Nat.cast_pow] at hlower
  have hstrict := mul_lt_mul_of_pos_right hbig (pow_pos (Nat.cast_pos.mpr hM : (0 : ℝ) < M) 3)
  linarith

end Submission.Obl.br3_rw_multiscale_of_expansion.ABCFailure
