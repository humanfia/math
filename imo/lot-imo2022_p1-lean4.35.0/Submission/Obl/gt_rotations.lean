import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.gt_rotations`

For `p, s > 0` with `p + s = n`, the four-block row `A^p B^p A^s B^s` is valid and none of
the four rotations `A^p B^p A^s B^s`, `B^s A^p B^p A^s`, `A^s B^s A^p B^p`, `B^p A^s B^s A^p`
has its leftmost `n` coins all equal.

The validity is a counting statement: the `A`-coins of a four-block row `A^p B^q A^s _` are
exactly the interval `[0, p)` and the interval `[p + q, p + q + s)`, so there are `p + s` of
them. Each rotation fails `leftmostNSame` because its first block has length `p` or `s`, both
`< n`, and the next block carries the other coin: position `0` and position `p` (or `s`) are
two positions among the leftmost `n` carrying different coins.
-/

namespace Submission.Obl.gt_rotations

open Imo2022P1
open scoped Finset

/-- The four-block row `A^p B^p A^s B^s`. -/
def rot0 (n p s : ℕ) : Row n :=
  fun i => if (i : ℕ) < p then Coin.A else if (i : ℕ) < p + p then Coin.B
    else if (i : ℕ) < p + p + s then Coin.A else Coin.B

/-- The rotation `B^s A^p B^p A^s` of `A^p B^p A^s B^s`. -/
def rot1 (n p s : ℕ) : Row n :=
  fun i => if (i : ℕ) < s then Coin.B else if (i : ℕ) < s + p then Coin.A
    else if (i : ℕ) < s + p + p then Coin.B else Coin.A

/-- The rotation `A^s B^s A^p B^p` of `A^p B^p A^s B^s`. -/
def rot2 (n p s : ℕ) : Row n :=
  fun i => if (i : ℕ) < s then Coin.A else if (i : ℕ) < s + s then Coin.B
    else if (i : ℕ) < s + s + p then Coin.A else Coin.B

/-- The rotation `B^p A^s B^s A^p` of `A^p B^p A^s B^s`. -/
def rot3 (n p s : ℕ) : Row n :=
  fun i => if (i : ℕ) < p then Coin.B else if (i : ℕ) < p + s then Coin.A
    else if (i : ℕ) < p + s + s then Coin.B else Coin.A

/-- In a four-block row `A^p B^q A^s _`, a position carries `A` iff it lies in the
first block or in the third block. -/
lemma four_block_eq_A_iff {n p q s : ℕ} {i : Fin (2 * n)} :
    (if (i : ℕ) < p then Coin.A
      else if (i : ℕ) < p + q then Coin.B
      else if (i : ℕ) < p + q + s then Coin.A else Coin.B) = Coin.A ↔
      ((i : ℕ) < p ∨ (p + q ≤ (i : ℕ) ∧ (i : ℕ) < p + q + s)) := by
  constructor
  · intro hA
    by_cases h1 : (i : ℕ) < p
    · exact Or.inl h1
    · by_cases h2 : (i : ℕ) < p + q
      · rw [ite_eq_right h1, ite_eq_left h2] at hA
        exact absurd hA (by decide)
      · by_cases h3 : (i : ℕ) < p + q + s
        · exact Or.inr ⟨by omega, h3⟩
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at hA
          exact absurd hA (by decide)
  · rintro (h1 | ⟨h2, h3⟩)
    · rw [ite_eq_left h1]
    · rw [ite_eq_right (by omega : ¬ (i : ℕ) < p),
          ite_eq_right (by omega : ¬ (i : ℕ) < p + q), ite_eq_left h3]

/-- A four-block row with `p + q + s < 2 * n` has exactly `p + s` aluminium coins. -/
lemma card_four_block {n p q s : ℕ} (h : p + q + s < 2 * n) :
    #(Finset.univ.filter fun i : Fin (2 * n) =>
        (if (i : ℕ) < p then Coin.A
          else if (i : ℕ) < p + q then Coin.B
          else if (i : ℕ) < p + q + s then Coin.A else Coin.B) = Coin.A) = p + s := by
  have hp2n : p < 2 * n := by omega
  have hpq2n : p + q < 2 * n := by omega
  have hfilter : (Finset.univ.filter fun i : Fin (2 * n) =>
        (if (i : ℕ) < p then Coin.A
          else if (i : ℕ) < p + q then Coin.B
          else if (i : ℕ) < p + q + s then Coin.A else Coin.B) = Coin.A) =
      (Finset.univ.filter fun i : Fin (2 * n) =>
        ((i : ℕ) < p ∨ (p + q ≤ (i : ℕ) ∧ (i : ℕ) < p + q + s))) := by
    apply Finset.filter_congr
    intro i _
    exact four_block_eq_A_iff
  rw [hfilter, Finset.filter_or]
  have h1 : #(Finset.univ.filter fun i : Fin (2 * n) => (i : ℕ) < p) = p := by
    have heq : (Finset.univ.filter fun i : Fin (2 * n) => (i : ℕ) < p)
        = Finset.Iio (⟨p, hp2n⟩ : Fin (2 * n)) := by
      ext i
      simp [Fin.lt_def]
    rw [heq, Fin.card_Iio]
  have h2 : #(Finset.univ.filter fun i : Fin (2 * n) =>
        p + q ≤ (i : ℕ) ∧ (i : ℕ) < p + q + s) = s := by
    have heq : (Finset.univ.filter fun i : Fin (2 * n) =>
          p + q ≤ (i : ℕ) ∧ (i : ℕ) < p + q + s)
        = Finset.Ico (⟨p + q, hpq2n⟩ : Fin (2 * n)) (⟨p + q + s, h⟩ : Fin (2 * n)) := by
      ext i
      simp [Fin.le_def, Fin.lt_def]
    rw [heq, Fin.card_Ico]
    simp only [Fin.val_mk]
    omega
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin (2 * n) => (i : ℕ) < p)
      (Finset.univ.filter fun i : Fin (2 * n) =>
        p + q ≤ (i : ℕ) ∧ (i : ℕ) < p + q + s) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega
  rw [Finset.card_union_of_disjoint hdisj, h1, h2]

/-- If a row takes different values at two positions among the leftmost `n`, then its
leftmost `n` coins are not all equal. -/
lemma not_leftmostNSame_of_ne {n : ℕ} {c : Row n} {j₁ j₂ : Fin (2 * n)}
    (h₁ : (j₁ : ℕ) < n) (h₂ : (j₂ : ℕ) < n) (hne : c j₁ ≠ c j₂) :
    ¬ c.leftmostNSame := by
  intro h
  exact hne (h j₁ j₂ h₁ h₂)

lemma rot0_zero {n p s : ℕ} (hp : 0 < p) (h2n : 0 < 2 * n) :
    rot0 n p s ⟨0, h2n⟩ = Coin.A := by
  simp [rot0, hp]

lemma rot0_p {n p s : ℕ} (hp : 0 < p) (hp2n : p < 2 * n) :
    rot0 n p s ⟨p, hp2n⟩ = Coin.B := by
  unfold rot0
  simp only [Fin.val_mk]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]

lemma rot1_zero {n p s : ℕ} (hs : 0 < s) (h2n : 0 < 2 * n) :
    rot1 n p s ⟨0, h2n⟩ = Coin.B := by
  simp [rot1, hs]

lemma rot1_s {n p s : ℕ} (hp : 0 < p) (hs2n : s < 2 * n) :
    rot1 n p s ⟨s, hs2n⟩ = Coin.A := by
  unfold rot1
  simp only [Fin.val_mk]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]

lemma rot2_zero {n p s : ℕ} (hs : 0 < s) (h2n : 0 < 2 * n) :
    rot2 n p s ⟨0, h2n⟩ = Coin.A := by
  simp [rot2, hs]

lemma rot2_s {n p s : ℕ} (hs : 0 < s) (hs2n : s < 2 * n) :
    rot2 n p s ⟨s, hs2n⟩ = Coin.B := by
  unfold rot2
  simp only [Fin.val_mk]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]

lemma rot3_zero {n p s : ℕ} (hp : 0 < p) (h2n : 0 < 2 * n) :
    rot3 n p s ⟨0, h2n⟩ = Coin.B := by
  simp [rot3, hp]

lemma rot3_p {n p s : ℕ} (hs : 0 < s) (hp2n : p < 2 * n) :
    rot3 n p s ⟨p, hp2n⟩ = Coin.A := by
  unfold rot3
  simp only [Fin.val_mk]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]

/-- The row `A^p B^p A^s B^s` is valid when `p + s = n`. -/
lemma rot0_valid {n p s : ℕ} (hps : p + s = n) (hp : 0 < p) (hs : 0 < s) :
    Row.valid (rot0 n p s) := by
  have h : p + p + s < 2 * n := by omega
  unfold Row.valid rot0
  rw [card_four_block (n := n) (p := p) (q := p) (s := s) h]
  omega

lemma rot0_not_leftmost {n p s : ℕ} (hps : p + s = n) (hp : 0 < p) (hs : 0 < s) :
    ¬ (rot0 n p s).leftmostNSame := by
  have h2n : 0 < 2 * n := by omega
  have hp2n : p < 2 * n := by omega
  have hpn : p < n := by omega
  have h0n : 0 < n := by omega
  refine not_leftmostNSame_of_ne (j₁ := ⟨0, h2n⟩) (j₂ := ⟨p, hp2n⟩) h0n hpn ?_
  rw [rot0_zero hp h2n, rot0_p hp hp2n]
  decide

lemma rot1_not_leftmost {n p s : ℕ} (hps : p + s = n) (hp : 0 < p) (hs : 0 < s) :
    ¬ (rot1 n p s).leftmostNSame := by
  have h2n : 0 < 2 * n := by omega
  have hs2n : s < 2 * n := by omega
  have hsn : s < n := by omega
  have h0n : 0 < n := by omega
  refine not_leftmostNSame_of_ne (j₁ := ⟨0, h2n⟩) (j₂ := ⟨s, hs2n⟩) h0n hsn ?_
  rw [rot1_zero hs h2n, rot1_s hp hs2n]
  decide

lemma rot2_not_leftmost {n p s : ℕ} (hps : p + s = n) (hp : 0 < p) (hs : 0 < s) :
    ¬ (rot2 n p s).leftmostNSame := by
  have h2n : 0 < 2 * n := by omega
  have hs2n : s < 2 * n := by omega
  have hsn : s < n := by omega
  have h0n : 0 < n := by omega
  refine not_leftmostNSame_of_ne (j₁ := ⟨0, h2n⟩) (j₂ := ⟨s, hs2n⟩) h0n hsn ?_
  rw [rot2_zero hs h2n, rot2_s hs hs2n]
  decide

lemma rot3_not_leftmost {n p s : ℕ} (hps : p + s = n) (hp : 0 < p) (hs : 0 < s) :
    ¬ (rot3 n p s).leftmostNSame := by
  have h2n : 0 < 2 * n := by omega
  have hp2n : p < 2 * n := by omega
  have hpn : p < n := by omega
  have h0n : 0 < n := by omega
  refine not_leftmostNSame_of_ne (j₁ := ⟨0, h2n⟩) (j₂ := ⟨p, hp2n⟩) h0n hpn ?_
  rw [rot3_zero hp h2n, rot3_p hs hp2n]
  decide

end Submission.Obl.gt_rotations

open Submission.Obl.gt_rotations

theorem Submission.gt_rotations : ∀ (n p s : ℕ), p + s = n → 0 < p → 0 < s → Imo2022P1.Row.valid (fun i : Fin (2 * n) => if (i : ℕ) < p then Imo2022P1.Coin.A else if (i : ℕ) < p + p then Imo2022P1.Coin.B else if (i : ℕ) < p + p + s then Imo2022P1.Coin.A else Imo2022P1.Coin.B) ∧ ¬ Imo2022P1.Row.leftmostNSame (fun i : Fin (2 * n) => if (i : ℕ) < p then Imo2022P1.Coin.A else if (i : ℕ) < p + p then Imo2022P1.Coin.B else if (i : ℕ) < p + p + s then Imo2022P1.Coin.A else Imo2022P1.Coin.B) ∧ ¬ Imo2022P1.Row.leftmostNSame (fun i : Fin (2 * n) => if (i : ℕ) < s then Imo2022P1.Coin.B else if (i : ℕ) < s + p then Imo2022P1.Coin.A else if (i : ℕ) < s + p + p then Imo2022P1.Coin.B else Imo2022P1.Coin.A) ∧ ¬ Imo2022P1.Row.leftmostNSame (fun i : Fin (2 * n) => if (i : ℕ) < s then Imo2022P1.Coin.A else if (i : ℕ) < s + s then Imo2022P1.Coin.B else if (i : ℕ) < s + s + p then Imo2022P1.Coin.A else Imo2022P1.Coin.B) ∧ ¬ Imo2022P1.Row.leftmostNSame (fun i : Fin (2 * n) => if (i : ℕ) < p then Imo2022P1.Coin.B else if (i : ℕ) < p + s then Imo2022P1.Coin.A else if (i : ℕ) < p + s + s then Imo2022P1.Coin.B else Imo2022P1.Coin.A) := by
  intro n p s hps hp hs
  exact ⟨rot0_valid hps hp hs, rot0_not_leftmost hps hp hs,
    rot1_not_leftmost hps hp hs, rot2_not_leftmost hps hp hs, rot3_not_leftmost hps hp hs⟩
