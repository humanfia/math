/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/PairRowSelection.lean,
branch x0145 through f1e1d91f (OriginalFrameProducts from the same session).
Earlier attributions are retained below.
-/

import Mathlib

namespace Submission.Lib.BR3OriginalMiddle

open Finset
open scoped Classical

/-- A row chosen from a pair population after discarding only pairs
below one quarter of the ORIGINAL independent label mass. -/
structure TrimmedPairRow {Θ : Type*} [Fintype Θ]
    (ν : Θ → ℝ) (q : Θ → Θ → ℝ) where
  pin : Θ
  pin_pos : 0 < ν pin
  law : Θ → ℝ
  nonneg : ∀ θ, 0 ≤ law θ
  total : ∑ θ, law θ = 1
  comparison : ∀ θ, law θ * ν pin ≤ 2 * q pin θ
  source : ∀ θ, 0 < law θ → 0 < q pin θ
  floor : ∀ θ, 0 < law θ → ν pin * ν θ ≤ 4 * q pin θ

/-- Every original row window bound passes to the chosen probability
row with only a factor two. The full original pin mass cancels. -/
theorem TrimmedPairRow.sum_le {Θ : Type*} [Fintype Θ]
    {ν : Θ → ℝ} {q : Θ → Θ → ℝ} (T : TrimmedPairRow ν q)
    (E : Finset Θ) {R : ℝ} (hbound : ∑ θ ∈ E, q T.pin θ ≤ R * ν T.pin) :
    ∑ θ ∈ E, T.law θ ≤ 2 * R := by
  apply (mul_le_mul_iff_left₀ T.pin_pos).mp
  calc
    _ = ∑ θ ∈ E, T.law θ * ν T.pin := sum_mul _ _ _
    _ ≤ ∑ θ ∈ E, 2 * q T.pin θ := sum_le_sum (fun θ _ => T.comparison θ)
    _ = 2 * ∑ θ ∈ E, q T.pin θ := (mul_sum _ _ _).symm
    _ ≤ 2 * (R * ν T.pin) := mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = _ := by ring

/-- There is a row retaining both the original pair support and its
all-radius row caps, with only a factor two in the latter. -/
theorem exists_trimmed_pair_row {Θ : Type*} [Fintype Θ]
    (ν : Θ → ℝ) (hν : ∀ θ, 0 ≤ ν θ) (hν1 : ∑ θ, ν θ = 1)
    (q : Θ → Θ → ℝ) (hq : ∀ a b, 0 ≤ q a b) (hq1 : ∑ a, ∑ b, q a b = 1)
    {K : ℝ} (_hK : 0 ≤ K) (hrow : ∀ a, ∑ b, q a b ≤ K * ν a) :
    Nonempty (TrimmedPairRow ν q) := by
  let good : Θ → Θ → ℝ := fun a b => if ν a * ν b ≤ 4 * q a b then q a b else 0
  let row : Θ → ℝ := fun a => ∑ b, good a b
  have hgood (a b : Θ) : 0 ≤ good a b := by
    dsimp only [good]
    split_ifs <;> first | exact hq a b | exact le_rfl
  have hgood_le (a b : Θ) : good a b ≤ q a b := by
    dsimp only [good]
    split_ifs <;> first | exact le_rfl | exact hq a b
  have hpoint (a b : Θ) : q a b - good a b ≤ (1 / 4) * (ν a * ν b) := by
    dsimp only [good]
    split_ifs with h
    · have hνab := mul_nonneg (hν a) (hν b)
      linarith
    · have h := not_le.mp h
      linarith
  have hsum : (∑ a, row a) ≥ 3 / 4 := by
    have h := sum_le_sum (s := univ) (fun a _ => sum_le_sum (s := univ) (fun b _ => hpoint a b))
    simp only [sum_sub_distrib, ← mul_sum] at h
    simp only [hν1, mul_one, hq1] at h
    change 1 - ∑ a, row a ≤ 1 / 4 at h
    linarith only [h]
  have hex : ∃ a, 0 < row a ∧ ν a ≤ 2 * row a := by
    by_contra! hnone
    have hle : (∑ a, row a) ≤ (1 / 2) * ∑ a, ν a := by
      rw [mul_sum]
      apply sum_le_sum
      intro a _
      by_cases hr : 0 < row a
      · have h := hnone a hr
        linarith
      · linarith [not_lt.mp hr, hν a]
    rw [hν1] at hle
    linarith only [hsum, hle]
  obtain ⟨a, ha, hratio⟩ := hex
  have hrowa : row a ≤ K * ν a := by
    exact (sum_le_sum (fun b _ => hgood_le a b)).trans (hrow a)
  have hνa : 0 < ν a := by
    by_contra! h
    have hz : ν a = 0 := le_antisymm h (hν a)
    rw [hz, mul_zero] at hrowa
    linarith only [hrowa, ha]
  let law : Θ → ℝ := fun b => good a b / row a
  have hlaw (b : Θ) : 0 ≤ law b := div_nonneg (hgood a b) ha.le
  have hsource (b : Θ) (hb : 0 < law b) :
      ν a * ν b ≤ 4 * q a b ∧ 0 < q a b := by
    have hpos : 0 < good a b := (div_pos_iff_of_pos_right ha).mp hb
    have hf : ν a * ν b ≤ 4 * q a b := by
      by_contra h
      simp only [good, ite_eq_right h] at hpos
      exact lt_irrefl _ hpos
    exact ⟨hf, hpos.trans_le (hgood_le a b)⟩
  refine ⟨⟨a, hνa, law, hlaw, ?_, ?_, ?_, ?_⟩⟩
  · dsimp only [law]
    rw [← sum_div]
    exact div_self ha.ne'
  · intro b
    calc
      law b * ν a ≤ law b * (2 * row a) := mul_le_mul_of_nonneg_left hratio (hlaw b)
      _ = 2 * good a b := by dsimp only [law]; field_simp
      _ ≤ 2 * q a b := mul_le_mul_of_nonneg_left (hgood_le a b) (by norm_num)
  · exact fun b hb => (hsource b hb).2
  · exact fun b hb => (hsource b hb).1

end Submission.Lib.BR3OriginalMiddle
