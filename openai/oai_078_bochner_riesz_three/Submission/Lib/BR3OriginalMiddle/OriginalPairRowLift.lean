/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/OriginalPairRowLift.lean,
branch x0145 through f1e1d91f (OriginalFrameProducts from the same session).
Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.PairRowSelection
import Submission.Lib.BR3PacketCut.ConditionalCopies

/-!
The conditional-copy comparison below specializes the summation argument
from this LOT tree, o211, x0838, commit0c391f19,
Submission/Obl/br3_affine_block_law_closure_rules/ParameterPairs.lean.
That file uses the accepted BR3PacketCut.ConditionalCopies identities.
The row selection and lift here retain the original pinned column.
-/

namespace Submission.Lib.BR3OriginalMiddle

open Finset Submission.Lib.BR3PacketCut
open scoped Classical

noncomputable def originalLabelPair {P Θ : Type*} [Fintype P] [Fintype Θ]
    (π : P → Θ → ℝ) (a b : Θ) : ℝ := ∑ x, conditionalCopyLaw π ((x, a), b)

theorem originalLabelPair_row {P Θ : Type*} [Fintype P] [Fintype Θ]
    (π : P → Θ → ℝ) (hp : ∀ x a, 0 ≤ π x a) (ν : Θ → ℝ)
    (hcol : ∀ a, ∑ x, π x a = ν a) (a : Θ) :
    ∑ b, originalLabelPair π a b = ν a := by
  unfold originalLabelPair
  rw [sum_comm]
  simp_rw [conditionalCopyLaw_row π hp]
  exact hcol a

/-- Apply the row selection to any probability law dominated by the
original two-label marginal. -/
theorem exists_original_pair_row {P Θ : Type*} [Fintype P] [Fintype Θ]
    (π : P → Θ → ℝ) (hp : ∀ x a, 0 ≤ π x a) (ν : Θ → ℝ)
    (hν : ∀ a, 0 ≤ ν a) (hν1 : ∑ a, ν a = 1)
    (hcol : ∀ a, ∑ x, π x a = ν a)
    (q : Θ → Θ → ℝ) (hq : ∀ a b, 0 ≤ q a b) (hq1 : ∑ a, ∑ b, q a b = 1)
    {K : ℝ} (hK : 0 ≤ K) (hdom : ∀ a b, q a b ≤ K * originalLabelPair π a b) :
    Nonempty (TrimmedPairRow ν q) := by
  apply exists_trimmed_pair_row ν hν hν1 q hq hq1 hK
  intro a
  calc
    _ ≤ ∑ b, K * originalLabelPair π a b := sum_le_sum (fun b _ => hdom a b)
    _ = K * ν a := by rw [← mul_sum, originalLabelPair_row π hp ν hcol]

/-- The actual copy at the free label is compared with its ORIGINAL
label law. The pinned point column stays named throughout. -/
theorem conditionalCopyLaw_pinned_column_bound {P Θ : Type*} [Fintype P] [Fintype Θ]
    (π : P → Θ → ℝ) (hp : ∀ x a, 0 ≤ π x a) (ν : Θ → ℝ)
    (hν : ∀ a, 0 ≤ ν a) {B : ℝ} (hB : 0 ≤ B)
    (hpair : ∀ x b, π x b ≤ B * (∑ a, π x a) * ν b) (x : P) (a b : Θ) :
    conditionalCopyLaw π ((x, a), b) ≤ B * π x a * ν b := by
  rw [conditionalCopyLaw_eq]
  by_cases hz : (∑ c, π x c) = 0
  · rw [hz, div_zero]
    exact mul_nonneg (mul_nonneg hB (hp x a)) (hν b)
  · have hsum : 0 < ∑ c, π x c :=
      lt_of_le_of_ne (sum_nonneg (fun c _ => hp x c)) (Ne.symm hz)
    apply (div_le_iff₀ hsum).mpr
    calc
      _ ≤ π x a * (B * (∑ c, π x c) * ν b) :=
        mul_le_mul_of_nonneg_left (hpair x b) (hp x a)
      _ = _ := by ring

theorem conditionalCopyLaw_positive_columns {P Θ : Type*} [Fintype P] [Fintype Θ]
    (π : P → Θ → ℝ) (hp : ∀ x a, 0 ≤ π x a)
    {x : P} {a b : Θ} (h : 0 < conditionalCopyLaw π ((x, a), b)) :
    0 < π x a ∧ 0 < π x b := by
  constructor
  · by_contra! hz
    have heq := le_antisymm hz (hp x a)
    rw [conditionalCopyLaw_eq, heq, zero_mul, zero_div] at h
    exact lt_irrefl _ h
  · by_contra! hz
    have heq := le_antisymm hz (hp x b)
    rw [conditionalCopyLaw_eq, heq, mul_zero, zero_div] at h
    exact lt_irrefl _ h

/-- Lift the selected pair row through the ACTUAL original conditional
copy law. Its point comparison is precisely the original pinned
column, and its label comparison is the selected direction row. -/
theorem original_pair_row_lift_spec {P Θ : Type*} [Fintype P] [Fintype Θ]
    (π : P → Θ → ℝ) (hp : ∀ x a, 0 ≤ π x a) (ν : Θ → ℝ)
    (hν : ∀ a, 0 ≤ ν a) (hcol : ∀ a, ∑ x, π x a = ν a)
    {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hpair : ∀ x b, π x b ≤ B * (∑ a, π x a) * ν b)
    (q : Θ → Θ → ℝ) (hdom : ∀ a b, q a b ≤ K * originalLabelPair π a b)
    (T : TrimmedPairRow ν q) :
    let μ := fun x => π x T.pin / ν T.pin
    let joint := fun x b => T.law b * conditionalCopyLaw π ((x, T.pin), b) /
      originalLabelPair π T.pin b
    (∀ x, 0 ≤ μ x) ∧ (∑ x, μ x) = 1 ∧
      (∀ x b, 0 ≤ joint x b) ∧ (∑ x, ∑ b, joint x b) = 1 ∧
      (∀ x b, joint x b ≤ (4 * B * K) * μ x * T.law b) ∧
      (∀ x b, 0 < joint x b → 0 < π x T.pin ∧ 0 < π x b ∧ 0 < q T.pin b) := by
  let μ := fun x => π x T.pin / ν T.pin
  let C := fun x b => conditionalCopyLaw π ((x, T.pin), b)
  let star := fun b => originalLabelPair π T.pin b
  let joint := fun x b => T.law b * C x b / star b
  have hC (x : P) (b : Θ) : 0 ≤ C x b := conditionalCopyLaw_nonneg π hp _
  have hstar (b : Θ) : 0 ≤ star b := sum_nonneg (fun x _ => hC x b)
  have hstarpos (b : Θ) (hb : 0 < T.law b) : 0 < star b := by
    have hq := (T.source b hb).trans_le (hdom T.pin b)
    by_contra! hs
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hK hs
    exact not_lt_of_ge hnonpos hq
  have hμ (x : P) : 0 ≤ μ x := div_nonneg (hp x T.pin) T.pin_pos.le
  have hμ1 : ∑ x, μ x = 1 := by
    dsimp only [μ]
    rw [← sum_div, hcol, div_self T.pin_pos.ne']
  have hjoint (x : P) (b : Θ) : 0 ≤ joint x b :=
    div_nonneg (mul_nonneg (T.nonneg b) (hC x b)) (hstar b)
  have hjoint_col (b : Θ) : (∑ x, joint x b) = T.law b := by
    by_cases hb : 0 < T.law b
    · have hs := hstarpos b hb
      dsimp only [joint]
      rw [← sum_div, ← mul_sum]
      change T.law b * star b / star b = T.law b
      exact mul_div_cancel_right₀ _ hs.ne'
    · have hz : T.law b = 0 := le_antisymm (not_lt.mp hb) (T.nonneg b)
      simp only [joint, hz, zero_mul, zero_div, sum_const_zero]
  have hcomp (x : P) (b : Θ) : joint x b ≤ (4 * B * K) * μ x * T.law b := by
    by_cases hb : 0 < T.law b
    · have hs := hstarpos b hb
      have hfloor : ν T.pin * ν b ≤ 4 * K * star b := by
        exact (T.floor b hb).trans (by
          have hd := mul_le_mul_of_nonneg_left (hdom T.pin b) (by norm_num : (0 : ℝ) ≤ 4)
          simpa only [star, mul_assoc] using hd)
      have hcopy := conditionalCopyLaw_pinned_column_bound π hp ν hν hB hpair x T.pin b
      have hmul : ν T.pin * C x b ≤ (4 * B * K) * π x T.pin * star b := by
        calc
          _ ≤ ν T.pin * (B * π x T.pin * ν b) := mul_le_mul_of_nonneg_left hcopy T.pin_pos.le
          _ = (B * π x T.pin) * (ν T.pin * ν b) := by ring
          _ ≤ (B * π x T.pin) * (4 * K * star b) :=
            mul_le_mul_of_nonneg_left hfloor (mul_nonneg hB (hp x T.pin))
          _ = _ := by ring
      have hratio : C x b / star b ≤ (4 * B * K) * μ x := by
        apply (div_le_iff₀ hs).mpr
        apply (mul_le_mul_iff_right₀ T.pin_pos).mp
        calc
          _ ≤ (4 * B * K) * π x T.pin * star b := hmul
          _ = _ := by dsimp only [μ]; field_simp [T.pin_pos.ne']
      calc
        joint x b = (C x b / star b) * T.law b := by dsimp only [joint]; ring
        _ ≤ ((4 * B * K) * μ x) * T.law b := mul_le_mul_of_nonneg_right hratio (T.nonneg b)
    · have hz : T.law b = 0 := le_antisymm (not_lt.mp hb) (T.nonneg b)
      simp only [joint, hz, zero_mul, zero_div, mul_zero, le_refl]
  refine ⟨hμ, hμ1, hjoint, ?_, hcomp, ?_⟩
  · change (∑ x, ∑ b, joint x b) = 1
    rw [sum_comm]
    simp_rw [hjoint_col]
    exact T.total
  · intro x b hb
    change 0 < joint x b at hb
    have hlawpos : 0 < T.law b := by
      by_contra! h
      have hz := le_antisymm h (T.nonneg b)
      simp only [joint, hz, zero_mul, zero_div] at hb
      exact lt_irrefl _ hb
    have hc : 0 < C x b := by
      by_contra! h
      have hz := le_antisymm h (hC x b)
      simp only [joint, hz, mul_zero, zero_div] at hb
      exact lt_irrefl _ hb
    obtain ⟨hpin, hfree⟩ := conditionalCopyLaw_positive_columns π hp hc
    exact ⟨hpin, hfree, T.source b hlawpos⟩

end Submission.Lib.BR3OriginalMiddle
