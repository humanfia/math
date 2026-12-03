/-
Adapted from: here:o032
Finite conditioning begun by session x0226; arbitrary observations and
countable retained profiles developed by session x0295.
-/

import Submission.Lib.BR3Transport
import Submission.Lib.BR3PacketFinite.RelativeEntropy

/-!
Finite conditioning with an unrestricted parent alphabet.  The bounds
depend on the child support or a density ratio, never on the number of
parent values.  These are the conditioning estimates of Section 2 of
the supplied paper, written directly for nonnegative real tables.
-/

namespace Submission.Lib.BR3Homogenization

namespace FiniteConditioning

open Finset
open Submission.Lib.BR3Transport

variable {α β : Type*} [Fintype β]

noncomputable def row (p : α → β → ℝ) (i : α) : ℝ := ∑ j, p i j

theorem row_nonneg {p : α → β → ℝ} (hp : ∀ i j, 0 ≤ p i j) (i : α) :
    0 ≤ row p i := sum_nonneg (fun j _ => hp i j)

theorem entry_le_row {p : α → β → ℝ} (hp : ∀ i j, 0 ≤ p i j) (i : α) (j : β) :
    p i j ≤ row p i := single_le_sum (fun k _ => hp i k) (mem_univ j)

theorem row_pos {p : α → β → ℝ} (hp : ∀ i j, 0 ≤ p i j)
    {i : α} {j : β} (hij : 0 < p i j) : 0 < row p i :=
  hij.trans_le (entry_le_row hp i j)

theorem row_domination {p q : α → β → ℝ} {K : ℝ}
    (hdom : ∀ i j, q i j ≤ K * p i j) (i : α) : row q i ≤ K * row p i := by
  simpa only [row, mul_sum] using sum_le_sum (s := univ) (fun j _ => hdom i j)

/-- Discarding parent values with a small likelihood ratio costs at most eta. -/
theorem likelihood_tail {ι : Type*} [Fintype ι] (u v : ι → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hv1 : ∑ i, v i = 1) {η : ℝ} (hη : 0 ≤ η) :
    (∑ i, if u i < η * v i then u i else 0) ≤ η := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    show (if u i < η * v i then u i else 0) ≤ η * v i from by
      split_ifs with hi
      · exact hi.le
      · exact mul_nonneg hη (hv i))
  simpa only [← mul_sum, hv1, mul_one] using h

/-- On a retained parent, pointwise domination passes to conditional laws. -/
theorem conditional_domination {p q : α → β → ℝ} {K η : ℝ}
    (hp : ∀ i j, 0 ≤ p i j) (hK : 0 ≤ K) (hη : 0 < η)
    (hdom : ∀ i j, q i j ≤ K * p i j)
    {i : α} (hp_row : 0 < row p i) (hq_row : 0 < row q i)
    (hretained : η * row p i ≤ row q i) (j : β) :
    q i j / row q i ≤ (K / η) * (p i j / row p i) := by
  calc
    q i j / row q i ≤ (K * p i j) / row q i :=
      div_le_div_of_nonneg_right (hdom i j) hq_row.le
    _ ≤ (K * p i j) / (η * row p i) :=
      div_le_div_of_nonneg_left (mul_nonneg hK (hp i j))
        (mul_pos hη hp_row) hretained
    _ = _ := by ring

/-- The total probability of very small conditional child masses has no
dependence on the parent alphabet. -/
theorem conditional_small_mass [Fintype α] {p : α → β → ℝ} (hp : ∀ i j, 0 ≤ p i j)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    (∑ i, ∑ j, if p i j < θ * row p i then p i j else 0) ≤
      (Fintype.card β : ℝ) * θ * (∑ i, row p i) := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ =>
      show (if p i j < θ * row p i then p i j else 0) ≤ θ * row p i from by
        split_ifs with hij
        · exact hij.le
        · exact mul_nonneg hθ (row_nonneg hp i)))
  convert h using 1
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  ring

/-- A lower bound on every retained conditional mass bounds the retained
child support, even when the parent has arbitrarily small probability. -/
theorem support_count {p : α → β → ℝ} (hp : ∀ i j, 0 ≤ p i j)
    {i : α} (hi : 0 < row p i) (S : Finset β) {δ : ℝ}
    (hS : ∀ j ∈ S, δ * row p i ≤ p i j) : (S.card : ℝ) * δ ≤ 1 := by
  have h₁ := sum_le_sum (fun j hj => hS j hj)
  have h₂ : ∑ j ∈ S, p i j ≤ row p i :=
    sum_le_univ_sum_of_nonneg (fun j => hp i j)
  have h₃ : (S.card : ℝ) * δ * row p i ≤ row p i := by
    simpa only [sum_const, nsmul_eq_mul, mul_assoc] using h₁.trans h₂
  exact (mul_le_mul_iff_left₀ hi).mp (by simpa only [one_mul] using h₃)

variable [Fintype α]

/-- Natural-log conditional entropy, with zero rows contributing zero. -/
noncomputable def conditionalEntropy (p : α → β → ℝ) : ℝ :=
  -(∑ i, ∑ j, p i j * Real.log (p i j / row p i))

noncomputable def crossConditionalEntropy (q p : α → β → ℝ) : ℝ :=
  -(∑ i, ∑ j, q i j * Real.log (p i j / row p i))

noncomputable def relativeEntropy {ι : Type*} [Fintype ι] (q p : ι → ℝ) : ℝ :=
  ∑ i, q i * Real.log (q i / p i)

/-- Gibbs' inequality, including unequal total masses. -/
theorem relativeEntropy_nonneg {ι : Type*} [Fintype ι] (q p : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, 0 ≤ p i)
    (hsupport : ∀ i, 0 < q i → 0 < p i) (htotal : ∑ i, p i ≤ ∑ i, q i) :
    0 ≤ relativeEntropy q p := by
  have heq : relativeEntropy q p = ∑ i, q i * (Real.log (q i) - Real.log (p i)) := by
    apply sum_congr rfl
    intro i _
    rcases eq_or_lt_of_le (hq i) with hi | hi
    · simp [← hi]
    · rw [Real.log_div hi.ne' (hsupport i hi).ne']
  rw [heq]
  by_cases hzero : ∑ i, q i = 0
  · have hqzero (i : ι) : q i = 0 := by
      have hle := single_le_sum (fun i _ => hq i) (mem_univ i)
      rw [hzero] at hle
      exact le_antisymm hle (hq i)
    simp only [hqzero, zero_mul, sum_const_zero, le_refl]
  have hqpos : 0 < ∑ i, q i :=
    lt_of_le_of_ne (sum_nonneg (fun i _ => hq i)) (Ne.symm hzero)
  have hppos : 0 < ∑ i, p i := by
    obtain ⟨i, _, hi⟩ := (sum_pos_iff_of_nonneg (fun i _ => hq i)).mp hqpos
    exact (hsupport i hi).trans_le (single_le_sum (fun i _ => hp i) (mem_univ i))
  have hlower := Submission.Lib.BR3PacketFinite.Information.homogeneous_log_sum
    univ p q (fun i _ => hp i) (fun i _ => hq i) (fun i _ => hsupport i)
  exact (mul_nonneg hqpos.le (sub_nonneg.mpr (Real.log_le_log hppos htotal))).trans hlower

/-- A density upper bound controls the full relative entropy. -/
theorem relativeEntropy_le_log {ι : Type*} [Fintype ι] (q p : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, 0 ≤ p i) (hq1 : ∑ i, q i = 1)
    {K : ℝ} (_hK : 0 < K) (hdom : ∀ i, q i ≤ K * p i) :
    relativeEntropy q p ≤ Real.log K := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    show q i * Real.log (q i / p i) ≤ q i * Real.log K from by
      rcases eq_or_lt_of_le (hq i) with hi | hi
      · simp [← hi]
      · have hpi : 0 < p i := by
          by_contra! hnot
          have hzero := le_antisymm hnot (hp i)
          have := hdom i
          simp only [hzero, mul_zero] at this
          linarith
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (div_pos hi hpi) ((div_le_iff₀ hpi).mpr (hdom i))) hi.le)
  simpa only [relativeEntropy, ← sum_mul, hq1, one_mul] using h

/-- The conditional relative entropy is the joint relative entropy less
the parent relative entropy.  All zero entries are covered by this identity. -/
theorem conditional_relative_identity {p q : α → β → ℝ}
    (hp : ∀ i j, 0 ≤ p i j) (hq : ∀ i j, 0 ≤ q i j)
    (hsupport : ∀ i j, 0 < q i j → 0 < p i j) :
    crossConditionalEntropy q p - conditionalEntropy q =
      relativeEntropy (Function.uncurry q) (Function.uncurry p) -
        relativeEntropy (row q) (row p) := by
  have hterm (i : α) (j : β) :
      q i j * (Real.log (q i j / row q i) - Real.log (p i j / row p i)) =
        q i j * Real.log (q i j / p i j) -
          q i j * Real.log (row q i / row p i) := by
    rcases eq_or_lt_of_le (hq i j) with hij | hij
    · simp [← hij]
    · have hpij := hsupport i j hij
      rw [Real.log_div hij.ne' (row_pos hq hij).ne',
        Real.log_div hpij.ne' (row_pos hp hpij).ne',
        Real.log_div hij.ne' hpij.ne',
        Real.log_div (row_pos hq hij).ne' (row_pos hp hpij).ne']
      ring
  unfold crossConditionalEntropy conditionalEntropy relativeEntropy
  rw [show (-(∑ i, ∑ j, q i j * Real.log (p i j / row p i))) -
      (-(∑ i, ∑ j, q i j * Real.log (q i j / row q i))) =
      ∑ i, ∑ j, q i j * (Real.log (q i j / row q i) -
        Real.log (p i j / row p i)) by
    simp only [mul_sub, sum_sub_distrib]; ring]
  simp_rw [hterm]
  simp only [sum_sub_distrib, Fintype.sum_prod_type, Function.uncurry_apply_pair,
    ← sum_mul]
  rfl

/-- Conditioning costs at most log K under a density loss K. -/
theorem crossConditionalEntropy_sub_le_log {p q : α → β → ℝ}
    (hp : ∀ i j, 0 ≤ p i j) (hq : ∀ i j, 0 ≤ q i j)
    (hp1 : (∑ i, ∑ j, p i j) = 1) (hq1 : (∑ i, ∑ j, q i j) = 1)
    {K : ℝ} (hK : 0 < K) (hdom : ∀ i j, q i j ≤ K * p i j) :
    crossConditionalEntropy q p - conditionalEntropy q ≤ Real.log K := by
  have hsupp (i : α) (j : β) (hij : 0 < q i j) : 0 < p i j := by
    have h := hdom i j
    nlinarith [hp i j]
  have hrowsupp (i : α) (hi : 0 < row q i) : 0 < row p i := by
    have h := row_domination hdom i
    nlinarith [row_nonneg hp i]
  rw [conditional_relative_identity hp hq hsupp]
  have hlower := relativeEntropy_nonneg (row q) (row p)
    (row_nonneg hq) (row_nonneg hp) hrowsupp (by simp only [row, hp1, hq1, le_refl])
  have hupper := relativeEntropy_le_log (Function.uncurry q) (Function.uncurry p)
    (fun ij => hq ij.1 ij.2) (fun ij => hp ij.1 ij.2)
    (by simpa only [Fintype.sum_prod_type, Function.uncurry_apply_pair] using hq1)
    hK (fun ij => hdom ij.1 ij.2)
  linarith

theorem conditionalEntropy_eq_sum {p : α → β → ℝ} (hp : ∀ i j, 0 ≤ p i j) :
    conditionalEntropy p =
      ∑ i, ∑ j, p i j * (Real.log (row p i) - Real.log (p i j)) := by
  simp only [conditionalEntropy, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rcases eq_or_lt_of_le (hp i j) with hij | hij
  · simp [← hij]
  · rw [Real.log_div hij.ne' (row_pos hp hij).ne']
    ring

/-- Bounding the number of positive children controls conditional entropy. -/
theorem conditionalEntropy_le_log_support {p : α → β → ℝ}
    (hp : ∀ i j, 0 ≤ p i j) (hp1 : (∑ i, ∑ j, p i j) = 1)
    {M : ℝ} (_hM : 0 < M)
    (hcount : ∀ i, 0 < row p i →
      ((univ.filter (fun j => 0 < p i j)).card : ℝ) ≤ M) :
    conditionalEntropy p ≤ Real.log M := by
  classical
  have hrow (i : α) :
      (∑ j, p i j * (Real.log (row p i) - Real.log (p i j))) ≤
        row p i * Real.log M := by
    let S := univ.filter (fun j => 0 < p i j)
    have hzero (j : β) (hj : j ∉ S) : p i j = 0 := by
      have hnot : ¬ 0 < p i j := by simpa only [S, mem_filter, mem_univ, true_and] using hj
      exact le_antisymm (le_of_not_gt hnot) (hp i j)
    have hsum : ∑ j ∈ S, p i j = row p i := by
      apply sum_subset (filter_subset _ _)
      intro j _ hj
      exact hzero j hj
    rcases eq_or_lt_of_le (row_nonneg hp i) with hi | hi
    · have hpzero (j : β) : p i j = 0 :=
        le_antisymm (by linarith [entry_le_row hp i j]) (hp i j)
      simp only [hpzero, zero_mul, sum_const_zero, ← hi, le_refl]
    · have hS : S.Nonempty := by
        by_contra! hnot
        rw [hnot, sum_empty] at hsum
        linarith
      have hcard : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
      have hb := sum_mul_log_mass_le_finset S (p i) (fun j _ => hp i j)
      rw [hsum] at hb
      have hsum' :
          (∑ j ∈ S, p i j * (Real.log (row p i) - Real.log (p i j))) =
            ∑ j, p i j * (Real.log (row p i) - Real.log (p i j)) := by
        apply sum_subset (filter_subset _ _)
        intro j _ hj
        rw [hzero j hj, zero_mul]
      rw [hsum'] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log hcard (hcount i hi)) hi.le)
  rw [conditionalEntropy_eq_sum hp]
  have h := sum_le_sum (s := univ) (fun i _ => hrow i)
  simpa only [← sum_mul, row, hp1, one_mul] using h

/-- A homogeneous bin of the original conditional masses remains an entropy
bin after any bounded density change.  The law of the parent may change. -/
theorem entropy_bounds_of_conditional_bin {p q : α → β → ℝ}
    (hp : ∀ i j, 0 ≤ p i j) (hq : ∀ i j, 0 ≤ q i j)
    (hp1 : (∑ i, ∑ j, p i j) = 1) (hq1 : (∑ i, ∑ j, q i j) = 1)
    {K δ U : ℝ} (hK : 0 < K) (hδ : 0 < δ)
    (hdom : ∀ i j, q i j ≤ K * p i j)
    (hbin : ∀ i j, 0 < q i j →
      δ ≤ p i j / row p i ∧ p i j / row p i ≤ U) :
    -Real.log U - Real.log K ≤ conditionalEntropy q ∧
      conditionalEntropy q ≤ -Real.log δ := by
  classical
  have hsupp (i : α) (j : β) (hij : 0 < q i j) : 0 < p i j := by
    have h := hdom i j
    nlinarith [hp i j]
  have hcross : -Real.log U ≤ crossConditionalEntropy q p := by
    have hterm (i : α) (j : β) :
        q i j * Real.log (p i j / row p i) ≤ q i j * Real.log U := by
      rcases eq_or_lt_of_le (hq i j) with hij | hij
      · simp [← hij]
      · have hpij := hsupp i j hij
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (div_pos hpij (row_pos hp hpij)) (hbin i j hij).2) hij.le
    have h := sum_le_sum (s := univ) (fun i _ =>
      sum_le_sum (s := univ) (fun j _ => hterm i j))
    simp only [← sum_mul, hq1, one_mul] at h
    unfold crossConditionalEntropy
    linarith
  constructor
  · have h := crossConditionalEntropy_sub_le_log hp hq hp1 hq1 hK hdom
    linarith
  · have hcount (i : α) (hi : 0 < row q i) :
        ((univ.filter (fun j => 0 < q i j)).card : ℝ) ≤ 1 / δ := by
      have hpi : 0 < row p i := by
        have h := row_domination hdom i
        nlinarith [row_nonneg hp i]
      have h := support_count hp hpi (univ.filter (fun j => 0 < q i j))
        (δ := δ) (fun j hj => (le_div_iff₀ hpi).mp (hbin i j (mem_filter.mp hj).2).1)
      exact (le_div_iff₀ hδ).mpr h
    have h := conditionalEntropy_le_log_support hq hq1 (one_div_pos.mpr hδ) hcount
    simpa only [one_div, Real.log_inv] using h

/-- The small-child estimate uses the retained support size, rather than
the full ambient child alphabet. -/
theorem conditional_small_mass_support {p : α → β → ℝ}
    (hp : ∀ i j, 0 ≤ p i j) {M θ : ℝ} (_hM : 0 ≤ M) (hθ : 0 ≤ θ)
    (hcount : ∀ i, 0 < row p i →
      ((univ.filter (fun j => 0 < p i j)).card : ℝ) ≤ M) :
    (∑ i, ∑ j, if p i j < θ * row p i then p i j else 0) ≤
      M * θ * (∑ i, row p i) := by
  classical
  have hrow (i : α) :
      (∑ j, if p i j < θ * row p i then p i j else 0) ≤ M * θ * row p i := by
    rcases eq_or_lt_of_le (row_nonneg hp i) with hi | hi
    · have hzero (j : β) : p i j = 0 :=
        le_antisymm (by linarith [entry_le_row hp i j]) (hp i j)
      simp [hzero, ← hi]
    · let S := univ.filter (fun j => 0 < p i j)
      have hzero (j : β) (hj : j ∉ S) : p i j = 0 := by
        have hnot : ¬ 0 < p i j := by simpa only [S, mem_filter, mem_univ, true_and] using hj
        exact le_antisymm (le_of_not_gt hnot) (hp i j)
      have heq : (∑ j, if p i j < θ * row p i then p i j else 0) =
          ∑ j ∈ S, if p i j < θ * row p i then p i j else 0 := by
        symm
        apply sum_subset (filter_subset _ _)
        intro j _ hj
        simp [hzero j hj]
      rw [heq]
      calc
        _ ≤ ∑ _j ∈ S, θ * row p i := sum_le_sum (fun j _ => by
          split_ifs with hj
          · exact hj.le
          · exact mul_nonneg hθ hi.le)
        _ = (S.card : ℝ) * (θ * row p i) := by simp
        _ ≤ M * θ * row p i := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
            (hcount i hi) (mul_nonneg hθ hi.le)
  have h := sum_le_sum (s := univ) (fun i _ => hrow i)
  simpa only [← mul_sum, mul_assoc] using h

/-- Away from parent likelihood tails, domination bounds the sampled
conditional masses from above. -/
theorem conditional_large_mass {p q : α → β → ℝ}
    (hp : ∀ i j, 0 ≤ p i j) (hq : ∀ i j, 0 ≤ q i j)
    (hp1 : (∑ i, ∑ j, p i j) = 1) {K η U : ℝ}
    (hK : 0 < K) (hη : 0 < η)
    (hdom : ∀ i j, q i j ≤ K * p i j)
    (hupper : ∀ i j, 0 < q i j → p i j / row p i ≤ U) :
    (∑ i, ∑ j, if (K / η) * U < q i j / row q i then q i j else 0) ≤ η := by
  have hpoint (i : α) (j : β) :
      (if (K / η) * U < q i j / row q i then q i j else 0) ≤
        if row q i < η * row p i then q i j else 0 := by
    by_cases hi : row q i < η * row p i
    · rw [ite_eq_left hi]
      split_ifs
      · exact le_rfl
      · exact hq i j
    · rw [ite_eq_right hi]
      by_cases hij : q i j = 0
      · simp [hij]
      have hqij : 0 < q i j := lt_of_le_of_ne (hq i j) (Ne.symm hij)
      have hpij : 0 < p i j := by nlinarith [hdom i j, hp i j]
      have h := conditional_domination hp hK.le hη hdom (row_pos hp hpij)
        (row_pos hq hqij) (le_of_not_gt hi) j
      have hu := mul_le_mul_of_nonneg_left (hupper i j hqij) (div_nonneg hK.le hη.le)
      rw [ite_eq_right (not_lt_of_ge (h.trans hu))]
  have h := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => hpoint i j))
  have hsum : (∑ i, ∑ j, if row q i < η * row p i then q i j else 0) =
      ∑ i, if row q i < η * row p i then row q i else 0 := by
    apply sum_congr rfl
    intro i _
    split_ifs <;> simp [row]
  rw [hsum] at h
  exact h.trans (likelihood_tail (row q) (row p) (row_nonneg hp) hp1 hη.le)

/-- A homogeneous bin retains two-sided bounds on sampled conditional
masses outside probability at most 2 eta, under any dominated law. -/
theorem conditional_bin_mass_tail {p q : α → β → ℝ}
    (hp : ∀ i j, 0 ≤ p i j) (hq : ∀ i j, 0 ≤ q i j)
    (hp1 : (∑ i, ∑ j, p i j) = 1) (hq1 : (∑ i, ∑ j, q i j) = 1)
    {K δ U η : ℝ} (hK : 0 < K) (hδ : 0 < δ) (hη : 0 < η)
    (hdom : ∀ i j, q i j ≤ K * p i j)
    (hbin : ∀ i j, 0 < q i j →
      δ ≤ p i j / row p i ∧ p i j / row p i ≤ U) :
    (∑ i, ∑ j, if q i j / row q i < η * δ ∨
      (K / η) * U < q i j / row q i then q i j else 0) ≤ 2 * η := by
  classical
  have hcount (i : α) (hi : 0 < row q i) :
      ((univ.filter (fun j => 0 < q i j)).card : ℝ) ≤ 1 / δ := by
    have hpi : 0 < row p i := by
      have h := row_domination hdom i
      nlinarith [row_nonneg hp i]
    have h := support_count hp hpi (univ.filter (fun j => 0 < q i j))
      (δ := δ) (fun j hj => (le_div_iff₀ hpi).mp (hbin i j (mem_filter.mp hj).2).1)
    exact (le_div_iff₀ hδ).mpr h
  have hsmall := conditional_small_mass_support hq (one_div_nonneg.mpr hδ.le)
    (mul_nonneg hη.le hδ.le) hcount
  have hsmall' :
      (∑ i, ∑ j, if q i j / row q i < η * δ then q i j else 0) ≤ η := by
    have heq (i : α) (j : β) :
        (if q i j / row q i < η * δ then q i j else 0) =
          if q i j < (η * δ) * row q i then q i j else 0 := by
      rcases eq_or_lt_of_le (row_nonneg hq i) with hi | hi
      · have hij : q i j = 0 :=
          le_antisymm (by linarith [entry_le_row hq i j]) (hq i j)
        simp [hij]
      · simp only [div_lt_iff₀ hi]
    simp_rw [heq]
    have hcancel : 1 / δ * (η * δ) = η := by field_simp
    simpa only [row, hq1, mul_one, hcancel] using hsmall
  have hlarge := conditional_large_mass hp hq hp1 hK hη hdom
    (fun i j hij => (hbin i j hij).2)
  have hpoint (i : α) (j : β) :
      (if q i j / row q i < η * δ ∨ (K / η) * U < q i j / row q i then q i j else 0) ≤
        (if q i j / row q i < η * δ then q i j else 0) +
          (if (K / η) * U < q i j / row q i then q i j else 0) := by
    split_ifs <;> first | linarith [hq i j] | tauto
  have h := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => hpoint i j))
  simp only [sum_add_distrib] at h
  linarith

/-- The normalized form used in homogeneous entropy profiles. -/
theorem normalized_entropy_bounds_of_bin {p q : α → β → ℝ}
    (hp : ∀ i j, 0 ≤ p i j) (hq : ∀ i j, 0 ≤ q i j)
    (hp1 : (∑ i, ∑ j, p i j) = 1) (hq1 : (∑ i, ∑ j, q i j) = 1)
    {e K d a : ℝ} (he : 0 < e) (he1 : e < 1) (hK : 0 < K)
    (hdom : ∀ i j, q i j ≤ K * p i j)
    (hbin : ∀ i j, 0 < q i j →
      e ^ (d + a) ≤ p i j / row p i ∧ p i j / row p i ≤ e ^ d) :
    d - Real.log K / Real.log (1 / e) ≤ conditionalEntropy q / Real.log (1 / e) ∧
      conditionalEntropy q / Real.log (1 / e) ≤ d + a := by
  have hell : 0 < Real.log (1 / e) := Real.log_pos ((one_lt_div he).mpr he1)
  have hlog : Real.log e = -Real.log (1 / e) := by simp only [one_div, Real.log_inv, neg_neg]
  have h := entropy_bounds_of_conditional_bin hp hq hp1 hq1 hK
    (Real.rpow_pos_of_pos he (d + a)) hdom hbin
  simp only [Real.log_rpow he, hlog] at h
  constructor
  · apply (le_div_iff₀ hell).mpr
    have hcancel : (d - Real.log K / Real.log (1 / e)) * Real.log (1 / e) =
        d * Real.log (1 / e) - Real.log K := by field_simp
    rw [hcancel]
    nlinarith [h.1]
  · apply (div_le_iff₀ hell).mpr
    nlinarith [h.2]

end FiniteConditioning

end Submission.Lib.BR3Homogenization
