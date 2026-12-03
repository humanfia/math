import Submission.Obl.br3_affine_block_law_closure_rules.TwoDirectionMass
import Submission.Lib.BR3PacketCut.ConditionalCopies

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3PacketCut

/-- Conditional independent pins give the elementary square-root bound
from two transverse scalar images of a named Frostman source. -/
theorem two_pin_count {P V : Type*} [Fintype P] [Fintype V]
    (p : P → V → ℝ) (μ μ₀ : P → ℝ) (ν : V → ℝ) (x y : P → ℝ) (slope : V → ℝ)
    {K L ε M C δ α s : ℝ} (hp : ∀ a k, 0 ≤ p a k) (hμ₀ : ∀ a, 0 ≤ μ₀ a)
    (hν : ∀ k, 0 ≤ ν k) (hν1 : ∑ k, ν k = 1) (hp1 : ∑ a, ∑ k, p a k = 1)
    (hrow : ∀ a, ∑ k, p a k = μ a) (hK : 0 ≤ K) (hL : 0 ≤ L) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1 / 2)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hδ : 0 < δ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hslope : ∀ k, |slope k| ≤ 1)
    (hpair : ∀ a k, p a k ≤ K * μ a * ν k) (hpoint : ∀ a, μ a ≤ L * μ₀ a)
    (hnear : ∀ a i, ∑ j ∈ univ.filter (fun j => |slope i - slope j| < α), p a j ≤ ε * μ a)
    (hbins : ∀ k, (((univ.filter (fun a => 0 < p a k)).image
      (fun a => ⌊(y a - slope k * x a) / δ⌋)).card : ℝ) ≤ M)
    (hcap : ∀ z₀ z₁ : ℝ,
      ∑ a ∈ univ.filter (fun a => |x a - z₀| ≤ 4 * δ / α ∧ |y a - z₁| ≤ 4 * δ / α),
        μ₀ a ≤ C * (4 * δ / α) ^ s) :
    1 ≤ 2 * K ^ 2 * L * M ^ 2 * (C * (4 * δ / α) ^ s) := by
  classical
  let R := fun i j => |slope i - slope j| < α
  let w := fun a i j => conditionalCopyLaw p ((a, i), j)
  have hμ (a : P) : 0 ≤ μ a := by rw [← hrow a]; exact sum_nonneg (fun k _ => hp a k)
  have hw (a : P) (i j : V) : 0 ≤ w a i j := conditionalCopyLaw_nonneg p hp _
  have hwrow (a : P) (i : V) : ∑ j, w a i j = p a i := conditionalCopyLaw_row p hp (a, i)
  have hbad (a : P) (i : V) : ∑ j ∈ univ.filter (R i), w a i j ≤ ε * p a i := by
    by_cases ha : μ a = 0
    · simp only [w, conditionalCopyLaw_eq, hrow, ha, div_zero, sum_const_zero]
      exact mul_nonneg hε (hp a i)
    · have ha0 : 0 < μ a := lt_of_le_of_ne (hμ a) (Ne.symm ha)
      simp only [w, conditionalCopyLaw_eq, hrow, ← sum_div, ← mul_sum]
      apply (div_le_iff₀ ha0).mpr
      have h := mul_le_mul_of_nonneg_left (hnear a i) (hp a i)
      nlinarith only [h]
  have hfarLower : 1 - ε ≤ ∑ a, ∑ i, ∑ j ∈ univ.filter (fun j => ¬ R i j), w a i j := by
    have hpt (a : P) (i : V) : (1 - ε) * p a i ≤
        ∑ j ∈ univ.filter (fun j => ¬ R i j), w a i j := by
      have hs := sum_filter_add_sum_filter_not univ (R i) (w a i)
      rw [hwrow] at hs
      linarith [hbad a i]
    have h := sum_le_sum (s := univ) (fun a _ => sum_le_sum (s := univ) (fun i _ => hpt a i))
    simpa only [← mul_sum, hp1, mul_one] using h
  have hcomp (a : P) (i j : V) : w a i j ≤ K ^ 2 * L * μ₀ a * ν i * ν j := by
    by_cases ha : μ a = 0
    · simp only [w, conditionalCopyLaw_eq, hrow, ha, div_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg K) hL) (hμ₀ a)) (hν i)) (hν j)
    · have ha0 : 0 < μ a := lt_of_le_of_ne (hμ a) (Ne.symm ha)
      have hwcomp : w a i j ≤ K ^ 2 * μ a * ν i * ν j := by
        dsimp only [w]
        rw [conditionalCopyLaw_eq, hrow]
        apply (div_le_iff₀ ha0).mpr
        have h := mul_le_mul (hpair a i) (hpair a j) (hp a j)
          (mul_nonneg (mul_nonneg hK (hμ a)) (hν i))
        nlinarith only [h]
      apply hwcomp.trans
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hpoint a) (sq_nonneg K)) (hν i)) (hν j)
      simpa only [mul_assoc] using h
  let B := M ^ 2 * (C * (4 * δ / α) ^ s)
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) (mul_nonneg hC (Real.rpow_nonneg (by positivity) _))
  have hpairMass (i j : V) (hij : ¬ R i j) :
      ∑ a, w a i j ≤ (K ^ 2 * L * B) * ν i * ν j := by
    let S := univ.filter (fun a => 0 < p a i ∧ 0 < p a j)
    have hzero : ∑ a, w a i j = ∑ a ∈ S, w a i j := by
      symm
      rw [sum_filter]
      apply sum_congr rfl
      intro a _
      by_cases ha : 0 < p a i ∧ 0 < p a j
      · simp only [ite_eq_left ha]
      · obtain hi | hj := not_and_or.mp ha
        · have hz := le_antisymm (not_lt.mp hi) (hp a i)
          simp [w, conditionalCopyLaw_eq, hz]
        · have hz := le_antisymm (not_lt.mp hj) (hp a j)
          simp [w, conditionalCopyLaw_eq, hz]
    have hcount (k : V) (hk : k = i ∨ k = j) :
        ((S.image (fun a => ⌊(y a - slope k * x a) / δ⌋)).card : ℝ) ≤ M := by
      apply le_trans _ (hbins k)
      have hsub : S ⊆ univ.filter (fun a => 0 < p a k) := by
        intro a ha
        obtain ⟨hi, hj⟩ := (mem_filter.mp ha).2
        rcases hk with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ a, by assumption⟩
      exact_mod_cast card_le_card (image_subset_image hsub)
    have hmass : ∑ a ∈ S, μ₀ a ≤ B := by
      have h := two_direction_mass_bound μ₀ hμ₀ S x y hα hα1 hδ hC (not_lt.mp hij) (hslope i) hcap
      apply h.trans
      have hc := mul_le_mul (hcount i (Or.inl rfl)) (hcount j (Or.inr rfl))
        (Nat.cast_nonneg _) hM
      have hc' := mul_le_mul_of_nonneg_right hc
        (mul_nonneg hC (Real.rpow_nonneg (show (0 : ℝ) ≤ 4 * δ / α by positivity) s))
      simpa only [B, pow_two] using hc'
    rw [hzero]
    calc
      _ ≤ ∑ a ∈ S, K ^ 2 * L * μ₀ a * ν i * ν j := sum_le_sum (fun a _ => hcomp a i j)
      _ = (K ^ 2 * L * (∑ a ∈ S, μ₀ a)) * ν i * ν j := by
        simp only [← sum_mul, ← mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmass (mul_nonneg (sq_nonneg K) hL)) (hν i)) (hν j)
  have hfarUpper : ∑ a, ∑ i, ∑ j ∈ univ.filter (fun j => ¬ R i j), w a i j ≤ K ^ 2 * L * B := by
    calc
      _ = ∑ i, ∑ j ∈ univ.filter (fun j => ¬ R i j), ∑ a, w a i j := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
      _ ≤ ∑ i, ∑ j ∈ univ.filter (fun j => ¬ R i j), (K ^ 2 * L * B) * ν i * ν j :=
        sum_le_sum (fun i _ => sum_le_sum (fun j hj => hpairMass i j (mem_filter.mp hj).2))
      _ ≤ ∑ i, ∑ j, (K ^ 2 * L * B) * ν i * ν j := by
        apply sum_le_sum
        intro i _
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun j _ _ => mul_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg K) hL) hB) (hν i)) (hν j))
      _ = _ := by simp only [← mul_sum, hν1, mul_one]
  have h := hfarLower.trans hfarUpper
  dsimp [B] at h
  nlinarith only [h, hεhalf]

end Submission.Obl.br3_affine_block_law_closure_rules
