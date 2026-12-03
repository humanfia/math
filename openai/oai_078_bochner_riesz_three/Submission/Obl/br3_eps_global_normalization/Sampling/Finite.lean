import Mathlib

/-! Adapted from: here:o005, session x0114, branch x0114-sampling_lib,
commit 537c091, Submission/Lib/BR3Sampling/Finite.lean -/

/-! Global thinning of finite set systems by independent selection. Exponential
penalties allow all lower and upper cardinality constraints to be imposed on
one subset of the union, preserving the union/fiber ratio. -/

namespace Submission.Obl.br3_eps_global_normalization.Sampling

open Finset

variable {X : Type*} [DecidableEq X]

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_aligned_wide_grains_assembly.selW, obligation o171, Submission/Obl/wz_aligned_wide_grains_assembly/RandomSelection.lean:25-27, lib da2150fe199f.
--   where it stands there: namespace Submission.Obl.wz_aligned_wide_grains_assembly | open Finset | section | variable {ι : Type*} [DecidableEq ι]
/-- The probability weight of a subfamily when every object is kept with
probability `p`. -/
def weight (G : Finset X) (p : ℝ) (W : Finset X) : ℝ :=
  p ^ W.card * (1 - p) ^ (G.card - W.card)

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_aligned_wide_grains_assembly.sum_selW, obligation o171, Submission/Obl/wz_aligned_wide_grains_assembly/RandomSelection.lean:35-38, lib da2150fe199f.
--   where it stands there: namespace Submission.Obl.wz_aligned_wide_grains_assembly | open Finset | section | variable {ι : Type*} [DecidableEq ι]
omit [DecidableEq X] in
theorem sum_weight (G : Finset X) (p : ℝ) :
    ∑ W ∈ G.powerset, weight G p W = 1 := by
  unfold weight
  rw [sum_pow_mul_eq_add_pow p (1 - p) G]
  simp

omit [DecidableEq X] in
/-- Nonnegative weights permit finite averaging without a measure space. -/
theorem weight_nonneg (G : Finset X) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (W : Finset X) : 0 ≤ weight G p W := by
  unfold weight
  positivity

/-- Exact product expectation for independent selection. -/
theorem weighted_prod (G : Finset X) (p : ℝ) (a : X → ℝ) :
    ∑ W ∈ G.powerset, weight G p W * ∏ x ∈ W, a x =
      ∏ x ∈ G, (p * a x + (1 - p)) := by
  rw [prod_add]
  apply sum_congr rfl
  intro W hW
  rw [prod_mul_distrib, prod_const, prod_const,
    card_sdiff_of_subset (mem_powerset.mp hW)]
  unfold weight
  ring

/-- Exact exponential moment for the number of selected members of a set. -/
theorem weighted_exp_inter (G A : Finset X) (hAG : A ⊆ G) (p t : ℝ) :
    ∑ W ∈ G.powerset, weight G p W * Real.exp (t * ((W ∩ A).card : ℝ)) =
      (p * Real.exp t + (1 - p)) ^ A.card := by
  have hfilter (W : Finset X) : W.filter (fun x => x ∈ A) = W ∩ A := by
    ext x
    simp
  have hprod (W : Finset X) :
      (∏ x ∈ W, if x ∈ A then Real.exp t else 1) =
        Real.exp (t * ((W ∩ A).card : ℝ)) := by
    rw [prod_ite, prod_const, prod_const_one, mul_one, hfilter]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [← hprod]
  rw [weighted_prod]
  have hite (x : X) : p * (if x ∈ A then Real.exp t else 1) + (1 - p) =
      if x ∈ A then p * Real.exp t + (1 - p) else 1 := by
    split_ifs <;> ring
  simp_rw [hite]
  rw [prod_ite, prod_const, prod_const_one, mul_one]
  congr 1
  congr 1
  exact filter_mem_eq_inter.trans (inter_eq_right.mpr hAG)

/-- The exponential moment is bounded in terms of its mean. -/
theorem weighted_exp_inter_le (G A : Finset X) (hAG : A ⊆ G)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    ∑ W ∈ G.powerset, weight G p W * Real.exp (t * ((W ∩ A).card : ℝ)) ≤
      Real.exp ((Real.exp t - 1) * p * A.card) := by
  rw [weighted_exp_inter G A hAG]
  have hb : 0 ≤ p * Real.exp t + (1 - p) := by positivity
  have hbase : p * Real.exp t + (1 - p) ≤ Real.exp (p * (Real.exp t - 1)) := by
    have h := Real.add_one_le_exp (p * (Real.exp t - 1))
    linarith
  have hpow := pow_le_pow_left₀ hb hbase A.card
  rw [← Real.exp_nat_mul] at hpow
  convert hpow using 1
  congr 1
  ring

omit [DecidableEq X] in
/-- Any real functional has a value below one if its weighted mean is below one. -/
theorem exists_lt_one_of_average_lt_one (G : Finset X) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (F : Finset X → ℝ)
    (hF : (∑ W ∈ G.powerset, weight G p W * F W) < 1) :
    ∃ W ∈ G.powerset, F W < 1 := by
  by_contra h
  push Not at h
  have hmean : 1 ≤ ∑ W ∈ G.powerset, weight G p W * F W := by
    rw [← sum_weight G p]
    apply sum_le_sum
    intro W hW
    exact le_mul_of_one_le_right (weight_nonneg G hp hp1 W) (h W hW)
  linarith

/-- A lower-count constraint has an exponentially small expected penalty. -/
theorem lower_penalty_le (G A : Finset X) (hAG : A ⊆ G)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ W ∈ G.powerset, weight G p W *
      Real.exp (p * A.card / 4 - ((W ∩ A).card : ℝ))) ≤
        Real.exp (-(p * A.card) / 4) := by
  have hμ : 0 ≤ p * (A.card : ℝ) := mul_nonneg hp (Nat.cast_nonneg _)
  have hexp : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    simpa only [one_div] using
      (inv_le_inv₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)).mpr Real.exp_one_gt_two.le
  calc
    _ = Real.exp (p * A.card / 4) *
        ∑ W ∈ G.powerset, weight G p W * Real.exp ((-1) * ((W ∩ A).card : ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro W _
      rw [show p * A.card / 4 - ((W ∩ A).card : ℝ) =
          p * A.card / 4 + (-1) * ((W ∩ A).card : ℝ) by ring, Real.exp_add]
      ring
    _ ≤ Real.exp (p * A.card / 4) *
        Real.exp ((Real.exp (-1) - 1) * p * A.card) :=
      mul_le_mul_of_nonneg_left (weighted_exp_inter_le G A hAG hp hp1 (-1)) (Real.exp_nonneg _)
    _ = Real.exp (p * A.card / 4 + (Real.exp (-1) - 1) * p * A.card) :=
      (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonneg_right hexp hμ])

/-- An upper cap at least four times the expected count also has a small penalty. -/
theorem upper_penalty_le (G A : Finset X) (hAG : A ⊆ G)
    {p H : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hH : 4 * p * A.card ≤ H) :
    (∑ W ∈ G.powerset, weight G p W *
      Real.exp (((W ∩ A).card : ℝ) - H)) ≤ Real.exp (-H / 2) := by
  have hμ : 0 ≤ p * (A.card : ℝ) := mul_nonneg hp (Nat.cast_nonneg _)
  calc
    _ = Real.exp (-H) *
        ∑ W ∈ G.powerset, weight G p W * Real.exp (1 * ((W ∩ A).card : ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro W _
      rw [show ((W ∩ A).card : ℝ) - H = -H + 1 * ((W ∩ A).card : ℝ) by ring,
        Real.exp_add]
      ring
    _ ≤ Real.exp (-H) * Real.exp ((Real.exp 1 - 1) * p * A.card) :=
      mul_le_mul_of_nonneg_left (weighted_exp_inter_le G A hAG hp hp1 1) (Real.exp_nonneg _)
    _ = Real.exp (-H + (Real.exp 1 - 1) * p * A.card) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hμ])

/-- Global thinning with simultaneous fiber lower bounds and local upper caps.
All constraints hold for the same subset of `G`. The hypothesis is a finite
exponentially small error budget. -/
theorem exists_global_sample {I J : Type*} (G : Finset X) (IL : Finset I) (JU : Finset J)
    (A : I → Finset X) (B : J → Finset X) (H : J → ℝ)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hA : ∀ i ∈ IL, A i ⊆ G) (hB : ∀ j ∈ JU, B j ⊆ G)
    (hH : ∀ j ∈ JU, 4 * p * (B j).card ≤ H j)
    (hbudget : (∑ i ∈ IL, Real.exp (-(p * (A i).card) / 4)) +
        (∑ j ∈ JU, Real.exp (-(H j) / 2)) < 1) :
    ∃ W ⊆ G, (∀ i ∈ IL, p * (A i).card / 4 ≤ ((W ∩ A i).card : ℝ)) ∧
      ∀ j ∈ JU, ((W ∩ B j).card : ℝ) ≤ H j := by
  classical
  let F (W : Finset X) : ℝ :=
    (∑ i ∈ IL, Real.exp (p * (A i).card / 4 - ((W ∩ A i).card : ℝ))) +
    (∑ j ∈ JU, Real.exp (((W ∩ B j).card : ℝ) - H j))
  have hmean : (∑ W ∈ G.powerset, weight G p W * F W) < 1 := by
    calc
      _ = (∑ i ∈ IL, ∑ W ∈ G.powerset, weight G p W *
            Real.exp (p * (A i).card / 4 - ((W ∩ A i).card : ℝ))) +
          (∑ j ∈ JU, ∑ W ∈ G.powerset, weight G p W *
            Real.exp (((W ∩ B j).card : ℝ) - H j)) := by
        simp only [F, mul_add, mul_sum, sum_add_distrib]
        congr 1 <;> exact sum_comm
      _ ≤ (∑ i ∈ IL, Real.exp (-(p * (A i).card) / 4)) +
          (∑ j ∈ JU, Real.exp (-(H j) / 2)) :=
        add_le_add (sum_le_sum fun i hi => lower_penalty_le G (A i) (hA i hi) hp hp1)
          (sum_le_sum fun j hj => upper_penalty_le G (B j) (hB j hj) hp hp1 (hH j hj))
      _ < 1 := hbudget
  obtain ⟨W, hWG, hF⟩ := exists_lt_one_of_average_lt_one G hp hp1 F hmean
  refine ⟨W, mem_powerset.mp hWG, ?_, ?_⟩
  · intro i hi
    have hterm : Real.exp (p * (A i).card / 4 - ((W ∩ A i).card : ℝ)) ≤ F W := by
      dsimp only [F]
      apply (single_le_sum (fun k hk => Real.exp_nonneg
        (p * (A k).card / 4 - ((W ∩ A k).card : ℝ))) hi).trans
      exact le_add_of_nonneg_right (sum_nonneg fun j hj => Real.exp_nonneg _)
    have hnegative := Real.exp_lt_one_iff.mp (hterm.trans_lt hF)
    linarith
  · intro j hj
    have hterm : Real.exp (((W ∩ B j).card : ℝ) - H j) ≤ F W := by
      dsimp only [F]
      apply (single_le_sum (fun k hk => Real.exp_nonneg
        (((W ∩ B k).card : ℝ) - H k)) hj).trans
      exact le_add_of_nonneg_left (sum_nonneg fun i hi => Real.exp_nonneg _)
    have hnegative := Real.exp_lt_one_iff.mp (hterm.trans_lt hF)
    linarith

/-- The sample can also have a controlled size in the whole union. -/
theorem exists_global_sample_with_size {I J : Type*} (G : Finset X)
    (IL : Finset I) (JU : Finset J)
    (A : I → Finset X) (B : J → Finset X) (H : J → ℝ)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hA : ∀ i ∈ IL, A i ⊆ G) (hB : ∀ j ∈ JU, B j ⊆ G)
    (hH : ∀ j ∈ JU, 4 * p * (B j).card ≤ H j)
    (hbudget : (∑ i ∈ IL, Real.exp (-(p * (A i).card) / 4)) +
        (∑ j ∈ JU, Real.exp (-(H j) / 2)) +
          Real.exp (-2 * p * G.card) < 1) :
    ∃ W ⊆ G, (W.card : ℝ) ≤ 4 * p * G.card ∧
      (∀ i ∈ IL, p * (A i).card / 4 ≤ ((W ∩ A i).card : ℝ)) ∧
      ∀ j ∈ JU, ((W ∩ B j).card : ℝ) ≤ H j := by
  classical
  let K : Finset (Option J) := insert none (JU.image some)
  let B' : Option J → Finset X := fun j => j.elim G B
  let H' : Option J → ℝ := fun j => j.elim (4 * p * G.card) H
  have hB' : ∀ j ∈ K, B' j ⊆ G := by
    intro j hj
    rcases Finset.mem_insert.mp hj with hnone | hjImage
    · subst j
      exact Subset.rfl
    · obtain ⟨k, hk, hkEq⟩ := Finset.mem_image.mp hjImage
      subst j
      exact hB k hk
  have hH' : ∀ j ∈ K, 4 * p * (B' j).card ≤ H' j := by
    intro j hj
    rcases Finset.mem_insert.mp hj with hnone | hjImage
    · subst j
      exact le_rfl
    · obtain ⟨k, hk, hkEq⟩ := Finset.mem_image.mp hjImage
      subst j
      exact hH k hk
  have hsum : (∑ j ∈ K, Real.exp (-(H' j) / 2)) =
      (∑ j ∈ JU, Real.exp (-(H j) / 2)) + Real.exp (-2 * p * G.card) := by
    dsimp only [K]
    rw [Finset.sum_insert (by simp), Finset.sum_image (by intros a ha b hb h; exact Option.some.inj h)]
    simp only [H', Option.elim_none, Option.elim_some]
    rw [show -(4 * p * (G.card : ℝ)) / 2 = -2 * p * G.card by ring]
    exact add_comm _ _
  have hb : (∑ i ∈ IL, Real.exp (-(p * (A i).card) / 4)) +
      (∑ j ∈ K, Real.exp (-(H' j) / 2)) < 1 := by
    rw [hsum]
    linarith
  obtain ⟨W, hWG, hlow, hupp⟩ :=
    exists_global_sample G IL K A B' H' hp hp1 hA hB' hH' hb
  refine ⟨W, hWG, ?_, hlow, ?_⟩
  · simpa only [B', H', Option.elim_none, Finset.inter_eq_left.mpr hWG] using
      hupp none (Finset.mem_insert_self _ _)
  · intro j hj
    exact hupp (some j) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hj, rfl⟩))

end Submission.Obl.br3_eps_global_normalization.Sampling
