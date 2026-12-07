import Mathlib

open Topology Filter Nat

noncomputable abbrev putnam_2014_a4_solution : ℝ := 1 / 3
-- 1 / 3

private lemma putnam_2014_a4_summable_of_tsum_ne_zero
    {f : ℕ → ℝ} {a : ℝ} (ha : a ≠ 0) (hf : (∑' n : ℕ, f n) = a) : Summable f := by
  by_contra h
  have hzero : (∑' n : ℕ, f n) = 0 := tsum_eq_zero_of_not_summable h
  have : a = 0 := by
    rw [← hf, hzero]
  exact ha this

private lemma putnam_2014_a4_poly_nonneg_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    0 ≤ (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
  by_cases h1 : n = 1
  · subst n
    norm_num
  by_cases h2 : n = 2
  · subst n
    norm_num
  by_cases h3 : n = 3
  · subst n
    norm_num
  have h1non : 0 ≤ (n : ℝ) - 1 := by
    exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have h2non : 0 ≤ (n : ℝ) - 2 := by
    exact sub_nonneg.mpr (by exact_mod_cast (show 2 ≤ n by omega))
  have h3non : 0 ≤ (n : ℝ) - 3 := by
    exact sub_nonneg.mpr (by exact_mod_cast (show 3 ≤ n by omega))
  exact mul_nonneg (mul_nonneg h1non h2non) h3non

private lemma putnam_2014_a4_lower_bound (X : ℕ → ℝ)
    (hprob : ∀ n : ℕ, X n ∈ Set.Icc (0 : ℝ) 1)
    (hsum0 : (∑' n : ℕ, X n) = 1)
    (hsum1 : (∑' n : ℕ, (n : ℝ) * X n) = 1)
    (hsum2 : (∑' n : ℕ, (n : ℝ) ^ 2 * X n) = 2)
    (hsum3 : (∑' n : ℕ, (n : ℝ) ^ 3 * X n) = 5) :
    (1 : ℝ) / 3 ≤ X 0 := by
  let q : ℕ → ℝ := fun n => ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)
  have hs0 : Summable (fun n : ℕ => X n) :=
    putnam_2014_a4_summable_of_tsum_ne_zero (by norm_num : (1 : ℝ) ≠ 0) hsum0
  have hs1 : Summable (fun n : ℕ => (n : ℝ) * X n) :=
    putnam_2014_a4_summable_of_tsum_ne_zero (by norm_num : (1 : ℝ) ≠ 0) hsum1
  have hs2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * X n) :=
    putnam_2014_a4_summable_of_tsum_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hsum2
  have hs3 : Summable (fun n : ℕ => (n : ℝ) ^ 3 * X n) :=
    putnam_2014_a4_summable_of_tsum_ne_zero (by norm_num : (5 : ℝ) ≠ 0) hsum3
  have hq_summable : Summable (fun n : ℕ => q n * X n) := by
    have hcombo : Summable (fun n : ℕ =>
        ((n : ℝ) ^ 3 * X n - 6 * ((n : ℝ) ^ 2 * X n) +
          11 * ((n : ℝ) * X n) - 6 * X n)) := by
      exact ((hs3.sub (hs2.mul_left 6)).add (hs1.mul_left 11)).sub (hs0.mul_left 6)
    convert hcombo using 1
    ext n
    simp [q]
    ring
  have hqsum : (∑' n : ℕ, q n * X n) = -2 := by
    calc
      (∑' n : ℕ, q n * X n)
          = (∑' n : ℕ,
              ((n : ℝ) ^ 3 * X n - 6 * ((n : ℝ) ^ 2 * X n) +
                11 * ((n : ℝ) * X n) - 6 * X n)) := by
            apply tsum_congr
            intro n
            simp [q]
            ring
      _ = ((∑' n : ℕ, (n : ℝ) ^ 3 * X n) - 6 * (∑' n : ℕ, (n : ℝ) ^ 2 * X n) +
              11 * (∑' n : ℕ, (n : ℝ) * X n) - 6 * (∑' n : ℕ, X n)) := by
            rw [(((hs3.sub (hs2.mul_left 6)).add (hs1.mul_left 11)).tsum_sub
              (hs0.mul_left 6))]
            rw [((hs3.sub (hs2.mul_left 6)).tsum_add (hs1.mul_left 11))]
            rw [hs3.tsum_sub (hs2.mul_left 6)]
            rw [hs2.tsum_mul_left 6, hs1.tsum_mul_left 11, hs0.tsum_mul_left 6]
      _ = -2 := by
            rw [hsum3, hsum2, hsum1, hsum0]
            norm_num
  have hfinite_le : (∑ n ∈ ({0} : Finset ℕ), q n * X n) ≤ (∑' n : ℕ, q n * X n) := by
    refine Summable.sum_le_tsum ({0} : Finset ℕ) ?_ hq_summable
    intro n hn
    have hn0 : n ≠ 0 := by
      simpa using hn
    exact mul_nonneg (putnam_2014_a4_poly_nonneg_of_ne_zero hn0) (hprob n).1
  have hq0 : (∑ n ∈ ({0} : Finset ℕ), q n * X n) = -6 * X 0 := by
    norm_num [q]
  have : -6 * X 0 ≤ -2 := by
    rw [hq0, hqsum] at hfinite_le
    exact hfinite_le
  nlinarith

/--
Suppose $X$ is a random variable that takes on only nonnegative integer values, with $E\left[X\right]=1$, $E\left[X^2\right]=2$, and $E\left[X^3\right]=5$. (Here $E\left[Y\right]$ denotes the expectation of the random variable $Y$.) Determine the smallest possible value of the probability of the event $X=0$.
-/
theorem putnam_2014_a4
(Xrandvar : (ℕ → ℝ) → Prop)
(hXrandvar : Xrandvar = (fun X : ℕ → ℝ => (∀ n : ℕ, X n ∈ Set.Icc 0 1) ∧ ∑' n : ℕ, X n = 1))
(E : (ℕ → ℝ) → (ℕ → ℝ) → ℝ)
(hE : E = (fun (X : ℕ → ℝ) (f : ℕ → ℝ) => ∑' n : ℕ, f n * X n))
: sInf {X0 : ℝ | ∃ X : ℕ → ℝ, Xrandvar X ∧ E X (fun x : ℕ => x) = 1 ∧ E X (fun x : ℕ => x ^ 2) = 2 ∧ E X (fun x : ℕ => x ^ 3) = 5 ∧ X0 = X 0} = putnam_2014_a4_solution :=
by
  rw [hXrandvar, hE]
  let S : Set ℝ := {X0 : ℝ | ∃ X : ℕ → ℝ,
    ((∀ n : ℕ, X n ∈ Set.Icc (0 : ℝ) 1) ∧ (∑' n : ℕ, X n) = 1) ∧
      (∑' n : ℕ, (n : ℝ) * X n) = 1 ∧
      (∑' n : ℕ, (n : ℝ) ^ 2 * X n) = 2 ∧
      (∑' n : ℕ, (n : ℝ) ^ 3 * X n) = 5 ∧ X0 = X 0}
  change sInf S = (1 : ℝ) / 3
  have hmem : ((1 : ℝ) / 3) ∈ S := by
    let X : ℕ → ℝ := fun n =>
      if n = 0 then (1 : ℝ) / 3 else if n = 1 then (1 : ℝ) / 2 else
        if n = 3 then (1 : ℝ) / 6 else 0
    have hsupport : ∀ n ∉ ({0, 1, 3} : Finset ℕ), X n = 0 := by
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      push_neg at hn
      simp [X, hn.1, hn.2.1, hn.2.2]
    have hprob : ∀ n : ℕ, X n ∈ Set.Icc (0 : ℝ) 1 := by
      intro n
      by_cases h0 : n = 0
      · subst n
        norm_num [X]
      by_cases h1 : n = 1
      · subst n
        norm_num [X]
      by_cases h3 : n = 3
      · subst n
        norm_num [X]
      simp [X, h0, h1, h3]
    refine ⟨X, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨hprob, by
        rw [tsum_eq_sum (s := ({0, 1, 3} : Finset ℕ)) hsupport]
        norm_num [X]⟩
    · rw [tsum_eq_sum (s := ({0, 1, 3} : Finset ℕ))]
      · norm_num [X]
      · intro n hn
        rw [hsupport n hn, mul_zero]
    · rw [tsum_eq_sum (s := ({0, 1, 3} : Finset ℕ))]
      · norm_num [X]
      · intro n hn
        rw [hsupport n hn, mul_zero]
    · rw [tsum_eq_sum (s := ({0, 1, 3} : Finset ℕ))]
      · norm_num [X]
      · intro n hn
        rw [hsupport n hn, mul_zero]
    · norm_num [X]
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, hmem⟩ ?_ ?_
  · intro X0 hX0
    rcases hX0 with ⟨X, hmass, hmean, hsquare, hcube, rfl⟩
    exact putnam_2014_a4_lower_bound X hmass.1 hmass.2 hmean hsquare hcube
  · intro w hw
    exact ⟨(1 : ℝ) / 3, hmem, hw⟩
