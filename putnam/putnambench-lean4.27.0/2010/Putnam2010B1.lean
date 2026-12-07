import Mathlib

open Filter Topology Set

private lemma putnam_2010_b1_no_sequence
    (a : ℕ → ℝ)
    (h : ∀ m : ℕ, m > 0 → ∑' i : ℕ, (a i)^m = (m : ℝ)) :
    False := by
  have h1 : (∑' i : ℕ, a i) = (1 : ℝ) := by
    simpa using h 1 (by norm_num)
  have h2 : (∑' i : ℕ, (a i)^2) = (2 : ℝ) := by
    simpa using h 2 (by norm_num)
  have h4 : (∑' i : ℕ, (a i)^4) = (4 : ℝ) := by
    simpa using h 4 (by norm_num)

  have hs2 : Summable fun i : ℕ => (a i)^2 := by
    by_contra hns
    have hzero : (∑' i : ℕ, (a i)^2) = (0 : ℝ) :=
      tsum_eq_zero_of_not_summable hns
    linarith
  have hs4 : Summable fun i : ℕ => (a i)^4 := by
    by_contra hns
    have hzero : (∑' i : ℕ, (a i)^4) = (0 : ℝ) :=
      tsum_eq_zero_of_not_summable hns
    linarith

  have hsquare_le_two (i : ℕ) : (a i)^2 ≤ (2 : ℝ) := by
    have hle := hs2.le_tsum i (fun j _ => sq_nonneg (a j))
    simpa [h2] using hle
  have hdelta_nonneg (i : ℕ) : 0 ≤ (2 : ℝ) * (a i)^2 - (a i)^4 := by
    have hsq_nonneg : 0 ≤ (a i)^2 := sq_nonneg (a i)
    have hsq_le : (a i)^2 ≤ (2 : ℝ) := hsquare_le_two i
    nlinarith
  have hsdelta : Summable fun i : ℕ => (2 : ℝ) * (a i)^2 - (a i)^4 :=
    (hs2.mul_left (2 : ℝ)).sub hs4
  have hdelta_sum :
      (∑' i : ℕ, ((2 : ℝ) * (a i)^2 - (a i)^4)) = 0 := by
    rw [Summable.tsum_sub (hs2.mul_left (2 : ℝ)) hs4]
    rw [hs2.tsum_mul_left (2 : ℝ)]
    rw [h2, h4]
    norm_num
  have hsquare_eq_zero_or_two (i : ℕ) : (a i)^2 = 0 ∨ (a i)^2 = (2 : ℝ) := by
    have hle_zero : (2 : ℝ) * (a i)^2 - (a i)^4 ≤ 0 := by
      have hle := hsdelta.le_tsum i (fun j _ => hdelta_nonneg j)
      nlinarith [hle, hdelta_sum]
    have hdelta_zero : (2 : ℝ) * (a i)^2 - (a i)^4 = 0 :=
      le_antisymm hle_zero (hdelta_nonneg i)
    have hfactor : (a i)^2 * (2 - (a i)^2) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hfactor with hzero | htwo
    · exact Or.inl hzero
    · right
      linarith

  have hatMostOne : ∀ ⦃i j : ℕ⦄, a i ≠ 0 → a j ≠ 0 → i = j := by
    intro i j hi hj
    by_contra hij
    have hi2 : (a i)^2 = (2 : ℝ) := by
      rcases hsquare_eq_zero_or_two i with hzero | htwo
      · exact False.elim (hi (sq_eq_zero_iff.mp hzero))
      · exact htwo
    have hj2 : (a j)^2 = (2 : ℝ) := by
      rcases hsquare_eq_zero_or_two j with hzero | htwo
      · exact False.elim (hj (sq_eq_zero_iff.mp hzero))
      · exact htwo
    have hpair :
        ∑ k ∈ ({i, j} : Finset ℕ), (a k)^2 = (4 : ℝ) := by
      rw [Finset.sum_pair hij]
      rw [hi2, hj2]
      norm_num
    have hpair_le :
        ∑ k ∈ ({i, j} : Finset ℕ), (a k)^2 ≤ ∑' k : ℕ, (a k)^2 :=
      hs2.sum_le_tsum ({i, j} : Finset ℕ) (fun k _ => sq_nonneg (a k))
    have : (4 : ℝ) ≤ 2 := by
      calc
        (4 : ℝ) = ∑ k ∈ ({i, j} : Finset ℕ), (a k)^2 := hpair.symm
        _ ≤ ∑' k : ℕ, (a k)^2 := hpair_le
        _ = 2 := h2
    norm_num at this

  by_cases hnonzero : ∃ k : ℕ, a k ≠ 0
  · rcases hnonzero with ⟨k, hk⟩
    have hother_zero : ∀ j : ℕ, j ≠ k → a j = 0 := by
      intro j hj
      by_contra hj_nonzero
      exact hj (hatMostOne hj_nonzero hk)
    have htsum_single : (∑' i : ℕ, a i) = a k :=
      tsum_eq_single k hother_zero
    have hak : a k = 1 := by
      linarith
    have hk2 : (a k)^2 = (2 : ℝ) := by
      rcases hsquare_eq_zero_or_two k with hzero | htwo
      · exact False.elim (hk (sq_eq_zero_iff.mp hzero))
      · exact htwo
    rw [hak] at hk2
    norm_num at hk2
  · have hall_zero : ∀ k : ℕ, a k = 0 := by
      intro k
      by_contra hk
      exact hnonzero ⟨k, hk⟩
    have htsum_zero : (∑' i : ℕ, a i) = 0 := by
      simp [hall_zero]
    linarith

abbrev putnam_2010_b1_solution : Prop := False
-- False
/--
Is there an infinite sequence of real numbers $a_1, a_2, a_3, \dots$ such that \[ a_1^m + a_2^m + a_3^m + \cdots = m \] for every positive integer $m$?
-/
theorem putnam_2010_b1
: (∃ a : ℕ → ℝ, ∀ m : ℕ, m > 0 → ∑' i : ℕ, (a i)^m = m) ↔ putnam_2010_b1_solution :=
by
  rw [putnam_2010_b1_solution]
  constructor
  · rintro ⟨a, ha⟩
    exact putnam_2010_b1_no_sequence a ha
  · exact False.elim
