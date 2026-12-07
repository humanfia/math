import Mathlib

abbrev putnam_2000_a1_solution : ℝ → Set ℝ := fun A : ℝ => Set.Ioo 0 (A ^ 2)
-- (fun A : ℝ => Set.Ioo 0 (A ^ 2))

private lemma putnam_2000_a1_bounds
    {A : ℝ} (hApos : 0 < A) {x : ℕ → ℝ}
    (hxpos : ∀ j : ℕ, 0 < x j) (hxsum : (∑' j : ℕ, x j) = A) :
    0 < (∑' j : ℕ, (x j) ^ 2) ∧ (∑' j : ℕ, (x j) ^ 2) < A ^ 2 := by
  have hx_summable : Summable x := by
    by_contra h
    have hzero : (∑' j : ℕ, x j) = 0 := tsum_eq_zero_of_not_summable h
    rw [hzero] at hxsum
    linarith
  have hxltA : ∀ j : ℕ, x j < A := by
    intro j
    have hsum2 : x j + x (j + 1) ≤ A := by
      have hle : (∑ i ∈ ({j, j + 1} : Finset ℕ), x i) ≤ (∑' i : ℕ, x i) :=
        hx_summable.sum_le_tsum ({j, j + 1} : Finset ℕ) (fun i _ => le_of_lt (hxpos i))
      rw [hxsum] at hle
      simpa [Finset.sum_insert, Nat.succ_ne_self] using hle
    linarith [hxpos (j + 1)]
  have hsquare_le : ∀ j : ℕ, x j ^ 2 ≤ A * x j := by
    intro j
    nlinarith [hxpos j, hxltA j]
  have hsquare_lt0 : x 0 ^ 2 < A * x 0 := by
    nlinarith [hxpos 0, hxltA 0]
  have hAsummable : Summable (fun j : ℕ => A * x j) := hx_summable.mul_left A
  have hsqsummable : Summable (fun j : ℕ => x j ^ 2) :=
    Summable.of_nonneg_of_le (fun j => sq_nonneg (x j)) hsquare_le hAsummable
  have hpos : 0 < (∑' j : ℕ, x j ^ 2) :=
    hsqsummable.tsum_pos (fun j => sq_nonneg (x j)) 0 (sq_pos_of_pos (hxpos 0))
  have hlt_tsum : (∑' j : ℕ, x j ^ 2) < (∑' j : ℕ, A * x j) :=
    Summable.tsum_lt_tsum (fun j => hsquare_le j) hsquare_lt0 hsqsummable hAsummable
  have hAt : (∑' j : ℕ, A * x j) = A ^ 2 := by
    rw [hx_summable.tsum_mul_left A, hxsum]
    ring
  exact ⟨hpos, by simpa [hAt] using hlt_tsum⟩

private lemma putnam_2000_a1_construct
    {A S : ℝ} (hApos : 0 < A) (hS : S ∈ Set.Ioo 0 (A ^ 2)) :
    ∃ x : ℕ → ℝ,
      (∀ j : ℕ, x j > 0) ∧
      (∑' j : ℕ, x j) = A ∧
      (∑' j : ℕ, (x j) ^ 2) = S := by
  let r : ℝ := (A ^ 2 - S) / (A ^ 2 + S)
  have hA2pos : 0 < A ^ 2 := sq_pos_of_pos hApos
  have hdenpos : 0 < A ^ 2 + S := by linarith [hA2pos, hS.1]
  have hdenne : A ^ 2 + S ≠ 0 := ne_of_gt hdenpos
  have hnumpos : 0 < A ^ 2 - S := by linarith [hS.2]
  have hrpos : 0 < r := by
    dsimp [r]
    exact div_pos hnumpos hdenpos
  have hrnonneg : 0 ≤ r := le_of_lt hrpos
  have hrlt1 : r < 1 := by
    dsimp [r]
    rw [div_lt_one hdenpos]
    linarith [hS.1]
  have h1mrpos : 0 < 1 - r := by linarith
  have h1prpos : 0 < 1 + r := by linarith
  have hr_eq : A ^ 2 * (1 - r) = S * (1 + r) := by
    dsimp [r]
    field_simp [hdenne]
    ring
  refine ⟨fun j : ℕ => A * (1 - r) * r ^ j, ?_, ?_, ?_⟩
  · intro j
    exact mul_pos (mul_pos hApos h1mrpos) (pow_pos hrpos j)
  · have hgeom : Summable (fun j : ℕ => r ^ j) := summable_geometric_of_lt_one hrnonneg hrlt1
    rw [hgeom.tsum_mul_left (A * (1 - r)), tsum_geometric_of_lt_one hrnonneg hrlt1]
    field_simp [ne_of_gt h1mrpos]
  · have hr2nonneg : 0 ≤ r ^ 2 := sq_nonneg r
    have hr2lt1 : r ^ 2 < 1 := by nlinarith [hrpos, hrlt1]
    have hgeom2 : Summable (fun j : ℕ => (r ^ 2) ^ j) :=
      summable_geometric_of_lt_one hr2nonneg hr2lt1
    have hsquare_terms : (fun j : ℕ => (A * (1 - r) * r ^ j) ^ 2)
        = fun j : ℕ => (A * (1 - r)) ^ 2 * (r ^ 2) ^ j := by
      funext j
      ring_nf
    rw [hsquare_terms, hgeom2.tsum_mul_left ((A * (1 - r)) ^ 2),
      tsum_geometric_of_lt_one hr2nonneg hr2lt1]
    rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]
    field_simp [ne_of_gt h1mrpos, ne_of_gt h1prpos]
    simpa [mul_comm] using hr_eq
/--
Let $A$ be a positive real number. What are the possible values of $\sum_{j=0}^\infty x_j^2$, given that $x_0,x_1,\ldots$ are positive numbers for which $\sum_{j=0}^\infty x_j=A$?
-/
theorem putnam_2000_a1
(A : ℝ)
(Apos : A > 0)
: {S : ℝ |
    ∃ x : ℕ → ℝ,
      (∀ j : ℕ, x j > 0) ∧
      (∑' j : ℕ, x j) = A ∧
      (∑' j : ℕ, (x j) ^ 2) = S}
  = putnam_2000_a1_solution A :=
by
  ext S
  constructor
  · rintro ⟨x, hxpos, hxsum, hsquares⟩
    have hbounds := putnam_2000_a1_bounds Apos hxpos hxsum
    simpa [hsquares] using hbounds
  · intro hS
    exact putnam_2000_a1_construct Apos (by simpa [putnam_2000_a1_solution] using hS)
