import Mathlib

noncomputable abbrev putnam_2018_a3_solution : ℝ := 480 / 49
-- 480/49

private lemma putnam_2018_a3_z_sub_cube_le (z : ℝ) (hz0 : 0 ≤ z) :
    z - z ^ 3 ≤ (2 : ℝ) / 5 := by
  by_cases hz_half : z ≤ 1 / 2
  · let u : ℝ := 1 / 2 - z
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 / 2 := by dsimp [u]; linarith
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    have hu3_le : u ^ 3 ≤ 1 / 2 * u ^ 2 := by
      calc
        u ^ 3 = u ^ 2 * u := by ring
        _ ≤ u ^ 2 * (1 / 2) := mul_le_mul_of_nonneg_left hu1 hu2
        _ = 1 / 2 * u ^ 2 := by ring
    have hident : (2 : ℝ) / 5 - (z - z ^ 3) =
        1 / 40 + 1 / 4 * u + 3 / 2 * u ^ 2 - u ^ 3 := by
      dsimp [u]
      ring
    nlinarith
  · have hz_ge_half : (1 : ℝ) / 2 ≤ z := le_of_lt (lt_of_not_ge hz_half)
    by_cases hz_three_fifths : z ≤ 3 / 5
    · let u : ℝ := z - 1 / 2
      have hu0 : 0 ≤ u := by dsimp [u]; linarith
      have hu1 : u ≤ 1 / 10 := by dsimp [u]; linarith
      have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
      have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
      have hident : (2 : ℝ) / 5 - (z - z ^ 3) =
          1 / 40 - 1 / 4 * u + 3 / 2 * u ^ 2 + u ^ 3 := by
        dsimp [u]
        ring
      nlinarith
    · let v : ℝ := z - 3 / 5
      have hv0 : 0 ≤ v := by
        dsimp [v]
        have hz_gt : (3 : ℝ) / 5 < z := lt_of_not_ge hz_three_fifths
        linarith
      have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
      have hv3 : 0 ≤ v ^ 3 := pow_nonneg hv0 3
      have hident : (2 : ℝ) / 5 - (z - z ^ 3) =
          2 / 125 + 2 / 25 * v + 9 / 5 * v ^ 2 + v ^ 3 := by
        dsimp [v]
        ring
      nlinarith

private lemma putnam_2018_a3_seven_bound (S : ℝ) (hS0 : 0 ≤ S) (hS3 : S ≤ 3) :
    S - S ^ 3 / 49 ≤ (120 : ℝ) / 49 := by
  have hnonneg : 0 ≤ (3 - S) * (S + 8) * (5 - S) := by
    have h1 : 0 ≤ 3 - S := by linarith
    have h2 : 0 ≤ S + 8 := by linarith
    have h3 : 0 ≤ 5 - S := by linarith
    exact mul_nonneg (mul_nonneg h1 h2) h3
  have hident : (120 : ℝ) / 49 - (S - S ^ 3 / 49) =
      ((3 - S) * (S + 8) * (5 - S)) / 49 := by
    ring
  have : 0 ≤ (120 : ℝ) / 49 - (S - S ^ 3 / 49) := by
    rw [hident]
    positivity
  linarith

private lemma putnam_2018_a3_neg_part_bound {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    (hz0 : ∀ i ∈ s, 0 ≤ z i)
    (hcard : s.card ≤ 10)
    (hSleComp : ∑ i ∈ s, z i ≤ ((10 - s.card : ℕ) : ℝ)) :
    ∑ i ∈ s, (z i - z i ^ 3) ≤ (120 : ℝ) / 49 := by
  classical
  by_cases hsmall : s.card ≤ 6
  · have hterm : ∀ i ∈ s, z i - z i ^ 3 ≤ (2 : ℝ) / 5 := by
      intro i hi
      exact putnam_2018_a3_z_sub_cube_le (z i) (hz0 i hi)
    calc
      ∑ i ∈ s, (z i - z i ^ 3) ≤ s.card • ((2 : ℝ) / 5) :=
        Finset.sum_le_card_nsmul s (fun i => z i - z i ^ 3) ((2 : ℝ) / 5) hterm
      _ = (s.card : ℝ) * ((2 : ℝ) / 5) := by
        simp [nsmul_eq_mul]
      _ ≤ 6 * ((2 : ℝ) / 5) := by
        nlinarith [show (s.card : ℝ) ≤ 6 by exact_mod_cast hsmall]
      _ ≤ (120 : ℝ) / 49 := by norm_num
  · have hge7 : 7 ≤ s.card := by omega
    by_cases hseven : s.card = 7
    · let S : ℝ := ∑ i ∈ s, z i
      have hpow := pow_sum_le_card_mul_sum_pow (s := s) (f := z) hz0 2
      have hpow' : S ^ 3 ≤ (49 : ℝ) * ∑ i ∈ s, z i ^ 3 := by
        have hpow7 : S ^ 3 ≤ (7 : ℝ) ^ 2 * ∑ i ∈ s, z i ^ 3 := by
          simpa [S, hseven] using hpow
        norm_num at hpow7 ⊢
        exact hpow7
      have hcube_lower : S ^ 3 / 49 ≤ ∑ i ∈ s, z i ^ 3 := by
        rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 49)]
        simpa [mul_comm] using hpow'
      have hsum_le : ∑ i ∈ s, (z i - z i ^ 3) ≤ S - S ^ 3 / 49 := by
        rw [Finset.sum_sub_distrib]
        exact sub_le_sub_left hcube_lower S
      have hS0 : 0 ≤ S := Finset.sum_nonneg hz0
      have hS3 : S ≤ 3 := by
        simpa [S, hseven] using hSleComp
      exact hsum_le.trans (putnam_2018_a3_seven_bound S hS0 hS3)
    · have hge8 : 8 ≤ s.card := by omega
      have hterm : ∀ i ∈ s, z i - z i ^ 3 ≤ z i := by
        intro i hi
        have hcube_nonneg : 0 ≤ z i ^ 3 := pow_nonneg (hz0 i hi) 3
        linarith
      have hcomp_le_two_nat : 10 - s.card ≤ 2 := by omega
      have hsum_z_le_two : ∑ i ∈ s, z i ≤ (2 : ℝ) := by
        have hcast : ((10 - s.card : ℕ) : ℝ) ≤ 2 := by
          exact_mod_cast hcomp_le_two_nat
        linarith
      calc
        ∑ i ∈ s, (z i - z i ^ 3) ≤ ∑ i ∈ s, z i := Finset.sum_le_sum hterm
        _ ≤ (2 : ℝ) := hsum_z_le_two
        _ ≤ (120 : ℝ) / 49 := by norm_num

private lemma putnam_2018_a3_cube_sum_bound (x : Fin 10 → ℝ)
    (hx : ∑ i, Real.cos (x i) = 0) :
    ∑ i, Real.cos (x i) ^ 3 ≤ (120 : ℝ) / 49 := by
  classical
  let y : Fin 10 → ℝ := fun i => Real.cos (x i)
  let neg : Finset (Fin 10) := Finset.univ.filter fun i => y i < 0
  let z : Fin 10 → ℝ := fun i => -y i
  have hysum : ∑ i, y i = 0 := by simpa [y] using hx
  have hcube_to_neg :
      ∑ i, y i ^ 3 ≤ ∑ i ∈ neg, (z i - z i ^ 3) := by
    have hsum_sub : ∑ i, y i ^ 3 = ∑ i, (y i ^ 3 - y i) := by
      rw [Finset.sum_sub_distrib, hysum]
      ring
    calc
      ∑ i, y i ^ 3 = ∑ i, (y i ^ 3 - y i) := hsum_sub
      _ ≤ ∑ i, (if y i < 0 then z i - z i ^ 3 else 0) := by
        refine Finset.sum_le_sum ?_
        intro i _
        by_cases hi : y i < 0
        · have heq : y i ^ 3 - y i = z i - z i ^ 3 := by
            dsimp [z]
            ring
          rw [if_pos hi]
          exact le_of_eq heq
        · have hy0 : 0 ≤ y i := le_of_not_gt hi
          have hy1 : y i ≤ 1 := by simpa [y] using Real.cos_le_one (x i)
          have hnonneg : 0 ≤ y i * (1 - y i) * (1 + y i) := by
            have h1 : 0 ≤ 1 - y i := by linarith
            have h2 : 0 ≤ 1 + y i := by linarith
            exact mul_nonneg (mul_nonneg hy0 h1) h2
          have hle : y i ^ 3 - y i ≤ 0 := by nlinarith
          simp [hi, hle]
      _ = ∑ i ∈ neg, (z i - z i ^ 3) := by
        change (∑ i, if y i < 0 then z i - z i ^ 3 else 0) =
          ∑ i ∈ (Finset.univ.filter fun i => y i < 0), (z i - z i ^ 3)
        exact (Finset.sum_filter (s := (Finset.univ : Finset (Fin 10)))
          (p := fun i => y i < 0) (f := fun i => z i - z i ^ 3)).symm
  have hz0 : ∀ i ∈ neg, 0 ≤ z i := by
    intro i hi
    have hyneg : y i < 0 := (Finset.mem_filter.mp hi).2
    dsimp [z]
    linarith
  have hcard : neg.card ≤ 10 := by
    have hle := Finset.card_filter_le (s := (Finset.univ : Finset (Fin 10)))
      (p := fun i => y i < 0)
    simpa [neg] using hle
  have hSleComp : ∑ i ∈ neg, z i ≤ ((10 - neg.card : ℕ) : ℝ) := by
    let nonneg : Finset (Fin 10) := Finset.univ.filter fun i => ¬ y i < 0
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin 10))) (p := fun i => y i < 0) (f := y)
    have hnonneg_eq : ∑ i ∈ nonneg, y i = ∑ i ∈ neg, z i := by
      have hzsum : ∑ i ∈ neg, z i = -∑ i ∈ neg, y i := by
        simp [z]
      have hsplit' : ∑ i ∈ neg, y i + ∑ i ∈ nonneg, y i = 0 := by
        simpa [neg, nonneg, hysum] using hsplit
      linarith
    have hnonneg_le_card : ∑ i ∈ nonneg, y i ≤ (nonneg.card : ℝ) := by
      calc
        ∑ i ∈ nonneg, y i ≤ ∑ i ∈ nonneg, (1 : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro i _
          exact Real.cos_le_one (x i)
        _ = (nonneg.card : ℝ) := by simp
    have hcard_nonneg : nonneg.card = 10 - neg.card := by
      have hcard_sum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 10))) (p := fun i => y i < 0)
      have htotal : neg.card + nonneg.card = 10 := by
        simpa [neg, nonneg] using hcard_sum
      omega
    calc
      ∑ i ∈ neg, z i = ∑ i ∈ nonneg, y i := hnonneg_eq.symm
      _ ≤ (nonneg.card : ℝ) := hnonneg_le_card
      _ = ((10 - neg.card : ℕ) : ℝ) := by rw [hcard_nonneg]
  exact hcube_to_neg.trans (putnam_2018_a3_neg_part_bound neg z hz0 hcard hSleComp)

set_option linter.unusedVariables false in
/--
Determine the greatest possible value of $\sum_{i=1}^{10} \cos(3x_i)$ for real numbers $x_1, x_2, \ldots, x_{10}$ satisfying $\sum_{i=1}^{10} \cos(x_i) = 0$.
-/
theorem putnam_2018_a3 :
    IsGreatest
      {∑ i, Real.cos (3 * x i) | (x : Fin 10 → ℝ) (hx : ∑ i, Real.cos (x i) = 0)}
      putnam_2018_a3_solution :=
by
  constructor
  · have hcos_arccos : Real.cos (Real.arccos (-(3 : ℝ) / 7)) = -(3 : ℝ) / 7 := by
      rw [Real.cos_arccos] <;> norm_num
    refine ⟨fun i => if (i : ℕ) < 3 then 0 else Real.arccos (-(3 : ℝ) / 7), ?_, ?_⟩
    · simp [Fin.sum_univ_succ, hcos_arccos]
      norm_num
    · simp only [putnam_2018_a3_solution]
      have hcos3_arccos :
          Real.cos (3 * Real.arccos (-(3 : ℝ) / 7)) = (333 : ℝ) / 343 := by
        rw [Real.cos_three_mul, hcos_arccos]
        norm_num
      simp [Fin.sum_univ_succ, hcos3_arccos]
      norm_num
  · rintro y ⟨x, hx, rfl⟩
    have hcube := putnam_2018_a3_cube_sum_bound x hx
    have htriple :
        ∑ i, Real.cos (3 * x i) = 4 * ∑ i, Real.cos (x i) ^ 3 := by
      calc
        ∑ i, Real.cos (3 * x i)
            = ∑ i, (4 * Real.cos (x i) ^ 3 - 3 * Real.cos (x i)) := by
              simp [Real.cos_three_mul]
        _ = 4 * ∑ i, Real.cos (x i) ^ 3 - 3 * ∑ i, Real.cos (x i) := by
              simp [Finset.mul_sum, Finset.sum_sub_distrib]
        _ = 4 * ∑ i, Real.cos (x i) ^ 3 := by
              rw [hx]
              ring
    rw [htriple]
    simp only [putnam_2018_a3_solution]
    nlinarith
