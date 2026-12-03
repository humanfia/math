import Mathlib

open Topology Filter Matrix

private lemma putnam_2011_b1_gap_eq_inv (n : ℕ) :
    Real.sqrt ((n + 2 : ℕ) : ℝ) - Real.sqrt ((n + 1 : ℕ) : ℝ) =
      1 / (Real.sqrt ((n + 2 : ℕ) : ℝ) + Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
  rw [eq_div_iff]
  · ring_nf
    rw [Real.sq_sqrt, Real.sq_sqrt]
    norm_num
    all_goals positivity
  · positivity

private lemma putnam_2011_b1_large_sqrt_pair (δ : ℝ) (hδ : 1 / 3 < δ) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      δ < |Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)| ∧
      |Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)| < 2 * δ := by
  let a : ℕ := Nat.floor ((δ + 1) ^ 2) + 1
  have hxlt : (δ + 1) ^ 2 < (a : ℝ) := by
    simpa [a] using (Nat.lt_floor_add_one ((δ + 1) ^ 2) :
      (δ + 1) ^ 2 < (Nat.floor ((δ + 1) ^ 2) : ℝ) + 1)
  have hsqrt_gt : δ + 1 < Real.sqrt (a : ℝ) := by
    rw [Real.lt_sqrt]
    · simpa using hxlt
    · nlinarith [hδ]
  have hdiff_pos : 0 < Real.sqrt (a : ℝ) - Real.sqrt ((1 : ℕ) : ℝ) := by
    norm_num
    linarith
  have hsqrt_lt : Real.sqrt (a : ℝ) < 2 * δ + 1 := by
    have hfloor_le : (a : ℝ) ≤ (δ + 1) ^ 2 + 1 := by
      have hcast : ((Nat.floor ((δ + 1) ^ 2) : ℕ) : ℝ) ≤ (δ + 1) ^ 2 :=
        Nat.floor_le (by positivity : 0 ≤ (δ + 1) ^ 2)
      dsimp [a]
      norm_num
      linarith
    have htarget : (δ + 1) ^ 2 + 1 < (2 * δ + 1) ^ 2 := by
      nlinarith [hδ]
    rw [Real.sqrt_lt']
    · exact lt_of_le_of_lt hfloor_le htarget
    · nlinarith [hδ]
  refine ⟨a, 1, by positivity, by norm_num, ?_, ?_⟩
  · rw [abs_of_pos hdiff_pos]
    norm_num
    linarith
  · rw [abs_of_pos hdiff_pos]
    norm_num
    linarith

private lemma putnam_2011_b1_middle_sqrt_pair (δ : ℝ) (hlo : 1 / 4 < δ)
    (hhi : δ ≤ 1 / 3) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      δ < |Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)| ∧
      |Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)| < 2 * δ := by
  have hsqrt_gt : (4 / 3 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt]
    · norm_num
    · norm_num
  have hsqrt_lt : Real.sqrt 2 < (3 / 2 : ℝ) := by
    rw [Real.sqrt_lt']
    · norm_num
    · norm_num
  have hdiff_pos : 0 < Real.sqrt ((2 : ℕ) : ℝ) - Real.sqrt ((1 : ℕ) : ℝ) := by
    norm_num
    linarith
  refine ⟨2, 1, by norm_num, by norm_num, ?_, ?_⟩
  · rw [abs_of_pos hdiff_pos]
    norm_num
    linarith
  · rw [abs_of_pos hdiff_pos]
    norm_num
    linarith

private lemma putnam_2011_b1_small_sqrt_pair (δ : ℝ) (hδpos : 0 < δ)
    (hδle : δ ≤ 1 / 4) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      δ < |Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)| ∧
      |Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)| < 2 * δ := by
  let N : ℕ := Nat.floor (1 / (9 * δ ^ 2))
  refine ⟨N + 2, N + 1, by omega, by omega, ?_⟩
  have hδsq_pos : 0 < δ ^ 2 := sq_pos_of_pos hδpos
  have hfloor_add : 1 / (9 * δ ^ 2) < (N : ℝ) + 1 := by
    simpa [N] using (Nat.lt_floor_add_one (1 / (9 * δ ^ 2)) :
      1 / (9 * δ ^ 2) < (Nat.floor (1 / (9 * δ ^ 2)) : ℝ) + 1)
  have hfloor_le : (N : ℝ) ≤ 1 / (9 * δ ^ 2) := by
    exact Nat.floor_le (by positivity : 0 ≤ 1 / (9 * δ ^ 2))
  have hone16_lt : 1 / (16 * δ ^ 2) < 1 / (9 * δ ^ 2) := by
    field_simp [hδsq_pos.ne']
    nlinarith
  have hN1_gt : 1 / (16 * δ ^ 2) < (((N + 1 : ℕ) : ℝ)) := by
    have h' : 1 / (16 * δ ^ 2) < (N : ℝ) + 1 :=
      lt_trans hone16_lt hfloor_add
    simpa using h'
  have hsqrtN1_gt : 1 / (4 * δ) < Real.sqrt (((N + 1 : ℕ) : ℝ)) := by
    rw [Real.lt_sqrt]
    · have hsq : (1 / (4 * δ)) ^ 2 = 1 / (16 * δ ^ 2) := by
        field_simp [hδpos.ne']
        ring
      rw [hsq]
      exact hN1_gt
    · positivity
  have hsqrtN1_lt_sqrtN2 :
      Real.sqrt (((N + 1 : ℕ) : ℝ)) < Real.sqrt (((N + 2 : ℕ) : ℝ)) := by
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hden_gt : 1 / (2 * δ) <
      Real.sqrt (((N + 2 : ℕ) : ℝ)) + Real.sqrt (((N + 1 : ℕ) : ℝ)) := by
    have hhalf : 1 / (2 * δ) = 2 * (1 / (4 * δ)) := by
      field_simp [hδpos.ne']
      ring
    nlinarith
  have haux_upper : 1 / (9 * δ ^ 2) + 2 < 1 / (4 * δ ^ 2) := by
    have hδsq_le : δ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      nlinarith [mul_nonneg hδpos.le (sub_nonneg.mpr hδle)]
    field_simp [hδsq_pos.ne']
    nlinarith
  have hN2_lt : (((N + 2 : ℕ) : ℝ)) < 1 / (4 * δ ^ 2) := by
    have h' : (N : ℝ) + 2 < 1 / (4 * δ ^ 2) := by
      nlinarith
    simpa using h'
  have hsqrtN2_lt : Real.sqrt (((N + 2 : ℕ) : ℝ)) < 1 / (2 * δ) := by
    rw [Real.sqrt_lt']
    · have hsq : (1 / (2 * δ)) ^ 2 = 1 / (4 * δ ^ 2) := by
        field_simp [hδpos.ne']
        ring
      rw [hsq]
      exact hN2_lt
    · positivity
  have hden_lt :
      Real.sqrt (((N + 2 : ℕ) : ℝ)) + Real.sqrt (((N + 1 : ℕ) : ℝ)) <
        1 / δ := by
    have htwo : 2 * (1 / (2 * δ)) = 1 / δ := by
      field_simp [hδpos.ne']
    nlinarith
  have hden_pos :
      0 < Real.sqrt (((N + 2 : ℕ) : ℝ)) + Real.sqrt (((N + 1 : ℕ) : ℝ)) := by
    positivity
  have hgap_pos :
      0 < Real.sqrt (((N + 2 : ℕ) : ℝ)) - Real.sqrt (((N + 1 : ℕ) : ℝ)) := by
    exact sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) (by norm_num))
  constructor
  · rw [abs_of_pos hgap_pos, putnam_2011_b1_gap_eq_inv]
    exact (lt_one_div hδpos hden_pos).2 hden_lt
  · rw [abs_of_pos hgap_pos, putnam_2011_b1_gap_eq_inv]
    exact (one_div_lt hden_pos (by positivity : 0 < 2 * δ)).2 hden_gt

private lemma putnam_2011_b1_sqrt_pair (δ : ℝ) (hδpos : 0 < δ) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      δ < |Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)| ∧
      |Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)| < 2 * δ := by
  by_cases hlarge : 1 / 3 < δ
  · exact putnam_2011_b1_large_sqrt_pair δ hlarge
  · have hle13 : δ ≤ 1 / 3 := le_of_not_gt hlarge
    by_cases hmid : 1 / 4 < δ
    · exact putnam_2011_b1_middle_sqrt_pair δ hmid hle13
    · exact putnam_2011_b1_small_sqrt_pair δ hδpos (le_of_not_gt hmid)

private lemma putnam_2011_b1_sqrt_scaled (c : ℤ) (hc : 0 < c) (a : ℕ) :
    Real.sqrt (((c * c * (a : ℤ) : ℤ) : ℝ)) = (c : ℝ) * Real.sqrt (a : ℝ) := by
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  have hcast : (((c * c * (a : ℤ) : ℤ) : ℝ) = (c : ℝ) * (c : ℝ) * (a : ℝ)) := by
    norm_num
  rw [hcast]
  rw [Real.sqrt_mul (mul_self_nonneg (c : ℝ))]
  rw [Real.sqrt_mul_self_eq_abs, abs_of_pos hcR]

private lemma putnam_2011_b1_scaled_abs (h k : ℤ) (hh : 0 < h) (hk : 0 < k)
    (a b : ℕ) :
    |h * Real.sqrt (((k * k * (a : ℤ) : ℤ) : ℝ)) -
        k * Real.sqrt (((h * h * (b : ℤ) : ℤ) : ℝ))| =
      ((h : ℝ) * (k : ℝ)) * |Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)| := by
  have hhR : 0 < (h : ℝ) := by exact_mod_cast hh
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hhkR : 0 < (h : ℝ) * (k : ℝ) := mul_pos hhR hkR
  have hsqrtm : Real.sqrt (((k * k * (a : ℤ) : ℤ) : ℝ)) =
      (k : ℝ) * Real.sqrt (a : ℝ) :=
    putnam_2011_b1_sqrt_scaled k hk a
  have hsqrtn : Real.sqrt (((h * h * (b : ℤ) : ℤ) : ℝ)) =
      (h : ℝ) * Real.sqrt (b : ℝ) :=
    putnam_2011_b1_sqrt_scaled h hh b
  have hdiff : h * Real.sqrt (((k * k * (a : ℤ) : ℤ) : ℝ)) -
      k * Real.sqrt (((h * h * (b : ℤ) : ℤ) : ℝ)) =
      ((h : ℝ) * (k : ℝ)) * (Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)) := by
    rw [hsqrtm, hsqrtn]
    ring
  rw [hdiff, abs_mul, abs_of_pos hhkR]

/--
Let $h$ and $k$ be positive integers. Prove that for every $\epsilon>0$, there are positive integers $m$ and $n$ such that $\epsilon<|h\sqrt{m}-k\sqrt{n}|<2\epsilon$.
-/
theorem putnam_2011_b1
(h k : ℤ)
(hkpos : h > 0 ∧ k > 0)
: ∀ ε > 0, ∃ m n : ℤ, m > 0 ∧ n > 0 ∧ ε < |h * Real.sqrt m - k * Real.sqrt n| ∧ |h * Real.sqrt m - k * Real.sqrt n| < 2 * ε :=
by
  intro ε hε
  have hhR : 0 < (h : ℝ) := by exact_mod_cast hkpos.1
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hkpos.2
  have hhkR : 0 < (h : ℝ) * (k : ℝ) := mul_pos hhR hkR
  let δ : ℝ := ε / ((h : ℝ) * (k : ℝ))
  have hδpos : 0 < δ := div_pos hε hhkR
  rcases putnam_2011_b1_sqrt_pair δ hδpos with ⟨a, b, ha, hb, hlow, hup⟩
  have hδmul : ((h : ℝ) * (k : ℝ)) * δ = ε := by
    dsimp [δ]
    field_simp [hhkR.ne']
  refine ⟨k * k * (a : ℤ), h * h * (b : ℤ), ?_, ?_, ?_, ?_⟩
  · exact mul_pos (mul_pos hkpos.2 hkpos.2) (by exact_mod_cast ha)
  · exact mul_pos (mul_pos hkpos.1 hkpos.1) (by exact_mod_cast hb)
  · rw [putnam_2011_b1_scaled_abs h k hkpos.1 hkpos.2 a b]
    have hmul := mul_lt_mul_of_pos_left hlow hhkR
    nlinarith
  · rw [putnam_2011_b1_scaled_abs h k hkpos.1 hkpos.2 a b]
    have hmul := mul_lt_mul_of_pos_left hup hhkR
    nlinarith
