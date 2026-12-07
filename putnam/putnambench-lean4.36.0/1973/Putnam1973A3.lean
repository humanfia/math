import Mathlib

open Nat Set MeasureTheory Topology Filter

private lemma putnam_1973_a3_term_lower {n k m : ℤ} (hk : 0 < k)
    (hm_sq : m ^ 2 ≤ 4 * n + 1) :
    (m : ℝ) ≤ (k : ℝ) + (n : ℝ) / (k : ℝ) := by
  by_contra hnot
  have hlt : (k : ℝ) + (n : ℝ) / (k : ℝ) < (m : ℝ) := not_le.mp hnot
  have hkm : k ^ 2 + n < m * k := by
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hdiv : (n : ℝ) / (k : ℝ) < (m : ℝ) - (k : ℝ) := by linarith
    have hmul : (n : ℝ) < ((m : ℝ) - (k : ℝ)) * (k : ℝ) := by
      exact (div_lt_iff₀ hkR).mp hdiv
    have hkm_real : ((k ^ 2 + n : ℤ) : ℝ) < ((m * k : ℤ) : ℝ) := by
      norm_num
      nlinarith
    exact_mod_cast hkm_real
  let q : ℤ := k ^ 2 - m * k + n
  have hq_lt : q < 0 := by
    dsimp [q]
    nlinarith
  have hq : q ≤ -1 := by omega
  have hsquare : 0 ≤ (m - 2 * k) ^ 2 := sq_nonneg (m - 2 * k)
  have hident : m ^ 2 - 4 * n = (m - 2 * k) ^ 2 - 4 * q := by
    dsimp [q]
    ring
  nlinarith

private lemma putnam_1973_a3_upper_term {n M : ℤ} (hM : 3 ≤ M)
    (hupper : 4 * n + 1 < M ^ 2) :
    ∃ k : ℤ, 0 < k ∧ (k : ℝ) + (n : ℝ) / (k : ℝ) < (M : ℝ) := by
  let k : ℤ := M / 2
  let r : ℤ := M % 2
  have hdecomp : 2 * k + r = M := by
    dsimp [k, r]
    simpa [mul_comm] using (Int.mul_ediv_add_emod M 2)
  have hr_cases : r = 0 ∨ r = 1 := by
    dsimp [r]
    exact Int.emod_two_eq_zero_or_one M
  have hk_pos : 0 < k := by
    cases hr_cases with
    | inl hr => omega
    | inr hr => omega
  have hprod : n < k * (M - k) := by
    cases hr_cases with
    | inl hr =>
        nlinarith
    | inr hr =>
        nlinarith
  refine ⟨k, hk_pos, ?_⟩
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hquad : k ^ 2 + n < M * k := by nlinarith [hprod]
  have hquadR : ((k ^ 2 + n : ℤ) : ℝ) < ((M * k : ℤ) : ℝ) := by exact_mod_cast hquad
  have hdiv_num : (n : ℝ) < ((M : ℝ) - (k : ℝ)) * (k : ℝ) := by
    norm_num at hquadR ⊢
    nlinarith
  have hdiv : (n : ℝ) / (k : ℝ) < (M : ℝ) - (k : ℝ) := by
    exact (div_lt_iff₀ hkR).mpr hdiv_num
  linarith

/--
Let $n$ be a fixed positive integer and let $b(n)$ be the minimum value of $k + \frac{n}{k}$ as $k$ is allowed to range through all positive integers. Prove that $b(n)$ and $\sqrt{4n + 1}$ have the same integer part.
-/
theorem putnam_1973_a3
(b : ℤ → ℝ)
(hb : b = fun (n : ℤ) => sInf {k + (n : ℝ)/(k : ℝ) | k > (0 : ℤ)})
: ∀ n : ℤ, n > 0 → floor (b n) = floor (Real.sqrt (4 * n + 1)) :=
by
  intro n hn
  rw [hb]
  let S : Set ℝ := {k + (n : ℝ) / (k : ℝ) | k > (0 : ℤ)}
  let m : ℕ := Nat.floor (Real.sqrt (4 * (n : ℝ) + 1))
  change Nat.floor (sInf S) = m
  have hS_nonempty : S.Nonempty := by
    refine ⟨(1 : ℝ) + (n : ℝ) / (1 : ℝ), ?_⟩
    refine ⟨(1 : ℤ), ?_, ?_⟩
    · norm_num
    · norm_num
  have hx_nonneg : 0 ≤ 4 * (n : ℝ) + 1 := by
    exact_mod_cast (by nlinarith [hn] : (0 : ℤ) ≤ 4 * n + 1)
  have htwo_le_sqrt : (2 : ℝ) ≤ Real.sqrt (4 * (n : ℝ) + 1) := by
    rw [Real.le_sqrt] <;> norm_num
    · exact_mod_cast (by nlinarith [hn] : (4 : ℤ) ≤ 4 * n + 1)
    · exact hx_nonneg
  have hm_ge_two_nat : 2 ≤ m := by
    apply Nat.le_floor
    simpa [m] using htwo_le_sqrt
  have hm_ge_two : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm_ge_two_nat
  have hm_sq : (m : ℤ) ^ 2 ≤ 4 * n + 1 := by
    have hm_nonnegR : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt (4 * (n : ℝ) + 1) := by
      simpa [m] using
        (Nat.floor_le (Real.sqrt_nonneg (4 * (n : ℝ) + 1)) :
          (Nat.floor (Real.sqrt (4 * (n : ℝ) + 1)) : ℝ) ≤ Real.sqrt (4 * (n : ℝ) + 1))
    have hm_sq_real : (m : ℝ) ^ 2 ≤ 4 * (n : ℝ) + 1 := by
      exact (Real.le_sqrt hm_nonnegR hx_nonneg).mp hm_le_sqrt
    have hm_sq_real' : (((m : ℤ) ^ 2 : ℤ) : ℝ) ≤ ((4 * n + 1 : ℤ) : ℝ) := by
      norm_num
      simpa using hm_sq_real
    exact_mod_cast hm_sq_real'
  have hS_lower : ∀ y ∈ S, (m : ℝ) ≤ y := by
    intro y hy
    rcases hy with ⟨k, hk, rfl⟩
    simpa using putnam_1973_a3_term_lower (n := n) (k := k) (m := (m : ℤ)) hk hm_sq
  have hlower : (m : ℝ) ≤ sInf S := le_csInf hS_nonempty hS_lower
  have hsInf_nonneg : 0 ≤ sInf S := le_trans (by positivity : (0 : ℝ) ≤ (m : ℝ)) hlower
  have hupper_sq : 4 * n + 1 < ((m : ℤ) + 1) ^ 2 := by
    have hM_posR : (0 : ℝ) < ((m : ℤ) + 1 : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) < (m : ℤ) + 1)
    have hsqrt_lt_M : Real.sqrt (4 * (n : ℝ) + 1) < ((m : ℤ) + 1 : ℝ) := by
      have := Nat.lt_floor_add_one (Real.sqrt (4 * (n : ℝ) + 1))
      norm_num at this ⊢
      simpa [m] using this
    have hsq_real : 4 * (n : ℝ) + 1 < ((m : ℤ) + 1 : ℝ) ^ 2 := by
      exact (Real.sqrt_lt' hM_posR).mp hsqrt_lt_M
    have hsq_real' : ((4 * n + 1 : ℤ) : ℝ) < ((((m : ℤ) + 1) ^ 2 : ℤ) : ℝ) := by
      norm_num
      simpa using hsq_real
    exact_mod_cast hsq_real'
  have hupper_term : ∃ k : ℤ, 0 < k ∧ (k : ℝ) + (n : ℝ) / (k : ℝ) < (m : ℝ) + 1 := by
    rcases putnam_1973_a3_upper_term (n := n) (M := (m : ℤ) + 1) (by omega) hupper_sq with
      ⟨k, hk, hlt⟩
    exact ⟨k, hk, by simpa using hlt⟩
  have hupper : sInf S < (m : ℝ) + 1 := by
    rcases hupper_term with ⟨k, hk, hlt⟩
    have hS_bdd : BddBelow S := ⟨(m : ℝ), hS_lower⟩
    have hmem : (k : ℝ) + (n : ℝ) / (k : ℝ) ∈ S := ⟨k, hk, rfl⟩
    exact lt_of_le_of_lt (csInf_le hS_bdd hmem) hlt
  rw [Nat.floor_eq_iff hsInf_nonneg]
  exact ⟨hlower, hupper⟩
