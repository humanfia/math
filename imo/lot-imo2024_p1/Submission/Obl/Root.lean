import ChallengeDeps
import Submission.Helpers
open Imo2024P1

namespace Submission.Obl.Root

/-! ### A summation formula -/

lemma two_mul_sum_Icc_one (n : ℕ) :
    2 * (∑ i ∈ Finset.Icc 1 n, (i : ℤ)) = (n : ℤ) * ((n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (a := 1) (b := k) (by omega)
      (f := fun i : ℕ => (i : ℤ))]
    have h2 : 2 * ((∑ i ∈ Finset.Icc 1 k, (i : ℤ)) + ((k + 1 : ℕ) : ℤ))
        = 2 * (∑ i ∈ Finset.Icc 1 k, (i : ℤ)) + 2 * ((k + 1 : ℕ) : ℤ) := by ring
    rw [h2, ih]
    push_cast
    ring

lemma two_mul_sum_Icc_one_real (n : ℕ) :
    2 * (∑ i ∈ Finset.Icc 1 n, (i : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (two_mul_sum_Icc_one n)
  push_cast at h
  exact h

lemma sum_Icc_one_real (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (i : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  have h := two_mul_sum_Icc_one_real n
  linarith

/-! ### Even integers are solutions -/

lemma dvd_sum_two_mul_int (m : ℤ) (n : ℕ) (_hn : 0 < n) :
    (n : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, ⌊(i : ℝ) * (2 * (m : ℝ))⌋ := by
  have hterm : ∀ i : ℕ, ⌊(i : ℝ) * (2 * (m : ℝ))⌋ = 2 * m * (i : ℤ) := by
    intro i
    have hcast : (i : ℝ) * (2 * (m : ℝ)) = (((i : ℤ) * 2 * m : ℤ) : ℝ) := by
      push_cast
      ring
    rw [hcast, Int.floor_intCast]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  refine ⟨m * ((n : ℤ) + 1), ?_⟩
  calc ∑ i ∈ Finset.Icc 1 n, 2 * m * (i : ℤ)
      = 2 * m * ∑ i ∈ Finset.Icc 1 n, (i : ℤ) := (Finset.mul_sum _ _ _).symm
    _ = m * (2 * ∑ i ∈ Finset.Icc 1 n, (i : ℤ)) := by ring
    _ = m * ((n : ℤ) * ((n : ℤ) + 1)) := by rw [two_mul_sum_Icc_one]
    _ = (n : ℤ) * (m * ((n : ℤ) + 1)) := by ring

/-! ### Only even integers are solutions -/

lemma mem_solutionSet_of_dvd (α : ℝ)
    (h : ∀ n : ℕ, 0 < n → (n : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, ⌊(i : ℝ) * α⌋) :
    α ∈ solutionSet := by
  -- For every `n` the sum is `n` times an integer `A n`.
  have hAex : ∀ n : ℕ, ∃ a : ℤ,
      (∑ i ∈ Finset.Icc 1 n, ⌊(i : ℝ) * α⌋) = (n : ℤ) * a := by
    intro n
    by_cases hn : 0 < n
    · exact h n hn
    · refine ⟨0, ?_⟩
      have h0 : n = 0 := by omega
      rw [h0]
      simp
  let A : ℕ → ℤ := fun n => (hAex n).choose
  have hA : ∀ n : ℕ, (∑ i ∈ Finset.Icc 1 n, ⌊(i : ℝ) * α⌋) = (n : ℤ) * A n := by
    intro n
    exact (hAex n).choose_spec
  -- The sum of the fractional parts.
  let F : ℕ → ℝ := fun n => ∑ i ∈ Finset.Icc 1 n, Int.fract ((i : ℝ) * α)
  have hF_nonneg : ∀ n : ℕ, 0 ≤ F n := by
    intro n
    exact Finset.sum_nonneg (fun i _ => Int.fract_nonneg _)
  have hF_lt : ∀ n : ℕ, 0 < n → F n < (n : ℝ) := by
    intro n hn
    have hmem : 1 ∈ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      omega
    have hlt : ∃ i ∈ Finset.Icc 1 n, Int.fract ((i : ℝ) * α) < (1 : ℝ) :=
      ⟨1, hmem, Int.fract_lt_one _⟩
    have hsum_lt := Finset.sum_lt_sum (f := fun i : ℕ => Int.fract ((i : ℝ) * α))
      (g := fun _ : ℕ => (1 : ℝ)) (fun i _ => (Int.fract_lt_one _).le) hlt
    simpa [F] using hsum_lt
  -- The sum, as a real number.
  have hsum_real : ∀ n : ℕ, ((∑ i ∈ Finset.Icc 1 n, ⌊(i : ℝ) * α⌋ : ℤ) : ℝ)
      = α * ((n : ℝ) * ((n : ℝ) + 1) / 2) - F n := by
    intro n
    have hpush : ((∑ i ∈ Finset.Icc 1 n, ⌊(i : ℝ) * α⌋ : ℤ) : ℝ)
        = ∑ i ∈ Finset.Icc 1 n, ((⌊(i : ℝ) * α⌋ : ℤ) : ℝ) := by
      push_cast
      rfl
    rw [hpush]
    have hterm : ∀ i ∈ Finset.Icc 1 n,
        ((⌊(i : ℝ) * α⌋ : ℤ) : ℝ) = (i : ℝ) * α - Int.fract ((i : ℝ) * α) := by
      intro i _
      have hfr := Int.floor_add_fract ((i : ℝ) * α)
      linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_Icc_one_real]
    simp only [F]
    ring
  -- `A n` is close to `α (n+1) / 2`.
  have hA_real : ∀ n : ℕ, 0 < n →
      (A n : ℝ) = α * ((n : ℝ) + 1) / 2 - F n / (n : ℝ) := by
    intro n hn
    have h1 : ((∑ i ∈ Finset.Icc 1 n, ⌊(i : ℝ) * α⌋ : ℤ) : ℝ) = (n : ℝ) * (A n : ℝ) := by
      rw [hA n]
      push_cast
      ring
    have hnR : (n : ℝ) ≠ 0 := by
      exact_mod_cast hn.ne'
    have key : (n : ℝ) * (A n : ℝ)
        = (n : ℝ) * (α * ((n : ℝ) + 1) / 2 - F n / (n : ℝ)) := by
      rw [← h1, hsum_real n]
      field_simp
    exact mul_left_cancel₀ hnR key
  -- The increments of `A` are `(⌊(n+1)α⌋ - A n) / (n + 1)`.
  have hid : ∀ n : ℕ, 0 < n →
      ((n : ℝ) + 1) * ((A (n + 1) : ℝ) - (A n : ℝ))
        = ((⌊(((n + 1 : ℕ) : ℝ) * α)⌋ : ℤ) : ℝ) - (A n : ℝ) := by
    intro n hn
    have hs : (∑ i ∈ Finset.Icc 1 (n + 1), ⌊(i : ℝ) * α⌋)
        = (∑ i ∈ Finset.Icc 1 n, ⌊(i : ℝ) * α⌋) + ⌊(((n + 1 : ℕ) : ℝ) * α)⌋ := by
      rw [Finset.sum_Icc_succ_top (a := 1) (b := n) (by omega)
        (f := fun i : ℕ => ⌊(i : ℝ) * α⌋)]
    have h1 : (∑ i ∈ Finset.Icc 1 (n + 1), ⌊(i : ℝ) * α⌋) = ((n + 1 : ℕ) : ℤ) * A (n + 1) :=
      hA (n + 1)
    have h2 : (∑ i ∈ Finset.Icc 1 n, ⌊(i : ℝ) * α⌋) = (n : ℤ) * A n := hA n
    rw [hs, h2] at h1
    have h1' : (n : ℝ) * (A n : ℝ) + ((⌊((n : ℝ) + 1) * α⌋ : ℤ) : ℝ)
        = ((n : ℝ) + 1) * (A (n + 1) : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) h1
      push_cast at this
      exact this
    have harg : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
      push_cast
      ring
    rw [harg]
    linarith
  -- The increments are within `1 / (n + 1)` of `α / 2`.
  have hbound : ∀ n : ℕ, 1 ≤ n →
      |(((A (n + 1) - A n : ℤ)) : ℝ) - α / 2| < 1 / ((n : ℝ) + 1) := by
    intro n hn
    have hn0 : 0 < n := hn
    have hcast : (((A (n + 1) - A n : ℤ)) : ℝ) = (A (n + 1) : ℝ) - (A n : ℝ) := by
      push_cast
      ring
    rw [hcast]
    have hfloor : ((⌊(((n + 1 : ℕ) : ℝ) * α)⌋ : ℤ) : ℝ)
        = ((n : ℝ) + 1) * α - Int.fract (((n + 1 : ℕ) : ℝ) * α) := by
      have hfr := Int.floor_add_fract (((n + 1 : ℕ) : ℝ) * α)
      push_cast at hfr ⊢
      linarith
    have hstep : (A (n + 1) : ℝ) - (A n : ℝ) - α / 2
        = (F n / (n : ℝ) - Int.fract (((n + 1 : ℕ) : ℝ) * α)) / ((n : ℝ) + 1) := by
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have h2 : ((⌊(((n + 1 : ℕ) : ℝ) * α)⌋ : ℤ) : ℝ) - (A n : ℝ) - ((n : ℝ) + 1) * α / 2
          = F n / (n : ℝ) - Int.fract (((n + 1 : ℕ) : ℝ) * α) := by
        rw [hfloor, hA_real n hn0]
        ring
      have h1 : ((n : ℝ) + 1) * ((A (n + 1) : ℝ) - (A n : ℝ) - α / 2)
          = F n / (n : ℝ) - Int.fract (((n + 1 : ℕ) : ℝ) * α) := by
        calc ((n : ℝ) + 1) * ((A (n + 1) : ℝ) - (A n : ℝ) - α / 2)
            = ((n : ℝ) + 1) * ((A (n + 1) : ℝ) - (A n : ℝ)) - ((n : ℝ) + 1) * α / 2 := by
              ring
          _ = ((⌊(((n + 1 : ℕ) : ℝ) * α)⌋ : ℤ) : ℝ) - (A n : ℝ) - ((n : ℝ) + 1) * α / 2 := by
              rw [hid n hn0]
          _ = F n / (n : ℝ) - Int.fract (((n + 1 : ℕ) : ℝ) * α) := h2
      rw [eq_div_iff hn1]
      calc ((A (n + 1) : ℝ) - (A n : ℝ) - α / 2) * ((n : ℝ) + 1)
          = ((n : ℝ) + 1) * ((A (n + 1) : ℝ) - (A n : ℝ) - α / 2) := by ring
        _ = F n / (n : ℝ) - Int.fract (((n + 1 : ℕ) : ℝ) * α) := h1
    rw [hstep]
    have hFn_lt : F n / (n : ℝ) < 1 := by
      rw [div_lt_one (by positivity : (0 : ℝ) < n)]
      exact hF_lt n hn0
    have hFn_nonneg : 0 ≤ F n / (n : ℝ) :=
      div_nonneg (hF_nonneg n) (by positivity)
    have hf0 : 0 ≤ Int.fract (((n + 1 : ℕ) : ℝ) * α) := Int.fract_nonneg _
    have hf1 : Int.fract (((n + 1 : ℕ) : ℝ) * α) < 1 := Int.fract_lt_one _
    have habs : |F n / (n : ℝ) - Int.fract (((n + 1 : ℕ) : ℝ) * α)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    exact div_lt_div_of_pos_right habs (by positivity)
  -- So there is an integer within `1 / (n + 1)` of `α / 2`, for every `n ≥ 1`.
  have hb : ∀ n : ℕ, 1 ≤ n → ∃ k : ℤ, |(k : ℝ) - α / 2| < 1 / ((n : ℝ) + 1) := by
    intro n hn
    exact ⟨A (n + 1) - A n, hbound n hn⟩
  obtain ⟨k, hk⟩ := hb 1 le_rfl
  have hk2 : |(k : ℝ) - α / 2| < 1 / 2 := by
    have h := hk
    norm_num at h ⊢
    exact h
  -- All these integers agree, since they are all within `1/2` of `α / 2`.
  have hall : ∀ n : ℕ, 1 ≤ n → (((A (n + 1) - A n : ℤ)) : ℝ) = (k : ℝ) := by
    intro n hn
    have h1 := hbound n hn
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := by
      have hn1 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      exact one_div_le_one_div_of_le (by norm_num) hn1
    have h2 : |((A (n + 1) - A n : ℤ) : ℝ) - α / 2| < 1 / 2 := lt_of_lt_of_le h1 hle
    have hlt : |((A (n + 1) - A n : ℤ) : ℝ) - (k : ℝ)| < 1 := by
      calc |((A (n + 1) - A n : ℤ) : ℝ) - (k : ℝ)|
          = |(((A (n + 1) - A n : ℤ) : ℝ) - α / 2) - ((k : ℝ) - α / 2)| := by ring_nf
        _ ≤ |((A (n + 1) - A n : ℤ) : ℝ) - α / 2| + |(k : ℝ) - α / 2| := by
              simpa [abs_sub_comm] using abs_sub_le (((A (n + 1) - A n : ℤ) : ℝ) - α / 2) 0
                ((k : ℝ) - α / 2)
        _ < 1 / 2 + 1 / 2 := by linarith
        _ = 1 := by norm_num
    have hz : A (n + 1) - A n = k := by
      have hx := abs_lt.mp hlt
      have h1' : (A (n + 1) - A n : ℤ) - k < 1 := by exact_mod_cast hx.2
      have h2' : -1 < (A (n + 1) - A n : ℤ) - k := by exact_mod_cast hx.1
      omega
    rw [hz]
  -- Hence `k = α / 2`.
  have hk_eq : (k : ℝ) = α / 2 := by
    by_contra hne
    have hdpos : 0 < |(k : ℝ) - α / 2| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / |(k : ℝ) - α / 2|)
    have hNpos : 0 < N := by
      have hpos : 0 < 1 / |(k : ℝ) - α / 2| := by positivity
      have : (0 : ℝ) < (N : ℝ) := lt_trans hpos hN
      exact_mod_cast this
    have hN1 : 1 ≤ N := hNpos
    have hd_lt : |(k : ℝ) - α / 2| < 1 / ((N : ℝ) + 1) := by
      have h1 := hbound N hN1
      rw [hall N hN1] at h1
      exact h1
    have hstep1 : 1 / ((N : ℝ) + 1) ≤ 1 / (N : ℝ) := by
      refine one_div_le_one_div_of_le (by positivity : (0 : ℝ) < N) ?_
      linarith
    have hstep2 : 1 / (N : ℝ) < |(k : ℝ) - α / 2| := by
      have hNd : 1 < (N : ℝ) * |(k : ℝ) - α / 2| := (div_lt_iff₀ hdpos).mp hN
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ))]
      linarith
    linarith
  exact ⟨k, by linarith⟩

end Submission.Obl.Root

namespace Submission

theorem imo2024_p1 (α : ℝ) :
  α ∈ solutionSet ↔
  ∀ n : ℕ, 0 < n → (n : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, ⌊i * α⌋ := by
  constructor
  · rintro ⟨m, rfl⟩
    exact Submission.Obl.Root.dvd_sum_two_mul_int m
  · intro h
    exact Submission.Obl.Root.mem_solutionSet_of_dvd α h

end Submission
