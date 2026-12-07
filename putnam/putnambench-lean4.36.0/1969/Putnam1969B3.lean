import Mathlib

open Matrix Filter Topology Set Nat

/--
Suppose $T$ is a sequence which satisfies $T_n * T_{n+1} = n$ whenever $n \geq 1$, and also $\lim_{n \to \infty} \frac{T_n}{T_{n+1}} = 1. Show that $\pi * T_1^2 = 2$.
-/
theorem putnam_1969_b3
(T : ℕ → ℝ)
(hT1 : ∀ n : ℕ, n ≥ 1 → (T n) * (T (n + 1)) = n)
(hT2 : Tendsto (fun n => (T n)/(T (n + 1))) atTop (𝓝 1))
: Real.pi * (T 1)^2 = 2 :=
by
  let A : ℕ → ℝ := fun n => (T (2 * n + 1))^2 / (2 * n + 1 : ℕ)
  have hratio_eq_A : ∀ n : ℕ, T (2*n+1) / T (2*n+2) = A n := by
    intro n
    let m := 2 * n + 1
    have hm_ge : m ≥ 1 := by omega
    have hprod : T m * T (m + 1) = (m : ℝ) := by simpa using hT1 m hm_ge
    have hm_ne_nat : m ≠ 0 := by omega
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_ne_nat
    have hden : T (m + 1) ≠ 0 := by
      intro hzero
      have : (m : ℝ) = 0 := by simpa [hzero] using hprod.symm
      exact hm_ne this
    have hnum : T m ≠ 0 := by
      intro hzero
      have : (m : ℝ) = 0 := by simpa [hzero] using hprod.symm
      exact hm_ne this
    have hratio : T m / T (m + 1) = (T m)^2 / (m : ℝ) := by
      calc
        T m / T (m + 1) = (T m * T m) / (T m * T (m + 1)) := by
          field_simp [hnum, hden]
        _ = (T m)^2 / (m : ℝ) := by
          rw [hprod, pow_two]
    simpa [A, m, pow_two, Nat.cast_add, Nat.cast_mul] using hratio
  have hodd : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop := by
    refine Filter.tendsto_atTop_atTop_of_monotone ?mono ?unbounded
    · intro a b hab
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hab) 1
    · intro b
      exact ⟨b, by omega⟩
  have hratio_odd : Tendsto (fun n : ℕ => T (2 * n + 1) / T (2 * n + 2)) atTop (𝓝 1) := by
    simpa [Function.comp_def, Nat.add_assoc] using hT2.comp hodd
  have hA_lim : Tendsto A atTop (𝓝 1) := by
    exact hratio_odd.congr' (Filter.Eventually.of_forall hratio_eq_A)
  have hA_succ : ∀ n : ℕ,
      A (n + 1) = A n * (((2 : ℝ) * n + 2) / ((2 : ℝ) * n + 1) * (((2 : ℝ) * n + 2) / ((2 : ℝ) * n + 3))) := by
    intro n
    let m : ℕ := 2 * n + 1
    have hm_ge : m ≥ 1 := by omega
    have hm1_ge : m + 1 ≥ 1 := by omega
    have hprod1 : T m * T (m + 1) = (m : ℝ) := by simpa using hT1 m hm_ge
    have hprod2 : T (m + 1) * T (m + 2) = ((m + 1 : ℕ) : ℝ) := by
      simpa [Nat.add_assoc] using hT1 (m + 1) hm1_ge
    have hm_ne_nat : m ≠ 0 := by omega
    have hm2_ne_nat : m + 2 ≠ 0 := by omega
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_ne_nat
    have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hm2_ne_nat
    have hpq : (m : ℝ) * T (m + 2) = T m * ((m + 1 : ℕ) : ℝ) := by
      rw [← hprod1, ← hprod2]
      ring
    have hstep_m : (T (m + 2))^2 / ((m + 2 : ℕ) : ℝ) =
        (T m)^2 / (m : ℝ) * (((m + 1 : ℕ) : ℝ) / (m : ℝ) * (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ))) := by
      field_simp [hm_ne, hm2_ne]
      calc
        (T (m + 2)) ^ 2 * (m : ℝ) ^ 2 = ((m : ℝ) * T (m + 2)) ^ 2 := by ring
        _ = (T m * ((m + 1 : ℕ) : ℝ)) ^ 2 := by rw [hpq]
        _ = (T m) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 := by ring
    norm_num [A, m, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_two,
      add_assoc, add_comm, add_left_comm, mul_add, two_mul] at hstep_m ⊢
    exact hstep_m
  have hA_eq_W : ∀ n : ℕ, A n = (T 1)^2 * Real.Wallis.W n := by
    intro n
    induction n with
    | zero =>
        simp [A, Real.Wallis.W]
    | succ n ih =>
        rw [hA_succ n, ih, Real.Wallis.W_succ]
        ring
  have hconstW_lim_one : Tendsto (fun n : ℕ => (T 1)^2 * Real.Wallis.W n) atTop (𝓝 1) :=
    hA_lim.congr' (Filter.Eventually.of_forall hA_eq_W)
  have hconstW_lim_pi : Tendsto (fun n : ℕ => (T 1)^2 * Real.Wallis.W n) atTop (𝓝 ((T 1)^2 * (Real.pi / 2))) :=
    Real.Wallis.tendsto_W_nhds_pi_div_two.const_mul ((T 1)^2)
  have hmain : (T 1)^2 * (Real.pi / 2) = 1 :=
    tendsto_nhds_unique hconstW_lim_pi hconstW_lim_one
  nlinarith [hmain]
