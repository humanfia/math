import Mathlib

open Topology Filter

private lemma putnam_1966_a4_round_sqrt_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < round (Real.sqrt (n : ℝ)) := by
  have hs : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hn
  have hlt :
      (Real.sqrt (n : ℝ) : ℝ) - 1 / 2 < (round (Real.sqrt (n : ℝ)) : ℝ) := by
    exact sub_half_lt_round (Real.sqrt (n : ℝ))
  have : (0 : ℝ) < (round (Real.sqrt (n : ℝ)) : ℝ) := by nlinarith
  exact_mod_cast this

private lemma putnam_1966_a4_round_sqrt_bounds {n : ℕ} (hn : 1 ≤ n) :
    let k : ℤ := round (Real.sqrt (n : ℝ))
    k ^ 2 - k < (n : ℤ) ∧ (n : ℤ) ≤ k ^ 2 + k := by
  dsimp
  let k : ℤ := round (Real.sqrt (n : ℝ))
  have hkpos : 0 < k := by
    dsimp [k]
    exact putnam_1966_a4_round_sqrt_pos hn
  have hmem : Real.sqrt (n : ℝ) ∈ Set.Ico ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) := by
    have hround : round (Real.sqrt (n : ℝ)) = k := by rfl
    exact (round_eq_iff (x := Real.sqrt (n : ℝ)) (n := k)).mp hround
  have hlow : (k : ℝ) - 1 / 2 ≤ Real.sqrt (n : ℝ) := hmem.1
  have hup : Real.sqrt (n : ℝ) < (k : ℝ) + 1 / 2 := hmem.2
  have hkmhalf_nonneg : 0 ≤ (k : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
    nlinarith
  have hsq_low : ((k : ℝ) - 1 / 2) ^ 2 ≤ (n : ℝ) := by
    have hpow := pow_le_pow_left₀ hkmhalf_nonneg hlow 2
    simpa [Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)] using hpow
  have hlt_real : (k : ℝ) ^ 2 - k < (n : ℝ) := by nlinarith
  have hsq_up : (n : ℝ) < ((k : ℝ) + 1 / 2) ^ 2 := by
    have hpow :=
      pow_lt_pow_left₀ hup (Real.sqrt_nonneg (n : ℝ)) (by norm_num : (2 : ℕ) ≠ 0)
    simpa [Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)] using hpow
  have hle_real : (n : ℝ) < (k : ℝ) ^ 2 + k + 1 / 4 := by nlinarith
  constructor
  · exact_mod_cast hlt_real
  · have : (n : ℝ) < ((k ^ 2 + k : ℤ) : ℝ) + 1 := by
      norm_num [Int.cast_add, Int.cast_pow]
      nlinarith
    exact_mod_cast (Int.le_of_lt_add_one (by
      exact_mod_cast this : (n : ℤ) < k ^ 2 + k + 1))

private lemma putnam_1966_a4_round_sqrt_eq_of_bounds {n : ℕ} {k : ℤ}
    (hkpos : 0 < k) (hlow : k ^ 2 - k < (n : ℤ))
    (hup : (n : ℤ) ≤ k ^ 2 + k) :
    round (Real.sqrt (n : ℝ)) = k := by
  rw [round_eq_iff]
  constructor
  · have hlow_int : k ^ 2 - k + 1 ≤ (n : ℤ) := by omega
    have hlow_real : ((k ^ 2 - k + 1 : ℤ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hlow_int
    apply Real.le_sqrt_of_sq_le
    have : ((k : ℝ) - 1 / 2) ^ 2 ≤ (n : ℝ) := by
      norm_num [Int.cast_add, Int.cast_sub, Int.cast_pow] at hlow_real ⊢
      nlinarith
    exact this
  · have hup_real : (n : ℝ) ≤ ((k ^ 2 + k : ℤ) : ℝ) := by
      exact_mod_cast hup
    have hkp : 0 < (k : ℝ) + 1 / 2 := by
      have : (0 : ℝ) < k := by exact_mod_cast hkpos
      nlinarith
    rw [Real.sqrt_lt (show 0 ≤ (n : ℝ) by positivity) hkp.le]
    norm_num [Int.cast_add, Int.cast_pow] at hup_real ⊢
    nlinarith

private lemma putnam_1966_a4_no_square_between {k x : ℤ} (hk : 0 ≤ k)
    (hlo : k ^ 2 < x) (hhi : x < (k + 1) ^ 2) :
    ¬ ∃ m : ℤ, m ^ 2 = x := by
  rintro ⟨m, hm⟩
  have h1 : k ^ 2 < m ^ 2 := by simpa [hm] using hlo
  have h2 : m ^ 2 < (k + 1) ^ 2 := by simpa [hm] using hhi
  have habs1 : |k| < |m| := (sq_lt_sq.mp h1)
  have habs2 : |m| < |k + 1| := (sq_lt_sq.mp h2)
  have hkabs : |k| = k := abs_of_nonneg hk
  have hk1abs : |k + 1| = k + 1 := abs_of_nonneg (by omega)
  omega

open Classical in
private lemma putnam_1966_a4_step (n : ℕ) (hn : 1 ≤ n) :
    let k : ℤ := round (Real.sqrt (n : ℝ))
    (if ((∃ m : ℤ, m ^ 2 = (n : ℤ) + k + 1) = True) then
        (n : ℤ) + k + 2
      else
        (n : ℤ) + k + 1) =
      ((n + 1 : ℕ) : ℤ) + round (Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
  dsimp
  let k : ℤ := round (Real.sqrt (n : ℝ))
  have hkpos : 0 < k := by
    dsimp [k]
    exact putnam_1966_a4_round_sqrt_pos hn
  have hbounds : k ^ 2 - k < (n : ℤ) ∧ (n : ℤ) ≤ k ^ 2 + k := by
    dsimp [k]
    exact putnam_1966_a4_round_sqrt_bounds hn
  by_cases htop : (n : ℤ) = k ^ 2 + k
  · have hcond : ((∃ m : ℤ, m ^ 2 = (n : ℤ) + k + 1) = True) := by
      have hsquare : ∃ m : ℤ, m ^ 2 = (n : ℤ) + k + 1 := by
        refine ⟨k + 1, ?_⟩
        rw [htop]
        ring
      simpa using hsquare
    have hroundsucc : round (Real.sqrt ((n + 1 : ℕ) : ℝ)) = k + 1 := by
      apply putnam_1966_a4_round_sqrt_eq_of_bounds (by omega)
      · norm_num [Nat.cast_add, Nat.cast_one]
        rw [htop]
        ring_nf
        omega
      · norm_num [Nat.cast_add, Nat.cast_one]
        rw [htop]
        ring_nf
        nlinarith [hkpos]
    rw [if_pos hcond, hroundsucc]
    ring
  · have htop_lt : (n : ℤ) < k ^ 2 + k := lt_of_le_of_ne hbounds.2 htop
    have hnotcond : ¬ ((∃ m : ℤ, m ^ 2 = (n : ℤ) + k + 1) = True) := by
      have hnot_square : ¬ ∃ m : ℤ, m ^ 2 = (n : ℤ) + k + 1 := by
        apply putnam_1966_a4_no_square_between (k := k) (x := (n : ℤ) + k + 1) (by omega)
        · nlinarith [hbounds.1]
        · ring_nf
          nlinarith [htop_lt]
      simpa using hnot_square
    have hroundsucc : round (Real.sqrt ((n + 1 : ℕ) : ℝ)) = k := by
      apply putnam_1966_a4_round_sqrt_eq_of_bounds hkpos
      · omega
      · omega
    rw [if_neg hnotcond, hroundsucc]
    ring

open Classical in
/--
Prove that the $n$th item in the ascending list of non-perfect-square positive integers equals $n + \{\sqrt{n}\}$, where $\{m\}$ denotes the closest integer to $m$.
-/
theorem putnam_1966_a4
(a : ℕ → ℤ)
(ha1 : a 1 = 2)
(hai : ∀ n ≥ 1, a (n + 1) = (if ∃ m : ℤ, m^2 = a n + 1 = True then a n + 2 else a n + 1))
: ∀ n ≥ 1, a n = n + round (Real.sqrt n) :=
by
  intro n hn
  refine Nat.le_induction ?base ?step n hn
  · simpa using ha1
  · intro n hn ih
    calc
      a (n + 1) =
          (if ∃ m : ℤ, m ^ 2 = a n + 1 = True then a n + 2 else a n + 1) := hai n hn
      _ = ((n + 1 : ℕ) : ℤ) + round (Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
        rw [ih]
        simpa [add_assoc] using putnam_1966_a4_step n hn
