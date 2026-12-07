import Mathlib

open Set Nat Polynomial Filter Topology

open MeasureTheory
open scoped BigOperators

lemma putnam_1974_b5_integral_recurrence (n : ℕ) (x : ℝ) :
    (∫ t in 0..x, Real.exp (-t) * t ^ (n + 1)) =
      (n + 1 : ℝ) * (∫ t in 0..x, Real.exp (-t) * t ^ n) -
        Real.exp (-x) * x ^ (n + 1) := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := x)
    (u := fun t : ℝ => t ^ (n + 1))
    (v := fun t : ℝ => -Real.exp (-t))
    (u' := fun t : ℝ => (n + 1 : ℝ) * t ^ n)
    (v' := fun t : ℝ => Real.exp (-t))
    (fun t _ => by
      simpa [Nat.cast_add, Nat.cast_one, mul_comm] using (hasDerivAt_pow (n + 1) t))
    (fun t _ => by
      have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-(Real.exp (-t))) t := by
        exact ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by simp)
      exact h1.neg.congr_deriv (neg_neg _))
    ((by fun_prop : Continuous (fun t : ℝ => (n + 1 : ℝ) * t ^ n)).intervalIntegrable 0 x)
    ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-t))).intervalIntegrable 0 x)
  have hInt : (∫ t in 0..x, ((n + 1 : ℝ) * t ^ n) * (-Real.exp (-t))) =
      -((n + 1 : ℝ) * (∫ t in 0..x, Real.exp (-t) * t ^ n)) := by
    calc
      (∫ t in 0..x, ((n + 1 : ℝ) * t ^ n) * (-Real.exp (-t)))
          = ∫ t in 0..x, -((n + 1 : ℝ) * (Real.exp (-t) * t ^ n)) := by
            congr with t
            ring
      _ = -(∫ t in 0..x, (n + 1 : ℝ) * (Real.exp (-t) * t ^ n)) := by
            rw [intervalIntegral.integral_neg]
      _ = -((n + 1 : ℝ) * (∫ t in 0..x, Real.exp (-t) * t ^ n)) := by
            rw [intervalIntegral.integral_const_mul]
  calc
    (∫ t in 0..x, Real.exp (-t) * t ^ (n + 1))
        = ∫ t in 0..x, t ^ (n + 1) * Real.exp (-t) := by
          congr with t
          ring
    _ = (n + 1 : ℝ) * (∫ t in 0..x, Real.exp (-t) * t ^ n) -
        Real.exp (-x) * x ^ (n + 1) := by
      rw [hibp, hInt]
      change x ^ (n + 1) * (-Real.exp (-x)) - 0 ^ (n + 1) * (-Real.exp (-0)) -
          -((↑n + 1) * (∫ (t : ℝ) in 0..x, Real.exp (-t) * t ^ n)) =
        (↑n + 1) * (∫ (t : ℝ) in 0..x, Real.exp (-t) * t ^ n) -
          Real.exp (-x) * x ^ (n + 1)
      rw [zero_pow (Nat.succ_ne_zero n)]
      simp only [neg_zero, Real.exp_zero, zero_mul, sub_zero]
      have hneg : x ^ (n + 1) * (-Real.exp (-x)) =
          -(Real.exp (-x) * x ^ (n + 1)) := by ring
      rw [hneg, sub_neg_eq_add]
      exact (add_comm (-(Real.exp (-x) * x ^ (n + 1)))
        ((↑n + 1) * (∫ (t : ℝ) in 0..x, Real.exp (-t) * t ^ n))).trans
        (sub_eq_add_neg _ _).symm

lemma putnam_1974_b5_integral_formula (n : ℕ) (x : ℝ) :
    (∫ t in 0..x, Real.exp (-t) * t ^ n) =
      (Nat.factorial n : ℝ) *
        (1 - Real.exp (-x) *
          (∑ i ∈ Finset.range (n + 1), x ^ i / (Nat.factorial i : ℝ))) := by
  induction n with
  | zero =>
      calc
        (∫ t in 0..x, Real.exp (-t) * t ^ (0 : ℕ))
            = ∫ t in 0..x, Real.exp (-t) := by simp
        _ = ∫ t in -x..0, Real.exp t := by
          rw [intervalIntegral.integral_comp_neg
            (f := fun t : ℝ => Real.exp t) (a := 0) (b := x)]
          simp
        _ = Real.exp 0 - Real.exp (-x) := by rw [integral_exp]
        _ = (Nat.factorial 0 : ℝ) *
            (1 - Real.exp (-x) *
              (∑ i ∈ Finset.range (0 + 1), x ^ i / (Nat.factorial i : ℝ))) := by
          simp
  | succ n ih =>
      let S : ℝ := ∑ i ∈ Finset.range (n + 1), x ^ i / (Nat.factorial i : ℝ)
      have hsum : (∑ i ∈ Finset.range (n + 1 + 1),
          x ^ i / (Nat.factorial i : ℝ)) =
          S + x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
        dsimp [S]
        rw [Finset.sum_range_succ]
      rw [putnam_1974_b5_integral_recurrence n x, ih, hsum]
      dsimp [S]
      rw [Nat.factorial_succ]
      norm_num [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
      ring

lemma putnam_1974_b5_reflection_le (n : ℕ) (hn : 0 < n) {y : ℝ}
    (hy0 : 0 < y) (hylt : y < (n : ℝ)) :
    Real.exp (-((n : ℝ) - y)) * ((n : ℝ) - y) ^ n ≤
      Real.exp (-((n : ℝ) + y)) * ((n : ℝ) + y) ^ n := by
  have hNpos : 0 < (n : ℝ) := by exact_mod_cast hn
  let N : ℝ := n
  have hNpos' : 0 < N := by simpa [N] using hNpos
  have hyltN : y < N := by simpa [N] using hylt
  have hNminus_pos : 0 < N - y := sub_pos.mpr hyltN
  have hz0 : 0 ≤ y / N := by positivity
  have hzlt : y / N < 1 := (div_lt_one hNpos').mpr hyltN
  have hdenpos : 0 < 1 - y / N := by linarith
  have hlog0 := Real.sum_range_le_log_div (x := y / N) hz0 hzlt 1
  have hlog1 : y / N ≤
      (1 / 2) * Real.log ((1 + y / N) / (1 - y / N)) := by
    simpa using hlog0
  have hlog : 2 * (y / N) ≤
      Real.log ((1 + y / N) / (1 - y / N)) := by
    linarith
  have hratio_pos : 0 < (1 + y / N) / (1 - y / N) := by positivity
  have hexp : Real.exp (2 * (y / N)) ≤
      (1 + y / N) / (1 - y / N) := by
    rw [← Real.le_log_iff_exp_le hratio_pos]
    exact hlog
  have hbase : (N - y) * Real.exp (2 * (y / N)) ≤ N + y := by
    have hmul := mul_le_mul_of_nonneg_left hexp hdenpos.le
    have hmul' : (1 - y / N) * Real.exp (2 * (y / N)) ≤ 1 + y / N := by
      calc
        (1 - y / N) * Real.exp (2 * (y / N))
            ≤ (1 - y / N) * ((1 + y / N) / (1 - y / N)) := hmul
        _ = 1 + y / N := by field_simp [hdenpos.ne']
    calc
      (N - y) * Real.exp (2 * (y / N))
          = N * ((1 - y / N) * Real.exp (2 * (y / N))) := by
            field_simp [hNpos'.ne']
      _ ≤ N * (1 + y / N) := mul_le_mul_of_nonneg_left hmul' hNpos'.le
      _ = N + y := by field_simp [hNpos'.ne']
  have hpow :=
    pow_le_pow_left₀ (mul_nonneg hNminus_pos.le (Real.exp_pos _).le) hbase n
  have hexpn : (Real.exp (2 * (y / N))) ^ n = Real.exp (2 * y) := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [hNpos'.ne']
    ring
  have hpow' : (N - y) ^ n * Real.exp (2 * y) ≤ (N + y) ^ n := by
    calc
      (N - y) ^ n * Real.exp (2 * y)
          = ((N - y) * Real.exp (2 * (y / N))) ^ n := by
            rw [mul_pow, hexpn]
      _ ≤ (N + y) ^ n := hpow
  have hmul := mul_le_mul_of_nonneg_left hpow' (Real.exp_pos (-(N + y))).le
  have hident :
      Real.exp (-(N - y)) * (N - y) ^ n =
        Real.exp (-(N + y)) * ((N - y) ^ n * Real.exp (2 * y)) := by
    rw [show -(N - y) = -(N + y) + 2 * y by ring, Real.exp_add]
    ring
  calc
    Real.exp (-((n : ℝ) - y)) * ((n : ℝ) - y) ^ n
        = Real.exp (-(N - y)) * (N - y) ^ n := by simp [N]
    _ = Real.exp (-(N + y)) * ((N - y) ^ n * Real.exp (2 * y)) := hident
    _ ≤ Real.exp (-(N + y)) * (N + y) ^ n := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hmul
    _ = Real.exp (-((n : ℝ) + y)) * ((n : ℝ) + y) ^ n := by simp [N]

lemma putnam_1974_b5_finite_integral_le_factorial (n : ℕ) (hn : 0 < n) :
    (∫ t in 0..(2 * (n : ℝ)), Real.exp (-t) * t ^ n) ≤
      (Nat.factorial n : ℝ) := by
  have hspos : 0 < (n : ℝ) + 1 := by positivity
  have hpow : ((n : ℝ) + 1 - 1) = (n : ℝ) := by ring
  have hfi : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ n) (Set.Ioi 0) volume := by
    simpa [hpow, Real.rpow_natCast] using
      Real.GammaIntegral_convergent (s := (n : ℝ) + 1) hspos
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)]
      (fun t : ℝ => Real.exp (-t) * t ^ n) := by
    exact (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => by
      have htpos : 0 < t := ht
      positivity)
  have hsubset : Set.Ioc 0 (2 * (n : ℝ)) ≤ᵐ[volume] Set.Ioi 0 := by
    exact Eventually.of_forall (fun _ ht => ht.1)
  have hle_set :
      (∫ t in Set.Ioc 0 (2 * (n : ℝ)), Real.exp (-t) * t ^ n) ≤
        ∫ t in Set.Ioi 0, Real.exp (-t) * t ^ n :=
    setIntegral_mono_set hfi hnonneg hsubset
  have hinterval :
      (∫ t in 0..(2 * (n : ℝ)), Real.exp (-t) * t ^ n) =
        ∫ t in Set.Ioc 0 (2 * (n : ℝ)), Real.exp (-t) * t ^ n := by
    rw [intervalIntegral.integral_of_le]
    positivity
  have htotal :
      (∫ t in Set.Ioi 0, Real.exp (-t) * t ^ n) = (Nat.factorial n : ℝ) := by
    have hgamma := Real.Gamma_eq_integral (s := (n : ℝ) + 1) hspos
    rw [Real.Gamma_nat_eq_factorial] at hgamma
    simpa [hpow, Real.rpow_natCast] using hgamma.symm
  rw [hinterval]
  exact hle_set.trans_eq htotal

lemma putnam_1974_b5_integral_lt_half_factorial (n : ℕ) (hn : 0 < n) :
    (∫ t in 0..(n : ℝ), Real.exp (-t) * t ^ n) <
      (Nat.factorial n : ℝ) / 2 := by
  let f : ℝ → ℝ := fun t => Real.exp (-t) * t ^ n
  have hNpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcont_left : ContinuousOn (fun y : ℝ => f ((n : ℝ) - y))
      (Set.Icc 0 (n : ℝ)) := by fun_prop
  have hcont_right : ContinuousOn (fun y : ℝ => f ((n : ℝ) + y))
      (Set.Icc 0 (n : ℝ)) := by fun_prop
  have hle : ∀ y ∈ Set.Ioc 0 (n : ℝ),
      f ((n : ℝ) - y) ≤ f ((n : ℝ) + y) := by
    intro y hy
    by_cases hylt : y < (n : ℝ)
    · exact putnam_1974_b5_reflection_le n hn hy.1 hylt
    · have hyeq : y = (n : ℝ) := le_antisymm hy.2 (le_of_not_gt hylt)
      subst y
      dsimp [f]
      rw [sub_self]
      have hnne : n ≠ 0 := Nat.ne_of_gt hn
      simp [hnne]
      positivity
  have hstrict : ∃ c ∈ Set.Icc 0 (n : ℝ),
      f ((n : ℝ) - c) < f ((n : ℝ) + c) := by
    refine ⟨(n : ℝ), ⟨le_of_lt hNpos, le_rfl⟩, ?_⟩
    dsimp [f]
    rw [sub_self]
    have hnne : n ≠ 0 := Nat.ne_of_gt hn
    simp [hnne]
    positivity
  have hcmp := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hNpos hcont_left hcont_right hle hstrict
  have hleft_eq : (∫ y in 0..(n : ℝ), f ((n : ℝ) - y)) =
      ∫ y in 0..(n : ℝ), f y := by
    rw [intervalIntegral.integral_comp_sub_left
      (f := f) (a := 0) (b := (n : ℝ)) (d := (n : ℝ))]
    simp
  have hright_eq : (∫ y in 0..(n : ℝ), f ((n : ℝ) + y)) =
      ∫ y in (n : ℝ)..(2 * (n : ℝ)), f y := by
    rw [intervalIntegral.integral_comp_add_left
      (f := f) (a := 0) (b := (n : ℝ)) (d := (n : ℝ))]
    ring_nf
  have hseg : (∫ y in 0..(n : ℝ), f y) <
      ∫ y in (n : ℝ)..(2 * (n : ℝ)), f y := by
    rw [hleft_eq] at hcmp
    rw [hright_eq] at hcmp
    exact hcmp
  have hint1 : IntervalIntegrable f volume 0 (n : ℝ) :=
    (by fun_prop : Continuous f).intervalIntegrable 0 (n : ℝ)
  have hint2 : IntervalIntegrable f volume (n : ℝ) (2 * (n : ℝ)) :=
    (by fun_prop : Continuous f).intervalIntegrable (n : ℝ) (2 * (n : ℝ))
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have htwo : 2 * (∫ y in 0..(n : ℝ), f y) <
      ∫ y in 0..(2 * (n : ℝ)), f y := by
    rw [← hadd]
    linarith
  have hlefac := putnam_1974_b5_finite_integral_le_factorial n hn
  have : 2 * (∫ y in 0..(n : ℝ), f y) < (Nat.factorial n : ℝ) :=
    lt_of_lt_of_le htwo (by simpa [f] using hlefac)
  nlinarith

/--
Show that $1 + (n/1!) + (n^2/2!) + \dots + (n^n/n!) > e^n/2$ for every integer $n \geq 0$.
-/
theorem putnam_1974_b5
: ∀ n ≥ 0, ∑ i ∈ Finset.Icc (0 : ℕ) n, (n^i : ℝ)/(Nat.factorial i) > (Real.exp n)/2 :=
by
  intro n _hn
  by_cases hn0 : n = 0
  · subst n
    norm_num [Real.exp_zero]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    let S : ℝ := ∑ i ∈ Finset.range (n + 1), (n : ℝ) ^ i / (Nat.factorial i : ℝ)
    have hformula := putnam_1974_b5_integral_formula n (n : ℝ)
    have hlt := putnam_1974_b5_integral_lt_half_factorial n hnpos
    have hfact_pos : 0 < (Nat.factorial n : ℝ) := by positivity
    have hS : S > Real.exp (n : ℝ) / 2 := by
      have hmain : (Nat.factorial n : ℝ) *
          (1 - Real.exp (-(n : ℝ)) * S) < (Nat.factorial n : ℝ) / 2 := by
        simpa [S] using hformula.symm ▸ hlt
      have hhalf : 1 - Real.exp (-(n : ℝ)) * S < (1 : ℝ) / 2 := by
        have hmain' : (Nat.factorial n : ℝ) *
            (1 - Real.exp (-(n : ℝ)) * S) <
            (Nat.factorial n : ℝ) * ((1 : ℝ) / 2) := by
          simpa [div_eq_mul_inv] using hmain
        exact lt_of_mul_lt_mul_left hmain' (le_of_lt hfact_pos)
      have hmul : (1 : ℝ) / 2 < Real.exp (-(n : ℝ)) * S := by linarith
      have hdiv : (Real.exp (n : ℝ)) / 2 < S := by
        have hmul' := mul_lt_mul_of_pos_left hmul (Real.exp_pos (n : ℝ))
        rw [← mul_assoc, ← Real.exp_add] at hmul'
        have hcancel : Real.exp ((n : ℝ) + -(n : ℝ)) = (1 : ℝ) := by simp
        rw [hcancel] at hmul'
        nlinarith [Real.exp_pos (n : ℝ)]
      exact hdiv
    have hIcc : Finset.Icc (0 : ℕ) n = Finset.range (n + 1) := by
      ext i
      simp
    simpa [S, hIcc] using hS
