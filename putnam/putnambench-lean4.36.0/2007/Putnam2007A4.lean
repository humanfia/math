import Mathlib

open Set Nat

noncomputable section

open Polynomial Filter Topology

abbrev putnam_2007_a4_solution : Set (Polynomial ℝ) :=
  {f : Polynomial ℝ | ∃ d : ℕ, ∃ c : ℤ, c ≥ (1 : ℤ) - d ∧
    ∀ n : ℝ, f.eval n = (1 / 9) * (((10 : ℝ) ^ c) * (9 * n + 1) ^ d - 1)}
-- {f : Polynomial ℝ | ∃ d : ℕ, ∃ c ≥ (1 : ℤ) - d, ∀ n : ℝ, f.eval n = (1 / 9) * ((10 ^ c) * (9 * n + 1) ^ d - 1)}

private def putnam_2007_a4_R (k : ℕ) : ℝ :=
  ((10 : ℝ) ^ k - 1) / 9

private lemma putnam_2007_a4_R_succ (k : ℕ) :
    putnam_2007_a4_R (k + 1) = 1 + 10 * putnam_2007_a4_R k := by
  unfold putnam_2007_a4_R
  ring

private lemma putnam_2007_a4_nine_mul_R_add_one (k : ℕ) :
    9 * putnam_2007_a4_R k + 1 = (10 : ℝ) ^ k := by
  unfold putnam_2007_a4_R
  ring

private lemma putnam_2007_a4_ofDigits_replicate_one_eq_R (k : ℕ) :
    ((Nat.ofDigits 10 (List.replicate k 1) : ℕ) : ℝ) = putnam_2007_a4_R k := by
  induction k with
  | zero => simp [putnam_2007_a4_R]
  | succ k ih =>
      rw [List.replicate_succ, Nat.ofDigits_cons]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      rw [ih, putnam_2007_a4_R_succ]

private lemma putnam_2007_a4_digits_ofDigits_replicate_one (k : ℕ) :
    Nat.digits 10 (Nat.ofDigits 10 (List.replicate k 1)) = List.replicate k 1 := by
  apply Nat.digits_ofDigits
  · norm_num
  · intro l hl
    rw [List.mem_replicate] at hl
    omega
  · intro h
    have hlast : (List.replicate k 1).getLast h = 1 := by
      exact List.getLast_replicate (a := 1) (n := k) h
    simp [hlast]

private lemma putnam_2007_a4_digits_all_one_to_R {m : ℕ} (hpos : 0 < m)
    (hall : ∀ d ∈ Nat.digits 10 m, d = 1) :
    ∃ k : ℕ, 0 < k ∧ (m : ℝ) = putnam_2007_a4_R k := by
  let L := Nat.digits 10 m
  have hLrep : L = List.replicate L.length 1 := List.eq_replicate_of_mem hall
  refine ⟨L.length, ?_, ?_⟩
  · have hne : L ≠ [] := by
      rw [Nat.digits_ne_nil_iff_ne_zero]
      exact Nat.ne_of_gt hpos
    exact List.length_pos_iff.mpr hne
  · have hDigits : Nat.ofDigits 10 L = Nat.ofDigits 10 (List.replicate L.length 1) := by
      exact congrArg (Nat.ofDigits 10) hLrep
    calc
      (m : ℝ) = (Nat.ofDigits 10 L : ℕ) := by rw [Nat.ofDigits_digits]
      _ = (Nat.ofDigits 10 (List.replicate L.length 1) : ℕ) := by rw [hDigits]
      _ = putnam_2007_a4_R L.length :=
        putnam_2007_a4_ofDigits_replicate_one_eq_R L.length

private lemma putnam_2007_a4_R_repunit_digits (k : ℕ) :
    ∃ m : ℕ, (m : ℝ) = putnam_2007_a4_R k ∧
      Nat.digits 10 m = List.replicate k 1 := by
  refine ⟨Nat.ofDigits 10 (List.replicate k 1), ?_,
    putnam_2007_a4_digits_ofDigits_replicate_one k⟩
  exact putnam_2007_a4_ofDigits_replicate_one_eq_R k

private lemma putnam_2007_a4_repunit_iff_exists_R (repunit : ℝ → Prop)
    (hrepunit : ∀ x, repunit x ↔ x > 0 ∧ x = floor x ∧
      ∀ d ∈ (digits 10 (floor x)), d = 1) (x : ℝ) :
    repunit x ↔ ∃ k : ℕ, 0 < k ∧ x = putnam_2007_a4_R k := by
  constructor
  · intro hx
    rcases (hrepunit x).1 hx with ⟨hxpos, hxfloor, hall⟩
    have hfloorpos : 0 < floor x := by
      have hcast : (0 : ℝ) < (floor x : ℕ) := by
        have hxpos' := hxpos
        rw [hxfloor] at hxpos'
        exact hxpos'
      exact Nat.cast_pos.mp hcast
    obtain ⟨k, hk, hR⟩ := putnam_2007_a4_digits_all_one_to_R hfloorpos hall
    exact ⟨k, hk, hxfloor.trans hR⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨m, hmR, hdigits⟩ := putnam_2007_a4_R_repunit_digits k
    have hmpos : 0 < m := by
      have hlen : (Nat.digits 10 m).length = k := by
        rw [hdigits, List.length_replicate]
      have hne : Nat.digits 10 m ≠ [] := by
        intro hnil
        have : (Nat.digits 10 m).length = 0 := by simp [hnil]
        omega
      exact Nat.pos_of_ne_zero ((Nat.digits_ne_nil_iff_ne_zero).mp hne)
    apply (hrepunit (putnam_2007_a4_R k)).2
    refine ⟨?_, ?_, ?_⟩
    · rw [← hmR]
      exact_mod_cast hmpos
    · rw [← hmR]
      simp [Nat.floor_natCast]
    · rw [← hmR]
      rw [Nat.floor_natCast, hdigits]
      intro d hd
      exact (List.mem_replicate.mp hd).2

private def putnam_2007_a4_T (f : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C 9 * f.comp ((Polynomial.X - Polynomial.C 1) * Polynomial.C (1 / 9)) +
    Polynomial.C 1

private lemma putnam_2007_a4_T_eval (f : Polynomial ℝ) (x : ℝ) :
    (putnam_2007_a4_T f).eval x = 9 * f.eval ((x - 1) / 9) + 1 := by
  simp [putnam_2007_a4_T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
    sub_eq_add_neg]
  ring_nf

private lemma putnam_2007_a4_T_eval_power (f : Polynomial ℝ) (k : ℕ) :
    (putnam_2007_a4_T f).eval ((10 : ℝ) ^ k) =
      9 * f.eval (putnam_2007_a4_R k) + 1 := by
  rw [putnam_2007_a4_T_eval]
  congr 2

private lemma putnam_2007_a4_poly_ratio_tendsto (P : Polynomial ℝ) (hP : P ≠ 0) :
    Tendsto (fun x : ℝ => P.eval (10 * x) / P.eval x) atTop
      (𝓝 ((10 : ℝ) ^ P.natDegree)) := by
  let Q : Polynomial ℝ := P.comp (Polynomial.C 10 * Polynomial.X)
  have hqnat : Q.natDegree = P.natDegree := by
    dsimp [Q]
    rw [Polynomial.natDegree_comp_eq_of_mul_ne_zero]
    · rw [Polynomial.natDegree_C_mul_X]
      simp
      norm_num
    · rw [Polynomial.leadingCoeff_C_mul_X]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP) (pow_ne_zero _ (by norm_num))
  have hqlead : Q.leadingCoeff = P.leadingCoeff * (10 : ℝ) ^ P.natDegree := by
    dsimp [Q]
    rw [Polynomial.leadingCoeff_comp]
    · rw [Polynomial.leadingCoeff_C_mul_X]
    · rw [Polynomial.natDegree_C_mul_X]
      norm_num
      norm_num
  have hQ : Q ≠ 0 := by
    apply Polynomial.leadingCoeff_ne_zero.mp
    rw [hqlead]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP) (pow_ne_zero _ (by norm_num))
  have hdeg : Q.degree = P.degree := by
    rw [Polynomial.degree_eq_natDegree hQ, Polynomial.degree_eq_natDegree hP, hqnat]
  have hlim := Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq (P := Q) (Q := P) hdeg
  have hleaddiv : Q.leadingCoeff / P.leadingCoeff = (10 : ℝ) ^ P.natDegree := by
    rw [hqlead]
    field_simp [Polynomial.leadingCoeff_ne_zero.mpr hP]
  have hlim' : Tendsto (fun x : ℝ => Q.eval x / P.eval x) atTop
      (𝓝 ((10 : ℝ) ^ P.natDegree)) := by
    simpa [hleaddiv] using hlim
  refine hlim'.congr' ?_
  filter_upwards with x
  simp [Q, Polynomial.eval_comp]

private lemma putnam_2007_a4_zpow_ten_eq_of_near (d : ℕ) (z : ℤ)
    (hlo : ((10 : ℝ) ^ d) / 2 < (10 : ℝ) ^ z)
    (hhi : (10 : ℝ) ^ z < 2 * ((10 : ℝ) ^ d)) :
    z = (d : ℤ) := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hzle : z ≤ (d : ℤ) - 1 := by omega
    have hpowle : (10 : ℝ) ^ z ≤ (10 : ℝ) ^ ((d : ℤ) - 1) := by
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hzle
    have hstep : (10 : ℝ) ^ ((d : ℤ) - 1) ≤ ((10 : ℝ) ^ d) / 2 := by
      rw [zpow_sub₀ (by norm_num : (10 : ℝ) ≠ 0), zpow_natCast, zpow_one]
      have hpos : 0 < (10 : ℝ) ^ d := pow_pos (by norm_num) d
      nlinarith
    linarith
  · have hzge : (d : ℤ) + 1 ≤ z := by omega
    have hpowge : (10 : ℝ) ^ ((d : ℤ) + 1) ≤ (10 : ℝ) ^ z := by
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hzge
    have hstep : 2 * ((10 : ℝ) ^ d) < (10 : ℝ) ^ ((d : ℤ) + 1) := by
      rw [zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0), zpow_natCast, zpow_one]
      have hpos : 0 < (10 : ℝ) ^ d := pow_pos (by norm_num) d
      nlinarith
    linarith

private lemma putnam_2007_a4_ten_mul_pow (k : ℕ) :
    (10 : ℝ) * (10 : ℝ) ^ k = (10 : ℝ) ^ (k + 1) := by
  rw [pow_succ]
  ring

private lemma putnam_2007_a4_power10_ratio_eq {a b : ℕ} :
    ((10 : ℝ) ^ b) / ((10 : ℝ) ^ a) = (10 : ℝ) ^ ((b : ℤ) - (a : ℤ)) := by
  rw [zpow_sub₀ (by norm_num : (10 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]

private lemma putnam_2007_a4_explicit_eval_R (d k : ℕ) (c : ℤ)
    (hE : 0 ≤ c + (d * k : ℕ)) :
    (1 / 9 : ℝ) *
        (((10 : ℝ) ^ c) * (9 * putnam_2007_a4_R k + 1) ^ d - 1) =
      putnam_2007_a4_R (Int.toNat (c + (d * k : ℕ))) := by
  have hEcast : ((Int.toNat (c + (d * k : ℕ)) : ℕ) : ℤ) = c + (d * k : ℕ) := by
    rw [Int.toNat_of_nonneg hE]
  rw [putnam_2007_a4_nine_mul_R_add_one]
  unfold putnam_2007_a4_R
  have hpow : ((10 : ℝ) ^ c) * (((10 : ℝ) ^ k) ^ d) =
      (10 : ℝ) ^ (c + (d * k : ℕ)) := by
    rw [← pow_mul]
    rw [show k * d = d * k by rw [Nat.mul_comm]]
    rw [← zpow_natCast ((10 : ℝ)) (d * k)]
    rw [zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0)]
  rw [hpow]
  rw [← zpow_natCast (10 : ℝ) (Int.toNat (c + (d * k : ℕ)))]
  rw [hEcast]
  ring

private lemma putnam_2007_a4_poly_power10_monomial (P : Polynomial ℝ)
    (hpow : ∀ k : ℕ, 0 < k →
      ∃ m : ℕ, 0 < m ∧ P.eval ((10 : ℝ) ^ k) = (10 : ℝ) ^ m) :
    ∃ d : ℕ, ∃ c : ℤ, c ≥ (1 : ℤ) - d ∧
      ∀ x : ℝ, P.eval x = ((10 : ℝ) ^ c) * x ^ d := by
  obtain ⟨m1, hm1pos, hP_one⟩ := hpow 1 (by norm_num)
  have hP : P ≠ 0 := by
    intro hzero
    rw [hzero, Polynomial.eval_zero] at hP_one
    exact (pow_ne_zero m1 (by norm_num : (10 : ℝ) ≠ 0)) hP_one.symm
  let d := P.natDegree
  have hratio_seq :
      Tendsto (fun k : ℕ => P.eval (10 * (10 : ℝ) ^ k) / P.eval ((10 : ℝ) ^ k))
        atTop (𝓝 ((10 : ℝ) ^ d)) := by
    exact (putnam_2007_a4_poly_ratio_tendsto P hP).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 10))
  have hdpos : 0 < (10 : ℝ) ^ d := pow_pos (by norm_num) d
  have hnear_eventually : ∀ᶠ k : ℕ in atTop,
      ((10 : ℝ) ^ d) / 2 <
          P.eval (10 * (10 : ℝ) ^ k) / P.eval ((10 : ℝ) ^ k) ∧
        P.eval (10 * (10 : ℝ) ^ k) / P.eval ((10 : ℝ) ^ k) <
          2 * ((10 : ℝ) ^ d) := by
    exact (hratio_seq.eventually_const_lt (by nlinarith)).and
      (hratio_seq.eventually_lt_const (by nlinarith))
  rw [Filter.eventually_atTop] at hnear_eventually
  obtain ⟨N, hN⟩ := hnear_eventually
  let Q : Polynomial ℝ :=
    P.comp (Polynomial.C 10 * Polynomial.X) - Polynomial.C ((10 : ℝ) ^ d) * P
  have hQeval_large : ∀ k ≥ max 1 N, Q.eval ((10 : ℝ) ^ k) = 0 := by
    intro k hk
    have hkpos : 0 < k := lt_of_lt_of_le (by norm_num) (le_of_max_le_left hk)
    have hkN : N ≤ k := le_of_max_le_right hk
    obtain ⟨a, _ha_pos, hPa⟩ := hpow k hkpos
    obtain ⟨b, _hb_pos, hPb⟩ := hpow (k + 1) (Nat.succ_pos k)
    have hratio_pow :
        P.eval (10 * (10 : ℝ) ^ k) / P.eval ((10 : ℝ) ^ k) =
          (10 : ℝ) ^ ((b : ℤ) - (a : ℤ)) := by
      rw [putnam_2007_a4_ten_mul_pow k, hPb, hPa]
      exact putnam_2007_a4_power10_ratio_eq
    have hnear := hN k hkN
    have hzd : ((b : ℤ) - (a : ℤ)) = (d : ℤ) :=
      putnam_2007_a4_zpow_ten_eq_of_near d ((b : ℤ) - (a : ℤ))
        (by simpa [hratio_pow] using hnear.1)
        (by simpa [hratio_pow] using hnear.2)
    have hratio_d :
        P.eval (10 * (10 : ℝ) ^ k) / P.eval ((10 : ℝ) ^ k) = (10 : ℝ) ^ d := by
      rw [hratio_pow, hzd, zpow_natCast]
    have hden : P.eval ((10 : ℝ) ^ k) ≠ 0 := by
      rw [hPa]
      exact pow_ne_zero a (by norm_num : (10 : ℝ) ≠ 0)
    have hstep :
        P.eval (10 * (10 : ℝ) ^ k) = (10 : ℝ) ^ d * P.eval ((10 : ℝ) ^ k) := by
      field_simp [hden] at hratio_d
      simpa [mul_comm] using hratio_d
    simp [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp, hstep]
  have hQzero : Q = 0 := by
    have hinj : Function.Injective (fun j : ℕ => (10 : ℝ) ^ (max 1 N + j)) := by
      intro i j hij
      have hpowinj := pow_right_injective₀ (by norm_num : (0 : ℝ) < 10)
        (by norm_num : (10 : ℝ) ≠ 1) hij
      omega
    have hinf_range : (Set.range fun j : ℕ => (10 : ℝ) ^ (max 1 N + j)).Infinite :=
      Set.infinite_range_of_injective hinj
    have hsubset : (Set.range fun j : ℕ => (10 : ℝ) ^ (max 1 N + j)) ⊆
        {x : ℝ | Q.eval x = 0} := by
      rintro x ⟨j, rfl⟩
      exact hQeval_large (max 1 N + j) (by omega)
    have hinf_roots : {x : ℝ | Q.eval x = 0}.Infinite := hinf_range.mono hsubset
    have hinf_eq :
        {x : ℝ | Q.eval x = Polynomial.eval x (0 : Polynomial ℝ)}.Infinite := by
      simpa using hinf_roots
    exact Polynomial.eq_of_infinite_eval_eq Q 0 hinf_eq
  have hcomp : P.comp (Polynomial.C 10 * Polynomial.X) = Polynomial.C ((10 : ℝ) ^ d) * P := by
    dsimp [Q] at hQzero
    exact sub_eq_zero.mp hQzero
  have hcoeff_zero : ∀ n : ℕ, n ≠ d → P.coeff n = 0 := by
    intro n hn
    have hcoeff := congrArg (fun R : Polynomial ℝ => R.coeff n) hcomp
    change (P.comp (Polynomial.C 10 * Polynomial.X)).coeff n =
      (Polynomial.C ((10 : ℝ) ^ d) * P).coeff n at hcoeff
    rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_C_mul] at hcoeff
    have hpow_ne : (10 : ℝ) ^ n ≠ (10 : ℝ) ^ d := by
      intro heq
      exact hn ((pow_right_injective₀ (by norm_num : (0 : ℝ) < 10)
        (by norm_num : (10 : ℝ) ≠ 1) heq))
    have hmul : P.coeff n * ((10 : ℝ) ^ n - (10 : ℝ) ^ d) = 0 := by
      nlinarith
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hpow_ne)
  have hmon : P = Polynomial.C P.leadingCoeff * Polynomial.X ^ d := by
    ext n
    by_cases hn : n = d
    · subst n
      simp [d, Polynomial.coeff_natDegree]
    · rw [hcoeff_zero n hn, Polynomial.coeff_C_mul_X_pow]
      simp [hn]
  have hP_one' : P.eval (10 : ℝ) = (10 : ℝ) ^ m1 := by
    simpa using hP_one
  have hlc_eq : P.leadingCoeff = (10 : ℝ) ^ ((m1 : ℤ) - (d : ℤ)) := by
    have heval_mono : P.eval (10 : ℝ) = P.leadingCoeff * (10 : ℝ) ^ d := by
      rw [hmon]
      simp [Polynomial.eval_mul, Polynomial.eval_pow]
    rw [heval_mono] at hP_one'
    have hden : (10 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num : (10 : ℝ) ≠ 0)
    have hquot : P.leadingCoeff = ((10 : ℝ) ^ m1) / ((10 : ℝ) ^ d) := by
      field_simp [hden]
      exact hP_one'
    rw [hquot]
    exact putnam_2007_a4_power10_ratio_eq
  refine ⟨d, (m1 : ℤ) - (d : ℤ), ?_, ?_⟩
  · omega
  · intro x
    rw [hmon, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      hlc_eq]

/--
A \emph{repunit} is a positive integer whose digits in base 10 are all ones. Find all polynomials $f$ with real coefficients such that if $n$ is a repunit, then so is $f(n)$.
-/
theorem putnam_2007_a4
(S : Set (Polynomial ℝ))
(repunit : ℝ → Prop)
(hrepunit : ∀ x, repunit x ↔ x > 0 ∧ x = floor x ∧ ∀ d ∈ (digits 10 (floor x)), d = 1)
(hS : ∀ f, f ∈ S ↔ (∀ n : ℝ, repunit n → repunit (f.eval n)))
: (S = putnam_2007_a4_solution) :=
by
  ext f
  rw [hS]
  have hrepR := putnam_2007_a4_repunit_iff_exists_R repunit hrepunit
  constructor
  · intro hf
    let P := putnam_2007_a4_T f
    have hpow : ∀ k : ℕ, 0 < k →
        ∃ m : ℕ, 0 < m ∧ P.eval ((10 : ℝ) ^ k) = (10 : ℝ) ^ m := by
      intro k hk
      have hnrep : repunit (putnam_2007_a4_R k) :=
        (hrepR (putnam_2007_a4_R k)).2 ⟨k, hk, rfl⟩
      obtain ⟨m, hmpos, hm⟩ := (hrepR (f.eval (putnam_2007_a4_R k))).1
        (hf (putnam_2007_a4_R k) hnrep)
      refine ⟨m, hmpos, ?_⟩
      rw [putnam_2007_a4_T_eval_power, hm, putnam_2007_a4_nine_mul_R_add_one]
    obtain ⟨d, c, hc, hP⟩ := putnam_2007_a4_poly_power10_monomial P hpow
    refine ⟨d, c, hc, ?_⟩
    intro n
    have hTn : P.eval (9 * n + 1) = 9 * f.eval n + 1 := by
      rw [putnam_2007_a4_T_eval]
      congr 2
      ring_nf
    have hp := hP (9 * n + 1)
    rw [hTn] at hp
    nlinarith
  · rintro ⟨d, c, hc, hformula⟩ n hn
    obtain ⟨k, hk, rfl⟩ := (hrepR n).1 hn
    have hdk : (d : ℤ) ≤ (d * k : ℕ) := by
      exact_mod_cast Nat.le_mul_of_pos_right d hk
    have hE1 : (1 : ℤ) ≤ c + (d * k : ℕ) := by
      linarith
    have hEnonneg : 0 ≤ c + (d * k : ℕ) := le_trans (by norm_num) hE1
    let e : ℕ := Int.toNat (c + (d * k : ℕ))
    have hecast : (e : ℤ) = c + (d : ℤ) * (k : ℤ) := by
      dsimp [e]
      rw [Int.toNat_of_nonneg]
      rw [← Int.natCast_mul]
      exact hEnonneg
    have hepos : 0 < e := by
      have : (0 : ℤ) < e := by
        rw [hecast]
        rw [← Int.natCast_mul]
        linarith
      exact_mod_cast this
    apply (hrepR (f.eval (putnam_2007_a4_R k))).2
    refine ⟨e, hepos, ?_⟩
    calc
      f.eval (putnam_2007_a4_R k)
          = (1 / 9 : ℝ) *
              (((10 : ℝ) ^ c) * (9 * putnam_2007_a4_R k + 1) ^ d - 1) := hformula _
      _ = putnam_2007_a4_R e := by
        dsimp [e]
        exact putnam_2007_a4_explicit_eval_R d k c hEnonneg
