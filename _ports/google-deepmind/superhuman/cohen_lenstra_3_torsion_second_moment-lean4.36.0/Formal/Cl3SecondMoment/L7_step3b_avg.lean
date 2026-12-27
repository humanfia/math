/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_cubic_char
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_local_type
import Formal.Cl3SecondMoment.D_bad_data
import Formal.Cl3SecondMoment.D_refined_lattice
import Formal.Cl3SecondMoment.D_regimes
import Formal.Cl3SecondMoment.D_adm_spec
import Formal.Cl3SecondMoment.L1_mult_ineq
import Formal.Cl3SecondMoment.L2_4
import Formal.Cl3SecondMoment.L7_div_mult
import Formal.Cl3SecondMoment.L7_peak_box
import Formal.Cl3SecondMoment.L7_step3b_inner
import Formal.Cl3SecondMoment.D_P12
import Formal.Cl3SecondMoment.D_box_saving
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_shiu_split

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma nat_dvd_mul_exists {m a b : ℕ} (hm : 0 < m) (h : m ∣ a * b) :
    ∃ d1 d2 : ℕ, d1 ∣ a ∧ d2 ∣ b ∧ m = d1 * d2 := by
  have hg_pos : 0 < Nat.gcd m a := Nat.gcd_pos_of_pos_left a hm
  refine ⟨Nat.gcd m a, m / Nat.gcd m a, Nat.gcd_dvd_right m a, ?_,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left m a)).symm⟩
  have hcop : Nat.Coprime (m / Nat.gcd m a) (a / Nat.gcd m a) :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  have hdiv : m / Nat.gcd m a ∣ (a / Nat.gcd m a) * b := by
    rcases h with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : Nat.gcd m a * (m / Nat.gcd m a * k) =
        Nat.gcd m a * (a / Nat.gcd m a * b) := by
      calc Nat.gcd m a * (m / Nat.gcd m a * k)
          = (Nat.gcd m a * (m / Nat.gcd m a)) * k := by ring
        _ = m * k := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left m a)]
        _ = a * b := hk.symm
        _ = (Nat.gcd m a * (a / Nat.gcd m a)) * b := by
              rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right m a)]
        _ = Nat.gcd m a * (a / Nat.gcd m a * b) := by ring
    exact (Nat.mul_left_cancel hg_pos h1).symm
  exact hcop.dvd_of_dvd_mul_left hdiv

private lemma nat_dvd_mul4_exists {m a1 a2 a3 a4 : ℕ} (hm : 0 < m)
    (h : m ∣ a1 * (a2 * a3 * a4)) :
    ∃ d1 d2 d3 d4 : ℕ, 0 < d1 ∧ 0 < d2 ∧ 0 < d3 ∧ 0 < d4 ∧
      d1 ∣ a1 ∧ d2 ∣ a2 ∧ d3 ∣ a3 ∧ d4 ∣ a4 ∧ m = d1 * d2 * d3 * d4 := by
  rcases nat_dvd_mul_exists hm h with ⟨d1, r1, hd1, hr1, hm1⟩
  have hd1_pos : 0 < d1 := Nat.pos_of_mul_pos_right (hm1 ▸ hm)
  have hr1_pos : 0 < r1 := Nat.pos_of_mul_pos_left (hm1 ▸ hm)
  rw [mul_assoc] at hr1
  rcases nat_dvd_mul_exists hr1_pos hr1 with ⟨d2, r2, hd2, hr2, hm2⟩
  have hd2_pos : 0 < d2 := Nat.pos_of_mul_pos_right (hm2 ▸ hr1_pos)
  have hr2_pos : 0 < r2 := Nat.pos_of_mul_pos_left (hm2 ▸ hr1_pos)
  rcases nat_dvd_mul_exists hr2_pos hr2 with ⟨d3, d4, hd3, hd4, hm3⟩
  have hd3_pos : 0 < d3 := Nat.pos_of_mul_pos_right (hm3 ▸ hr2_pos)
  have hd4_pos : 0 < d4 := Nat.pos_of_mul_pos_left (hm3 ▸ hr2_pos)
  refine ⟨d1, d2, d3, d4, hd1_pos, hd2_pos, hd3_pos, hd4_pos, hd1, hd2, hd3, hd4, ?_⟩
  rw [hm1, hm2, hm3]
  ring

private lemma tauK_one_of_pos {n : ℕ} (hn : 0 < n) : tauK 1 n = 1 := by
  simp only [tauK]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  have hfilt : n.divisors.filter (fun d => n / d = 1) = {n} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, _⟩, hdiv⟩
      have hmul := Nat.mul_div_cancel' hd
      rw [hdiv, mul_one] at hmul
      exact hmul
    · rintro rfl
      exact ⟨⟨dvd_rfl, hn.ne'⟩, Nat.div_self hn⟩
  rw [hfilt, Finset.card_singleton]

private lemma div_pos_of_mem_divisors {n d : ℕ} (hd : d ∈ n.divisors) : 0 < n / d := by
  rcases Nat.mem_divisors.mp hd with ⟨hdvd, hne⟩
  have hn : 0 < n := Nat.pos_of_ne_zero hne
  exact Nat.div_pos (Nat.le_of_dvd hn hdvd) (Nat.pos_of_dvd_of_pos hdvd hn)

private lemma sum_divisors_three_const {m : ℕ} (c : ℝ) :
    ∑ d1 ∈ m.divisors, ∑ d2 ∈ (m / d1).divisors, ∑ _d3 ∈ (m / d1 / d2).divisors, c =
      (tauK 4 m : ℝ) * c := by
  have hnat :
      ∑ d1 ∈ m.divisors, ∑ d2 ∈ (m / d1).divisors, ∑ _d3 ∈ (m / d1 / d2).divisors, (1 : ℕ) =
        tauK 4 m := by
    change _ = ∑ d1 ∈ m.divisors, tauK 3 (m / d1)
    refine Finset.sum_congr rfl fun d1 _ => ?_
    change _ = ∑ d2 ∈ (m / d1).divisors, tauK 2 (m / d1 / d2)
    refine Finset.sum_congr rfl fun d2 _ => ?_
    change _ = ∑ d3 ∈ (m / d1 / d2).divisors, tauK 1 (m / d1 / d2 / d3)
    refine Finset.sum_congr rfl fun d3 hd3 => ?_
    exact (tauK_one_of_pos (div_pos_of_mem_divisors hd3)).symm
  have hreal :
      ∑ d1 ∈ m.divisors, ∑ d2 ∈ (m / d1).divisors, ∑ _d3 ∈ (m / d1 / d2).divisors, c =
        ((∑ d1 ∈ m.divisors, ∑ d2 ∈ (m / d1).divisors,
          ∑ _d3 ∈ (m / d1 / d2).divisors, (1 : ℕ) : ℕ) : ℝ) * c := by
    push_cast
    simp only [Finset.sum_mul, one_mul]
  rw [hreal, hnat]

private lemma card_Icc_ceil_floor_le (a U : ℝ) (hU : 1 ≤ U) :
    ((Finset.Icc (⌈a⌉ : ℤ) (⌊a + U⌋ : ℤ)).card : ℝ) ≤ 2 * U := by
  rw [Int.card_Icc]
  by_cases h : (0 : ℤ) ≤ ⌊a + U⌋ + 1 - ⌈a⌉
  · have hcast : (((⌊a + U⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) =
        ((⌊a + U⌋ : ℤ) : ℝ) + 1 - ((⌈a⌉ : ℤ) : ℝ) := by
      have h1 : ((⌊a + U⌋ + 1 - ⌈a⌉).toNat : ℤ) = ⌊a + U⌋ + 1 - ⌈a⌉ := Int.toNat_of_nonneg h
      exact_mod_cast h1
    rw [hcast]
    have hfl : (⌊a + U⌋ : ℝ) ≤ a + U := Int.floor_le (a + U)
    have hce : a ≤ (⌈a⌉ : ℝ) := Int.le_ceil a
    linarith
  · have h0 : (⌊a + U⌋ + 1 - ⌈a⌉).toNat = 0 := Int.toNat_of_nonpos (by omega)
    rw [h0, Nat.cast_zero]
    linarith

private lemma dyadic_bounds_of_log_eq {z m : ℕ} (hz : z ≠ 0) (h : dyadExp z = m) :
    2 ^ m ≤ z ∧ z < 2 * 2 ^ m := by
  unfold dyadExp at h
  subst h
  refine ⟨Nat.pow_log_le_self 2 hz, ?_⟩
  rw [← pow_succ']
  exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) z

private lemma natAbs_cast_eq_abs_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  cases Int.natAbs_eq z with
  | inl h =>
    have h1 := congrArg (fun x : ℤ => (x : ℝ)) h
    rw [Int.cast_natCast] at h1
    rw [h1, abs_of_nonneg (Nat.cast_nonneg _)]
  | inr h =>
    have h1 := congrArg (fun x : ℤ => (x : ℝ)) h
    rw [Int.cast_neg, Int.cast_natCast] at h1
    rw [h1, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

private lemma int_sign_mem_and_mul {x : ℤ} (hx : x ≠ 0) :
    (Int.sign x = 1 ∨ Int.sign x = -1) ∧ ((Int.sign x : ℤ) : ℝ) * (x : ℝ) = |(x : ℝ)| := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact absurd rfl hx
    | succ k =>
      refine ⟨Or.inl rfl, ?_⟩
      show ((1 : ℤ) : ℝ) * ((Int.ofNat (k + 1) : ℤ) : ℝ) = _
      have hnn : (0 : ℝ) ≤ ((Int.ofNat (k + 1) : ℤ) : ℝ) := by
        change (0 : ℝ) ≤ (((k + 1 : ℕ) : ℤ) : ℝ)
        rw [Int.cast_natCast]
        positivity
      rw [Int.cast_one, one_mul, abs_of_nonneg hnn]
  | negSucc k =>
    refine ⟨Or.inr rfl, ?_⟩
    show ((-1 : ℤ) : ℝ) * ((Int.negSucc k : ℤ) : ℝ) = _
    have hneg : ((Int.negSucc k : ℤ) : ℝ) < 0 := by
      have : (Int.negSucc k : ℤ) < 0 := Int.negSucc_lt_zero k
      exact_mod_cast this
    rw [Int.cast_neg, Int.cast_one, neg_one_mul, abs_of_neg hneg]

private lemma step3b_len_ge {B X Y Z : ℝ} (hB1 : 1 < B)
    (hX : B ^ (98 / 100 : ℝ) < X)
    (hY0 : 0 < Y) (hY : Y ≤ B ^ ((1 : ℝ) / 1000000))
    (hZ0 : 0 < Z) (hZ : Z ≤ B ^ ((2 : ℝ) / 100)) :
    B ^ (9 / 10 : ℝ) ≤ X / (Y * Z) := by
  have hB0 : 0 < B := by linarith
  rw [le_div_iff₀ (mul_pos hY0 hZ0)]
  calc B ^ (9 / 10 : ℝ) * (Y * Z)
      ≤ B ^ (9 / 10 : ℝ) * (B ^ ((1 : ℝ) / 1000000) * B ^ ((2 : ℝ) / 100)) := by
          gcongr
    _ = B ^ (9 / 10 + (1 / 1000000 + 2 / 100) : ℝ) := by
          rw [← Real.rpow_add hB0, ← Real.rpow_add hB0]
    _ ≤ B ^ (98 / 100 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hB1.le (by norm_num)
    _ ≤ X := hX.le

private lemma badPrimeSpec_B2_le_Mbad (S : BadPrimeSpec) : S.B2 ≤ S.Mbad :=
  Finset.prod_le_prod' fun _ hp =>
    Nat.pow_le_pow_right (S.prime_of_mem_primes hp).pos (S.isCandidate_tau hp).b2_le

private lemma badPrimeSpec_B3_le_Mbad (S : BadPrimeSpec) : S.B3 ≤ S.Mbad :=
  Finset.prod_le_prod' fun _ hp =>
    Nat.pow_le_pow_right (S.prime_of_mem_primes hp).pos (S.isCandidate_tau hp).b3_le

private lemma badPrimeSpec_B0_pos {S : BadPrimeSpec} (hS : IsAdmissibleSpec S) :
    1 ≤ (S.B2 * S.B3 * S.B4) / (∏ p ∈ S.primes, p ^ min (3 * (S.tau p).a) (S.tau p).e) := by
  have hC0_pos : 0 < ∏ p ∈ S.primes, p ^ min (3 * (S.tau p).a) (S.tau p).e :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ (S.prime_of_mem_primes hp).ne_zero)
  refine Nat.div_pos ?_ hC0_pos
  have hBprod : S.B2 * S.B3 * S.B4 =
      ∏ p ∈ S.primes, p ^ ((S.tau p).b2 + (S.tau p).b3 + (S.tau p).b4) := by
    simp only [BadPrimeSpec.B2, BadPrimeSpec.B3, BadPrimeSpec.B4,
      ← Finset.prod_mul_distrib, pow_add]
  rw [hBprod]
  refine Finset.prod_le_prod' fun p hp => ?_
  have hv := (hS p hp).isValid
  have hexp : min (3 * (S.tau p).a) (S.tau p).e ≤
      (S.tau p).b2 + (S.tau p).b3 + (S.tau p).b4 := by
    have heq := hv.eq_of_m_lt
    unfold LocalType.m LocalType.bs at heq
    omega
  exact Nat.pow_le_pow_right (S.prime_of_mem_primes hp).pos hexp

private lemma le_sum_of_mem_of_nonneg {α : Type*} {s : Finset α} {f : α → ℝ} {a : α} {c : ℝ}
    (ha : a ∈ s) (hc : c ≤ f a) (hnn : ∀ x ∈ s, 0 ≤ f x) : c ≤ ∑ x ∈ s, f x :=
  le_trans hc (Finset.single_le_sum hnn ha)

set_option maxHeartbeats 400000 in
private lemma step3b_rho3_average_aux
    {C_inner C_exp : ℝ}
    (hC_inner_pos : 0 < C_inner)
    (hC_inner :
      ∀ (B : ℝ), thresholdB1 ≤ B →
      ∀ (box : BoxR1 ⊕ BoxR2),
        (match box with
          | Sum.inl b1 => NonemptyR1 B b1 ∧ b1.Pi1 B ≤ B ^ ((1 : ℝ) / 100)
          | Sum.inr b2 => NonemptyR2 B b2 ∧ b2.Pi2 B ≤ B ^ ((1 : ℝ) / 100)) →
      ∀ (b : BoxR1),
        b = (match box with
          | Sum.inl b1 => b1
          | Sum.inr b2 => b2.toBoxR1) →
      ∀ (g0 : ℕ) (S : BadPrimeSpec),
        1 ≤ g0 →
        IsAdmissibleSpec S →
        Nat.Coprime g0 S.Mbad →
        (S.A0 : ℝ) * (S.Mbad : ℝ) ≤ B ^ ((1 : ℝ) / 1000000) →
        (S.D0 g0 : ℝ) ≤ B ^ ((1 : ℝ) / 100) →
      ∀ (Dstar d1 d2 d3 d4 : ℕ),
        (Dstar = g0 ^ 2 ∨ Dstar = g0 ^ 2 * S.gExt) →
        1 ≤ d1 → 1 ≤ d2 → 1 ≤ d3 → 1 ≤ d4 →
        Dstar = d1 * d2 * d3 * d4 →
      ∀ (σm σ3 σ4 : ℤ),
        (σm = 1 ∨ σm = -1) →
        (σ3 = 1 ∨ σ3 = -1) →
        (σ4 = 1 ∨ σ4 = -1) →
      ∀ (v1'' q2'' q3'' : ℤ),
        (b.V : ℝ) / ((S.A0 : ℝ) * (d1 : ℝ)) ≤ (v1'' : ℝ) →
        (v1'' : ℝ) < (2 * (b.V : ℝ)) / ((S.A0 : ℝ) * (d1 : ℝ)) →
        (b.Q2' : ℝ) / ((S.B2 : ℝ) * (d2 : ℝ)) ≤ |(q2'' : ℝ)| →
        |(q2'' : ℝ)| < (2 * (b.Q2' : ℝ)) / ((S.B2 : ℝ) * (d2 : ℝ)) →
        (b.Q3' : ℝ) / ((S.B3 : ℝ) * (d3 : ℝ)) ≤ (σ3 : ℝ) * (q3'' : ℝ) →
        (σ3 : ℝ) * (q3'' : ℝ) < (2 * (b.Q3' : ℝ)) / ((S.B3 : ℝ) * (d3 : ℝ)) →
      ∀ (v1 q2 q3 : ℤ) (C0' B0 : ℕ),
        v1 = (S.A0 : ℤ) * (d1 : ℤ) * v1'' →
        q2 = (S.B2 : ℤ) * (d2 : ℤ) * q2'' →
        q3 = (S.B3 : ℤ) * (d3 : ℤ) * q3'' →
        C0' = ∏ p ∈ S.primes, p ^ min (3 * (S.tau p).a) (S.tau p).e →
        B0 = (S.B2 * S.B3 * S.B4) / C0' →
      (∑ q4'' ∈ @Finset.filter ℤ
          (fun q4'' : ℤ =>
            (b.Q4' : ℝ) / ((S.B4 : ℝ) * (d4 : ℝ)) ≤ (σ4 : ℝ) * (q4'' : ℝ) ∧
            (σ4 : ℝ) * (q4'' : ℝ) < (2 * (b.Q4' : ℝ)) / ((S.B4 : ℝ) * (d4 : ℝ)) ∧
            ∃ (p : Rank2Pair) (d : Rank2Datum p),
              (match box with
                | Sum.inl b1 => RealizesBoxR1 B b1 d
                | Sum.inr b2 => RealizesBoxR2 B b2 d) ∧
              d.Realizes g0 S v1 q2 q3 ((S.B4 : ℤ) * (d4 : ℤ) * q4'') ∧
              Int.sign d.M1 = σm)
          (Classical.decPred _)
          (Finset.Icc (-(2 * (b.Q4' : ℤ))) (2 * (b.Q4' : ℤ))),
        (rho3Count (S.Mgood (q2 * q3 * ((S.B4 : ℤ) * (d4 : ℤ) * q4'') - v1 ^ 3))
          (q3 * q2 ^ 2) : ℝ)) ≤
        C_inner * (min ((b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ)) (b.M : ℝ) / (S.Mbad : ℝ)) *
          (((S.B2 : ℝ) * (S.B3 : ℝ)) / ((B0 : ℝ) * (d4 : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ))) *
          ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
          ((g0 : ℝ) / (Nat.totient g0 : ℝ)) *
          Real.exp (cubicCharSum B (q3 * q2 ^ 2)))
    (hC_exp_pos : 0 < C_exp)
    (hC_exp :
      ∀ (B : ℝ), 0 < B → 10000 ≤ Real.log B →
      ∀ (A : ℤ), A ≠ 0 →
      ∀ (a₀ U : ℝ), B ^ (9 / 10 : ℝ) ≤ U →
      ∀ (I : Set ℝ), I ⊆ Set.Icc a₀ (a₀ + U) →
        (∑ m ∈ Finset.Icc ⌈a₀⌉ ⌊a₀ + U⌋,
          Set.indicator {k : ℤ | (k : ℝ) ∈ I}
            (fun k => Real.exp (cubicCharSum B (A * k))) m) ≤ C_exp * U)
    {B : ℝ} (hB : thresholdB1 ≤ B)
    (box : BoxR1 ⊕ BoxR2)
    (hbox : match box with
      | Sum.inl b1 => NonemptyR1 B b1 ∧ b1.Pi1 B ≤ B ^ ((1 : ℝ) / 100)
      | Sum.inr b2 => NonemptyR2 B b2 ∧ b2.Pi2 B ≤ B ^ ((1 : ℝ) / 100))
    {g0 : ℕ} {S : BadPrimeSpec}
    (hg0 : 1 ≤ g0)
    (hS : IsAdmissibleSpec S)
    (hcop : Nat.Coprime g0 S.Mbad)
    (hAM : (S.A0 : ℝ) * (S.Mbad : ℝ) ≤ B ^ ((1 : ℝ) / 1000000))
    (hD0 : (S.D0 g0 : ℝ) ≤ B ^ ((1 : ℝ) / 100))
    {Dstar : ℕ} (hDstar : Dstar = g0 ^ 2 ∨ Dstar = g0 ^ 2 * S.gExt)
    {T : Finset (ℤ × ℤ × ℤ × ℤ)}
    (hT : ∀ v1 q2 q3 q4 : ℤ, (v1, q2, q3, q4) ∈ T →
      ∃ (p : Rank2Pair) (d : Rank2Datum p),
        (match (generalizing := false) box with
          | Sum.inl b1 => RealizesBoxR1 B b1 d
          | Sum.inr b2 => RealizesBoxR2 B b2 d) ∧
        d.Realizes g0 S v1 q2 q3 q4) :
    let b : BoxR1 := match (generalizing := false) box with
      | Sum.inl b1 => b1
      | Sum.inr b2 => b2.toBoxR1
    ∑ t ∈ T,
      (rho3Count (S.Mgood (t.2.1 * t.2.2.1 * t.2.2.2 - t.1 ^ 3))
        (t.2.2.1 * t.2.1 ^ 2) : ℝ) ≤
      (64 * C_inner * C_exp) * (b.N4 / ((S.A0 : ℝ) * (S.Mbad : ℝ))) *
        ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
        ((g0 : ℝ) / (Nat.totient g0 : ℝ)) *
        ((tauK 4 Dstar : ℝ) / (Dstar : ℝ)) := by
  classical
  intro b
  -- Basic bounds on B
  have hB_pos : 0 < B := lt_of_lt_of_le thresholdB1_pos hB
  have hB1 : 1 < B := lt_of_lt_of_le one_lt_thresholdB1 hB
  have hlogB : 10000 ≤ Real.log B := by
    have h1 : Real.log thresholdB1 ≤ Real.log B := Real.log_le_log thresholdB1_pos hB
    have h2 : Real.log thresholdB1 = (2 : ℝ) ^ (100 : ℕ) := by
      unfold thresholdB1
      exact Real.log_exp _
    rw [h2] at h1
    linarith [show (10000 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) by norm_num]
  have hB2 : 2 ≤ B := by
    have hexp : (2 : ℝ) ^ (100 : ℕ) + 1 ≤ thresholdB1 := by
      unfold thresholdB1
      exact Real.add_one_le_exp _
    linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) + 1 by norm_num]
  -- Peak box coordinate lower bounds
  have hpeak : B ^ (98 / 100 : ℝ) < (b.V : ℝ) ∧
      B ^ (98 / 100 : ℝ) < (b.Q2' : ℝ) ∧
      B ^ (98 / 100 : ℝ) < (b.Q3' : ℝ) := by
    cases box with
    | inl b1 =>
      have hp := (peak_box_lower_bounds hB).1 b1 hbox.1 hbox.2
      exact ⟨hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1⟩
    | inr b2 =>
      have hp := (peak_box_lower_bounds hB).2 b2 hbox.1 hbox.2
      exact ⟨hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1⟩
  -- Positivity and size bounds on S and Dstar
  have hA0_pos : (0 : ℝ) < (S.A0 : ℝ) := Nat.cast_pos.mpr S.A0_pos
  have hB2_pos : (0 : ℝ) < (S.B2 : ℝ) := Nat.cast_pos.mpr S.B2_pos
  have hB3_pos : (0 : ℝ) < (S.B3 : ℝ) := Nat.cast_pos.mpr S.B3_pos
  have hB4_pos : (0 : ℝ) < (S.B4 : ℝ) := Nat.cast_pos.mpr S.B4_pos
  have hMbad_pos : (0 : ℝ) < (S.Mbad : ℝ) := Nat.cast_pos.mpr S.Mbad_pos
  have hphiM_pos : (0 : ℝ) < (Nat.totient S.Mbad : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr S.Mbad_pos)
  have hphig_pos : (0 : ℝ) < (Nat.totient g0 : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hQ2_pos : (0 : ℝ) < (b.Q2' : ℝ) := by unfold BoxR1.Q2'; positivity
  have hQ3_pos : (0 : ℝ) < (b.Q3' : ℝ) := by unfold BoxR1.Q3'; positivity
  have hA0_le : (S.A0 : ℝ) ≤ B ^ ((1 : ℝ) / 1000000) := by
    have hM1 : (1 : ℝ) ≤ (S.Mbad : ℝ) := by exact_mod_cast S.Mbad_pos
    nlinarith
  have hMbad_le : (S.Mbad : ℝ) ≤ B ^ ((1 : ℝ) / 1000000) := by
    have hA1 : (1 : ℝ) ≤ (S.A0 : ℝ) := by exact_mod_cast S.A0_pos
    nlinarith
  have hB2_le : (S.B2 : ℝ) ≤ B ^ ((1 : ℝ) / 1000000) :=
    le_trans (by exact_mod_cast badPrimeSpec_B2_le_Mbad S) hMbad_le
  have hB3_le : (S.B3 : ℝ) ≤ B ^ ((1 : ℝ) / 1000000) :=
    le_trans (by exact_mod_cast badPrimeSpec_B3_le_Mbad S) hMbad_le
  have hDstar_pos : 0 < Dstar := by
    rcases hDstar with rfl | rfl
    · exact pow_pos (by omega) 2
    · exact mul_pos (pow_pos (by omega) 2) S.gExt_pos
  have hDstar_rpos : (0 : ℝ) < (Dstar : ℝ) := Nat.cast_pos.mpr hDstar_pos
  have hDstar_dvd : Dstar ∣ g0 ^ 2 * S.gExt := by
    rcases hDstar with rfl | rfl
    · exact dvd_mul_right _ _
    · exact dvd_rfl
  have hDstar_le : (Dstar : ℝ) ≤ B ^ ((2 : ℝ) / 100) := by
    have hgExt_le : S.gExt ≤ S.Eext := Nat.le_of_dvd S.Eext_pos S.gExt_dvd_Eext
    have hEext_pos : 1 ≤ S.Eext := S.Eext_pos
    have hnat : Dstar ≤ (S.D0 g0) ^ 2 := by
      unfold BadPrimeSpec.D0
      rw [mul_pow]
      rcases hDstar with rfl | rfl
      · exact Nat.le_mul_of_pos_right _ (pow_pos hEext_pos 2)
      · exact Nat.mul_le_mul_left _ (le_trans hgExt_le (by nlinarith))
    calc (Dstar : ℝ) ≤ ((S.D0 g0 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hnat
      _ ≤ (B ^ ((1 : ℝ) / 100)) ^ 2 := by gcongr
      _ = B ^ ((2 : ℝ) / 100) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le]
            norm_num
  have hBrpow_ge_one : (1 : ℝ) ≤ B ^ (9 / 10 : ℝ) :=
    Real.one_le_rpow hB1.le (by norm_num)
  -- Auxiliary definitions matching `step3b_inner_q4_sum`
  let C0' : ℕ := ∏ p ∈ S.primes, p ^ min (3 * (S.tau p).a) (S.tau p).e
  let B0 : ℕ := (S.B2 * S.B3 * S.B4) / C0'
  have hB0_ge_one_nat : 1 ≤ B0 := badPrimeSpec_B0_pos hS
  have hB0_ge_one : (1 : ℝ) ≤ (B0 : ℝ) := by exact_mod_cast hB0_ge_one_nat
  have hB0_pos : (0 : ℝ) < (B0 : ℝ) := by linarith
  let signs : Finset ℤ := {1, -1}
  have hsigns_card : (signs.card : ℝ) = 2 := by
    have : signs.card = 2 := by decide
    exact_mod_cast this
  let f : ℤ × ℤ × ℤ × ℤ → ℝ := fun t =>
    (rho3Count (S.Mgood (t.2.1 * t.2.2.1 * t.2.2.2 - t.1 ^ 3))
      (t.2.2.1 * t.2.1 ^ 2) : ℝ)
  have hf_nn : ∀ t, 0 ≤ f t := fun t => Nat.cast_nonneg _
  let U1f : ℕ → ℝ := fun d1 => (b.V : ℝ) / ((S.A0 : ℝ) * (d1 : ℝ))
  let U2f : ℕ → ℝ := fun d2 => (b.Q2' : ℝ) / ((S.B2 : ℝ) * (d2 : ℝ))
  let U3f : ℕ → ℝ := fun d3 => (b.Q3' : ℝ) / ((S.B3 : ℝ) * (d3 : ℝ))
  let a3f : ℕ → ℤ → ℝ := fun d3 σ3 => if σ3 = 1 then U3f d3 else -(2 * U3f d3)
  let I1f : ℕ → Finset ℤ := fun d1 =>
    (Finset.Icc (⌈U1f d1⌉ : ℤ) (⌊2 * U1f d1⌋ : ℤ)).filter
      (fun v1'' : ℤ => U1f d1 ≤ (v1'' : ℝ) ∧ (v1'' : ℝ) < 2 * U1f d1)
  let I2f : ℕ → Finset ℤ := fun d2 =>
    (Finset.Icc (⌈U2f d2⌉ : ℤ) (⌊2 * U2f d2⌋ : ℤ) ∪
     Finset.Icc (⌈-(2 * U2f d2)⌉ : ℤ) (⌊-U2f d2⌋ : ℤ)).filter
      (fun q2'' : ℤ => U2f d2 ≤ |(q2'' : ℝ)| ∧ |(q2'' : ℝ)| < 2 * U2f d2)
  let I3f : ℕ → ℤ → Finset ℤ := fun d3 σ3 =>
    (Finset.Icc (⌈a3f d3 σ3⌉ : ℤ) (⌊a3f d3 σ3 + U3f d3⌋ : ℤ)).filter
      (fun q3'' : ℤ => U3f d3 ≤ (σ3 : ℝ) * (q3'' : ℝ) ∧ (σ3 : ℝ) * (q3'' : ℝ) < 2 * U3f d3)
  let I4f : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → Finset ℤ := fun d4 σm σ4 v1 q2 q3 =>
    (Finset.Icc (-(2 * (b.Q4' : ℤ))) (2 * (b.Q4' : ℤ))).filter
      (fun q4'' : ℤ =>
        (b.Q4' : ℝ) / ((S.B4 : ℝ) * (d4 : ℝ)) ≤ (σ4 : ℝ) * (q4'' : ℝ) ∧
        (σ4 : ℝ) * (q4'' : ℝ) < (2 * (b.Q4' : ℝ)) / ((S.B4 : ℝ) * (d4 : ℝ)) ∧
        ∃ (p : Rank2Pair) (d : Rank2Datum p),
          (match (generalizing := false) box with
            | Sum.inl b1 => RealizesBoxR1 B b1 d
            | Sum.inr b2 => RealizesBoxR2 B b2 d) ∧
          d.Realizes g0 S v1 q2 q3 ((S.B4 : ℤ) * (d4 : ℤ) * q4'') ∧
          Int.sign d.M1 = σm)
  let indTerm : ℕ → ℕ → ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → ℤ × ℤ × ℤ × ℤ → ℝ :=
    fun d1 d2 d3 d4 v1'' q2'' q3'' q4'' t =>
      if t = ((S.A0 : ℤ) * (d1 : ℤ) * v1'',
              (S.B2 : ℤ) * (d2 : ℤ) * q2'',
              (S.B3 : ℤ) * (d3 : ℤ) * q3'',
              (S.B4 : ℤ) * (d4 : ℤ) * q4'')
      then f t else 0
  have hind_nn : ∀ d1 d2 d3 d4 v1'' q2'' q3'' q4'' t,
      0 ≤ indTerm d1 d2 d3 d4 v1'' q2'' q3'' q4'' t := by
    intro d1 d2 d3 d4 v1'' q2'' q3'' q4'' t
    dsimp only [indTerm]
    split_ifs
    · exact hf_nn t
    · exact le_rfl
  -- Every tuple in T appears in the nested sum
  have hcover : ∀ t ∈ T,
      f t ≤
        ∑ d1 ∈ Dstar.divisors,
        ∑ d2 ∈ (Dstar / d1).divisors,
        ∑ d3 ∈ (Dstar / d1 / d2).divisors,
        ∑ σm ∈ signs,
        ∑ σ3 ∈ signs,
        ∑ σ4 ∈ signs,
        ∑ v1'' ∈ I1f d1,
        ∑ q2'' ∈ I2f d2,
        ∑ q3'' ∈ I3f d3 σ3,
        ∑ q4'' ∈ I4f (Dstar / d1 / d2 / d3) σm σ4
          ((S.A0 : ℤ) * (d1 : ℤ) * v1'')
          ((S.B2 : ℤ) * (d2 : ℤ) * q2'')
          ((S.B3 : ℤ) * (d3 : ℤ) * q3''),
          indTerm d1 d2 d3 (Dstar / d1 / d2 / d3) v1'' q2'' q3'' q4'' t := by
    rintro ⟨v1, q2, q3, q4⟩ ht
    rcases hT v1 q2 q3 q4 ht with ⟨p, d, hreal_box, hreal_d⟩
    have hbox_info : B ^ 4 ≤ (p.D : ℝ) ∧ (p.D : ℝ) < 2 * B ^ 4 ∧
        d.IsNondeg ∧ d.toBoxR1 = b := by
      cases box with
      | inl b1 =>
        exact ⟨hreal_box.1, hreal_box.2.1, hreal_box.2.2.1, hreal_box.2.2.2.1⟩
      | inr b2 =>
        exact ⟨hreal_box.1, hreal_box.2.1, hreal_box.2.2.1,
          congrArg BoxR2.toBoxR1 hreal_box.2.2.2.1⟩
    rcases hbox_info with ⟨hD_lo, hD_hi, hnondeg, htobox⟩
    rcases hreal_d with ⟨_, hd_g0, hd_S, hd_v1, hd_q2, hd_q3, hd_q4⟩
    have hreal_d' : d.Realizes g0 S v1 q2 q3 q4 :=
      ⟨hnondeg, hd_g0, hd_S, hd_v1, hd_q2, hd_q3, hd_q4⟩
    have hdiv_all := (datum_divisibilities_and_mult.1 B hB2 d hD_lo hD_hi hnondeg).2.2.2.2.2.2.2.2.2
    rcases hdiv_all with ⟨v1', q2', q3', q4', hv1', hq2', hq3', hq4',
      hv1'_pos, hq2'_ne, hq3'_ne, hq4'_ne, hdvd_prod⟩
    have hA0_eq : d.A0 = S.A0 := congrArg BadPrimeSpec.A0 hd_S
    have hB2_eq : d.B2 = S.B2 := congrArg BadPrimeSpec.B2 hd_S
    have hB3_eq : d.B3 = S.B3 := congrArg BadPrimeSpec.B3 hd_S
    have hB4_eq : d.B4 = S.B4 := congrArg BadPrimeSpec.B4 hd_S
    have hgExt_eq : d.gExt = S.gExt := congrArg BadPrimeSpec.gExt hd_S
    rw [hd_g0, hgExt_eq] at hdvd_prod
    have hDstar_dvd_prod :
        Dstar ∣ v1'.natAbs * (q2'.natAbs * q3'.natAbs * q4'.natAbs) := by
      have h := dvd_trans hDstar_dvd hdvd_prod
      simpa only [Int.natAbs_mul] using h
    rcases nat_dvd_mul4_exists hDstar_pos hDstar_dvd_prod with
      ⟨d1, d2, d3, d4, hd1_pos, hd2_pos, hd3_pos, hd4_pos,
       hd1_dvd, hd2_dvd, hd3_dvd, hd4_dvd, hDstar_fac⟩
    rcases Int.natCast_dvd.mpr hd1_dvd with ⟨v1'', hv1''⟩
    rcases Int.natCast_dvd.mpr hd2_dvd with ⟨q2'', hq2''⟩
    rcases Int.natCast_dvd.mpr hd3_dvd with ⟨q3'', hq3''⟩
    rcases Int.natCast_dvd.mpr hd4_dvd with ⟨q4'', hq4''⟩
    have hv1_eq : v1 = (S.A0 : ℤ) * (d1 : ℤ) * v1'' := by
      rw [← hd_v1, hv1', hA0_eq, hv1'']; ring
    have hq2_eq : q2 = (S.B2 : ℤ) * (d2 : ℤ) * q2'' := by
      rw [← hd_q2, hq2', hB2_eq, hq2'']; ring
    have hq3_eq : q3 = (S.B3 : ℤ) * (d3 : ℤ) * q3'' := by
      rw [← hd_q3, hq3', hB3_eq, hq3'']; ring
    have hq4_eq : q4 = (S.B4 : ℤ) * (d4 : ℤ) * q4'' := by
      rw [← hd_q4, hq4', hB4_eq, hq4'']; ring
    have hq2''_ne : q2'' ≠ 0 := fun h0 => hq2'_ne (by rw [hq2'', h0, mul_zero])
    have hq3''_ne : q3'' ≠ 0 := fun h0 => hq3'_ne (by rw [hq3'', h0, mul_zero])
    have hq4''_ne : q4'' ≠ 0 := fun h0 => hq4'_ne (by rw [hq4'', h0, mul_zero])
    -- Divisor memberships
    have hd1_mem : d1 ∈ Dstar.divisors :=
      Nat.mem_divisors.mpr ⟨⟨d2 * d3 * d4, by rw [hDstar_fac]; ring⟩, hDstar_pos.ne'⟩
    have hdiv1 : Dstar / d1 = d2 * d3 * d4 := by
      have : Dstar = d1 * (d2 * d3 * d4) := by rw [hDstar_fac]; ring
      rw [this, Nat.mul_div_cancel_left _ hd1_pos]
    have hd2_mem : d2 ∈ (Dstar / d1).divisors := by
      rw [hdiv1]
      exact Nat.mem_divisors.mpr ⟨⟨d3 * d4, by ring⟩, by positivity⟩
    have hdiv2 : Dstar / d1 / d2 = d3 * d4 := by
      rw [hdiv1, mul_assoc, Nat.mul_div_cancel_left _ hd2_pos]
    have hd3_mem : d3 ∈ (Dstar / d1 / d2).divisors := by
      rw [hdiv2]
      exact Nat.mem_divisors.mpr ⟨⟨d4, rfl⟩, by positivity⟩
    have hdiv3 : Dstar / d1 / d2 / d3 = d4 := by
      rw [hdiv2, Nat.mul_div_cancel_left _ hd3_pos]
    -- Signs
    let σm : ℤ := Int.sign d.M1
    let σ3 : ℤ := Int.sign q3''
    let σ4 : ℤ := Int.sign q4''
    have hσm_or : σm = 1 ∨ σm = -1 := (int_sign_mem_and_mul hnondeg.2.1).1
    have hσ3_spec := int_sign_mem_and_mul hq3''_ne
    have hσ4_spec := int_sign_mem_and_mul hq4''_ne
    have hσm_mem : σm ∈ signs := by
      simp only [signs, Finset.mem_insert, Finset.mem_singleton]; exact hσm_or
    have hσ3_mem : σ3 ∈ signs := by
      simp only [signs, Finset.mem_insert, Finset.mem_singleton]; exact hσ3_spec.1
    have hσ4_mem : σ4 ∈ signs := by
      simp only [signs, Finset.mem_insert, Finset.mem_singleton]; exact hσ4_spec.1
    -- Dyadic ranges from `d.toBoxR1 = b`
    have htobox_c := (d.toBoxR1_eq_iff b).mp htobox
    have hv1_pos : 1 ≤ v1 := hd_v1 ▸ hnondeg.1
    have hv1_dyad := dyadic_bounds_of_log_eq (Int.natAbs_ne_zero.mpr (by omega))
      (hd_v1 ▸ htobox_c.2.2.2.2.1)
    have hq2_ne : q2 ≠ 0 := by
      rw [hq2_eq]
      exact mul_ne_zero
        (mul_ne_zero (Nat.cast_ne_zero.mpr S.B2_pos.ne') (Nat.cast_ne_zero.mpr hd2_pos.ne'))
        hq2''_ne
    have hq3_ne : q3 ≠ 0 := by
      rw [hq3_eq]
      exact mul_ne_zero
        (mul_ne_zero (Nat.cast_ne_zero.mpr S.B3_pos.ne') (Nat.cast_ne_zero.mpr hd3_pos.ne'))
        hq3''_ne
    have hq4_ne : q4 ≠ 0 := by
      rw [hq4_eq]
      exact mul_ne_zero
        (mul_ne_zero (Nat.cast_ne_zero.mpr S.B4_pos.ne') (Nat.cast_ne_zero.mpr hd4_pos.ne'))
        hq4''_ne
    have hq2_dyad := dyadic_bounds_of_log_eq (Int.natAbs_ne_zero.mpr hq2_ne)
      (hd_q2 ▸ htobox_c.2.2.2.2.2.1)
    have hq3_dyad := dyadic_bounds_of_log_eq (Int.natAbs_ne_zero.mpr hq3_ne)
      (hd_q3 ▸ htobox_c.2.2.2.2.2.2.1)
    have hq4_dyad := dyadic_bounds_of_log_eq (Int.natAbs_ne_zero.mpr hq4_ne)
      (hd_q4 ▸ htobox_c.2.2.2.2.2.2.2.1)
    -- v1'' ∈ I1f d1
    have hd1_rpos : (0 : ℝ) < (d1 : ℝ) := Nat.cast_pos.mpr hd1_pos
    have hd2_rpos : (0 : ℝ) < (d2 : ℝ) := Nat.cast_pos.mpr hd2_pos
    have hd3_rpos : (0 : ℝ) < (d3 : ℝ) := Nat.cast_pos.mpr hd3_pos
    have hd4_rpos : (0 : ℝ) < (d4 : ℝ) := Nat.cast_pos.mpr hd4_pos
    have hv1''_lo : U1f d1 ≤ (v1'' : ℝ) := by
      dsimp only [U1f]
      rw [div_le_iff₀ (mul_pos hA0_pos hd1_rpos)]
      have h1 : (b.V : ℤ) ≤ v1 := by
        have : (b.V : ℕ) ≤ v1.natAbs := hv1_dyad.1
        omega
      have h2 : (b.V : ℝ) ≤ (v1 : ℝ) := by exact_mod_cast h1
      rw [hv1_eq] at h2
      push_cast at h2
      linarith
    have hv1''_hi : (v1'' : ℝ) < 2 * U1f d1 := by
      dsimp only [U1f]
      rw [← mul_div_assoc, lt_div_iff₀ (mul_pos hA0_pos hd1_rpos)]
      have h1 : v1 < 2 * (b.V : ℤ) := by
        have : v1.natAbs < 2 * b.V := hv1_dyad.2
        omega
      have h2 : (v1 : ℝ) < 2 * (b.V : ℝ) := by exact_mod_cast h1
      rw [hv1_eq] at h2
      push_cast at h2
      linarith
    have hv1''_mem : v1'' ∈ I1f d1 := by
      simp only [I1f, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Int.ceil_le.mpr hv1''_lo, Int.le_floor.mpr hv1''_hi.le⟩, hv1''_lo, hv1''_hi⟩
    -- q2'' ∈ I2f d2
    have hq2_abs : |(q2 : ℝ)| = (S.B2 : ℝ) * (d2 : ℝ) * |(q2'' : ℝ)| := by
      rw [hq2_eq]
      push_cast
      rw [abs_mul, abs_mul, abs_of_pos hB2_pos, abs_of_pos hd2_rpos]
    have hq2''_lo : U2f d2 ≤ |(q2'' : ℝ)| := by
      dsimp only [U2f]
      rw [div_le_iff₀ (mul_pos hB2_pos hd2_rpos)]
      have h1 : (b.Q2' : ℝ) ≤ |(q2 : ℝ)| := by
        rw [← natAbs_cast_eq_abs_real]
        exact_mod_cast hq2_dyad.1
      rw [hq2_abs] at h1
      linarith
    have hq2''_hi : |(q2'' : ℝ)| < 2 * U2f d2 := by
      dsimp only [U2f]
      rw [← mul_div_assoc, lt_div_iff₀ (mul_pos hB2_pos hd2_rpos)]
      have h1 : |(q2 : ℝ)| < 2 * (b.Q2' : ℝ) := by
        rw [← natAbs_cast_eq_abs_real]
        exact_mod_cast hq2_dyad.2
      rw [hq2_abs] at h1
      linarith
    have hq2''_mem : q2'' ∈ I2f d2 := by
      simp only [I2f, Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]
      refine ⟨?_, hq2''_lo, hq2''_hi⟩
      rcases le_total (0 : ℝ) (q2'' : ℝ) with hpos | hneg
      · rw [abs_of_nonneg hpos] at hq2''_lo hq2''_hi
        exact Or.inl ⟨Int.ceil_le.mpr hq2''_lo, Int.le_floor.mpr hq2''_hi.le⟩
      · rw [abs_of_nonpos hneg] at hq2''_lo hq2''_hi
        exact Or.inr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
    -- q3'' ∈ I3f d3 σ3
    have hq3_abs : |(q3 : ℝ)| = (S.B3 : ℝ) * (d3 : ℝ) * |(q3'' : ℝ)| := by
      rw [hq3_eq]
      push_cast
      rw [abs_mul, abs_mul, abs_of_pos hB3_pos, abs_of_pos hd3_rpos]
    have hq3''_lo : U3f d3 ≤ (σ3 : ℝ) * (q3'' : ℝ) := by
      rw [hσ3_spec.2]
      dsimp only [U3f]
      rw [div_le_iff₀ (mul_pos hB3_pos hd3_rpos)]
      have h1 : (b.Q3' : ℝ) ≤ |(q3 : ℝ)| := by
        rw [← natAbs_cast_eq_abs_real]
        exact_mod_cast hq3_dyad.1
      rw [hq3_abs] at h1
      linarith
    have hq3''_hi : (σ3 : ℝ) * (q3'' : ℝ) < 2 * U3f d3 := by
      rw [hσ3_spec.2]
      dsimp only [U3f]
      rw [← mul_div_assoc, lt_div_iff₀ (mul_pos hB3_pos hd3_rpos)]
      have h1 : |(q3 : ℝ)| < 2 * (b.Q3' : ℝ) := by
        rw [← natAbs_cast_eq_abs_real]
        exact_mod_cast hq3_dyad.2
      rw [hq3_abs] at h1
      linarith
    have hq3''_mem : q3'' ∈ I3f d3 σ3 := by
      simp only [I3f, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨?_, hq3''_lo, hq3''_hi⟩
      rcases hσ3_spec.1 with h1 | hm1
      · have h1' : σ3 = 1 := h1
        have ha : a3f d3 σ3 = U3f d3 := if_pos h1'
        rw [ha]
        rw [h1', Int.cast_one, one_mul] at hq3''_lo hq3''_hi
        exact ⟨Int.ceil_le.mpr hq3''_lo, Int.le_floor.mpr (by linarith)⟩
      · have hm1' : σ3 = -1 := hm1
        have ha : a3f d3 σ3 = -(2 * U3f d3) := if_neg (by omega)
        rw [ha]
        rw [hm1', Int.cast_neg, Int.cast_one, neg_one_mul] at hq3''_lo hq3''_hi
        exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
    -- q4'' ∈ I4f d4 σm σ4 v1 q2 q3
    have hq4_abs : |(q4 : ℝ)| = (S.B4 : ℝ) * (d4 : ℝ) * |(q4'' : ℝ)| := by
      rw [hq4_eq]
      push_cast
      rw [abs_mul, abs_mul, abs_of_pos hB4_pos, abs_of_pos hd4_rpos]
    have hq4''_lo : (b.Q4' : ℝ) / ((S.B4 : ℝ) * (d4 : ℝ)) ≤ (σ4 : ℝ) * (q4'' : ℝ) := by
      rw [hσ4_spec.2, div_le_iff₀ (mul_pos hB4_pos hd4_rpos)]
      have h1 : (b.Q4' : ℝ) ≤ |(q4 : ℝ)| := by
        rw [← natAbs_cast_eq_abs_real]
        exact_mod_cast hq4_dyad.1
      rw [hq4_abs] at h1
      linarith
    have hq4''_hi : (σ4 : ℝ) * (q4'' : ℝ) < (2 * (b.Q4' : ℝ)) / ((S.B4 : ℝ) * (d4 : ℝ)) := by
      rw [hσ4_spec.2, lt_div_iff₀ (mul_pos hB4_pos hd4_rpos)]
      have h1 : |(q4 : ℝ)| < 2 * (b.Q4' : ℝ) := by
        rw [← natAbs_cast_eq_abs_real]
        exact_mod_cast hq4_dyad.2
      rw [hq4_abs] at h1
      linarith
    have hq4''_icc : q4'' ∈ Finset.Icc (-(2 * (b.Q4' : ℤ))) (2 * (b.Q4' : ℤ)) := by
      rw [Finset.mem_Icc]
      have hna : q4.natAbs = S.B4 * d4 * q4''.natAbs := by
        rw [hq4_eq, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      have hle : q4''.natAbs ≤ S.B4 * d4 * q4''.natAbs :=
        Nat.le_mul_of_pos_left _ (Nat.mul_pos S.B4_pos hd4_pos)
      have hlt : q4''.natAbs < 2 * b.Q4' := lt_of_le_of_lt hle (hna ▸ hq4_dyad.2)
      omega
    have hq4''_mem : q4'' ∈ I4f d4 σm σ4
        ((S.A0 : ℤ) * (d1 : ℤ) * v1'')
        ((S.B2 : ℤ) * (d2 : ℤ) * q2'')
        ((S.B3 : ℤ) * (d3 : ℤ) * q3'') := by
      dsimp only [I4f]
      rw [Finset.mem_filter]
      refine ⟨hq4''_icc, hq4''_lo, hq4''_hi, p, d, hreal_box, ?_, rfl⟩
      rw [← hv1_eq, ← hq2_eq, ← hq3_eq, ← hq4_eq]
      exact hreal_d'
    -- Bound f t by the single witness term inside the 10 nested sums
    refine le_sum_of_mem_of_nonneg hd1_mem ?_
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => hind_nn _ _ _ _ _ _ _ _ _)
    refine le_sum_of_mem_of_nonneg hd2_mem ?_
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        hind_nn _ _ _ _ _ _ _ _ _)
    refine le_sum_of_mem_of_nonneg hd3_mem ?_
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => hind_nn _ _ _ _ _ _ _ _ _)
    rw [hdiv3]
    refine le_sum_of_mem_of_nonneg hσm_mem ?_
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        hind_nn _ _ _ _ _ _ _ _ _)
    refine le_sum_of_mem_of_nonneg hσ3_mem ?_
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => hind_nn _ _ _ _ _ _ _ _ _)
    refine le_sum_of_mem_of_nonneg hσ4_mem ?_
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        hind_nn _ _ _ _ _ _ _ _ _)
    refine le_sum_of_mem_of_nonneg hv1''_mem ?_
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => hind_nn _ _ _ _ _ _ _ _ _)
    refine le_sum_of_mem_of_nonneg hq2''_mem ?_
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        hind_nn _ _ _ _ _ _ _ _ _)
    refine le_sum_of_mem_of_nonneg hq3''_mem ?_
      (fun _ _ => Finset.sum_nonneg fun _ _ => hind_nn _ _ _ _ _ _ _ _ _)
    refine le_sum_of_mem_of_nonneg hq4''_mem ?_
      (fun _ _ => hind_nn _ _ _ _ _ _ _ _ _)
    dsimp only [indTerm]
    rw [if_pos (by rw [hv1_eq, hq2_eq, hq3_eq, hq4_eq])]
  -- Target per-factorization, per-sign-triple upper bound
  let Mbase : ℝ :=
    (8 * C_inner * C_exp) * (b.N4 / ((S.A0 : ℝ) * (S.Mbad : ℝ))) *
      ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
      ((g0 : ℝ) / (Nat.totient g0 : ℝ)) *
      (1 / (Dstar : ℝ))
  have hMbase_nn : 0 ≤ Mbase := by
    have hN4_nn : 0 ≤ b.N4 := by
      unfold BoxR1.N4
      exact le_min (by positivity) (by positivity)
    positivity
  have hN4_eq : (b.V : ℝ) * min ((b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ)) (b.M : ℝ) = b.N4 := by
    unfold BoxR1.N4
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg b.V)]
    congr 1
    ring
  -- Bound the contribution of each factorization (d1, d2, d3, d4) of Dstar
  have hd_bound :
      ∀ d1 ∈ Dstar.divisors, ∀ d2 ∈ (Dstar / d1).divisors, ∀ d3 ∈ (Dstar / d1 / d2).divisors,
        ∑ t ∈ T,
          ∑ σm ∈ signs, ∑ σ3 ∈ signs, ∑ σ4 ∈ signs,
          ∑ v1'' ∈ I1f d1, ∑ q2'' ∈ I2f d2, ∑ q3'' ∈ I3f d3 σ3,
          ∑ q4'' ∈ I4f (Dstar / d1 / d2 / d3) σm σ4
            ((S.A0 : ℤ) * (d1 : ℤ) * v1'')
            ((S.B2 : ℤ) * (d2 : ℤ) * q2'')
            ((S.B3 : ℤ) * (d3 : ℤ) * q3''),
            indTerm d1 d2 d3 (Dstar / d1 / d2 / d3) v1'' q2'' q3'' q4'' t ≤
          (8 : ℝ) * Mbase := by
    intro d1 hd1 d2 hd2 d3 hd3
    let d4 : ℕ := Dstar / d1 / d2 / d3
    have hd1_dvd : d1 ∣ Dstar := (Nat.mem_divisors.mp hd1).1
    have hd1_pos : 0 < d1 := Nat.pos_of_dvd_of_pos hd1_dvd hDstar_pos
    have hdiv1_pos : 0 < Dstar / d1 := div_pos_of_mem_divisors hd1
    have hd2_dvd : d2 ∣ Dstar / d1 := (Nat.mem_divisors.mp hd2).1
    have hd2_pos : 0 < d2 := Nat.pos_of_dvd_of_pos hd2_dvd hdiv1_pos
    have hdiv2_pos : 0 < Dstar / d1 / d2 := div_pos_of_mem_divisors hd2
    have hd3_dvd : d3 ∣ Dstar / d1 / d2 := (Nat.mem_divisors.mp hd3).1
    have hd3_pos : 0 < d3 := Nat.pos_of_dvd_of_pos hd3_dvd hdiv2_pos
    have hd4_pos : 0 < d4 := div_pos_of_mem_divisors hd3
    have hDstar_fac : Dstar = d1 * d2 * d3 * d4 := by
      calc Dstar = d1 * (Dstar / d1) := (Nat.mul_div_cancel' hd1_dvd).symm
        _ = d1 * (d2 * (Dstar / d1 / d2)) := by rw [Nat.mul_div_cancel' hd2_dvd]
        _ = d1 * (d2 * (d3 * d4)) := by rw [Nat.mul_div_cancel' hd3_dvd]
        _ = d1 * d2 * d3 * d4 := by ring
    have hd1_rpos : (0 : ℝ) < (d1 : ℝ) := Nat.cast_pos.mpr hd1_pos
    have hd2_rpos : (0 : ℝ) < (d2 : ℝ) := Nat.cast_pos.mpr hd2_pos
    have hd3_rpos : (0 : ℝ) < (d3 : ℝ) := Nat.cast_pos.mpr hd3_pos
    have hd4_rpos : (0 : ℝ) < (d4 : ℝ) := Nat.cast_pos.mpr hd4_pos
    have hd1_nat : d1 ≤ Dstar := Nat.le_of_dvd hDstar_pos hd1_dvd
    have hd2_nat : d2 ≤ Dstar :=
      le_trans (Nat.le_of_dvd hdiv1_pos hd2_dvd) (Nat.div_le_self _ _)
    have hd3_nat : d3 ≤ Dstar :=
      le_trans (Nat.le_of_dvd hdiv2_pos hd3_dvd)
        (le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _))
    have hd1_le : (d1 : ℝ) ≤ B ^ ((2 : ℝ) / 100) :=
      le_trans (by exact_mod_cast hd1_nat) hDstar_le
    have hd2_le : (d2 : ℝ) ≤ B ^ ((2 : ℝ) / 100) :=
      le_trans (by exact_mod_cast hd2_nat) hDstar_le
    have hd3_le : (d3 : ℝ) ≤ B ^ ((2 : ℝ) / 100) :=
      le_trans (by exact_mod_cast hd3_nat) hDstar_le
    have hU1_ge : 1 ≤ U1f d1 :=
      le_trans hBrpow_ge_one (step3b_len_ge hB1 hpeak.1 hA0_pos hA0_le hd1_rpos hd1_le)
    have hU2_ge : 1 ≤ U2f d2 :=
      le_trans hBrpow_ge_one (step3b_len_ge hB1 hpeak.2.1 hB2_pos hB2_le hd2_rpos hd2_le)
    have hU3_ge : B ^ (9 / 10 : ℝ) ≤ U3f d3 :=
      step3b_len_ge hB1 hpeak.2.2 hB3_pos hB3_le hd3_rpos hd3_le
    have hU3_nn : 0 ≤ U3f d3 := by linarith
    let W : ℝ :=
      C_inner * (min ((b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ)) (b.M : ℝ) / (S.Mbad : ℝ)) *
        (((S.B2 : ℝ) * (S.B3 : ℝ)) / ((B0 : ℝ) * (d4 : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ))) *
        ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
        ((g0 : ℝ) / (Nat.totient g0 : ℝ))
    have hW_nn : 0 ≤ W := by
      have hmin_nn : 0 ≤ min ((b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ)) (b.M : ℝ) :=
        le_min (by positivity) (by positivity)
      positivity
    have hcard1 : ((I1f d1).card : ℝ) ≤ 2 * U1f d1 := by
      have hsub : ((I1f d1).card : ℝ) ≤
          ((Finset.Icc (⌈U1f d1⌉ : ℤ) (⌊2 * U1f d1⌋ : ℤ)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
      have hca := card_Icc_ceil_floor_le (U1f d1) (U1f d1) hU1_ge
      rw [show U1f d1 + U1f d1 = 2 * U1f d1 by ring] at hca
      exact le_trans hsub hca
    have hcard2 : ((I2f d2).card : ℝ) ≤ 4 * U2f d2 := by
      have hsub : (I2f d2).card ≤
          (Finset.Icc (⌈U2f d2⌉ : ℤ) (⌊2 * U2f d2⌋ : ℤ)).card +
          (Finset.Icc (⌈-(2 * U2f d2)⌉ : ℤ) (⌊-U2f d2⌋ : ℤ)).card :=
        le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (Finset.card_union_le _ _)
      have hca : ((Finset.Icc (⌈U2f d2⌉ : ℤ) (⌊2 * U2f d2⌋ : ℤ)).card : ℝ) ≤ 2 * U2f d2 := by
        have h := card_Icc_ceil_floor_le (U2f d2) (U2f d2) hU2_ge
        rwa [show U2f d2 + U2f d2 = 2 * U2f d2 by ring] at h
      have hcb : ((Finset.Icc (⌈-(2 * U2f d2)⌉ : ℤ) (⌊-U2f d2⌋ : ℤ)).card : ℝ) ≤ 2 * U2f d2 := by
        have h := card_Icc_ceil_floor_le (-(2 * U2f d2)) (U2f d2) hU2_ge
        rwa [show -(2 * U2f d2) + U2f d2 = -U2f d2 by ring] at h
      have hsub_r : ((I2f d2).card : ℝ) ≤
          ((Finset.Icc (⌈U2f d2⌉ : ℤ) (⌊2 * U2f d2⌋ : ℤ)).card : ℝ) +
          ((Finset.Icc (⌈-(2 * U2f d2)⌉ : ℤ) (⌊-U2f d2⌋ : ℤ)).card : ℝ) := by
        exact_mod_cast hsub
      linarith
    have hprod_le : (2 * U1f d1) * ((4 * U2f d2) * (W * (C_exp * U3f d3))) ≤ Mbase := by
      have hDstar_cast : (Dstar : ℝ) = (d1 : ℝ) * (d2 : ℝ) * (d3 : ℝ) * (d4 : ℝ) := by
        exact_mod_cast hDstar_fac
      have heq : (2 * U1f d1) * ((4 * U2f d2) * (W * (C_exp * U3f d3))) =
          (1 / (B0 : ℝ)) * Mbase := by
        simp only [U1f, U2f, U3f, W, Mbase, ← hN4_eq, hDstar_cast]
        field_simp
        ring
      rw [heq]
      have hinv : 1 / (B0 : ℝ) ≤ 1 := by
        rw [div_le_one hB0_pos]
        exact hB0_ge_one
      calc (1 / (B0 : ℝ)) * Mbase ≤ 1 * Mbase :=
            mul_le_mul_of_nonneg_right hinv hMbase_nn
        _ = Mbase := one_mul _
    -- Bound for each fixed sign triple (σm, σ3, σ4)
    have hsign_bound : ∀ σm ∈ signs, ∀ σ3 ∈ signs, ∀ σ4 ∈ signs,
        ∑ t ∈ T,
          ∑ v1'' ∈ I1f d1, ∑ q2'' ∈ I2f d2, ∑ q3'' ∈ I3f d3 σ3,
          ∑ q4'' ∈ I4f d4 σm σ4
            ((S.A0 : ℤ) * (d1 : ℤ) * v1'')
            ((S.B2 : ℤ) * (d2 : ℤ) * q2'')
            ((S.B3 : ℤ) * (d3 : ℤ) * q3''),
            indTerm d1 d2 d3 d4 v1'' q2'' q3'' q4'' t ≤ Mbase := by
      intro σm hσm σ3 hσ3 σ4 hσ4
      have hσm_or : σm = 1 ∨ σm = -1 := by
        simpa only [signs, Finset.mem_insert, Finset.mem_singleton] using hσm
      have hσ3_or : σ3 = 1 ∨ σ3 = -1 := by
        simpa only [signs, Finset.mem_insert, Finset.mem_singleton] using hσ3
      have hσ4_or : σ4 = 1 ∨ σ4 = -1 := by
        simpa only [signs, Finset.mem_insert, Finset.mem_singleton] using hσ4
      have hv1_step : ∀ v1'' ∈ I1f d1,
          ∑ t ∈ T,
            ∑ q2'' ∈ I2f d2, ∑ q3'' ∈ I3f d3 σ3,
            ∑ q4'' ∈ I4f d4 σm σ4
              ((S.A0 : ℤ) * (d1 : ℤ) * v1'')
              ((S.B2 : ℤ) * (d2 : ℤ) * q2'')
              ((S.B3 : ℤ) * (d3 : ℤ) * q3''),
              indTerm d1 d2 d3 d4 v1'' q2'' q3'' q4'' t ≤
            (4 * U2f d2) * (W * (C_exp * U3f d3)) := by
        intro v1'' hv1''
        have hv1''_bnd := (Finset.mem_filter.mp hv1'').2
        have hq2_step : ∀ q2'' ∈ I2f d2,
            ∑ t ∈ T,
              ∑ q3'' ∈ I3f d3 σ3,
              ∑ q4'' ∈ I4f d4 σm σ4
                ((S.A0 : ℤ) * (d1 : ℤ) * v1'')
                ((S.B2 : ℤ) * (d2 : ℤ) * q2'')
                ((S.B3 : ℤ) * (d3 : ℤ) * q3''),
                indTerm d1 d2 d3 d4 v1'' q2'' q3'' q4'' t ≤
              W * (C_exp * U3f d3) := by
          intro q2'' hq2''
          have hq2''_bnd := (Finset.mem_filter.mp hq2'').2
          have hq2''_ne : q2'' ≠ 0 := by
            intro h0
            rw [h0, Int.cast_zero, abs_zero] at hq2''_bnd
            linarith [hq2''_bnd.1, hU2_ge]
          let A : ℤ := (S.B3 : ℤ) * (d3 : ℤ) * ((S.B2 : ℤ) * (d2 : ℤ) * q2'') ^ 2
          have hA_ne : A ≠ 0 := by
            dsimp only [A]
            have hB2_ne : (S.B2 : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr S.B2_pos.ne'
            have hB3_ne : (S.B3 : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr S.B3_pos.ne'
            have hd2_ne : (d2 : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd2_pos.ne'
            have hd3_ne : (d3 : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd3_pos.ne'
            exact mul_ne_zero (mul_ne_zero hB3_ne hd3_ne)
              (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hB2_ne hd2_ne) hq2''_ne))
          have hq3_step : ∀ q3'' ∈ I3f d3 σ3,
              ∑ t ∈ T,
                ∑ q4'' ∈ I4f d4 σm σ4
                  ((S.A0 : ℤ) * (d1 : ℤ) * v1'')
                  ((S.B2 : ℤ) * (d2 : ℤ) * q2'')
                  ((S.B3 : ℤ) * (d3 : ℤ) * q3''),
                  indTerm d1 d2 d3 d4 v1'' q2'' q3'' q4'' t ≤
                W * Real.exp (cubicCharSum B (A * q3'')) := by
            intro q3'' hq3''
            have hq3''_bnd := (Finset.mem_filter.mp hq3'').2
            rw [Finset.sum_comm]
            have hdrop :
                ∑ q4'' ∈ I4f d4 σm σ4
                  ((S.A0 : ℤ) * (d1 : ℤ) * v1'')
                  ((S.B2 : ℤ) * (d2 : ℤ) * q2'')
                  ((S.B3 : ℤ) * (d3 : ℤ) * q3''),
                  ∑ t ∈ T, indTerm d1 d2 d3 d4 v1'' q2'' q3'' q4'' t ≤
                ∑ q4'' ∈ I4f d4 σm σ4
                  ((S.A0 : ℤ) * (d1 : ℤ) * v1'')
                  ((S.B2 : ℤ) * (d2 : ℤ) * q2'')
                  ((S.B3 : ℤ) * (d3 : ℤ) * q3''),
                  f ((S.A0 : ℤ) * (d1 : ℤ) * v1'',
                     (S.B2 : ℤ) * (d2 : ℤ) * q2'',
                     (S.B3 : ℤ) * (d3 : ℤ) * q3'',
                     (S.B4 : ℤ) * (d4 : ℤ) * q4'') := by
              refine Finset.sum_le_sum fun q4'' _ => ?_
              dsimp only [indTerm]
              simp only [Finset.sum_ite_eq']
              split_ifs
              · exact le_rfl
              · exact hf_nn _
            have hinner := hC_inner B hB box hbox b rfl
              g0 S hg0 hS hcop hAM hD0
              Dstar d1 d2 d3 d4 hDstar hd1_pos hd2_pos hd3_pos hd4_pos hDstar_fac
              σm σ3 σ4 hσm_or hσ3_or hσ4_or v1'' q2'' q3''
              hv1''_bnd.1 (by simpa only [U1f, mul_div_assoc] using hv1''_bnd.2)
              hq2''_bnd.1 (by simpa only [U2f, mul_div_assoc] using hq2''_bnd.2)
              hq3''_bnd.1 (by simpa only [U3f, mul_div_assoc] using hq3''_bnd.2)
              ((S.A0 : ℤ) * (d1 : ℤ) * v1'')
              ((S.B2 : ℤ) * (d2 : ℤ) * q2'')
              ((S.B3 : ℤ) * (d3 : ℤ) * q3'')
              C0' B0 rfl rfl rfl rfl rfl
            have hAeq : ((S.B3 : ℤ) * (d3 : ℤ) * q3'') *
                ((S.B2 : ℤ) * (d2 : ℤ) * q2'') ^ 2 = A * q3'' := by
              dsimp only [A]; ring
            refine le_trans hdrop (le_trans (le_of_eq ?_) (le_trans hinner (le_of_eq ?_)))
            · refine Finset.sum_congr ?_ fun _ _ => rfl
              ext q4''
              dsimp only [I4f]
              rw [Finset.mem_filter, @Finset.mem_filter _ _ (Classical.decPred _)]
            · dsimp only [W]
              rw [hAeq]
          rw [Finset.sum_comm]
          calc _ ≤ ∑ q3'' ∈ I3f d3 σ3, W * Real.exp (cubicCharSum B (A * q3'')) :=
                  Finset.sum_le_sum hq3_step
            _ = W * ∑ q3'' ∈ I3f d3 σ3, Real.exp (cubicCharSum B (A * q3'')) := by
                  rw [← Finset.mul_sum]
            _ ≤ W * (C_exp * U3f d3) := by
                  refine mul_le_mul_of_nonneg_left ?_ hW_nn
                  have hsub : I3f d3 σ3 ⊆
                      Finset.Icc (⌈a3f d3 σ3⌉ : ℤ) (⌊a3f d3 σ3 + U3f d3⌋ : ℤ) :=
                    Finset.filter_subset _ _
                  calc ∑ q3'' ∈ I3f d3 σ3, Real.exp (cubicCharSum B (A * q3''))
                      ≤ ∑ m ∈ Finset.Icc (⌈a3f d3 σ3⌉ : ℤ) (⌊a3f d3 σ3 + U3f d3⌋ : ℤ),
                          Real.exp (cubicCharSum B (A * m)) :=
                        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.exp_nonneg _
                    _ = ∑ m ∈ Finset.Icc (⌈a3f d3 σ3⌉ : ℤ) (⌊a3f d3 σ3 + U3f d3⌋ : ℤ),
                          Set.indicator
                            {k : ℤ | (k : ℝ) ∈ Set.Icc (a3f d3 σ3) (a3f d3 σ3 + U3f d3)}
                            (fun k => Real.exp (cubicCharSum B (A * k))) m := by
                        refine Finset.sum_congr rfl fun m hm => ?_
                        rw [Finset.mem_Icc] at hm
                        have hmem : m ∈
                            {k : ℤ | (k : ℝ) ∈ Set.Icc (a3f d3 σ3) (a3f d3 σ3 + U3f d3)} :=
                          ⟨Int.ceil_le.mp hm.1, Int.le_floor.mp hm.2⟩
                        rw [Set.indicator_of_mem hmem]
                    _ ≤ C_exp * U3f d3 :=
                        hC_exp B hB_pos hlogB A hA_ne (a3f d3 σ3) (U3f d3) hU3_ge
                          (Set.Icc (a3f d3 σ3) (a3f d3 σ3 + U3f d3)) Set.Subset.rfl
        rw [Finset.sum_comm]
        calc _ ≤ ∑ _q2'' ∈ I2f d2, W * (C_exp * U3f d3) := Finset.sum_le_sum hq2_step
          _ = ((I2f d2).card : ℝ) * (W * (C_exp * U3f d3)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (4 * U2f d2) * (W * (C_exp * U3f d3)) :=
                mul_le_mul_of_nonneg_right hcard2
                  (mul_nonneg hW_nn (mul_nonneg hC_exp_pos.le hU3_nn))
      rw [Finset.sum_comm]
      calc _ ≤ ∑ _v1'' ∈ I1f d1, (4 * U2f d2) * (W * (C_exp * U3f d3)) :=
              Finset.sum_le_sum hv1_step
        _ = ((I1f d1).card : ℝ) * ((4 * U2f d2) * (W * (C_exp * U3f d3))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * U1f d1) * ((4 * U2f d2) * (W * (C_exp * U3f d3))) :=
              mul_le_mul_of_nonneg_right hcard1
                (mul_nonneg (by linarith) (mul_nonneg hW_nn (mul_nonneg hC_exp_pos.le hU3_nn)))
        _ ≤ Mbase := hprod_le
    -- Sum over the 8 sign triples (σm, σ3, σ4) ∈ {1, -1}³
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _σm ∈ signs, (4 : ℝ) * Mbase := by
            refine Finset.sum_le_sum fun σm hσm => ?_
            rw [Finset.sum_comm]
            calc _ ≤ ∑ _σ3 ∈ signs, (2 : ℝ) * Mbase := by
                    refine Finset.sum_le_sum fun σ3 hσ3 => ?_
                    rw [Finset.sum_comm]
                    calc _ ≤ ∑ _σ4 ∈ signs, Mbase :=
                            Finset.sum_le_sum fun σ4 hσ4 => hsign_bound σm hσm σ3 hσ3 σ4 hσ4
                      _ = (2 : ℝ) * Mbase := by
                            rw [Finset.sum_const, nsmul_eq_mul, hsigns_card]
              _ = (4 : ℝ) * Mbase := by
                    rw [Finset.sum_const, nsmul_eq_mul, hsigns_card]
                    ring
      _ = (8 : ℝ) * Mbase := by
            rw [Finset.sum_const, nsmul_eq_mul, hsigns_card]
            ring
  -- Combine cover inequality with the factorization sum
  refine le_trans (Finset.sum_le_sum hcover) ?_
  rw [Finset.sum_comm]
  calc _ ≤ ∑ d1 ∈ Dstar.divisors, ∑ d2 ∈ (Dstar / d1).divisors,
            ∑ _d3 ∈ (Dstar / d1 / d2).divisors, (8 : ℝ) * Mbase := by
          refine Finset.sum_le_sum fun d1 hd1 => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun d2 hd2 => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_le_sum fun d3 hd3 => hd_bound d1 hd1 d2 hd2 d3 hd3
    _ = (tauK 4 Dstar : ℝ) * ((8 : ℝ) * Mbase) :=
          sum_divisors_three_const ((8 : ℝ) * Mbase)
    _ = (64 * C_inner * C_exp) * (b.N4 / ((S.A0 : ℝ) * (S.Mbad : ℝ))) *
          ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
          ((g0 : ℝ) / (Nat.totient g0 : ℝ)) *
          ((tauK 4 Dstar : ℝ) / (Dstar : ℝ)) := by
          dsimp only [Mbase]
          ring

theorem step3b_rho3_average :
    ∃ C : ℝ, 0 < C ∧
      (∀ B : ℝ, thresholdB1 ≤ B →
        ∀ b1 : BoxR1,
          NonemptyR1 B b1 →
          b1.Pi1 B ≤ B ^ ((1 : ℝ) / 100) →
          ∀ (g0 : ℕ) (S : BadPrimeSpec),
            1 ≤ g0 →
            IsAdmissibleSpec S →
            Nat.Coprime g0 S.Mbad →
            (S.A0 : ℝ) * (S.Mbad : ℝ) ≤ B ^ ((1 : ℝ) / 1000000) →
            (S.D0 g0 : ℝ) ≤ B ^ ((1 : ℝ) / 100) →
            ∀ Dstar : ℕ, (Dstar = g0 ^ 2 ∨ Dstar = g0 ^ 2 * S.gExt) →
              ∀ T : Finset (ℤ × ℤ × ℤ × ℤ),
                (∀ v1 q2 q3 q4 : ℤ, (v1, q2, q3, q4) ∈ T →
                  ∃ (p : Rank2Pair) (d : Rank2Datum p),
                    RealizesBoxR1 B b1 d ∧ d.Realizes g0 S v1 q2 q3 q4) →
                ∑ t ∈ T,
                  (rho3Count (S.Mgood (t.2.1 * t.2.2.1 * t.2.2.2 - t.1 ^ 3))
                    (t.2.2.1 * t.2.1 ^ 2) : ℝ) ≤
                  C * (b1.N4 / ((S.A0 : ℝ) * (S.Mbad : ℝ))) *
                    ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
                    ((g0 : ℝ) / (Nat.totient g0 : ℝ)) *
                    ((tauK 4 Dstar : ℝ) / (Dstar : ℝ))) ∧
      (∀ B : ℝ, thresholdB1 ≤ B →
        ∀ b2 : BoxR2,
          NonemptyR2 B b2 →
          b2.Pi2 B ≤ B ^ ((1 : ℝ) / 100) →
          ∀ (g0 : ℕ) (S : BadPrimeSpec),
            1 ≤ g0 →
            IsAdmissibleSpec S →
            Nat.Coprime g0 S.Mbad →
            (S.A0 : ℝ) * (S.Mbad : ℝ) ≤ B ^ ((1 : ℝ) / 1000000) →
            (S.D0 g0 : ℝ) ≤ B ^ ((1 : ℝ) / 100) →
            ∀ Dstar : ℕ, (Dstar = g0 ^ 2 ∨ Dstar = g0 ^ 2 * S.gExt) →
              ∀ T : Finset (ℤ × ℤ × ℤ × ℤ),
                (∀ v1 q2 q3 q4 : ℤ, (v1, q2, q3, q4) ∈ T →
                  ∃ (p : Rank2Pair) (d : Rank2Datum p),
                    RealizesBoxR2 B b2 d ∧ d.Realizes g0 S v1 q2 q3 q4) →
                ∑ t ∈ T,
                  (rho3Count (S.Mgood (t.2.1 * t.2.2.1 * t.2.2.2 - t.1 ^ 3))
                    (t.2.2.1 * t.2.1 ^ 2) : ℝ) ≤
                  C * (b2.N4 / ((S.A0 : ℝ) * (S.Mbad : ℝ))) *
                    ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
                    ((g0 : ℝ) / (Nat.totient g0 : ℝ)) *
                    ((tauK 4 Dstar : ℝ) / (Dstar : ℝ))) := by
  rcases step3b_inner_q4_sum with ⟨C_inner, hC_inner_pos, hC_inner⟩
  rcases cubic_exp_moment with ⟨C_exp, hC_exp_pos, hC_exp⟩
  refine ⟨64 * C_inner * C_exp, by positivity, ?_, ?_⟩
  · intro B hB b1 hne hpi g0 S hg0 hS hcop hAM hD0 Dstar hDstar T hT
    exact step3b_rho3_average_aux hC_inner_pos hC_inner hC_exp_pos hC_exp hB
      (Sum.inl b1) ⟨hne, hpi⟩ hg0 hS hcop hAM hD0 hDstar hT
  · intro B hB b2 hne hpi g0 S hg0 hS hcop hAM hD0 Dstar hDstar T hT
    exact step3b_rho3_average_aux hC_inner_pos hC_inner hC_exp_pos hC_exp hB
      (Sum.inr b2) ⟨hne, hpi⟩ hg0 hS hcop hAM hD0 hDstar hT

end Cl3SecondMoment
end
