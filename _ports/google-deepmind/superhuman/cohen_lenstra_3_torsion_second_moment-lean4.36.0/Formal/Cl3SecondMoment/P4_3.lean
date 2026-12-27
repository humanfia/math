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
import Formal.Cl3SecondMoment.D_strata
import Formal.Cl3SecondMoment.L3_datum_s3
import Formal.Cl3SecondMoment.L3_4
import Formal.Cl3SecondMoment.L4_3_red
import Formal.Cl3SecondMoment.L4_3_lat
import Formal.Cl3SecondMoment.L4_3_sum
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_lattice_geom
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_rank2_pair

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private def s2Bad (g s1 s2 k : ℕ) : ℕ :=
  ∏ p ∈ s2.primeFactors.filter (fun p => p ∣ g * k * s1), p ^ s2.factorization p

private lemma tauK_one_of_pos {n : ℕ} (hn : 0 < n) : tauK 1 n = 1 := by
  simp only [tauK]
  rw [Finset.sum_eq_single n]
  · simp [Nat.div_self hn]
  · intro d hd hdn
    rw [if_neg]
    intro h
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
    rw [h, mul_one] at hmul
    exact hdn hmul
  · intro hn_not
    exact absurd (Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩) hn_not

private lemma tauK_two_of_pos {n : ℕ} (hn : 0 < n) : tauK 2 n = n.divisors.card := by
  simp only [tauK]
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hpos : 0 < n / d :=
    Nat.div_pos (Nat.le_of_dvd hn hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd hn)
  exact tauK_one_of_pos hpos

private lemma tauK_three_of_pos {m : ℕ} (hm : 0 < m) :
    tauK 3 m = ∑ d ∈ m.divisors, (m / d).divisors.card := by
  simp only [tauK]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd).1
  have hpos : 0 < m / d :=
    Nat.div_pos (Nat.le_of_dvd hm hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd hm)
  exact tauK_two_of_pos hpos

private lemma int_eq_of_nonneg_iff_and_natAbs_eq {x y : ℤ}
    (hs : 0 ≤ x ↔ 0 ≤ y) (hn : x.natAbs = y.natAbs) : x = y := by
  by_cases hx : 0 ≤ x
  · have hy : 0 ≤ y := hs.mp hx
    rw [← Int.natAbs_of_nonneg hx, ← Int.natAbs_of_nonneg hy, hn]
  · have hy : ¬ 0 ≤ y := fun h => hx (hs.mpr h)
    have hx' : x ≤ 0 := le_of_not_ge hx
    have hy' : y ≤ 0 := le_of_not_ge hy
    have h1 : -x = (x.natAbs : ℤ) := by
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (neg_nonneg.mpr hx')]
    have h2 : -y = (y.natAbs : ℤ) := by
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (neg_nonneg.mpr hy')]
    have hcast : (x.natAbs : ℤ) = (y.natAbs : ℤ) := by exact_mod_cast hn
    linarith

private lemma signed_triples_card_le {Q : ℤ} (hQ : Q ≠ 0)
    (T : Finset (ℤ × ℤ × ℤ))
    (hT : ∀ q ∈ T, q.1 * q.2.1 * q.2.2 = Q) :
    T.card ≤ 4 * tauK 3 Q.natAbs := by
  set m : ℕ := Q.natAbs
  have hm : 0 < m := Int.natAbs_pos.mpr hQ
  let target : Finset (Bool × Bool × (Σ _ : ℕ, ℕ)) :=
    (Finset.univ : Finset Bool) ×ˢ
      ((Finset.univ : Finset Bool) ×ˢ
        (m.divisors.sigma (fun d1 => (m / d1).divisors)))
  let ψ : ℤ × ℤ × ℤ → Bool × Bool × (Σ _ : ℕ, ℕ) :=
    fun q => (decide (0 ≤ q.1), decide (0 ≤ q.2.1), ⟨q.1.natAbs, q.2.1.natAbs⟩)
  have hmaps : ∀ q ∈ T, ψ q ∈ target := by
    intro q hq
    have hprod : q.1 * q.2.1 * q.2.2 = Q := hT q hq
    have hq1 : q.1 ≠ 0 := by intro h; simp [h] at hprod; exact hQ hprod.symm
    have hq2 : q.2.1 ≠ 0 := by intro h; simp [h] at hprod; exact hQ hprod.symm
    have hq3 : q.2.2 ≠ 0 := by intro h; simp [h] at hprod; exact hQ hprod.symm
    have hm_eq : m = q.1.natAbs * (q.2.1.natAbs * q.2.2.natAbs) := by
      dsimp only [m]
      rw [← hprod, Int.natAbs_mul, Int.natAbs_mul, mul_assoc]
    have hd1 : q.1.natAbs ∈ m.divisors := by
      rw [Nat.mem_divisors]
      exact ⟨⟨q.2.1.natAbs * q.2.2.natAbs, hm_eq⟩, hm.ne'⟩
    have hdiv_eq : m / q.1.natAbs = q.2.1.natAbs * q.2.2.natAbs := by
      rw [hm_eq, Nat.mul_div_right _ (Int.natAbs_pos.mpr hq1)]
    have hd2 : q.2.1.natAbs ∈ (m / q.1.natAbs).divisors := by
      rw [Nat.mem_divisors, hdiv_eq]
      exact ⟨⟨q.2.2.natAbs, rfl⟩,
        mul_ne_zero (Int.natAbs_ne_zero.mpr hq2) (Int.natAbs_ne_zero.mpr hq3)⟩
    simp only [target, ψ, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_sigma]
    exact ⟨hd1, hd2⟩
  have hinj : Set.InjOn ψ T := by
    intro a ha b hb hab
    have ha_prod : a.1 * a.2.1 * a.2.2 = Q := hT a ha
    have hb_prod : b.1 * b.2.1 * b.2.2 = Q := hT b hb
    simp only [ψ, Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq] at hab
    rcases hab with ⟨hs1, hs2, hn1, hn2⟩
    have h1 : a.1 = b.1 :=
      int_eq_of_nonneg_iff_and_natAbs_eq (by simpa [decide_eq_decide] using hs1) hn1
    have h2 : a.2.1 = b.2.1 :=
      int_eq_of_nonneg_iff_and_natAbs_eq (by simpa [decide_eq_decide] using hs2) hn2
    have h12_ne : a.1 * a.2.1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at ha_prod
      exact hQ ha_prod.symm
    have h3 : a.2.2 = b.2.2 := by
      apply mul_left_cancel₀ h12_ne
      rw [ha_prod, ← hb_prod, h1, h2]
    exact Prod.ext h1 (Prod.ext h2 h3)
  calc T.card
      ≤ target.card := Finset.card_le_card_of_injOn ψ hmaps hinj
    _ = 4 * tauK 3 m := by
        simp only [target, Finset.card_product, Finset.card_univ, Fintype.card_bool,
          Finset.card_sigma, tauK_three_of_pos hm]
        ring

private lemma card_filter_eq_sum_filter {α β : Type*} [DecidableEq β]
    (s : Finset α) (P : α → Prop) [DecidablePred P]
    (f : α → β) (t : Finset β) (hf : ∀ a ∈ s, P a → f a ∈ t) :
    (s.filter P).card = ∑ b ∈ t, (s.filter (fun a => P a ∧ f a = b)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := t)]
  · refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    ext a
    simp [and_assoc]
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_filter] at ha
    exact Finset.mem_coe.mpr (hf a ha.1 ha.2)

private lemma exists_n4_zero_datum {p : Rank2Pair} (d : Rank2Datum p)
    (hv1 : 1 ≤ d.v1) (hM1 : d.M1 ≠ 0) (hn : d.n2 * d.n3 * d.n4 = 0) :
    ∃ d' : Rank2Datum p, 1 ≤ d'.v1 ∧ d'.M1 ≠ 0 ∧ d'.n4 = 0 := by
  rcases mul_eq_zero.mp hn with h23 | h4
  · rcases mul_eq_zero.mp h23 with h2 | h3
    · obtain ⟨d', _, _, hv1', hM1', _, _, _, _, hnF, _⟩ :=
        datum_permute_s3 d (Equiv.swap (0 : Fin 3) 2)
      refine ⟨d', by omega, by rwa [hM1'], ?_⟩
      have h := hnF 2
      simpa using h.trans h2
    · obtain ⟨d', _, _, hv1', hM1', _, _, _, _, hnF, _⟩ :=
        datum_permute_s3 d (Equiv.swap (1 : Fin 3) 2)
      refine ⟨d', by omega, by rwa [hM1'], ?_⟩
      have h := hnF 2
      simpa using h.trans h3
  · exact ⟨d, hv1, hM1, h4⟩

private structure NZeroWitness (B : ℝ) (p : Rank2Pair) where
  d : Rank2Datum p
  hv1 : 1 ≤ d.v1
  hM1 : d.M1 ≠ 0
  hn4 : d.n4 = 0
  hn23 : d.n2 * d.n3 ≠ 0
  g : ℕ
  v1' : ℕ
  s1 : ℕ
  s2 : ℕ
  k : ℕ
  n2' : ℤ
  n3' : ℤ
  hg : 1 ≤ g
  hv1' : 1 ≤ v1'
  hs1 : 1 ≤ s1
  hs2 : 1 ≤ s2
  hk : 1 ≤ k
  hprim : IsPrimVec (![n2', n3'] : Fin 2 → ℤ)
  hn23' : n2' * n3' ≠ 0
  hv1_eq : d.v1 = (g : ℤ) * (v1' : ℤ)
  hv1_lt : (d.v1 : ℝ) < 2 * B
  hgs_lt : (g : ℝ) * (s1 : ℝ) * (s2 : ℝ) ^ 2 < 16 * B ^ 3
  hq_prod : d.q2 * d.q3 * d.q4 =
    (g : ℤ) * ((g : ℤ) ^ 2 * (v1' : ℤ) ^ 3 - (s1 : ℤ) * (s2 : ℤ) ^ 2)
  hq_ne : d.q2 * d.q3 * d.q4 ≠ 0
  hn2_eq : d.n2 = (s1 : ℤ) * (s2 : ℤ) * (k : ℤ) * n2'
  hn3_eq : d.n3 = (s1 : ℤ) * (s2 : ℤ) * (k : ℤ) * n3'
  hy2_eq : (v1' : ℤ) * (s1 : ℤ) * (k : ℤ) ^ 2 * n2' ^ 2 = (d.y2 : ℤ)
  hy2_lt : (d.y2 : ℝ) < B ^ 2
  hy3_eq : (v1' : ℤ) * (s1 : ℤ) * (k : ℤ) ^ 2 * n3' ^ 2 = (d.y3 : ℤ)
  hy3_lt : (d.y3 : ℝ) < B ^ 2
  s2_bad : ℕ
  s2_good : ℕ
  hs2_bad : s2_bad = s2Bad g s1 s2 k
  hs2_eq : s2 = s2_bad * s2_good
  hcop : Nat.gcd s2_good (g * k * s1 * v1' * (d.q2 * d.q3 * d.q4).natAbs) = 1
  hcong : n2' ^ 3 * d.q3 + n3' ^ 3 * d.q2 ≡ 0 [ZMOD (s2_good : ℤ)]

private lemma nonempty_nZeroWitness {B : ℝ} (hB : 2 ≤ B) {p : Rank2Pair}
    (hp : p ∈ dyadNZeroSet B) : Nonempty (NZeroWitness B p) := by
  rcases hp with ⟨hD_lo, hD_hi, d₀, hv1₀, hM1₀, hn₀⟩
  obtain ⟨d, hv1, hM1, hn4⟩ := exists_n4_zero_datum d₀ hv1₀ hM1₀ hn₀
  obtain ⟨hn23, _, g, v1', s1, s2, k, n2', n3', hg, hv1', hs1, hs2, hk, _, _, hprim, hn23',
    ⟨hv1_eq, hv1_lt, _, _, hgs_lt, hq_prod, hq_ne, _⟩,
    ⟨hn2_eq, hn3_eq, hy2_eq, hy2_lt, hy3_eq, hy3_lt⟩,
    ⟨s2_bad, s2_good, hs2_bad, hs2_eq, hcop, hcong⟩⟩ :=
    n_zero_reduction d hB hD_lo hD_hi hv1 hM1 hn4
  exact ⟨⟨d, hv1, hM1, hn4, hn23, g, v1', s1, s2, k, n2', n3', hg, hv1', hs1, hs2, hk,
    hprim, hn23', hv1_eq, hv1_lt, hgs_lt, hq_prod, hq_ne, hn2_eq, hn3_eq,
    hy2_eq, hy2_lt, hy3_eq, hy3_lt, s2_bad, s2_good, hs2_bad, hs2_eq, hcop, hcong⟩⟩

private lemma witness_g_mem {B : ℝ} {p : Rank2Pair} (w : NZeroWitness B p) :
    w.g ∈ Finset.Ico 1 (Nat.ceil (2 * B)) := by
  rw [Finset.mem_Ico]
  refine ⟨w.hg, Nat.lt_ceil.mpr ?_⟩
  have hv1_cast : (w.d.v1 : ℝ) = (w.g : ℝ) * (w.v1' : ℝ) := by exact_mod_cast w.hv1_eq
  have hv1'_ge : (1 : ℝ) ≤ (w.v1' : ℝ) := by exact_mod_cast w.hv1'
  have hg_nn : (0 : ℝ) ≤ (w.g : ℝ) := by positivity
  nlinarith [w.hv1_lt]

private lemma witness_v1'_mem {B : ℝ} {p : Rank2Pair} (w : NZeroWitness B p) :
    w.v1' ∈ Finset.Ico 1 (Nat.ceil (2 * B / (w.g : ℝ))) := by
  rw [Finset.mem_Ico]
  refine ⟨w.hv1', Nat.lt_ceil.mpr ?_⟩
  have hg_pos : (0 : ℝ) < (w.g : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos w.hg
  rw [lt_div_iff₀ hg_pos]
  have hv1_cast : (w.d.v1 : ℝ) = (w.g : ℝ) * (w.v1' : ℝ) := by exact_mod_cast w.hv1_eq
  linarith [w.hv1_lt]

private lemma witness_s1_mem {B : ℝ} {p : Rank2Pair} (w : NZeroWitness B p) :
    w.s1 ∈ Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (w.g : ℝ))) := by
  rw [Finset.mem_Ico]
  refine ⟨w.hs1, Nat.lt_ceil.mpr ?_⟩
  have hg_pos : (0 : ℝ) < (w.g : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos w.hg
  rw [lt_div_iff₀ hg_pos]
  have hs2_ge : (1 : ℝ) ≤ (w.s2 : ℝ) := by exact_mod_cast w.hs2
  have hgs_nn : (0 : ℝ) ≤ (w.g : ℝ) * (w.s1 : ℝ) := by positivity
  have hs2_sq : (1 : ℝ) ≤ (w.s2 : ℝ) ^ 2 := by nlinarith
  calc (w.s1 : ℝ) * (w.g : ℝ)
      = (w.g : ℝ) * (w.s1 : ℝ) := mul_comm _ _
    _ ≤ (w.g : ℝ) * (w.s1 : ℝ) * (w.s2 : ℝ) ^ 2 := le_mul_of_one_le_right hgs_nn hs2_sq
    _ < 16 * B ^ 3 := w.hgs_lt

private lemma witness_s2_mem {B : ℝ} {p : Rank2Pair} (w : NZeroWitness B p) :
    w.s2 ∈ (Finset.Ico 1
        (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((w.g : ℝ) * (w.s1 : ℝ)))))).filter
        (fun s2 => w.g ^ 2 * w.v1' ^ 3 ≠ w.s1 * s2 ^ 2) := by
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨w.hs2, Nat.lt_ceil.mpr ?_⟩, ?_⟩
  · have hgs_pos : (0 : ℝ) < (w.g : ℝ) * (w.s1 : ℝ) := by
      have hg : (0 : ℝ) < (w.g : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos w.hg
      have hs1 : (0 : ℝ) < (w.s1 : ℝ) := by
        exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos w.hs1
      positivity
    have hsq_lt : (w.s2 : ℝ) ^ 2 < 16 * B ^ 3 / ((w.g : ℝ) * (w.s1 : ℝ)) := by
      rw [lt_div_iff₀ hgs_pos]
      linarith [w.hgs_lt]
    calc (w.s2 : ℝ) = Real.sqrt ((w.s2 : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ < Real.sqrt (16 * B ^ 3 / ((w.g : ℝ) * (w.s1 : ℝ))) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  · intro heq
    have hcast : (w.g : ℤ) ^ 2 * (w.v1' : ℤ) ^ 3 = (w.s1 : ℤ) * (w.s2 : ℤ) ^ 2 := by
      exact_mod_cast heq
    have hq0 : w.d.q2 * w.d.q3 * w.d.q4 = 0 := by
      rw [w.hq_prod, hcast, sub_self, mul_zero]
    exact w.hq_ne hq0

private lemma witness_k_sq_mul_lt {B : ℝ} {p : Rank2Pair} (w : NZeroWitness B p) :
    (w.k : ℝ) ^ 2 * ((w.v1' : ℝ) * (w.s1 : ℝ)) < B ^ 2 := by
  have hn2'_ne : w.n2' ≠ 0 := left_ne_zero_of_mul w.hn23'
  have hn2'_sq_int : (1 : ℤ) ≤ w.n2' ^ 2 := by
    have : w.n2' ≤ -1 ∨ 1 ≤ w.n2' := by omega
    rcases this with h | h <;> nlinarith
  have hn2'_sq : (1 : ℝ) ≤ (w.n2' : ℝ) ^ 2 := by exact_mod_cast hn2'_sq_int
  have hy2_cast :
      (w.v1' : ℝ) * (w.s1 : ℝ) * (w.k : ℝ) ^ 2 * (w.n2' : ℝ) ^ 2 = (w.d.y2 : ℝ) := by
    exact_mod_cast w.hy2_eq
  have hpos : (0 : ℝ) ≤ (w.v1' : ℝ) * (w.s1 : ℝ) * (w.k : ℝ) ^ 2 := by positivity
  nlinarith [w.hy2_lt]

private lemma witness_k_mem {B : ℝ} (hB : 2 ≤ B) {p : Rank2Pair} (w : NZeroWitness B p) :
    w.k ∈ Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((w.v1' : ℝ) * (w.s1 : ℝ)))) := by
  rw [Finset.mem_Ico]
  refine ⟨w.hk, Nat.lt_ceil.mpr ?_⟩
  have hvs_pos : (0 : ℝ) < (w.v1' : ℝ) * (w.s1 : ℝ) := by
    have hv : (0 : ℝ) < (w.v1' : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos w.hv1'
    have hs : (0 : ℝ) < (w.s1 : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos w.hs1
    positivity
  have hsqrt_pos : 0 < Real.sqrt ((w.v1' : ℝ) * (w.s1 : ℝ)) := Real.sqrt_pos.mpr hvs_pos
  rw [lt_div_iff₀ hsqrt_pos]
  have hsq : ((w.k : ℝ) * Real.sqrt ((w.v1' : ℝ) * (w.s1 : ℝ))) ^ 2 < B ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hvs_pos.le]
    exact witness_k_sq_mul_lt w
  have hnn : 0 ≤ (w.k : ℝ) * Real.sqrt ((w.v1' : ℝ) * (w.s1 : ℝ)) := by positivity
  nlinarith

private lemma witness_n_mem_Icc {B : ℝ} (hB : 2 ≤ B) {p : Rank2Pair} (w : NZeroWitness B p) :
    ∀ i : Fin 2,
      ((![w.n2', w.n3'] : Fin 2 → ℤ) i : ℝ) ∈
        Set.Icc (-(B / ((w.k : ℝ) * Real.sqrt ((w.v1' : ℝ) * (w.s1 : ℝ)))))
          (B / ((w.k : ℝ) * Real.sqrt ((w.v1' : ℝ) * (w.s1 : ℝ)))) := by
  set N' : ℝ := B / ((w.k : ℝ) * Real.sqrt ((w.v1' : ℝ) * (w.s1 : ℝ)))
  have hv_pos : (0 : ℝ) < (w.v1' : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos w.hv1'
  have hs_pos : (0 : ℝ) < (w.s1 : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos w.hs1
  have hk_pos : (0 : ℝ) < (w.k : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos w.hk
  have hvs_pos : (0 : ℝ) < (w.v1' : ℝ) * (w.s1 : ℝ) := mul_pos hv_pos hs_pos
  have hN'_pos : 0 < N' := by positivity
  have hN'_sq : N' ^ 2 * ((w.v1' : ℝ) * (w.s1 : ℝ) * (w.k : ℝ) ^ 2) = B ^ 2 := by
    dsimp only [N']
    rw [div_pow, mul_pow, Real.sq_sqrt hvs_pos.le]
    have hden : (w.k : ℝ) ^ 2 * ((w.v1' : ℝ) * (w.s1 : ℝ)) ≠ 0 := by positivity
    field_simp
  have hbound : ∀ (n : ℤ) (y : ℕ),
      (w.v1' : ℤ) * (w.s1 : ℤ) * (w.k : ℤ) ^ 2 * n ^ 2 = (y : ℤ) →
      (y : ℝ) < B ^ 2 → (n : ℝ) ∈ Set.Icc (-N') N' := by
    intro n y heq hlt
    have hcast : (w.v1' : ℝ) * (w.s1 : ℝ) * (w.k : ℝ) ^ 2 * (n : ℝ) ^ 2 = (y : ℝ) := by
      exact_mod_cast heq
    have hden_pos : (0 : ℝ) < (w.v1' : ℝ) * (w.s1 : ℝ) * (w.k : ℝ) ^ 2 := by positivity
    have hsq_lt : (n : ℝ) ^ 2 < N' ^ 2 := by
      nlinarith
    exact ⟨by nlinarith, by nlinarith⟩
  rw [Fin.forall_fin_two]
  exact ⟨hbound w.n2' w.d.y2 w.hy2_eq w.hy2_lt, hbound w.n3' w.d.y3 w.hy3_eq w.hy3_lt⟩

theorem n_zero_stratum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B → (dyadNZeroCount B : ℝ) ≤ C * B ^ (7 / 2 : ℝ) := by
  obtain ⟨C, hC_pos, hsum_bound⟩ := n_zero_sum_bound
  refine ⟨C, hC_pos, fun B hB => ?_⟩
  classical
  have hfin := dyadNZeroSet_finite B
  set S_fin : Finset Rank2Pair := hfin.toFinset
  set S_att : Finset {p // p ∈ S_fin} := S_fin.attach
  have hcount_eq : dyadNZeroCount B = S_att.card := by
    rw [dyadNZeroCount_eq_ncard, ← Set.Finite.coe_toFinset hfin, Set.ncard_coe_finset,
      Finset.card_attach]
  let w : ∀ x : {p // p ∈ S_fin}, NZeroWitness B x.1 := fun x =>
    Classical.choice (nonempty_nZeroWitness hB ((Set.Finite.mem_toFinset hfin).mp x.2))
  let G : Finset ℕ := Finset.Ico 1 (Nat.ceil (2 * B))
  let V : ℕ → Finset ℕ := fun g => Finset.Ico 1 (Nat.ceil (2 * B / (g : ℝ)))
  let S1 : ℕ → Finset ℕ := fun g => Finset.Ico 1 (Nat.ceil (16 * B ^ 3 / (g : ℝ)))
  let S2 : ℕ → ℕ → ℕ → Finset ℕ := fun g v1' s1 =>
    (Finset.Ico 1
      (Nat.ceil (Real.sqrt (16 * B ^ 3 / ((g : ℝ) * (s1 : ℝ)))))).filter
      (fun s2 => g ^ 2 * v1' ^ 3 ≠ s1 * s2 ^ 2)
  let K : ℕ → ℕ → Finset ℕ := fun v1' s1 =>
    Finset.Ico 1 (Nat.ceil (B / Real.sqrt ((v1' : ℝ) * (s1 : ℝ))))
  let P1 (g : ℕ) (x : {p // p ∈ S_fin}) : Prop := (w x).g = g
  let P2 (g v1' : ℕ) (x : {p // p ∈ S_fin}) : Prop := P1 g x ∧ (w x).v1' = v1'
  let P3 (g v1' s1 : ℕ) (x : {p // p ∈ S_fin}) : Prop := P2 g v1' x ∧ (w x).s1 = s1
  let P4 (g v1' s1 s2 : ℕ) (x : {p // p ∈ S_fin}) : Prop := P3 g v1' s1 x ∧ (w x).s2 = s2
  let P5 (g v1' s1 s2 k : ℕ) (x : {p // p ∈ S_fin}) : Prop := P4 g v1' s1 s2 x ∧ (w x).k = k
  have hcard_eq :
      S_att.card =
        ∑ g ∈ G, ∑ v1' ∈ V g, ∑ s1 ∈ S1 g, ∑ s2 ∈ S2 g v1' s1, ∑ k ∈ K v1' s1,
          (S_att.filter (P5 g v1' s1 s2 k)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => (w x).g) (t := G)
      (fun x _ => witness_g_mem (w x))]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [card_filter_eq_sum_filter S_att (P1 g) (fun x => (w x).v1') (V g)
      (fun x _ hx => hx ▸ witness_v1'_mem (w x))]
    refine Finset.sum_congr rfl fun v1' _ => ?_
    rw [card_filter_eq_sum_filter S_att (P2 g v1') (fun x => (w x).s1) (S1 g)
      (fun x _ hx => hx.1 ▸ witness_s1_mem (w x))]
    refine Finset.sum_congr rfl fun s1 _ => ?_
    rw [card_filter_eq_sum_filter S_att (P3 g v1' s1) (fun x => (w x).s2) (S2 g v1' s1)
      (fun x _ hx => by
        have h1 : (w x).g = g := hx.1.1
        have h2 : (w x).v1' = v1' := hx.1.2
        have h3 : (w x).s1 = s1 := hx.2
        rw [← h1, ← h2, ← h3]
        exact witness_s2_mem (w x))]
    refine Finset.sum_congr rfl fun s2 _ => ?_
    exact card_filter_eq_sum_filter S_att (P4 g v1' s1 s2) (fun x => (w x).k) (K v1' s1)
      (fun x _ hx => by
        have h2 : (w x).v1' = v1' := hx.1.1.2
        have h3 : (w x).s1 = s1 := hx.1.2
        rw [← h2, ← h3]
        exact witness_k_mem hB (w x))
  have hfiber_bound : ∀ g v1' s1 s2 k : ℕ,
      ((S_att.filter (P5 g v1' s1 s2 k)).card : ℝ) ≤
        4 * (tauK 3 ((g : ℤ) * ((g : ℤ) ^ 2 * (v1' : ℤ) ^ 3 -
              (s1 : ℤ) * (s2 : ℤ) ^ 2)).natAbs : ℝ) *
          (3 : ℝ) ^ smallOmega (s2 / s2Bad g s1 s2 k) *
          (2 + 50 * B ^ 2 /
            ((k : ℝ) ^ 2 * (v1' : ℝ) * (s1 : ℝ) *
              ((s2 / s2Bad g s1 s2 k : ℕ) : ℝ))) := by
    intro g v1' s1 s2 k
    set F : Finset {p // p ∈ S_fin} := S_att.filter (P5 g v1' s1 s2 k)
    by_cases hF : F.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hF
      have hx₀P : P5 g v1' s1 s2 k x₀ := (Finset.mem_filter.mp hx₀).2
      have hg₀ : (w x₀).g = g := hx₀P.1.1.1.1
      have hv1'₀ : (w x₀).v1' = v1' := hx₀P.1.1.1.2
      have hs1₀ : (w x₀).s1 = s1 := hx₀P.1.1.2
      have hs2₀ : (w x₀).s2 = s2 := hx₀P.1.2
      have hk₀ : (w x₀).k = k := hx₀P.2
      set Q : ℤ := (g : ℤ) * ((g : ℤ) ^ 2 * (v1' : ℤ) ^ 3 - (s1 : ℤ) * (s2 : ℤ) ^ 2)
      set sb : ℕ := s2Bad g s1 s2 k
      set sg : ℕ := s2 / sb
      set N' : ℝ := B / ((k : ℝ) * Real.sqrt ((v1' : ℝ) * (s1 : ℝ)))
      have hg_ge : 1 ≤ g := hg₀ ▸ (w x₀).hg
      have hv1'_ge : 1 ≤ v1' := hv1'₀ ▸ (w x₀).hv1'
      have hs1_ge : 1 ≤ s1 := hs1₀ ▸ (w x₀).hs1
      have hs2_ge : 1 ≤ s2 := hs2₀ ▸ (w x₀).hs2
      have hk_ge : 1 ≤ k := hk₀ ▸ (w x₀).hk
      have hQ_ne : Q ≠ 0 := by
        have hprod := (w x₀).hq_prod
        rw [hg₀, hv1'₀, hs1₀, hs2₀] at hprod
        dsimp only [Q]
        rw [← hprod]
        exact (w x₀).hq_ne
      have hsb_eq₀ : (w x₀).s2_bad = sb := by
        have h := (w x₀).hs2_bad
        rwa [hg₀, hs1₀, hs2₀, hk₀] at h
      have hs2_fac₀ : s2 = sb * (w x₀).s2_good := by
        have h := (w x₀).hs2_eq
        rwa [hs2₀, hsb_eq₀] at h
      have hsb_pos : 0 < sb := by
        by_contra h0
        have hsb0 : sb = 0 := by omega
        rw [hsb0, zero_mul] at hs2_fac₀
        omega
      have hsg_eq₀ : (w x₀).s2_good = sg := by
        dsimp only [sg]
        rw [hs2_fac₀, Nat.mul_div_right _ hsb_pos]
      have hsg_ge : 1 ≤ sg := by
        by_contra h0
        have hsg0 : sg = 0 := by omega
        rw [← hsg_eq₀] at hsg0
        rw [hsg0, mul_zero] at hs2_fac₀
        omega
      have hcop_Q : Nat.Coprime sg Q.natAbs := by
        have hcop₀ := (w x₀).hcop
        have hprod₀ := (w x₀).hq_prod
        rw [hg₀, hv1'₀, hs1₀, hs2₀] at hprod₀
        rw [hsg_eq₀, hg₀, hk₀, hs1₀, hv1'₀, hprod₀] at hcop₀
        have hcop_full : Nat.Coprime sg (g * k * s1 * v1' * Q.natAbs) := hcop₀
        exact hcop_full.coprime_dvd_right (dvd_mul_left _ _)
      have hN'_ge : 1 ≤ N' := by
        have hv_pos : (0 : ℝ) < (v1' : ℝ) := by
          exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hv1'_ge
        have hs_pos : (0 : ℝ) < (s1 : ℝ) := by
          exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hs1_ge
        have hk_pos : (0 : ℝ) < (k : ℝ) := by
          exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hk_ge
        have hvs_pos : (0 : ℝ) < (v1' : ℝ) * (s1 : ℝ) := mul_pos hv_pos hs_pos
        have hden_pos : 0 < (k : ℝ) * Real.sqrt ((v1' : ℝ) * (s1 : ℝ)) := by positivity
        dsimp only [N']
        rw [one_le_div hden_pos]
        have hsq := witness_k_sq_mul_lt (w x₀)
        rw [hk₀, hv1'₀, hs1₀] at hsq
        have hsq' : ((k : ℝ) * Real.sqrt ((v1' : ℝ) * (s1 : ℝ))) ^ 2 < B ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hvs_pos.le]
          exact hsq
        nlinarith
      let fq : {p // p ∈ S_fin} → ℤ × ℤ × ℤ := fun x => ((w x).d.q2, (w x).d.q3, (w x).d.q4)
      let fn : {p // p ∈ S_fin} → (Fin 2 → ℤ) := fun x => ![(w x).n2', (w x).n3']
      let Q_img : Finset (ℤ × ℤ × ℤ) := F.image fq
      have hQ_img_prod : ∀ q ∈ Q_img, q.1 * q.2.1 * q.2.2 = Q := by
        intro q hq
        obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hq
        have hxP : P5 g v1' s1 s2 k x := (Finset.mem_filter.mp hxF).2
        have hprod := (w x).hq_prod
        rwa [hxP.1.1.1.1, hxP.1.1.1.2, hxP.1.1.2, hxP.1.2] at hprod
      have hQ_card : Q_img.card ≤ 4 * tauK 3 Q.natAbs :=
        signed_triples_card_le hQ_ne Q_img hQ_img_prod
      have hF_split : F.card = ∑ q ∈ Q_img, (F.filter (fun x => fq x = q)).card :=
        Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem fq hx)
      have hFq_bound : ∀ q ∈ Q_img,
          ((F.filter (fun x => fq x = q)).card : ℝ) ≤
            (3 : ℝ) ^ smallOmega sg * (2 + 50 * N' ^ 2 / (sg : ℝ)) := by
        intro q hq
        have hq_prod : q.1 * q.2.1 * q.2.2 = Q := hQ_img_prod q hq
        have hdvd_q : (q.1 * q.2.1).natAbs ∣ Q.natAbs := by
          refine ⟨q.2.2.natAbs, ?_⟩
          rw [← hq_prod, Int.natAbs_mul]
        have hcop_q : Nat.Coprime sg (q.1 * q.2.1).natAbs :=
          hcop_Q.coprime_dvd_right hdvd_q
        obtain ⟨hL_fin, hL_bound⟩ :=
          n_zero_fiber_count sg hsg_ge q.1 q.2.1 hcop_q N' hN'_ge
        have hmaps : ∀ x ∈ F.filter (fun x => fq x = q), fn x ∈ hL_fin.toFinset := by
          intro x hx
          rw [Finset.mem_filter] at hx
          have hxP : P5 g v1' s1 s2 k x := (Finset.mem_filter.mp hx.1).2
          have hxg : (w x).g = g := hxP.1.1.1.1
          have hxv : (w x).v1' = v1' := hxP.1.1.1.2
          have hxs1 : (w x).s1 = s1 := hxP.1.1.2
          have hxs2 : (w x).s2 = s2 := hxP.1.2
          have hxk : (w x).k = k := hxP.2
          have hxq : fq x = q := hx.2
          have hq2 : (w x).d.q2 = q.1 := congrArg Prod.fst hxq
          have hq3 : (w x).d.q3 = q.2.1 := congrArg (fun t => t.2.1) hxq
          rw [Set.Finite.mem_toFinset]
          refine ⟨?_, (w x).hprim, ?_⟩
          · have hIcc := witness_n_mem_Icc hB (w x)
            rwa [hxk, hxv, hxs1] at hIcc
          · have hsb_x : (w x).s2_bad = sb := by
              have h := (w x).hs2_bad
              rwa [hxg, hxs1, hxs2, hxk] at h
            have hsg_x : (w x).s2_good = sg := by
              have h := (w x).hs2_eq
              rw [hxs2, hsb_x] at h
              dsimp only [sg]
              rw [h, Nat.mul_div_right _ hsb_pos]
            have hcong := (w x).hcong
            rw [hq2, hq3, hsg_x] at hcong
            simpa [fn] using hcong
        have hinj : Set.InjOn fn (F.filter (fun x => fq x = q)) := by
          intro x hx y hy hfn_eq
          rw [Finset.mem_coe, Finset.mem_filter] at hx hy
          have hxP : P5 g v1' s1 s2 k x := (Finset.mem_filter.mp hx.1).2
          have hyP : P5 g v1' s1 s2 k y := (Finset.mem_filter.mp hy.1).2
          have hxq : fq x = q := hx.2
          have hyq : fq y = q := hy.2
          have hq_eq : fq x = fq y := hxq.trans hyq.symm
          have hn2'_eq : (w x).n2' = (w y).n2' := by
            simpa [fn] using congrFun hfn_eq 0
          have hn3'_eq : (w x).n3' = (w y).n3' := by
            simpa [fn] using congrFun hfn_eq 1
          have hv1_eq : (w x).d.v1 = (w y).d.v1 := by
            rw [(w x).hv1_eq, (w y).hv1_eq, hxP.1.1.1.1, hyP.1.1.1.1, hxP.1.1.1.2, hyP.1.1.1.2]
          have hn2_eq : (w x).d.n2 = (w y).d.n2 := by
            rw [(w x).hn2_eq, (w y).hn2_eq, hxP.1.1.2, hyP.1.1.2, hxP.1.2, hyP.1.2,
              hxP.2, hyP.2, hn2'_eq]
          have hn3_eq : (w x).d.n3 = (w y).d.n3 := by
            rw [(w x).hn3_eq, (w y).hn3_eq, hxP.1.1.2, hyP.1.1.2, hxP.1.2, hyP.1.2,
              hxP.2, hyP.2, hn3'_eq]
          have hn4_eq : (w x).d.n4 = (w y).d.n4 := (w x).hn4.trans (w y).hn4.symm
          have hq2_eq : (w x).d.q2 = (w y).d.q2 := congrArg Prod.fst hq_eq
          have hq3_eq : (w x).d.q3 = (w y).d.q3 := congrArg (fun t => t.2.1) hq_eq
          have hq4_eq : (w x).d.q4 = (w y).d.q4 := congrArg (fun t => t.2.2) hq_eq
          have h7 : (w x).d.sevenTuple = (w y).d.sevenTuple := by
            simp only [Rank2Datum.sevenTuple, hv1_eq, hq2_eq, hq3_eq, hq4_eq,
              hn2_eq, hn3_eq, hn4_eq]
          have hnx : (w x).d.nVec ≠ (0, 0, 0) := by
            intro h0
            have h20 : (w x).d.n2 = 0 := congrArg Prod.fst h0
            exact (w x).hn23 (by simp [h20])
          have hny : (w y).d.nVec ≠ (0, 0, 0) := by
            intro h0
            have h20 : (w y).d.n2 = 0 := congrArg Prod.fst h0
            exact (w y).hn23 (by simp [h20])
          exact Subtype.ext
            (datum_unique_recovery (w x).d (w y).d
              (w x).hv1 (w x).hM1 hnx (w y).hv1 (w y).hM1 hny h7)
        have hcard_le : (F.filter (fun x => fq x = q)).card ≤ hL_fin.toFinset.card :=
          Finset.card_le_card_of_injOn fn hmaps hinj
        have hncard : (hL_fin.toFinset.card : ℝ) =
            (({n : Fin 2 → ℤ | (∀ i : Fin 2, (n i : ℝ) ∈ Set.Icc (-N') N') ∧
              IsPrimVec n ∧
              (n 0) ^ 3 * q.2.1 + (n 1) ^ 3 * q.1 ≡ 0 [ZMOD (sg : ℤ)]}).ncard : ℝ) := by
          congr 1
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        calc ((F.filter (fun x => fq x = q)).card : ℝ)
            ≤ (hL_fin.toFinset.card : ℝ) := by exact_mod_cast hcard_le
          _ ≤ (3 : ℝ) ^ smallOmega sg * (2 + 50 * N' ^ 2 / (sg : ℝ)) := by
              rw [hncard]
              exact hL_bound
      have hN'_eq :
          50 * N' ^ 2 / (sg : ℝ) =
            50 * B ^ 2 / ((k : ℝ) ^ 2 * (v1' : ℝ) * (s1 : ℝ) * (sg : ℝ)) := by
        have hv_pos : (0 : ℝ) < (v1' : ℝ) := by
          exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hv1'_ge
        have hs_pos : (0 : ℝ) < (s1 : ℝ) := by
          exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hs1_ge
        have hk_pos : (0 : ℝ) < (k : ℝ) := by
          exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hk_ge
        have hsg_pos : (0 : ℝ) < (sg : ℝ) := by
          exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hsg_ge
        dsimp only [N']
        rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hv_pos.le hs_pos.le)]
        field_simp
      have hfactor_nn : 0 ≤ (3 : ℝ) ^ smallOmega sg * (2 + 50 * N' ^ 2 / (sg : ℝ)) := by
        positivity
      calc (F.card : ℝ)
          = ∑ q ∈ Q_img, ((F.filter (fun x => fq x = q)).card : ℝ) := by
              rw [hF_split]; push_cast; rfl
        _ ≤ ∑ _q ∈ Q_img, ((3 : ℝ) ^ smallOmega sg * (2 + 50 * N' ^ 2 / (sg : ℝ))) :=
              Finset.sum_le_sum hFq_bound
        _ = (Q_img.card : ℝ) * ((3 : ℝ) ^ smallOmega sg * (2 + 50 * N' ^ 2 / (sg : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * (tauK 3 Q.natAbs : ℝ)) *
              ((3 : ℝ) ^ smallOmega sg * (2 + 50 * N' ^ 2 / (sg : ℝ))) := by
              have hQc : (Q_img.card : ℝ) ≤ 4 * (tauK 3 Q.natAbs : ℝ) := by exact_mod_cast hQ_card
              exact mul_le_mul_of_nonneg_right hQc hfactor_nn
        _ = 4 * (tauK 3 Q.natAbs : ℝ) * (3 : ℝ) ^ smallOmega sg *
              (2 + 50 * B ^ 2 / ((k : ℝ) ^ 2 * (v1' : ℝ) * (s1 : ℝ) * (sg : ℝ))) := by
              rw [hN'_eq]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hF
      rw [hF, Finset.card_empty, Nat.cast_zero]
      positivity
  calc (dyadNZeroCount B : ℝ)
      = (S_att.card : ℝ) := by rw [hcount_eq]
    _ = ∑ g ∈ G, ∑ v1' ∈ V g, ∑ s1 ∈ S1 g, ∑ s2 ∈ S2 g v1' s1, ∑ k ∈ K v1' s1,
          ((S_att.filter (P5 g v1' s1 s2 k)).card : ℝ) := by
          rw [hcard_eq]; push_cast; rfl
    _ ≤ ∑ g ∈ G, ∑ v1' ∈ V g, ∑ s1 ∈ S1 g, ∑ s2 ∈ S2 g v1' s1, ∑ k ∈ K v1' s1,
          4 * (tauK 3 ((g : ℤ) * ((g : ℤ) ^ 2 * (v1' : ℤ) ^ 3 -
                (s1 : ℤ) * (s2 : ℤ) ^ 2)).natAbs : ℝ) *
            (3 : ℝ) ^ smallOmega (s2 / s2Bad g s1 s2 k) *
            (2 + 50 * B ^ 2 /
              ((k : ℝ) ^ 2 * (v1' : ℝ) * (s1 : ℝ) *
                ((s2 / s2Bad g s1 s2 k : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun v1' _ =>
            Finset.sum_le_sum fun s1 _ => Finset.sum_le_sum fun s2 _ =>
            Finset.sum_le_sum fun k _ => hfiber_bound g v1' s1 s2 k
    _ ≤ C * B ^ (7 / 2 : ℝ) := hsum_bound B hB

end Cl3SecondMoment
end
