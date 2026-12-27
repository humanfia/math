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
import Formal.Cl3SecondMoment.D_shiu_split
import Formal.Cl3SecondMoment.D_cubic_char
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_local_type
import Formal.Cl3SecondMoment.D_bad_data
import Formal.Cl3SecondMoment.D_refined_lattice
import Formal.Cl3SecondMoment.D_regimes
import Formal.Cl3SecondMoment.D_adm_spec
import Formal.Cl3SecondMoment.L1_mertens_explicit
import Formal.Cl3SecondMoment.L1_mertens_interval
import Formal.Cl3SecondMoment.L2_3
import Formal.Cl3SecondMoment.L2_4a
import Formal.Cl3SecondMoment.L5_5a
import Formal.Cl3SecondMoment.L7_peak_box
import Formal.Cl3SecondMoment.D_box_saving
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma natCast_natAbs_real (x : ℤ) : (x.natAbs : ℝ) = |(x : ℝ)| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (by exact_mod_cast hx)]
    have h : ((x.natAbs : ℤ) : ℝ) = (x : ℝ) :=
      congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg hx)
    simpa using h
  · rw [abs_of_nonpos (by exact_mod_cast hx)]
    have h1 : ((-x).natAbs : ℤ) = -x := Int.natAbs_of_nonneg (neg_nonneg.mpr hx)
    rw [Int.natAbs_neg] at h1
    have h : ((x.natAbs : ℤ) : ℝ) = ((-x : ℤ) : ℝ) := congrArg (Int.cast : ℤ → ℝ) h1
    simpa using h

private lemma mem_filter_prop {α : Type*} {s : Finset α} {p : α → Prop} {inst : DecidablePred p}
    {a : α} (h : a ∈ @Finset.filter α p inst s) : p a := by
  let : DecidablePred p := inst
  exact (Finset.mem_filter.mp h).2

private lemma shiu_mul_div_rearr (a b c d e f : ℝ) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) :
    a * (b / (d * e)) * f = a * (b / c) * ((c / d) * (f / e)) := by
  field_simp

private lemma ideal_absNorm_map_conjAut {D : ℕ} [Fact (IsNegFundDisc D)]
    (I : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) :
    Ideal.absNorm (Ideal.map (conjAut D).toRingHom I) = Ideal.absNorm I := by
  let e := Ideal.quotientEquiv I (Ideal.map (conjAut D).toRingHom I) (conjAut D) rfl
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
  change Nat.card (NumberField.RingOfIntegers (ImagQuadField D) ⧸
      Ideal.map (conjAut D).toRingHom I) =
    Nat.card (NumberField.RingOfIntegers (ImagQuadField D) ⧸ I)
  exact (Nat.card_congr e.toEquiv).symm

private lemma quadNorm_eq_absNorm_span {D : ℕ} [Fact (IsNegFundDisc D)]
    (z : NumberField.RingOfIntegers (ImagQuadField D)) :
    ImagQuadField.quadNorm (z : ImagQuadField D) = (Ideal.absNorm (Ideal.span {z}) : ℚ) := by
  have hzc : (z : ImagQuadField D) * ((conjAut D z : NumberField.RingOfIntegers (ImagQuadField D)) :
      ImagQuadField D) = algebraMap ℚ (ImagQuadField D) (ImagQuadField.quadNorm (z : ImagQuadField D)) := by
    change (z : ImagQuadField D) * ImagQuadField.conj (z : ImagQuadField D) =
      ⟨ImagQuadField.quadNorm (z : ImagQuadField D), 0⟩
    ext
    · simp [ImagQuadField.conj, ImagQuadField.quadNorm]
      ring
    · simp [ImagQuadField.conj]
      ring
  have hintK : IsIntegral ℤ
      (algebraMap ℚ (ImagQuadField D) (ImagQuadField.quadNorm (z : ImagQuadField D))) := by
    rw [← hzc]
    exact (z * conjAut D z).2
  have hintQ : IsIntegral ℤ (ImagQuadField.quadNorm (z : ImagQuadField D)) :=
    isIntegral_algebraMap_iff.mp hintK
  rcases IsIntegrallyClosed.isIntegral_iff.mp hintQ with ⟨N, hN⟩
  have hNq : (N : ℚ) = ImagQuadField.quadNorm (z : ImagQuadField D) := by
    simpa using hN
  have hq_nn : 0 ≤ ImagQuadField.quadNorm (z : ImagQuadField D) := by
    unfold ImagQuadField.quadNorm
    positivity
  have hN_nn : 0 ≤ N := by
    have : (0 : ℚ) ≤ (N : ℚ) := hNq.symm ▸ hq_nn
    exact_mod_cast this
  set M : ℕ := N.natAbs
  have hMN : (M : ℤ) = N := Int.natAbs_of_nonneg hN_nn
  have hMq : (M : ℚ) = ImagQuadField.quadNorm (z : ImagQuadField D) := by
    rw [← hNq, ← hMN, Int.cast_natCast]
  have hmul : z * conjAut D z = (M : NumberField.RingOfIntegers (ImagQuadField D)) := by
    apply Subtype.ext
    change (z : ImagQuadField D) * ((conjAut D z : NumberField.RingOfIntegers (ImagQuadField D)) :
      ImagQuadField D) = (M : ImagQuadField D)
    rw [hzc, ← hMq, map_natCast]
  have hspan_conj : Ideal.span {conjAut D z} =
      Ideal.map (conjAut D).toRingHom (Ideal.span {z}) := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have hnorm_M : Ideal.absNorm
      (Ideal.span {(M : NumberField.RingOfIntegers (ImagQuadField D))}) = M ^ 2 := by
    have hcast : (M : NumberField.RingOfIntegers (ImagQuadField D)) =
        algebraMap ℤ (NumberField.RingOfIntegers (ImagQuadField D)) (M : ℤ) := by
      simp
    rw [hcast, Ideal.absNorm_span_singleton, Algebra.norm_algebraMap,
      NumberField.RingOfIntegers.rank, ImagQuadField.finrank_eq_two]
    simp
  have hsq : Ideal.absNorm (Ideal.span {z}) ^ 2 = M ^ 2 := by
    calc Ideal.absNorm (Ideal.span {z}) ^ 2
        = Ideal.absNorm (Ideal.span {z}) * Ideal.absNorm (Ideal.span {z}) := sq _
      _ = Ideal.absNorm (Ideal.span {z}) * Ideal.absNorm (Ideal.span {conjAut D z}) := by
          rw [hspan_conj, ideal_absNorm_map_conjAut]
      _ = Ideal.absNorm (Ideal.span {z} * Ideal.span {conjAut D z}) := (map_mul _ _ _).symm
      _ = Ideal.absNorm (Ideal.span {z * conjAut D z}) := by
          rw [Ideal.span_singleton_mul_span_singleton]
      _ = M ^ 2 := by rw [hmul, hnorm_M]
  have heq : Ideal.absNorm (Ideal.span {z}) = M := by
    nlinarith
  rw [heq, hMq]

private lemma datum_coord_lt_two_mul_B {B : ℝ} (hB : 0 < B)
    {p : Rank2Pair} (d : Rank2Datum p) (hD : (p.D : ℝ) < 2 * B ^ 4) :
    |(d.v1 : ℝ)| < 2 * B ∧ |(d.q2 : ℝ)| < 2 * B ∧ |(d.q3 : ℝ)| < 2 * B ∧
      |(d.q4 : ℝ)| < 2 * B ∧ |(d.M1 : ℝ)| < 16 * B ^ 3 := by
  have hDpos : (0 : ℝ) < (p.D : ℝ) := Nat.cast_pos.mpr p.hD.1
  have h4_bound : ∀ (x y : ℤ) (N : ℕ)
      (z : NumberField.RingOfIntegers (ImagQuadField p.D)),
      (z : ImagQuadField p.D) = ImagQuadField.mkHalf p.D (x : ℚ) (y : ℚ) →
      Ideal.absNorm (Ideal.span {z}) = N →
      (N : ℝ) ^ 2 ≤ ((p.D : ℝ) / 3) ^ 3 →
      |(y : ℝ)| < 2 * B := by
    intro x y N z hz hN hNsq
    have hq := quadNorm_eq_absNorm_span z
    rw [hz, hN] at hq
    simp only [ImagQuadField.quadNorm, ImagQuadField.mkHalf] at hq
    have hr : ((x : ℝ) / 2) ^ 2 + (p.D : ℝ) * ((y : ℝ) / 2) ^ 2 = (N : ℝ) := by
      exact_mod_cast hq
    have hDy : (p.D : ℝ) * (y : ℝ) ^ 2 ≤ 4 * (N : ℝ) := by
      nlinarith [sq_nonneg ((x : ℝ) / 2)]
    have hDy_sq : ((p.D : ℝ) * (y : ℝ) ^ 2) ^ 2 ≤ (4 * (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hDy 2
    have hD2y4 : (p.D : ℝ) ^ 2 * (y : ℝ) ^ 4 ≤ (p.D : ℝ) ^ 3 := by
      calc (p.D : ℝ) ^ 2 * (y : ℝ) ^ 4
          = ((p.D : ℝ) * (y : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ (4 * (N : ℝ)) ^ 2 := hDy_sq
        _ = 16 * (N : ℝ) ^ 2 := by ring
        _ ≤ 16 * ((p.D : ℝ) / 3) ^ 3 := by linarith
        _ = (16 / 27 : ℝ) * (p.D : ℝ) ^ 3 := by ring
        _ ≤ (p.D : ℝ) ^ 3 := by nlinarith [pow_pos hDpos 3]
    have hy4 : (y : ℝ) ^ 4 ≤ (p.D : ℝ) := by
      nlinarith [pow_pos hDpos 2]
    have hy4_lt : |(y : ℝ)| ^ 4 < (2 * B) ^ 4 := by
      have habs4 : |(y : ℝ)| ^ 4 = (y : ℝ) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      rw [habs4]
      have h2B4 : 2 * B ^ 4 < (2 * B) ^ 4 := by
        have : 0 < B ^ 4 := pow_pos hB 4
        nlinarith
      linarith
    by_contra hge
    have := pow_le_pow_left₀ (by positivity) (not_lt.mp hge) 4
    linarith
  have hy2 : (d.y2 : ℝ) ^ 2 ≤ (p.D : ℝ) / 3 := by
    have : (3 : ℝ) * (d.y2 : ℝ) ^ 2 ≤ (p.D : ℝ) := by exact_mod_cast d.hy2_sq
    linarith
  have hy3 : (d.y3 : ℝ) ^ 2 ≤ (p.D : ℝ) / 3 := by
    have : (3 : ℝ) * (d.y3 : ℝ) ^ 2 ≤ (p.D : ℝ) := by exact_mod_cast d.hy3_sq
    linarith
  have hy4 : (d.y4 : ℝ) ^ 2 ≤ (p.D : ℝ) / 3 := by
    have : (3 : ℝ) * (d.y4 : ℝ) ^ 2 ≤ (p.D : ℝ) := by exact_mod_cast d.hy4_sq
    linarith
  have hv1 : |(d.v1 : ℝ)| < 2 * B := by
    refine h4_bound d.u1 d.v1 (d.y2 * d.y3 * d.y4) d.beta1 d.hbeta1_eq ?_ ?_
    · rw [d.hbeta1_span, map_mul, map_mul, d.hy2_def, d.hy3_def, d.hy4_def]
      rfl
    · push_cast
      calc ((d.y2 : ℝ) * (d.y3 : ℝ) * (d.y4 : ℝ)) ^ 2
          = (d.y2 : ℝ) ^ 2 * (d.y3 : ℝ) ^ 2 * (d.y4 : ℝ) ^ 2 := by ring
        _ ≤ ((p.D : ℝ) / 3) * ((p.D : ℝ) / 3) * ((p.D : ℝ) / 3) := by gcongr
        _ = ((p.D : ℝ) / 3) ^ 3 := by ring
  have hq2 : |(d.q2 : ℝ)| < 2 * B := by
    refine h4_bound d.w2 d.q2 (d.y2 ^ 3) d.alpha2 d.halpha2_eq ?_ ?_
    · rw [d.halpha2_span, map_pow, d.hy2_def]; rfl
    · push_cast
      rw [← pow_mul, show 3 * 2 = 2 * 3 from rfl, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hy2 3
  have hq3 : |(d.q3 : ℝ)| < 2 * B := by
    refine h4_bound d.w3 d.q3 (d.y3 ^ 3) d.alpha3 d.halpha3_eq ?_ ?_
    · rw [d.halpha3_span, map_pow, d.hy3_def]; rfl
    · push_cast
      rw [← pow_mul, show 3 * 2 = 2 * 3 from rfl, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hy3 3
  have hq4 : |(d.q4 : ℝ)| < 2 * B := by
    refine h4_bound d.w4 d.q4 (d.y4 ^ 3) d.alpha4 d.halpha4_eq ?_ ?_
    · rw [d.halpha4_span, map_pow, d.hy4_def]; rfl
    · push_cast
      rw [← pow_mul, show 3 * 2 = 2 * 3 from rfl, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hy4 3
  have hM1 : |(d.M1 : ℝ)| < 16 * B ^ 3 := by
    have hM1_eq : (d.M1 : ℝ) = (d.q2 : ℝ) * (d.q3 : ℝ) * (d.q4 : ℝ) - (d.v1 : ℝ) ^ 3 := by
      unfold Rank2Datum.M1; push_cast; ring
    rw [hM1_eq]
    have htri : |(d.q2 : ℝ) * (d.q3 : ℝ) * (d.q4 : ℝ) - (d.v1 : ℝ) ^ 3| ≤
        |(d.q2 : ℝ)| * |(d.q3 : ℝ)| * |(d.q4 : ℝ)| + |(d.v1 : ℝ)| ^ 3 := by
      calc |(d.q2 : ℝ) * (d.q3 : ℝ) * (d.q4 : ℝ) - (d.v1 : ℝ) ^ 3|
          ≤ |(d.q2 : ℝ) * (d.q3 : ℝ) * (d.q4 : ℝ)| + |(d.v1 : ℝ) ^ 3| := abs_sub _ _
        _ = |(d.q2 : ℝ)| * |(d.q3 : ℝ)| * |(d.q4 : ℝ)| + |(d.v1 : ℝ)| ^ 3 := by
            rw [abs_mul, abs_mul, abs_pow]
    have hprod : |(d.q2 : ℝ)| * |(d.q3 : ℝ)| * |(d.q4 : ℝ)| < (2 * B) * (2 * B) * (2 * B) := by
      have h23 : |(d.q2 : ℝ)| * |(d.q3 : ℝ)| < (2 * B) * (2 * B) :=
        mul_lt_mul'' hq2 hq3 (abs_nonneg _) (abs_nonneg _)
      exact mul_lt_mul'' h23 hq4 (by positivity) (abs_nonneg _)
    have hv3 : |(d.v1 : ℝ)| ^ 3 < (2 * B) ^ 3 :=
      pow_lt_pow_left₀ hv1 (abs_nonneg _) (by norm_num)
    linarith [show (2 * B) * (2 * B) * (2 * B) + (2 * B) ^ 3 = 16 * B ^ 3 by ring]
  exact ⟨hv1, hq2, hq3, hq4, hM1⟩

private lemma factorization_prod_prime_pow {s : Finset ℕ} (hs : ∀ r ∈ s, r.Prime)
    (e : ℕ → ℕ) {p : ℕ} (hp : p.Prime) :
    (∏ r ∈ s, r ^ e r).factorization p = if p ∈ s then e p else 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons r s hrs ih =>
    have hr : r.Prime := hs r (Finset.mem_cons_self r s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_cons_of_mem hq)
    have hprod_ne : (∏ q ∈ s, q ^ e q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hs' q hq).ne_zero
    rw [Finset.prod_cons, Nat.factorization_mul (pow_ne_zero _ hr.ne_zero) hprod_ne,
      Finsupp.add_apply, hr.factorization_pow, Finsupp.single_apply, ih hs']
    by_cases hpr : r = p
    · subst hpr
      simp [hrs]
    · have hpr' : p ≠ r := Ne.symm hpr
      simp [hpr, hpr']

private lemma prime_dvd_prod_prime_pow_iff {s : Finset ℕ} (hs : ∀ r ∈ s, r.Prime)
    (e : ℕ → ℕ) {p : ℕ} (hp : p.Prime) :
    p ∣ ∏ r ∈ s, r ^ e r ↔ p ∈ s ∧ 0 < e p := by
  have hne : (∏ r ∈ s, r ^ e r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hs q hq).ne_zero
  rw [hp.dvd_iff_one_le_factorization hne, factorization_prod_prime_pow hs e hp]
  by_cases h : p ∈ s
  · simp only [h, ↓reduceIte, true_and]; omega
  · simp [h]

private lemma sum_Icc_inv_mul_pred (N : ℕ) :
    ∑ k ∈ Finset.Icc 2 (N + 1), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) =
      1 - 1 / ((N + 1 : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hset : Finset.Icc 2 (N + 1 + 1) = insert (N + 2) (Finset.Icc 2 (N + 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : N + 2 ∉ Finset.Icc 2 (N + 1) := by simp
    rw [hset, Finset.sum_insert hnot, ih]
    have hsub : ((N + 2 : ℕ) : ℝ) - 1 = (N : ℝ) + 1 := by push_cast; ring
    have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
    rw [hsub]
    push_cast
    field_simp
    ring

private lemma sum_inv_mul_pred_le_one (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    ∑ p ∈ s, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
  set N := s.sup id
  have hsub : s ⊆ Finset.Icc 2 (N + 1) := by
    intro p hp
    rw [Finset.mem_Icc]
    refine ⟨hs p hp, ?_⟩
    have hle : p ≤ N := Finset.le_sup (f := id) hp
    omega
  have hnn : ∀ k ∈ Finset.Icc 2 (N + 1), (0 : ℝ) ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
    intro k hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    positivity
  calc ∑ p ∈ s, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ k ∈ Finset.Icc 2 (N + 1), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hnn k hk
    _ = 1 - 1 / ((N + 1 : ℕ) : ℝ) := sum_Icc_inv_mul_pred N
    _ ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
        linarith

private lemma totient_prod_prime_pow_real {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (e : ℕ → ℕ) (he : ∀ p ∈ s, 1 ≤ e p) :
    ((Nat.totient (∏ p ∈ s, p ^ e p) : ℕ) : ℝ) =
      ((∏ p ∈ s, p ^ e p : ℕ) : ℝ) * ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons p s hps ih =>
    have hp : p.Prime := hs p (Finset.mem_cons_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_cons_of_mem hq)
    have he' : ∀ q ∈ s, 1 ≤ e q := fun q hq => he q (Finset.mem_cons_of_mem hq)
    have hep : 1 ≤ e p := he p (Finset.mem_cons_self p s)
    have hcop : Nat.Coprime (p ^ e p) (∏ q ∈ s, q ^ e q) := by
      refine Nat.Coprime.pow_left _ ?_
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      exact hps ((prime_dvd_prod_prime_pow_iff hs' e hp).mp hdvd).1
    rw [Finset.prod_cons, Finset.prod_cons, Nat.totient_mul hcop, Nat.cast_mul, ih hs' he',
      Nat.totient_prime_pow hp (by omega)]
    have hpe : (Nat.cast (p ^ (e p - 1) * (p - 1)) : ℝ) =
        ((p ^ e p : ℕ) : ℝ) * (1 - (p : ℝ)⁻¹) := by
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hp1 : 1 ≤ p := hp.one_le
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hp1, Nat.cast_one]
      have hpow : (p : ℝ) ^ e p = (p : ℝ) ^ (e p - 1) * (p : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hep]
      rw [hpow]
      field_simp
    push_cast
    rw [show ((p : ℝ) ^ (e p - 1) * ((p - 1 : ℕ) : ℝ)) =
        ((p ^ e p : ℕ) : ℝ) * (1 - (p : ℝ)⁻¹) by
      simpa [Nat.cast_mul, Nat.cast_pow] using hpe]
    push_cast
    ring

private lemma div_totient_eq_prod_primeFactors {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / (Nat.totient n : ℝ) =
      ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn.ne'
  have htot : (Nat.totient n : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := totient_prod_prime_pow_real
      (fun p hp => (Nat.mem_primeFactors.mp hp).1)
      n.factorization
      (fun p hp => ((Nat.mem_primeFactors.mp hp).1.dvd_iff_one_le_factorization hn.ne').mp
        (Nat.mem_primeFactors.mp hp).2.1)
    rwa [hfac] at h
  have hprod_ne : (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
    have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [htot, Finset.prod_inv_distrib]
  field_simp

private lemma exp_inv_le_inv_one_sub {p : ℕ} (hp : 2 ≤ p) :
    Real.exp ((p : ℝ)⁻¹) ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpos : 0 < 1 - (p : ℝ)⁻¹ := by
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have h1 : 1 - (p : ℝ)⁻¹ ≤ Real.exp (-(p : ℝ)⁻¹) := by
    have := Real.add_one_le_exp (-(p : ℝ)⁻¹)
    linarith
  calc Real.exp ((p : ℝ)⁻¹)
      = (Real.exp (-(p : ℝ)⁻¹))⁻¹ := by rw [Real.exp_neg, inv_inv]
    _ ≤ (1 - (p : ℝ)⁻¹)⁻¹ := inv_anti₀ hpos h1

private lemma inv_one_sub_mul_exp_neg_le {p : ℕ} (hp : 2 ≤ p) :
    (1 - (p : ℝ)⁻¹)⁻¹ * Real.exp (-(p : ℝ)⁻¹) ≤
      Real.exp (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have heq : (1 - (p : ℝ)⁻¹)⁻¹ = 1 / ((p : ℝ) - 1) + 1 := by
    field_simp
    ring
  have h1 : (1 - (p : ℝ)⁻¹)⁻¹ ≤ Real.exp (1 / ((p : ℝ) - 1)) := by
    rw [heq]
    exact Real.add_one_le_exp _
  calc (1 - (p : ℝ)⁻¹)⁻¹ * Real.exp (-(p : ℝ)⁻¹)
      ≤ Real.exp (1 / ((p : ℝ) - 1)) * Real.exp (-(p : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    _ = Real.exp (1 / ((p : ℝ) - 1) + -(p : ℝ)⁻¹) := (Real.exp_add _ _).symm
    _ = Real.exp (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        congr 1
        field_simp
        ring

private lemma rpow_ge_one_add_of_thresholdB1 {B r : ℝ} (hB : thresholdB1 ≤ B) (hr : 0 ≤ r) :
    1 + r * (2 : ℝ) ^ (100 : ℕ) ≤ B ^ r := by
  have hBpos : 0 < B := lt_of_lt_of_le thresholdB1_pos hB
  have hlog : (2 : ℝ) ^ (100 : ℕ) ≤ Real.log B := by
    rwa [Real.le_log_iff_exp_le hBpos]
  rw [Real.rpow_def_of_pos hBpos]
  have h1 := Real.add_one_le_exp (Real.log B * r)
  have h2 : (2 : ℝ) ^ (100 : ℕ) * r ≤ Real.log B * r :=
    mul_le_mul_of_nonneg_right hlog hr
  linarith

private def shiuCubicPrimeVal (m : ℤ) (p : ℕ) : ℝ :=
  if p.Prime ∧ 7 ≤ p ∧ p % 3 = 1 then 1 + cubicTrace p m else 1

private def shiuCubicFn (m : ℤ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    ∏ p ∈ n.primeFactors, if n.factorization p = 1 then shiuCubicPrimeVal m p else 1

private lemma shiuCubicFn_prime (m : ℤ) {p : ℕ} (hp : p.Prime) :
    shiuCubicFn m p =
      1 + if 7 ≤ p ∧ p % 3 = 1 then cubicTrace p m else 0 := by
  unfold shiuCubicFn shiuCubicPrimeVal
  rw [if_neg hp.ne_zero, hp.primeFactors, Finset.prod_singleton, hp.factorization_self,
    if_pos rfl]
  by_cases h : 7 ≤ p ∧ p % 3 = 1
  · simp [hp, h]
  · simp [hp, h]

private lemma isShiuMult_shiuCubicFn (m : ℤ) : IsShiuMult (shiuCubicFn m) where
  nonneg n := by
    unfold shiuCubicFn
    split_ifs with hn
    · exact le_rfl
    · refine Finset.prod_nonneg fun p _ => ?_
      split_ifs
      · unfold shiuCubicPrimeVal
        split_ifs with h
        · have := ((cubic_trace_props h.1 h.2.2).2.1 m).2.2.2
          linarith
        · norm_num
      · norm_num
  map_one := by simp [shiuCubicFn]
  map_mul_of_coprime {a b} hab := by
    by_cases ha : a = 0
    · simp [shiuCubicFn, ha]
    · by_cases hb : b = 0
      · simp [shiuCubicFn, hb]
      · unfold shiuCubicFn
        rw [if_neg (mul_ne_zero ha hb), if_neg ha, if_neg hb,
          Nat.primeFactors_mul ha hb, Finset.prod_union hab.disjoint_primeFactors]
        congr 1
        · refine Finset.prod_congr rfl fun p hp => ?_
          have hnot : p ∉ b.primeFactors := Finset.disjoint_left.mp hab.disjoint_primeFactors hp
          have hbf : b.factorization p = 0 := by
            by_contra h0
            exact hnot (by simpa using Finsupp.mem_support_iff.mpr h0)
          rw [Nat.factorization_mul ha hb, Finsupp.add_apply, hbf, add_zero]
        · refine Finset.prod_congr rfl fun p hp => ?_
          have hnot : p ∉ a.primeFactors := Finset.disjoint_right.mp hab.disjoint_primeFactors hp
          have haf : a.factorization p = 0 := by
            by_contra h0
            exact hnot (by simpa using Finsupp.mem_support_iff.mpr h0)
          rw [Nat.factorization_mul ha hb, Finsupp.add_apply, haf, zero_add]
  prime_le_three {p} hp := by
    rw [shiuCubicFn_prime m hp]
    split_ifs with h
    · have hle : |cubicTrace p m| ≤ 2 := ((cubic_trace_props hp h.2).2.1 m).2.2.1
      linarith [(abs_le.mp hle).2]
    · norm_num
  prime_pow_eq_one {p ℓ} hp hℓ := by
    unfold shiuCubicFn
    have hℓ0 : ℓ ≠ 0 := by omega
    rw [if_neg (pow_ne_zero _ hp.ne_zero), Nat.primeFactors_pow p hℓ0, hp.primeFactors,
      Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same, if_neg (by omega)]

private lemma seven_le_of_prime_mod_three_eq_one {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    7 ≤ p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hne4 : p ≠ 4 := fun h => by subst h; norm_num at hp
  omega

private lemma rho3Count_eq_shiuCubicFn {n : ℕ} {m : ℤ} (hn0 : n ≠ 0) (hsq : Squarefree n)
    (hcop : ∀ p ∈ n.primeFactors, ¬ ((p : ℤ) ∣ m)) :
    (rho3Count n m : ℝ) = shiuCubicFn m n := by
  unfold rho3Count shiuCubicFn
  rw [if_neg hn0, Nat.cast_prod]
  have hsq1 : ∀ p ∈ n.primeFactors, n.factorization p = 1 := by
    intro p hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hpr, hdvd, _⟩
    have hge : 1 ≤ n.factorization p := (hpr.dvd_iff_one_le_factorization hn0).mp hdvd
    have hle : n.factorization p ≤ 1 := by
      by_contra hgt
      have h2 : p * p ∣ n := by
        rw [← sq]
        exact (Nat.pow_dvd_pow p (by omega : 2 ≤ n.factorization p)).trans (Nat.ordProj_dvd n p)
      exact hpr.ne_one (Nat.isUnit_iff.mp (hsq p h2))
    omega
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr : p.Prime := (Nat.mem_primeFactors.mp hp).1
  rw [if_pos (hsq1 p hp)]
  unfold shiuCubicPrimeVal
  by_cases hp3 : p % 3 = 1
  · have hp7 : 7 ≤ p := seven_le_of_prime_mod_three_eq_one hpr hp3
    rw [if_pos hp3, if_pos ⟨hpr, hp7, hp3⟩]
    unfold rho3PrimeCount
    exact (cubic_trace_props hpr hp3).2.2.2 m (hcop p hp)
  · rw [if_neg hp3, if_neg (fun h => hp3 h.2.2)]

private lemma abs_sum_Icc_sub_Icc_le {a b : ℕ} (ha : 7 ≤ a) (hb : 7 ≤ b)
    (P : ℕ → Prop) [DecidablePred P] (g : ℕ → ℝ) :
    |(∑ p ∈ (Finset.Icc 7 a).filter P, g p) - (∑ p ∈ (Finset.Icc 7 b).filter P, g p)| ≤
      ∑ p ∈ (Finset.Ioc (min a b) (max a b)).filter P, |g p| := by
  have hsplit : ∀ {u v : ℕ}, 7 ≤ u → u ≤ v →
      (∑ p ∈ (Finset.Icc 7 v).filter P, g p) - (∑ p ∈ (Finset.Icc 7 u).filter P, g p) =
        ∑ p ∈ (Finset.Ioc u v).filter P, g p := by
    intro u v hu huv
    have hunion : (Finset.Icc 7 v).filter P =
        (Finset.Icc 7 u).filter P ∪ (Finset.Ioc u v).filter P := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hP⟩
        by_cases hpu : p ≤ u
        · exact Or.inl ⟨⟨h1, hpu⟩, hP⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hP⟩
      · rintro (⟨⟨h1, h2⟩, hP⟩ | ⟨⟨h1, h2⟩, hP⟩)
        · exact ⟨⟨h1, by omega⟩, hP⟩
        · exact ⟨⟨by omega, h2⟩, hP⟩
    have hdisj : Disjoint ((Finset.Icc 7 u).filter P) ((Finset.Ioc u v).filter P) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
      omega
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab, ← neg_sub, abs_neg, hsplit ha hab]
    exact Finset.abs_sum_le_sum_abs _ _
  · rw [min_eq_right hba, max_eq_left hba, hsplit hb hba]
    exact Finset.abs_sum_le_sum_abs _ _

private lemma shiuEulerExp_factor_bound {C_mert B x' z : ℝ} {q Mbad g0 : ℕ} {m : ℤ}
    (hCmert_spec : ∀ y w : ℝ, 2 ≤ y → y ≤ w →
      ∑ p ∈ (Finset.Icc (Nat.ceil y) (Nat.floor w)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        Real.log (Real.log w / Real.log y) + C_mert)
    (hB : thresholdB1 ≤ B)
    (hMbad : 0 < Mbad) (hg0 : 0 < g0) (hcop_g0 : Nat.Coprime g0 Mbad)
    (hq_pos : 1 ≤ q)
    (hz_lo : B ^ (9 / 100 : ℝ) < z) (hz_hi : z < B ^ (7 / 20 : ℝ)) (hzx : z ≤ x')
    (hq_hi : (q : ℝ) < B ^ (203 / 100 : ℝ))
    (hq_supp : ∀ p : ℕ, p.Prime → p ∣ q → ¬ ((p : ℤ) ∣ m) → p ∣ Mbad * g0) :
    ((q : ℝ) / (Nat.totient q : ℝ)) *
        (shiuEulerExp (shiuCubicFn m) z q / Real.log x') ≤
      (Real.exp 4 * (Real.exp 1 * (2 : ℝ) ^ (22 : ℕ)) *
        Real.exp (2 * (Real.log 7 + C_mert))) *
        ((Mbad : ℝ) / (Nat.totient Mbad : ℝ)) *
        ((g0 : ℝ) / (Nat.totient g0 : ℝ)) *
        Real.exp (cubicCharSum B m) := by
  have hB1 : 1 < B := lt_of_lt_of_le one_lt_thresholdB1 hB
  have hBpos : 0 < B := by linarith
  have hB05_ge7 : (7 : ℝ) ≤ B ^ (1 / 20 : ℝ) := by
    have := rpow_ge_one_add_of_thresholdB1 hB (by norm_num : (0 : ℝ) ≤ 1 / 20)
    linarith [show (7 : ℝ) ≤ 1 + (1 / 20 : ℝ) * (2 : ℝ) ^ (100 : ℕ) by norm_num]
  have hB05_lt_z : B ^ (1 / 20 : ℝ) < z :=
    lt_trans (Real.rpow_lt_rpow_of_exponent_lt hB1 (by norm_num)) hz_lo
  have hB05_le_10 : B ^ (1 / 20 : ℝ) ≤ B ^ (1 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hB1.le (by norm_num)
  have hB10_le_35 : B ^ (1 / 10 : ℝ) ≤ B ^ (7 / 20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hB1.le (by norm_num)
  have hz_gt7 : 7 < z := lt_of_le_of_lt hB05_ge7 hB05_lt_z
  have hz_pos : 0 < z := by linarith
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hlogx_pos : 0 < Real.log x' := lt_of_lt_of_le hlogz_pos (Real.log_le_log hz_pos hzx)
  set Pz : Finset ℕ := (Finset.Iic (Nat.floor z)).filter Nat.Prime
  set Sz : ℝ :=
    ∑ p ∈ (Finset.Icc 7 (Nat.floor z)).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1),
      cubicTrace p m / (p : ℝ)
  set E_inv_all : ℝ := ∑ p ∈ Pz, (1 : ℝ) / (p : ℝ)
  set E_inv_q : ℝ := ∑ p ∈ Pz.filter (fun p : ℕ => p ∣ q), (1 : ℝ) / (p : ℝ)
  set E_tr_q : ℝ := ∑ p ∈ Pz.filter (fun p : ℕ => p ∣ q),
    if 7 ≤ p ∧ p % 3 = 1 then cubicTrace p m / (p : ℝ) else 0
  have hexp_eq :
      shiuEulerExp (shiuCubicFn m) z q =
        Real.exp E_inv_all * Real.exp (-E_inv_q) * Real.exp (Sz - cubicCharSum B m) *
          Real.exp (-E_tr_q) * Real.exp (cubicCharSum B m) := by
    unfold shiuEulerExp
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have hset : (Finset.range (Nat.floor z + 1)).filter (fun p : ℕ => p.Prime ∧ ¬ (p ∣ q)) =
        Pz.filter (fun p : ℕ => ¬ (p ∣ q)) := by
      ext p
      simp only [Pz, Finset.mem_filter, Finset.mem_range, Finset.mem_Iic, Nat.lt_succ_iff,
        and_assoc]
    rw [hset]
    have hsum1 :
        ∑ p ∈ Pz.filter (fun p : ℕ => ¬ (p ∣ q)), shiuCubicFn m p / (p : ℝ) =
          (∑ p ∈ Pz.filter (fun p : ℕ => ¬ (p ∣ q)), (1 : ℝ) / (p : ℝ)) +
          (∑ p ∈ Pz.filter (fun p : ℕ => ¬ (p ∣ q)),
            if 7 ≤ p ∧ p % 3 = 1 then cubicTrace p m / (p : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      rw [shiuCubicFn_prime m hpr, add_div]
      split_ifs <;> simp
    have hpart1 := Finset.sum_filter_add_sum_filter_not Pz (fun p : ℕ => p ∣ q)
      (fun p => (1 : ℝ) / (p : ℝ))
    have hpart2 := Finset.sum_filter_add_sum_filter_not Pz (fun p : ℕ => p ∣ q)
      (fun p => if 7 ≤ p ∧ p % 3 = 1 then cubicTrace p m / (p : ℝ) else 0)
    have hSz_eq :
        ∑ p ∈ Pz, (if 7 ≤ p ∧ p % 3 = 1 then cubicTrace p m / (p : ℝ) else 0) = Sz := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p
      simp only [Pz, Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc]
      tauto
    rw [hsum1]
    linarith [hpart1, hpart2, hSz_eq]
  have hT1 : Real.exp E_inv_all / Real.log x' ≤ Real.exp 4 := by
    have hm := sum_inv_prime_explicit.2 z (by linarith)
    have h1 : Real.exp E_inv_all ≤ Real.exp 4 * Real.log z := by
      calc Real.exp E_inv_all
          ≤ Real.exp (Real.log (Real.log z) + 4) := Real.exp_le_exp.mpr hm
        _ = Real.log z * Real.exp 4 := by rw [Real.exp_add, Real.exp_log hlogz_pos]
        _ = Real.exp 4 * Real.log z := mul_comm _ _
    have h2 : Real.log z ≤ Real.log x' := Real.log_le_log hz_pos hzx
    rw [div_le_iff₀ hlogx_pos]
    nlinarith [Real.exp_pos 4]
  have hT2 : ((q : ℝ) / (Nat.totient q : ℝ)) * Real.exp (-E_inv_q) ≤
      Real.exp 1 * (2 : ℝ) ^ (22 : ℕ) := by
    rw [div_totient_eq_prod_primeFactors (by omega : 0 < q)]
    set Qle := q.primeFactors.filter (fun p : ℕ => p ≤ Nat.floor z)
    set Qgt := q.primeFactors.filter (fun p : ℕ => ¬ (p ≤ Nat.floor z))
    have hQle_eq : Pz.filter (fun p : ℕ => p ∣ q) = Qle := by
      ext p
      simp only [Pz, Qle, Finset.mem_filter, Finset.mem_Iic, Nat.mem_primeFactors]
      refine ⟨fun ⟨⟨hle, hp⟩, hdvd⟩ => ⟨⟨hp, hdvd, by omega⟩, hle⟩,
        fun ⟨⟨hp, hdvd, _⟩, hle⟩ => ⟨⟨hle, hp⟩, hdvd⟩⟩
    have hsplit_q :
        ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ =
          (∏ p ∈ Qle, (1 - (p : ℝ)⁻¹)⁻¹) * (∏ p ∈ Qgt, (1 - (p : ℝ)⁻¹)⁻¹) :=
      (Finset.prod_filter_mul_prod_filter_not q.primeFactors
        (fun p : ℕ => p ≤ Nat.floor z) _).symm
    have hexp_le : Real.exp (-E_inv_q) = ∏ p ∈ Qle, Real.exp (-(p : ℝ)⁻¹) := by
      rw [← Real.exp_sum]
      congr 1
      change -(∑ p ∈ Pz.filter (fun p : ℕ => p ∣ q), (1 : ℝ) / (p : ℝ)) = _
      rw [hQle_eq, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => by rw [one_div]
    have hsmall :
        (∏ p ∈ Qle, (1 - (p : ℝ)⁻¹)⁻¹) * (∏ p ∈ Qle, Real.exp (-(p : ℝ)⁻¹)) ≤ Real.exp 1 := by
      rw [← Finset.prod_mul_distrib]
      calc ∏ p ∈ Qle, (1 - (p : ℝ)⁻¹)⁻¹ * Real.exp (-(p : ℝ)⁻¹)
          ≤ ∏ p ∈ Qle, Real.exp (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
            refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
            · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
                exact_mod_cast (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.two_le
              have : 0 ≤ 1 - (p : ℝ)⁻¹ := by
                have := inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ p)
                linarith
              positivity
            · exact inv_one_sub_mul_exp_neg_le
                (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.two_le
        _ = Real.exp (∑ p ∈ Qle, 1 / ((p : ℝ) * ((p : ℝ) - 1))) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp 1 := Real.exp_le_exp.mpr
            (sum_inv_mul_pred_le_one Qle fun p hp =>
              (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.two_le)
    have hcard_le : Qgt.card ≤ 22 := by
      have hprod_dvd : (∏ p ∈ Qgt, p) ∣ q :=
        (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
          (Nat.prod_primeFactors_dvd q)
      have hprod_le : (∏ p ∈ Qgt, (p : ℝ)) ≤ (q : ℝ) := by
        rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd (by omega) hprod_dvd
      have hz_pow : z ^ Qgt.card ≤ ∏ p ∈ Qgt, (p : ℝ) := by
        rw [← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun _ _ => hz_pos.le) fun p hp => ?_
        have hlt : Nat.floor z < p := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
        exact (Nat.lt_of_floor_lt hlt).le
      have hB_pow : B ^ ((9 / 100 : ℝ) * (Qgt.card : ℝ)) < B ^ (203 / 100 : ℝ) := by
        calc B ^ ((9 / 100 : ℝ) * (Qgt.card : ℝ))
            = (B ^ (9 / 100 : ℝ)) ^ (Qgt.card : ℝ) := Real.rpow_mul hBpos.le _ _
          _ = (B ^ (9 / 100 : ℝ)) ^ Qgt.card := Real.rpow_natCast _ _
          _ ≤ z ^ Qgt.card := pow_le_pow_left₀ (by positivity) hz_lo.le _
          _ ≤ ∏ p ∈ Qgt, (p : ℝ) := hz_pow
          _ ≤ (q : ℝ) := hprod_le
          _ < B ^ (203 / 100 : ℝ) := hq_hi
      have hexp_lt : (9 / 100 : ℝ) * (Qgt.card : ℝ) < 203 / 100 :=
        (Real.rpow_lt_rpow_left_iff hB1).mp hB_pow
      have hlt23 : (Qgt.card : ℝ) < 23 := by linarith
      have : Qgt.card < 23 := by exact_mod_cast hlt23
      omega
    have hlarge : ∏ p ∈ Qgt, (1 - (p : ℝ)⁻¹)⁻¹ ≤ (2 : ℝ) ^ (22 : ℕ) := by
      calc ∏ p ∈ Qgt, (1 - (p : ℝ)⁻¹)⁻¹
          ≤ ∏ _p ∈ Qgt, (2 : ℝ) := by
            refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
            · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
                exact_mod_cast (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.two_le
              have : 0 ≤ 1 - (p : ℝ)⁻¹ := by
                have := inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ p)
                linarith
              positivity
            · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
                exact_mod_cast (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.two_le
              have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
                rw [one_div]
                exact inv_anti₀ (by norm_num) hp2
              have hhalf : (1 / 2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by linarith
              calc (1 - (p : ℝ)⁻¹)⁻¹ ≤ ((1 / 2 : ℝ))⁻¹ := inv_anti₀ (by norm_num) hhalf
                _ = 2 := by norm_num
        _ = (2 : ℝ) ^ Qgt.card := Finset.prod_const _
        _ ≤ (2 : ℝ) ^ (22 : ℕ) := pow_le_pow_right₀ (by norm_num) hcard_le
    rw [hsplit_q, hexp_le]
    have hrearr :
        (∏ p ∈ Qle, (1 - (p : ℝ)⁻¹)⁻¹) * (∏ p ∈ Qgt, (1 - (p : ℝ)⁻¹)⁻¹) *
          (∏ p ∈ Qle, Real.exp (-(p : ℝ)⁻¹)) =
        ((∏ p ∈ Qle, (1 - (p : ℝ)⁻¹)⁻¹) * (∏ p ∈ Qle, Real.exp (-(p : ℝ)⁻¹))) *
          (∏ p ∈ Qgt, (1 - (p : ℝ)⁻¹)⁻¹) := by ring
    rw [hrearr]
    refine mul_le_mul hsmall hlarge (Finset.prod_nonneg fun p hp => ?_) (Real.exp_nonneg _)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.two_le
    have := inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ p)
    have : 0 ≤ 1 - (p : ℝ)⁻¹ := by linarith
    positivity
  have hT3 : Real.exp (Sz - cubicCharSum B m) ≤ Real.exp (2 * (Real.log 7 + C_mert)) := by
    refine Real.exp_le_exp.mpr ?_
    set u := Nat.floor z
    set v := Nat.floor (B ^ (1 / 10 : ℝ))
    have hu7 : 7 ≤ u := Nat.le_floor (show ((7 : ℕ) : ℝ) ≤ z by push_cast; linarith)
    have hv7 : 7 ≤ v :=
      Nat.le_floor (show ((7 : ℕ) : ℝ) ≤ B ^ (1 / 10 : ℝ) by push_cast; linarith)
    have hdiff : |Sz - cubicCharSum B m| ≤
        ∑ p ∈ (Finset.Ioc (min u v) (max u v)).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1),
          |cubicTrace p m / (p : ℝ)| :=
      abs_sum_Icc_sub_Icc_le hu7 hv7 _ _
    have hsub :
        (Finset.Ioc (min u v) (max u v)).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1) ⊆
          (Finset.Icc (Nat.ceil (B ^ (1 / 20 : ℝ))) (Nat.floor (B ^ (7 / 20 : ℝ)))).filter
            Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
      rcases hp with ⟨⟨hlo, hhi⟩, hpr, _⟩
      refine ⟨⟨Nat.ceil_le.mpr ?_, ?_⟩, hpr⟩
      · rcases min_lt_iff.mp hlo with hlt | hlt
        · exact le_trans hB05_lt_z.le (Nat.lt_of_floor_lt hlt).le
        · exact le_trans hB05_le_10 (Nat.lt_of_floor_lt hlt).le
      · exact hhi.trans (max_le (Nat.floor_mono hz_hi.le) (Nat.floor_mono hB10_le_35))
    have h2sum :
        ∑ p ∈ (Finset.Ioc (min u v) (max u v)).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1),
          |cubicTrace p m / (p : ℝ)| ≤
        2 * ∑ p ∈ (Finset.Icc (Nat.ceil (B ^ (1 / 20 : ℝ))) (Nat.floor (B ^ (7 / 20 : ℝ)))).filter
          Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      calc ∑ p ∈ (Finset.Ioc (min u v) (max u v)).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1),
              |cubicTrace p m / (p : ℝ)|
          ≤ ∑ p ∈ (Finset.Ioc (min u v) (max u v)).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1),
              2 * ((1 : ℝ) / (p : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rcases (Finset.mem_filter.mp hp).2 with ⟨hpr, hp3⟩
            have htr : |cubicTrace p m| ≤ 2 := ((cubic_trace_props hpr hp3).2.1 m).2.2.1
            rw [abs_div, Nat.abs_cast]
            have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
            calc |cubicTrace p m| / (p : ℝ) ≤ 2 / (p : ℝ) := div_le_div_of_nonneg_right htr hp0
              _ = 2 * ((1 : ℝ) / (p : ℝ)) := by ring
        _ = 2 * ∑ p ∈ (Finset.Ioc (min u v) (max u v)).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1),
              (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * ∑ p ∈ (Finset.Icc (Nat.ceil (B ^ (1 / 20 : ℝ)))
              (Nat.floor (B ^ (7 / 20 : ℝ)))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
    have hmert := hCmert_spec (B ^ (1 / 20 : ℝ)) (B ^ (7 / 20 : ℝ))
      (by linarith) (le_trans hB05_le_10 hB10_le_35)
    have hratio : Real.log (B ^ (7 / 20 : ℝ)) / Real.log (B ^ (1 / 20 : ℝ)) = 7 := by
      rw [Real.log_rpow hBpos, Real.log_rpow hBpos]
      have hlogB : Real.log B ≠ 0 := (Real.log_pos hB1).ne'
      field_simp
    rw [hratio] at hmert
    linarith [le_abs_self (Sz - cubicCharSum B m)]
  have hT4 : Real.exp (-E_tr_q) ≤
      ((Mbad : ℝ) / (Nat.totient Mbad : ℝ)) * ((g0 : ℝ) / (Nat.totient g0 : ℝ)) := by
    have hsum_le : -E_tr_q ≤ ∑ p ∈ (Mbad * g0).primeFactors, (1 : ℝ) / (p : ℝ) := by
      have hneg : -E_tr_q = ∑ p ∈ Pz.filter (fun p : ℕ => p ∣ q),
          if 7 ≤ p ∧ p % 3 = 1 then (-cubicTrace p m) / (p : ℝ) else 0 := by
        change -(∑ p ∈ Pz.filter (fun p : ℕ => p ∣ q), _) = _
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs <;> simp [neg_div]
      rw [hneg]
      set R' : Finset ℕ := (Pz.filter (fun p : ℕ => p ∣ q)).filter
        (fun p : ℕ => 7 ≤ p ∧ p % 3 = 1 ∧ ¬ ((p : ℤ) ∣ m))
      have h1 : ∑ p ∈ Pz.filter (fun p : ℕ => p ∣ q),
            (if 7 ≤ p ∧ p % 3 = 1 then (-cubicTrace p m) / (p : ℝ) else 0) =
          ∑ p ∈ R', (-cubicTrace p m) / (p : ℝ) := by
        rw [show ∑ p ∈ R', (-cubicTrace p m) / (p : ℝ) =
            ∑ p ∈ Pz.filter (fun p : ℕ => p ∣ q),
              if 7 ≤ p ∧ p % 3 = 1 ∧ ¬ ((p : ℤ) ∣ m) then (-cubicTrace p m) / (p : ℝ) else 0 from
          Finset.sum_filter _ _]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        by_cases h73 : 7 ≤ p ∧ p % 3 = 1
        · by_cases hdm : (p : ℤ) ∣ m
          · have h0 : cubicTrace p m = 0 := ((cubic_trace_props hpr h73.2).2.2.1 m).mpr hdm
            simp [h73, hdm, h0]
          · simp [h73, hdm]
        · have : ¬ (7 ≤ p ∧ p % 3 = 1 ∧ ¬ ((p : ℤ) ∣ m)) := fun h => h73 ⟨h.1, h.2.1⟩
          rw [if_neg h73, if_neg this]
      rw [h1]
      have hsub : R' ⊆ (Mbad * g0).primeFactors := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpq, _, _, hndm⟩
        rcases Finset.mem_filter.mp hpq with ⟨hpz, hdq⟩
        have hpr : p.Prime := (Finset.mem_filter.mp hpz).2
        rw [Nat.mem_primeFactors]
        exact ⟨hpr, hq_supp p hpr hdq hndm, (Nat.mul_pos hMbad hg0).ne'⟩
      calc ∑ p ∈ R', (-cubicTrace p m) / (p : ℝ)
          ≤ ∑ p ∈ R', (1 : ℝ) / (p : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rcases Finset.mem_filter.mp hp with ⟨hpq, _, hp3, _⟩
            have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hpq).1).2
            have hle1 : -cubicTrace p m ≤ 1 := ((cubic_trace_props hpr hp3).2.1 m).2.2.2
            exact div_le_div_of_nonneg_right hle1 (Nat.cast_nonneg p)
        _ ≤ ∑ p ∈ (Mbad * g0).primeFactors, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    calc Real.exp (-E_tr_q)
        ≤ Real.exp (∑ p ∈ (Mbad * g0).primeFactors, (1 : ℝ) / (p : ℝ)) :=
          Real.exp_le_exp.mpr hsum_le
      _ = ∏ p ∈ (Mbad * g0).primeFactors, Real.exp ((p : ℝ)⁻¹) := by
          rw [Real.exp_sum]
          refine Finset.prod_congr rfl fun p _ => by rw [one_div]
      _ ≤ ∏ p ∈ (Mbad * g0).primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ :=
          Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _)
            (fun p hp => exp_inv_le_inv_one_sub (Nat.mem_primeFactors.mp hp).1.two_le)
      _ = ((Mbad * g0 : ℕ) : ℝ) / (Nat.totient (Mbad * g0) : ℝ) :=
          (div_totient_eq_prod_primeFactors (Nat.mul_pos hMbad hg0)).symm
      _ = ((Mbad : ℝ) / (Nat.totient Mbad : ℝ)) * ((g0 : ℝ) / (Nat.totient g0 : ℝ)) := by
          rw [Nat.totient_mul hcop_g0.symm, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]
  rw [hexp_eq]
  have hre :
      ((q : ℝ) / (Nat.totient q : ℝ)) *
        (Real.exp E_inv_all * Real.exp (-E_inv_q) * Real.exp (Sz - cubicCharSum B m) *
          Real.exp (-E_tr_q) * Real.exp (cubicCharSum B m) / Real.log x') =
      (Real.exp E_inv_all / Real.log x') *
        (((q : ℝ) / (Nat.totient q : ℝ)) * Real.exp (-E_inv_q)) *
        Real.exp (Sz - cubicCharSum B m) *
        Real.exp (-E_tr_q) *
        Real.exp (cubicCharSum B m) := by ring
  rw [hre]
  have h12 :
      (Real.exp E_inv_all / Real.log x') *
        (((q : ℝ) / (Nat.totient q : ℝ)) * Real.exp (-E_inv_q)) ≤
      Real.exp 4 * (Real.exp 1 * (2 : ℝ) ^ (22 : ℕ)) :=
    mul_le_mul hT1 hT2 (by positivity) (by positivity)
  have h123 :
      (Real.exp E_inv_all / Real.log x') *
        (((q : ℝ) / (Nat.totient q : ℝ)) * Real.exp (-E_inv_q)) *
        Real.exp (Sz - cubicCharSum B m) ≤
      Real.exp 4 * (Real.exp 1 * (2 : ℝ) ^ (22 : ℕ)) *
        Real.exp (2 * (Real.log 7 + C_mert)) :=
    mul_le_mul h12 hT3 (by positivity) (by positivity)
  have h1234 :
      (Real.exp E_inv_all / Real.log x') *
        (((q : ℝ) / (Nat.totient q : ℝ)) * Real.exp (-E_inv_q)) *
        Real.exp (Sz - cubicCharSum B m) *
        Real.exp (-E_tr_q) ≤
      (Real.exp 4 * (Real.exp 1 * (2 : ℝ) ^ (22 : ℕ)) *
        Real.exp (2 * (Real.log 7 + C_mert))) *
        (((Mbad : ℝ) / (Nat.totient Mbad : ℝ)) * ((g0 : ℝ) / (Nat.totient g0 : ℝ))) :=
    mul_le_mul h123 hT4 (by positivity) (by positivity)
  have h12345 := mul_le_mul_of_nonneg_right h1234 (Real.exp_nonneg (cubicCharSum B m))
  linarith [show
    (Real.exp 4 * (Real.exp 1 * (2 : ℝ) ^ (22 : ℕ)) *
      Real.exp (2 * (Real.log 7 + C_mert))) *
      (((Mbad : ℝ) / (Nat.totient Mbad : ℝ)) * ((g0 : ℝ) / (Nat.totient g0 : ℝ))) *
      Real.exp (cubicCharSum B m) =
    (Real.exp 4 * (Real.exp 1 * (2 : ℝ) ^ (22 : ℕ)) *
      Real.exp (2 * (Real.log 7 + C_mert))) *
      ((Mbad : ℝ) / (Nat.totient Mbad : ℝ)) *
      ((g0 : ℝ) / (Nat.totient g0 : ℝ)) *
      Real.exp (cubicCharSum B m) by ring]

set_option maxRecDepth 4096 in
private lemma shiu_param_bounds {B M_min bM Mbad B4 d4 qr nmin L y'' x' q2a q3a : ℝ}
    (hB : thresholdB1 ≤ B)
    (hMbad_ge1 : 1 ≤ Mbad) (hMbad_le : Mbad ≤ B ^ (1 / 1000000 : ℝ))
    (_hB4_nn : 0 ≤ B4) (hB4_le : B4 ≤ Mbad)
    (hd4_nn : 0 ≤ d4) (hd4_le : d4 ≤ B ^ (2 / 100 : ℝ))
    (hmin_gt : B ^ (294 / 100 : ℝ) < M_min) (hmin_le : M_min ≤ bM)
    (hbM_lt : bM < 16 * B ^ 3)
    (hnmin_ge1 : 1 ≤ nmin) (hnmin_lt : nmin < 2 * bM / Mbad)
    (hq_ge1 : 1 ≤ qr) (hq_le_prod : qr ≤ B4 * d4 * q2a * q3a)
    (hq2_nn : 0 ≤ q2a) (hq2_lt : q2a < 2 * B)
    (hq3_nn : 0 ≤ q3a) (hq3_lt : q3a < 2 * B)
    (hL : L = 4 * M_min / Mbad) (hy : y'' = L + 1) (hx : x' = nmin - 1 / 2 + y'') :
    y'' ≤ 5 * M_min / Mbad ∧
    2 ≤ y'' ∧
    y'' ≤ x' ∧
    Real.exp ((2 : ℝ) ^ (95 : ℕ)) ≤ x' ∧
    x' ^ (1 / 2 : ℝ) ≤ y'' ∧
    qr < B ^ (203 / 100 : ℝ) ∧
    qr ≤ y'' ^ (3 / 4 : ℝ) ∧
    B ^ (9 / 100 : ℝ) < (y'' / qr) ^ (1 / 10 : ℝ) ∧
    (y'' / qr) ^ (1 / 10 : ℝ) < B ^ (7 / 20 : ℝ) ∧
    (y'' / qr) ^ (1 / 10 : ℝ) ≤ x' ∧
    0 < Real.log x' := by
  have hB1 : 1 < B := lt_of_lt_of_le one_lt_thresholdB1 hB
  have hBpos : 0 < B := by linarith
  have hB_pow_big : ∀ r : ℝ, 1 / 1000 ≤ r → (1000 : ℝ) < B ^ r := by
    intro r hr
    have h1 := rpow_ge_one_add_of_thresholdB1 hB (by linarith)
    have h2 : (1 / 1000 : ℝ) * (2 : ℝ) ^ (100 : ℕ) ≤ r * (2 : ℝ) ^ (100 : ℕ) := by gcongr
    have h3 : (1000 : ℝ) < 1 + (1 / 1000 : ℝ) * (2 : ℝ) ^ (100 : ℕ) := by norm_num
    linarith
  have hL_gt : 4 * B ^ (293 / 100 : ℝ) < L := by
    have hdiv : B ^ (294 / 100 : ℝ) / B ^ (1 / 1000000 : ℝ) =
        B ^ ((294 / 100 : ℝ) - 1 / 1000000) := (Real.rpow_sub hBpos _ _).symm
    have hpow_le : B ^ (293 / 100 : ℝ) ≤ B ^ ((294 / 100 : ℝ) - 1 / 1000000) :=
      Real.rpow_le_rpow_of_exponent_le hB1.le (by norm_num)
    have hfrac : B ^ (294 / 100 : ℝ) / B ^ (1 / 1000000 : ℝ) < M_min / Mbad := by
      calc B ^ (294 / 100 : ℝ) / B ^ (1 / 1000000 : ℝ)
          ≤ B ^ (294 / 100 : ℝ) / Mbad :=
            div_le_div_of_nonneg_left (by positivity) (by linarith) hMbad_le
        _ < M_min / Mbad := div_lt_div_of_pos_right hmin_gt (by linarith)
    rw [hL, mul_div_assoc]
    linarith
  have hy_gt_B293 : B ^ (293 / 100 : ℝ) < y'' := by
    have : 0 < B ^ (293 / 100 : ℝ) := by positivity
    linarith
  have hy_le_5 : y'' ≤ 5 * M_min / Mbad := by
    have hB293_gt1 : (1 : ℝ) < B ^ (293 / 100 : ℝ) :=
      lt_trans (by norm_num) (hB_pow_big _ (by norm_num))
    calc y'' = L + 1 := hy
      _ ≤ L + L / 4 := by linarith
      _ = 5 * M_min / Mbad := by rw [hL]; ring
  have hy_ge2 : 2 ≤ y'' := by
    have := hB_pow_big (293 / 100) (by norm_num)
    linarith
  have hx_ge_y : y'' ≤ x' := by linarith
  have hx_ge_exp : Real.exp ((2 : ℝ) ^ (95 : ℕ)) ≤ x' := by
    have hle : Real.exp ((2 : ℝ) ^ (95 : ℕ)) ≤ B :=
      le_trans (Real.exp_le_exp.mpr (by norm_num)) hB
    have hB_le : B ≤ B ^ (293 / 100 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one B]
      exact Real.rpow_le_rpow_of_exponent_le hB1.le (by norm_num)
    linarith
  have hbM_pos : 0 < bM := lt_of_lt_of_le (lt_trans (by positivity) hmin_gt) hmin_le
  have hL_lt : L < 64 * B ^ 3 := by
    calc L = 4 * M_min / Mbad := hL
      _ ≤ 4 * bM / 1 := div_le_div₀ (by linarith) (by linarith) (by norm_num) hMbad_ge1
      _ = 4 * bM := div_one _
      _ < 64 * B ^ 3 := by linarith
  have hx_lt : x' < 100 * B ^ 3 := by
    have h3 : 2 * bM / Mbad ≤ 2 * bM := div_le_self (by linarith) hMbad_ge1
    have hB3_gt1 : (1 : ℝ) < B ^ 3 := by
      have := hB_pow_big 3 (by norm_num)
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
      linarith
    linarith
  have hx_half_le_y : x' ^ (1 / 2 : ℝ) ≤ y'' := by
    have hx_le : x' ≤ B ^ (4 : ℝ) := by
      have h100 : (100 : ℝ) < B := by
        have := hB_pow_big 1 (by norm_num)
        rw [Real.rpow_one] at this
        linarith
      calc x' ≤ 100 * B ^ 3 := hx_lt.le
        _ ≤ B * B ^ 3 := by nlinarith [pow_pos hBpos 3]
        _ = B ^ (4 : ℕ) := by ring
        _ = B ^ (4 : ℝ) := (Real.rpow_natCast B 4).symm
    calc x' ^ (1 / 2 : ℝ) ≤ (B ^ (4 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by linarith) hx_le (by norm_num)
      _ = B ^ (2 : ℝ) := by rw [← Real.rpow_mul hBpos.le]; norm_num
      _ ≤ B ^ (293 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB1.le (by norm_num)
      _ ≤ y'' := hy_gt_B293.le
  have hq_lt : qr < B ^ (203 / 100 : ℝ) := by
    have h4_lt : (4 : ℝ) < B ^ (1 / 1000 : ℝ) :=
      lt_trans (by norm_num) (hB_pow_big _ le_rfl)
    have hB4_r : B4 ≤ B ^ (1 / 1000000 : ℝ) := hB4_le.trans hMbad_le
    calc qr ≤ B4 * d4 * q2a * q3a := hq_le_prod
      _ ≤ B ^ (1 / 1000000 : ℝ) * B ^ (2 / 100 : ℝ) * (2 * B) * (2 * B) := by
          have h12 : B4 * d4 ≤ B ^ (1 / 1000000 : ℝ) * B ^ (2 / 100 : ℝ) :=
            mul_le_mul hB4_r hd4_le hd4_nn (by positivity)
          have h34 : q2a * q3a ≤ (2 * B) * (2 * B) :=
            mul_le_mul hq2_lt.le hq3_lt.le hq3_nn (by positivity)
          have := mul_le_mul h12 h34 (by positivity) (by positivity)
          linarith
      _ = 4 * (B ^ (1 / 1000000 : ℝ) * B ^ (2 / 100 : ℝ) * B ^ (2 : ℝ)) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ < B ^ (1 / 1000 : ℝ) * (B ^ (1 / 1000000 : ℝ) * B ^ (2 / 100 : ℝ) * B ^ (2 : ℝ)) :=
          mul_lt_mul_of_pos_right h4_lt (by positivity)
      _ = B ^ ((1 / 1000 : ℝ) + 1 / 1000000 + 2 / 100 + 2) := by
          rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
          congr 1; ring
      _ ≤ B ^ (203 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB1.le (by norm_num)
  have hq_le_y34 : qr ≤ y'' ^ (3 / 4 : ℝ) := by
    calc qr ≤ B ^ (203 / 100 : ℝ) := hq_lt.le
      _ ≤ B ^ ((293 / 100 : ℝ) * (3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hB1.le (by norm_num)
      _ = (B ^ (293 / 100 : ℝ)) ^ (3 / 4 : ℝ) := Real.rpow_mul hBpos.le _ _
      _ ≤ y'' ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hy_gt_B293.le (by norm_num)
  have hz_lo : B ^ (9 / 100 : ℝ) < (y'' / qr) ^ (1 / 10 : ℝ) := by
    have hfrac : B ^ (90 / 100 : ℝ) < y'' / qr := by
      rw [lt_div_iff₀ (by linarith)]
      calc B ^ (90 / 100 : ℝ) * qr
          < B ^ (90 / 100 : ℝ) * B ^ (203 / 100 : ℝ) :=
            mul_lt_mul_of_pos_left hq_lt (by positivity)
        _ = B ^ (293 / 100 : ℝ) := by rw [← Real.rpow_add hBpos]; norm_num
        _ < y'' := hy_gt_B293
    calc B ^ (9 / 100 : ℝ)
        = (B ^ (90 / 100 : ℝ)) ^ (1 / 10 : ℝ) := by
            rw [← Real.rpow_mul hBpos.le]; norm_num
      _ < (y'' / qr) ^ (1 / 10 : ℝ) :=
            Real.rpow_lt_rpow (by positivity) hfrac (by norm_num)
  have hz_hi : (y'' / qr) ^ (1 / 10 : ℝ) < B ^ (7 / 20 : ℝ) := by
    have hfrac : y'' / qr < B ^ (7 / 2 : ℝ) := by
      have h100 : (100 : ℝ) < B ^ (1 / 2 : ℝ) :=
        lt_trans (by norm_num) (hB_pow_big _ (by norm_num))
      calc y'' / qr ≤ y'' := div_le_self (by linarith) hq_ge1
        _ ≤ x' := hx_ge_y
        _ < 100 * B ^ 3 := hx_lt
        _ < B ^ (1 / 2 : ℝ) * B ^ 3 := mul_lt_mul_of_pos_right h100 (by positivity)
        _ = B ^ (7 / 2 : ℝ) := by
            rw [show B ^ 3 = B ^ (3 : ℝ) from (Real.rpow_natCast B 3).symm,
              ← Real.rpow_add hBpos]; norm_num
    calc (y'' / qr) ^ (1 / 10 : ℝ)
        < (B ^ (7 / 2 : ℝ)) ^ (1 / 10 : ℝ) :=
            Real.rpow_lt_rpow (by positivity) hfrac (by norm_num)
      _ = B ^ (7 / 20 : ℝ) := by rw [← Real.rpow_mul hBpos.le]; norm_num
  have hzx : (y'' / qr) ^ (1 / 10 : ℝ) ≤ x' := by
    have h1 : B ^ (7 / 20 : ℝ) ≤ B ^ (293 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hB1.le (by norm_num)
    linarith
  have hlogx : 0 < Real.log x' := Real.log_pos (by linarith)
  exact ⟨hy_le_5, hy_ge2, hx_ge_y, hx_ge_exp, hx_half_le_y, hq_lt, hq_le_y34,
    hz_lo, hz_hi, hzx, hlogx⟩

set_option maxHeartbeats 600000 in
private lemma step3b_inner_q4_sum_aux {C_shiu C_mert B : ℝ}
    (hCshiu_pos : 0 < C_shiu)
    (hShiu : ∀ (f : ℕ → ℝ), IsShiuMult f →
      ∀ (x y : ℝ), 2 ≤ y → y ≤ x → Real.exp ((2 : ℝ) ^ (95 : ℕ)) ≤ x → x ^ (1 / 2 : ℝ) ≤ y →
      ∀ (q : ℕ) (a : ℤ), 1 ≤ q → (q : ℝ) ≤ y ^ (3 / 4 : ℝ) → Int.gcd a (q : ℤ) = 1 →
        (∑ n ∈ (Finset.Ioc (Nat.floor (x - y)) (Nat.floor x)).filter
            (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (q : ℤ)]), f n) ≤
          C_shiu * (y / ((Nat.totient q : ℝ) * Real.log x)) *
            shiuEulerExp f ((y / (q : ℝ)) ^ (1 / 10 : ℝ)) q)
    (hMert : ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      ∑ p ∈ (Finset.Icc (Nat.ceil y) (Nat.floor z)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        Real.log (Real.log z / Real.log y) + C_mert)
    (hB : thresholdB1 ≤ B)
    {b : BoxR1}
    (hpeak : B ^ (294 / 100 : ℝ) < (b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ) ∧
      B ^ (298 / 100 : ℝ) < (b.M : ℝ))
    {g0 : ℕ} {S : BadPrimeSpec}
    (hg0 : 1 ≤ g0) (hSadm : IsAdmissibleSpec S) (hcop_g0 : Nat.Coprime g0 S.Mbad)
    (hAMbad : (S.A0 : ℝ) * (S.Mbad : ℝ) ≤ B ^ ((1 : ℝ) / 1000000))
    (hD0 : (S.D0 g0 : ℝ) ≤ B ^ ((1 : ℝ) / 100))
    {Dstar d1 d2 d3 d4 : ℕ}
    (hDstar : Dstar = g0 ^ 2 ∨ Dstar = g0 ^ 2 * S.gExt)
    (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) (hd3 : 1 ≤ d3) (hd4 : 1 ≤ d4)
    (hDstar_eq : Dstar = d1 * d2 * d3 * d4)
    {σm σ3 σ4 : ℤ}
    (hσm : σm = 1 ∨ σm = -1) (hσ3 : σ3 = 1 ∨ σ3 = -1) (hσ4 : σ4 = 1 ∨ σ4 = -1)
    {v1'' q2'' q3'' : ℤ}
    (hq2_lo : (b.Q2' : ℝ) / ((S.B2 : ℝ) * (d2 : ℝ)) ≤ |(q2'' : ℝ)|)
    (hq2_hi : |(q2'' : ℝ)| < (2 * (b.Q2' : ℝ)) / ((S.B2 : ℝ) * (d2 : ℝ)))
    (hq3_lo : (b.Q3' : ℝ) / ((S.B3 : ℝ) * (d3 : ℝ)) ≤ (σ3 : ℝ) * (q3'' : ℝ))
    (hq3_hi : (σ3 : ℝ) * (q3'' : ℝ) < (2 * (b.Q3' : ℝ)) / ((S.B3 : ℝ) * (d3 : ℝ)))
    {v1 q2 q3 : ℤ} {C0' B0 : ℕ}
    (hv1_eq : v1 = (S.A0 : ℤ) * (d1 : ℤ) * v1'')
    (hq2_eq : q2 = (S.B2 : ℤ) * (d2 : ℤ) * q2'')
    (hq3_eq : q3 = (S.B3 : ℤ) * (d3 : ℤ) * q3'')
    (hC0'_eq : C0' = ∏ p ∈ S.primes, p ^ min (3 * (S.tau p).a) (S.tau p).e)
    (hB0_eq : B0 = (S.B2 * S.B3 * S.B4) / C0')
    (T : Finset ℤ)
    (hT_mem : ∀ q4'' ∈ T,
      (b.Q4' : ℝ) / ((S.B4 : ℝ) * (d4 : ℝ)) ≤ (σ4 : ℝ) * (q4'' : ℝ) ∧
      (σ4 : ℝ) * (q4'' : ℝ) < (2 * (b.Q4' : ℝ)) / ((S.B4 : ℝ) * (d4 : ℝ)) ∧
      ∃ (p : Rank2Pair) (d : Rank2Datum p),
        (p.D : ℝ) < 2 * B ^ 4 ∧
        d.IsNondeg ∧
        d.toBoxR1 = b ∧
        d.Realizes g0 S v1 q2 q3 ((S.B4 : ℤ) * (d4 : ℤ) * q4'') ∧
        Int.sign d.M1 = σm) :
    (∑ q4'' ∈ T,
      (rho3Count (S.Mgood (q2 * q3 * ((S.B4 : ℤ) * (d4 : ℤ) * q4'') - v1 ^ 3))
        (q3 * q2 ^ 2) : ℝ)) ≤
      (C_shiu * 5 * (Real.exp 4 * (Real.exp 1 * (2 : ℝ) ^ (22 : ℕ)) *
        Real.exp (2 * (Real.log 7 + C_mert)))) *
        (min ((b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ)) (b.M : ℝ) / (S.Mbad : ℝ)) *
        (((S.B2 : ℝ) * (S.B3 : ℝ)) / ((B0 : ℝ) * (d4 : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ))) *
        ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
        ((g0 : ℝ) / (Nat.totient g0 : ℝ)) *
        Real.exp (cubicCharSum B (q3 * q2 ^ 2)) := by
  have hB1 : 1 < B := lt_of_lt_of_le one_lt_thresholdB1 hB
  have hBpos : 0 < B := by linarith
  have hSval : S.IsValid := hSadm.isValid
  have hSpr : ∀ p ∈ S.primes, p.Prime := fun p hp => S.prime_of_mem_primes hp
  have hmin_le_bs : ∀ p ∈ S.primes,
      min (3 * (S.tau p).a) (S.tau p).e ≤ (S.tau p).bs := by
    intro p hp
    have hv := hSval p hp
    by_cases hlt : (S.tau p).m < (S.tau p).e
    · exact (min_le_left _ _).trans (hv.eq_of_m_lt hlt).le
    · exact (min_le_right _ _).trans ((not_lt.mp hlt).trans (min_le_right _ _))
  have hB234_eq : S.B2 * S.B3 * S.B4 = ∏ p ∈ S.primes, p ^ (S.tau p).bs := by
    unfold BadPrimeSpec.B2 BadPrimeSpec.B3 BadPrimeSpec.B4 LocalType.bs
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => by rw [← pow_add, ← pow_add]
  have hC0'_pos : 0 < C0' := by
    rw [hC0'_eq]
    exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ (hSpr p hp).ne_zero)
  have hB0_prod : B0 =
      ∏ p ∈ S.primes, p ^ ((S.tau p).bs - min (3 * (S.tau p).a) (S.tau p).e) := by
    have hmul : (∏ p ∈ S.primes, p ^ ((S.tau p).bs - min (3 * (S.tau p).a) (S.tau p).e)) * C0' =
        S.B2 * S.B3 * S.B4 := by
      rw [hC0'_eq, hB234_eq, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => by
        rw [← pow_add, Nat.sub_add_cancel (hmin_le_bs p hp)]
    rw [hB0_eq, ← hmul, Nat.mul_div_cancel _ hC0'_pos]
  have hB0_mul_C0' : B0 * C0' = S.B2 * S.B3 * S.B4 := by
    rw [hB0_prod, hC0'_eq, hB234_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => by
      rw [← pow_add, Nat.sub_add_cancel (hmin_le_bs p hp)]
  have hB0_pos : 0 < B0 := by
    rw [hB0_prod]
    exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ (hSpr p hp).ne_zero)
  have hQ2_pos : (0 : ℝ) < (b.Q2' : ℝ) := by unfold BoxR1.Q2'; positivity
  have hQ3_pos : (0 : ℝ) < (b.Q3' : ℝ) := by unfold BoxR1.Q3'; positivity
  have hQ4_pos : (0 : ℝ) < (b.Q4' : ℝ) := by unfold BoxR1.Q4'; positivity
  have hM_pos : (0 : ℝ) < (b.M : ℝ) := by unfold BoxR1.M; positivity
  have hMbad_pos : 0 < S.Mbad := S.Mbad_pos
  have hA0_pos : 0 < S.A0 := S.A0_pos
  have hB2_pos : 0 < S.B2 := S.B2_pos
  have hB3_pos : 0 < S.B3 := S.B3_pos
  have hB4_pos : 0 < S.B4 := S.B4_pos
  by_cases hT : T.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.sum_empty]
    have hmin_nn : 0 ≤ min ((b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ)) (b.M : ℝ) :=
      le_min (by positivity) hM_pos.le
    have htotM : 0 < Nat.totient S.Mbad := Nat.totient_pos.mpr hMbad_pos
    have htotg : 0 < Nat.totient g0 := Nat.totient_pos.mpr (by omega)
    positivity
  set A1 : ℕ := ∏ p ∈ S.primes, p ^ (3 * (S.tau p).a - min (3 * (S.tau p).a) (S.tau p).e)
  set E1 : ℕ := ∏ p ∈ S.primes, p ^ ((S.tau p).e - min (3 * (S.tau p).a) (S.tau p).e)
  have hA1_mul_C0' : A1 * C0' = S.A0 ^ 3 := by
    rw [hC0'_eq]
    unfold BadPrimeSpec.A0
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => by
      rw [← pow_add, Nat.sub_add_cancel (min_le_left _ _), ← pow_mul, mul_comm]
  have hE1_mul_C0' : E1 * C0' = S.Mbad := by
    rw [hC0'_eq]
    unfold BadPrimeSpec.Mbad
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => by
      rw [← pow_add, Nat.sub_add_cancel (min_le_right _ _)]
  have hE1_pos : 0 < E1 :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ (hSpr p hp).ne_zero)
  set C_q : ℤ := (B0 : ℤ) * (d2 : ℤ) * (d3 : ℤ) * (d4 : ℤ) * q2'' * q3''
  set C_v : ℤ := (A1 : ℤ) * (d1 : ℤ) ^ 3 * v1'' ^ 3
  set q : ℕ := C_q.natAbs
  have hq2''_ne : q2'' ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, abs_zero] at hq2_lo
    have : (0 : ℝ) < (b.Q2' : ℝ) / ((S.B2 : ℝ) * (d2 : ℝ)) := by positivity
    linarith
  have hq3''_abs : |(q3'' : ℝ)| = (σ3 : ℝ) * (q3'' : ℝ) := by
    have hpos : (0 : ℝ) < (σ3 : ℝ) * (q3'' : ℝ) := lt_of_lt_of_le (by positivity) hq3_lo
    have hσ3_abs : |(σ3 : ℝ)| = 1 := by rcases hσ3 with rfl | rfl <;> norm_num
    calc |(q3'' : ℝ)| = |(σ3 : ℝ)| * |(q3'' : ℝ)| := by rw [hσ3_abs, one_mul]
      _ = |(σ3 : ℝ) * (q3'' : ℝ)| := (abs_mul _ _).symm
      _ = (σ3 : ℝ) * (q3'' : ℝ) := abs_of_pos hpos
  have hq3''_ne : q3'' ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, mul_zero] at hq3_lo
    have : (0 : ℝ) < (b.Q3' : ℝ) / ((S.B3 : ℝ) * (d3 : ℝ)) := by positivity
    linarith
  have hCq_ne : C_q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by exact_mod_cast hB0_pos.ne') (by omega)) (by omega)) (by omega)) hq2''_ne) hq3''_ne
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hCq_ne)
  have hq_eq : q = B0 * d2 * d3 * d4 * q2''.natAbs * q3''.natAbs := by
    simp [q, C_q, Int.natAbs_mul]
  have hq2_ne : q2 ≠ 0 := by
    rw [hq2_eq]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hB2_pos.ne') (by omega)) hq2''_ne
  have hq3_ne : q3 ≠ 0 := by
    rw [hq3_eq]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hB3_pos.ne') (by omega)) hq3''_ne
  have hq_mul_C0' : q * C0' = S.B4 * d4 * q2.natAbs * q3.natAbs := by
    have hq2a : q2.natAbs = S.B2 * d2 * q2''.natAbs := by simp [hq2_eq, Int.natAbs_mul]
    have hq3a : q3.natAbs = S.B3 * d3 * q3''.natAbs := by simp [hq3_eq, Int.natAbs_mul]
    rw [hq_eq, hq2a, hq3a]
    calc B0 * d2 * d3 * d4 * q2''.natAbs * q3''.natAbs * C0'
        = (B0 * C0') * d2 * d3 * d4 * q2''.natAbs * q3''.natAbs := by ring
      _ = (S.B2 * S.B3 * S.B4) * d2 * d3 * d4 * q2''.natAbs * q3''.natAbs := by rw [hB0_mul_C0']
      _ = S.B4 * d4 * (S.B2 * d2 * q2''.natAbs) * (S.B3 * d3 * q3''.natAbs) := by ring
  let g : ℤ → ℕ := fun q4'' => S.Mgood (q2 * q3 * ((S.B4 : ℤ) * (d4 : ℤ) * q4'') - v1 ^ 3)
  have hT_props : ∀ q4'' ∈ T,
      let n := g q4''
      1 ≤ n ∧
      C_q * q4'' - C_v = σm * (E1 : ℤ) * (n : ℤ) ∧
      (b.M : ℝ) / (S.Mbad : ℝ) ≤ (n : ℝ) ∧
      (n : ℝ) < 2 * (b.M : ℝ) / (S.Mbad : ℝ) ∧
      (rho3Count n (q3 * q2 ^ 2) : ℝ) = shiuCubicFn (q3 * q2 ^ 2) n := by
    intro q4'' hq4''
    rcases hT_mem q4'' hq4'' with ⟨_, _, p, d, _, hnd, htoBox, hreal, hsign⟩
    rcases hreal with ⟨_, _, hSpec, hv1d, hq2d, hq3d, hq4d⟩
    have hM1_eq : d.M1 = q2 * q3 * ((S.B4 : ℤ) * (d4 : ℤ) * q4'') - v1 ^ 3 := by
      unfold Rank2Datum.M1; rw [hv1d, hq2d, hq3d, hq4d]
    have hM1_ne : d.M1 ≠ 0 := hnd.2.1
    have hM1_abs_ne : d.M1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hM1_ne
    have hMbad_dvd : S.Mbad ∣ d.M1.natAbs := by
      rw [← hSpec]
      unfold BadPrimeSpec.Mbad
      have hsub : d.badPrimeSpec.primes ⊆ d.M1.natAbs.primeFactors := by
        rw [d.badPrimeSpec_primes]
        exact Finset.filter_subset _ _
      have heq_prod : ∏ r ∈ d.badPrimeSpec.primes, r ^ (d.badPrimeSpec.tau r).e =
          ∏ r ∈ d.badPrimeSpec.primes, r ^ d.M1.natAbs.factorization r := by
        refine Finset.prod_congr rfl fun r hr => ?_
        have hr' : r ∈ d.badPrimes := by simpa using hr
        rw [d.badPrimeSpec_tau hr']
        rfl
      rw [heq_prod]
      have hfac : ∏ r ∈ d.M1.natAbs.primeFactors, r ^ d.M1.natAbs.factorization r = d.M1.natAbs := by
        simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hM1_abs_ne
      have hdvd' : (∏ r ∈ d.badPrimeSpec.primes, r ^ d.M1.natAbs.factorization r) ∣
          ∏ r ∈ d.M1.natAbs.primeFactors, r ^ d.M1.natAbs.factorization r :=
        Finset.prod_dvd_prod_of_subset _ _ _ hsub
      rwa [hfac] at hdvd'
    have hn_eq_d : g q4'' = d.Mgood := by
      show S.Mgood (q2 * q3 * ((S.B4 : ℤ) * (d4 : ℤ) * q4'') - v1 ^ 3) = d.badPrimeSpec.Mgood d.M1
      rw [hM1_eq, hSpec]
    have hmul_n : S.Mbad * g q4'' = d.M1.natAbs := by
      show S.Mbad * ((q2 * q3 * ((S.B4 : ℤ) * (d4 : ℤ) * q4'') - v1 ^ 3).natAbs / S.Mbad) = _
      rw [← hM1_eq]
      exact Nat.mul_div_cancel' hMbad_dvd
    have hn_pos : 1 ≤ g q4'' := by
      by_contra h0
      have : g q4'' = 0 := by omega
      rw [this, mul_zero] at hmul_n
      exact hM1_abs_ne hmul_n.symm
    have hlin : C_q * q4'' - C_v = σm * (E1 : ℤ) * (g q4'' : ℤ) := by
      have hC0'_ne : (C0' : ℤ) ≠ 0 := by exact_mod_cast hC0'_pos.ne'
      apply mul_left_cancel₀ hC0'_ne
      have hlhs : (C0' : ℤ) * (C_q * q4'' - C_v) = d.M1 := by
        rw [hM1_eq, hv1_eq, hq2_eq, hq3_eq]
        have hB0z : (C0' : ℤ) * (B0 : ℤ) = (S.B2 : ℤ) * (S.B3 : ℤ) * (S.B4 : ℤ) := by
          exact_mod_cast (mul_comm C0' B0).trans hB0_mul_C0'
        have hA1z : (C0' : ℤ) * (A1 : ℤ) = (S.A0 : ℤ) ^ 3 := by
          exact_mod_cast (mul_comm C0' A1).trans hA1_mul_C0'
        calc (C0' : ℤ) * (C_q * q4'' - C_v)
            = ((C0' : ℤ) * (B0 : ℤ)) * (d2 : ℤ) * (d3 : ℤ) * (d4 : ℤ) * q2'' * q3'' * q4'' -
              ((C0' : ℤ) * (A1 : ℤ)) * (d1 : ℤ) ^ 3 * v1'' ^ 3 := by
                simp only [C_q, C_v]; ring
          _ = ((S.B2 : ℤ) * (S.B3 : ℤ) * (S.B4 : ℤ)) * (d2 : ℤ) * (d3 : ℤ) * (d4 : ℤ) *
                q2'' * q3'' * q4'' -
              (S.A0 : ℤ) ^ 3 * (d1 : ℤ) ^ 3 * v1'' ^ 3 := by rw [hB0z, hA1z]
          _ = ((S.B2 : ℤ) * (d2 : ℤ) * q2'') * ((S.B3 : ℤ) * (d3 : ℤ) * q3'') *
                ((S.B4 : ℤ) * (d4 : ℤ) * q4'') - ((S.A0 : ℤ) * (d1 : ℤ) * v1'') ^ 3 := by ring
      have hrhs : (C0' : ℤ) * (σm * (E1 : ℤ) * (g q4'' : ℤ)) = d.M1 := by
        have hE1z : (C0' : ℤ) * (E1 : ℤ) = (S.Mbad : ℤ) := by
          exact_mod_cast (mul_comm C0' E1).trans hE1_mul_C0'
        have hMz : (S.Mbad : ℤ) * (g q4'' : ℤ) = (d.M1.natAbs : ℤ) := by exact_mod_cast hmul_n
        calc (C0' : ℤ) * (σm * (E1 : ℤ) * (g q4'' : ℤ))
            = σm * (((C0' : ℤ) * (E1 : ℤ)) * (g q4'' : ℤ)) := by ring
          _ = σm * ((S.Mbad : ℤ) * (g q4'' : ℤ)) := by rw [hE1z]
          _ = Int.sign d.M1 * (d.M1.natAbs : ℤ) := by rw [hMz, hsign]
          _ = d.M1 := Int.sign_mul_natAbs d.M1
      exact hlhs.trans hrhs.symm
    have hmM : dyadExp d.M1.natAbs = b.mM := congrArg BoxR1.mM htoBox
    have hM_lo : b.M ≤ d.M1.natAbs := by
      unfold BoxR1.M; rw [← hmM]; exact Nat.pow_log_le_self 2 hM1_abs_ne
    have hM_hi : d.M1.natAbs < 2 * b.M := by
      unfold BoxR1.M; rw [← hmM, mul_comm, ← pow_succ]
      exact Nat.lt_pow_succ_log_self (by norm_num) d.M1.natAbs
    have hn_lo : (b.M : ℝ) / (S.Mbad : ℝ) ≤ (g q4'' : ℝ) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hMbad_pos), mul_comm]
      have : (b.M : ℝ) ≤ ((S.Mbad * g q4'' : ℕ) : ℝ) := by rw [hmul_n]; exact_mod_cast hM_lo
      simpa [Nat.cast_mul] using this
    have hn_hi : (g q4'' : ℝ) < 2 * (b.M : ℝ) / (S.Mbad : ℝ) := by
      rw [lt_div_iff₀ (Nat.cast_pos.mpr hMbad_pos), mul_comm]
      have : ((S.Mbad * g q4'' : ℕ) : ℝ) < 2 * (b.M : ℝ) := by rw [hmul_n]; exact_mod_cast hM_hi
      simpa [Nat.cast_mul] using this
    have hrho : (rho3Count (g q4'') (q3 * q2 ^ 2) : ℝ) = shiuCubicFn (q3 * q2 ^ 2) (g q4'') := by
      have hbad := bad_data_valid_and_local_factor d hnd
      have hsq : Squarefree (g q4'') := by rw [hn_eq_d]; exact hbad.2.2.2.2.2.2.1
      have hcop_all := hbad.2.2.2.2.2.2.2.1
      refine rho3Count_eq_shiuCubicFn (by omega) hsq fun r hr => ?_
      have hr_pr : r.Prime := (Nat.mem_primeFactors.mp hr).1
      have hr_dvd_n : r ∣ d.Mgood := by rw [← hn_eq_d]; exact (Nat.mem_primeFactors.mp hr).2.1
      intro hdvd
      have hdvd_nat : r ∣ (q3 * q2 ^ 2).natAbs := by
        simpa [← Int.natAbs_dvd_natAbs] using hdvd
      rw [Int.natAbs_mul, Int.natAbs_pow, hr_pr.dvd_mul] at hdvd_nat
      have hr_dvd_big : r ∣
          d.v1.natAbs * d.q2.natAbs * d.q3.natAbs * d.q4.natAbs * d.F2 * d.F3 * d.F4 := by
        rcases hdvd_nat with h3 | h2
        · rw [← hq3d] at h3
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 _) _) _) _) _
        · have h2' : r ∣ d.q2.natAbs := by rw [hq2d]; exact hr_pr.dvd_of_dvd_pow h2
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right h2' _) _) _) _) _) _
      exact hr_pr.not_dvd_one (hcop_all.gcd_eq_one ▸ Nat.dvd_gcd hr_dvd_n hr_dvd_big)
    exact ⟨hn_pos, hlin, hn_lo, hn_hi, hrho⟩
  rcases hT with ⟨q4''_0, hq4''_0⟩
  rcases hT_mem q4''_0 hq4''_0 with ⟨hq40_lo, _, p0, d0, hD0_lt, hnd0, htoBox0, hreal0, _⟩
  rcases hreal0 with ⟨_, _, hSpec0, hv1_d0, hq2_d0, hq3_d0, hq4_d0⟩
  have hq4''_0_ne : q4''_0 ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, mul_zero] at hq40_lo
    have : (0 : ℝ) < (b.Q4' : ℝ) / ((S.B4 : ℝ) * (d4 : ℝ)) := by positivity
    linarith
  have hq40_ne : d0.q4 ≠ 0 := by
    rw [hq4_d0]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hB4_pos.ne') (by omega)) hq4''_0_ne
  have hcoords0 := datum_coord_lt_two_mul_B hBpos d0 hD0_lt
  have hq2_lt_2B : |(q2 : ℝ)| < 2 * B := hq2_d0 ▸ hcoords0.2.1
  have hq3_lt_2B : |(q3 : ℝ)| < 2 * B := hq3_d0 ▸ hcoords0.2.2.1
  have hbM_lt : (b.M : ℝ) < 16 * B ^ 3 := by
    have hmM0 : dyadExp d0.M1.natAbs = b.mM := congrArg BoxR1.mM htoBox0
    have hle : b.M ≤ d0.M1.natAbs := by
      unfold BoxR1.M; rw [← hmM0]
      exact Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.mpr hnd0.2.1)
    have hler : (b.M : ℝ) ≤ |(d0.M1 : ℝ)| := by
      rw [← natCast_natAbs_real]; exact_mod_cast hle
    exact lt_of_le_of_lt hler hcoords0.2.2.2.2
  have hcop_q_E1 : Nat.Coprime q E1 := by
    refine Nat.coprime_of_dvd fun r hr hrq hrE1 => ?_
    rcases (prime_dvd_prod_prime_pow_iff hSpr _ hr).mp hrE1 with ⟨hrS, hposE⟩
    have h3a_lt_e : 3 * (S.tau r).a < (S.tau r).e := by omega
    have h3a_eq_bs : 3 * (S.tau r).a = (S.tau r).bs :=
      (hSval r hrS).eq_of_m_lt (lt_of_le_of_lt (min_le_left _ _) h3a_lt_e)
    have hndvd_B0 : ¬ r ∣ B0 := by
      rw [hB0_prod, prime_dvd_prod_prime_pow_iff hSpr _ hr]
      rintro ⟨_, hpos⟩; omega
    have htau_eq : S.tau r = d0.localTypeAt r := by
      have hr_bad : r ∈ d0.badPrimes := by
        rw [← d0.badPrimeSpec_primes, hSpec0]; exact hrS
      rw [← hSpec0]; exact d0.badPrimeSpec_tau hr_bad
    have hndvd_factor : ∀ (x : ℤ) (Bx d' : ℕ) (x'' : ℤ) (bx : ℕ),
        x ≠ 0 → x = (Bx : ℤ) * (d' : ℤ) * x'' → 0 < Bx → 0 < d' → x'' ≠ 0 →
        Bx.factorization r = bx → bx = truncValNat r (S.tau r).e x → bx < (S.tau r).e →
        ¬ r ∣ d' * x''.natAbs := by
      intro x Bx d' x'' bx hx hx_eq hBx hd' hx'' hBxf hbx hbx_lt hdvd
      rw [truncValNat_of_ne_zero hx] at hbx
      have hxf : x.natAbs.factorization r = bx := by omega
      have hxabs : x.natAbs = Bx * (d' * x''.natAbs) := by
        rw [hx_eq, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
          mul_assoc]
      have hdx_ne : d' * x''.natAbs ≠ 0 := mul_ne_zero hd'.ne' (Int.natAbs_ne_zero.mpr hx'')
      rw [hxabs, Nat.factorization_mul hBx.ne' hdx_ne, Finsupp.add_apply, hBxf] at hxf
      have h1 : 1 ≤ (d' * x''.natAbs).factorization r :=
        (hr.dvd_iff_one_le_factorization hdx_ne).mp hdvd
      omega
    have hndvd_2 : ¬ r ∣ d2 * q2''.natAbs := by
      refine hndvd_factor d0.q2 S.B2 d2 q2'' (S.tau r).b2 (hq2_d0 ▸ hq2_ne)
        (hq2_d0.trans hq2_eq) hB2_pos (by omega) hq2''_ne ?_ ?_ ?_
      · unfold BadPrimeSpec.B2; rw [factorization_prod_prime_pow hSpr _ hr, if_pos hrS]
      · rw [htau_eq]; rfl
      · unfold LocalType.bs at h3a_eq_bs; omega
    have hndvd_3 : ¬ r ∣ d3 * q3''.natAbs := by
      refine hndvd_factor d0.q3 S.B3 d3 q3'' (S.tau r).b3 (hq3_d0 ▸ hq3_ne)
        (hq3_d0.trans hq3_eq) hB3_pos (by omega) hq3''_ne ?_ ?_ ?_
      · unfold BadPrimeSpec.B3; rw [factorization_prod_prime_pow hSpr _ hr, if_pos hrS]
      · rw [htau_eq]; rfl
      · unfold LocalType.bs at h3a_eq_bs; omega
    have hndvd_4 : ¬ r ∣ d4 * q4''_0.natAbs := by
      refine hndvd_factor d0.q4 S.B4 d4 q4''_0 (S.tau r).b4 hq40_ne
        hq4_d0 hB4_pos (by omega) hq4''_0_ne ?_ ?_ ?_
      · unfold BadPrimeSpec.B4; rw [factorization_prod_prime_pow hSpr _ hr, if_pos hrS]
      · rw [htau_eq]; rfl
      · unfold LocalType.bs at h3a_eq_bs; omega
    have hq_re : q = B0 * (d2 * q2''.natAbs) * (d3 * q3''.natAbs) * d4 := by rw [hq_eq]; ring
    rw [hq_re, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul] at hrq
    rcases hrq with ((hB0d | h2d) | h3d) | h4d
    · exact hndvd_B0 hB0d
    · exact hndvd_2 h2d
    · exact hndvd_3 h3d
    · exact hndvd_4 (dvd_mul_of_dvd_left h4d _)
  have hcop_q_Cv : Int.gcd C_v (q : ℤ) = 1 := by
    change Nat.Coprime C_v.natAbs q
    refine Nat.coprime_of_dvd fun r hr hrCv hrq => ?_
    have hr_lin := (hT_props q4''_0 hq4''_0).2.1
    have hrCq_z : (r : ℤ) ∣ C_q := by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]; exact hrq
    have hrCv_z : (r : ℤ) ∣ C_v := by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]; exact hrCv
    have hr_rhs : (r : ℤ) ∣ σm * (E1 : ℤ) * (g q4''_0 : ℤ) := by
      rw [← hr_lin]; exact dvd_sub (dvd_mul_of_dvd_left hrCq_z _) hrCv_z
    have hr_nat : r ∣ E1 * g q4''_0 := by
      have h1 : r ∣ (σm * (E1 : ℤ) * (g q4''_0 : ℤ)).natAbs := by
        simpa [← Int.natAbs_dvd_natAbs] using hr_rhs
      have hσ_abs : σm.natAbs = 1 := by rcases hσm with rfl | rfl <;> decide
      simpa [Int.natAbs_mul, hσ_abs] using h1
    have hr_n : r ∣ g q4''_0 := by
      rcases hr.dvd_mul.mp hr_nat with hrE | hrn
      · exact absurd (Nat.dvd_gcd hrq hrE) (by rw [hcop_q_E1.gcd_eq_one]; exact hr.not_dvd_one)
      · exact hrn
    have hn0_eq : g q4''_0 = d0.Mgood := by
      show S.Mgood (q2 * q3 * ((S.B4 : ℤ) * (d4 : ℤ) * q4''_0) - v1 ^ 3) =
        d0.badPrimeSpec.Mgood d0.M1
      have : d0.M1 = q2 * q3 * ((S.B4 : ℤ) * (d4 : ℤ) * q4''_0) - v1 ^ 3 := by
        unfold Rank2Datum.M1; rw [hv1_d0, hq2_d0, hq3_d0, hq4_d0]
      rw [this, hSpec0]
    have hCv_dvd : C_v.natAbs ∣ d0.v1.natAbs ^ 3 := by
      have hA1_dvd : A1 ∣ S.A0 ^ 3 := ⟨C0', hA1_mul_C0'.symm⟩
      have hv1a : d0.v1.natAbs ^ 3 = S.A0 ^ 3 * d1 ^ 3 * v1''.natAbs ^ 3 := by
        rw [hv1_d0, hv1_eq, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
          Int.natAbs_natCast, mul_pow, mul_pow]
      have hCva : C_v.natAbs = A1 * d1 ^ 3 * v1''.natAbs ^ 3 := by
        simp [C_v, Int.natAbs_mul, Int.natAbs_pow]
      rw [hv1a, hCva]
      exact mul_dvd_mul_right (mul_dvd_mul_right hA1_dvd _) _
    have hr_v1 : r ∣ d0.v1.natAbs := hr.dvd_of_dvd_pow (hrCv.trans hCv_dvd)
    have hcop_all := (bad_data_valid_and_local_factor d0 hnd0).2.2.2.2.2.2.2.1
    have hr_big : r ∣
        d0.v1.natAbs * d0.q2.natAbs * d0.q3.natAbs * d0.q4.natAbs * d0.F2 * d0.F3 * d0.F4 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr_v1 _) _) _) _) _) _
    rw [hn0_eq] at hr_n
    exact hr.not_dvd_one (hcop_all.gcd_eq_one ▸ Nat.dvd_gcd hr_n hr_big)
  let invE1 : ℤ := Nat.gcdA E1 q
  have hinvE1 : (E1 : ℤ) * invE1 ≡ 1 [ZMOD (q : ℤ)] := by
    have hbez := Nat.gcd_eq_gcd_ab E1 q
    rw [hcop_q_E1.symm.gcd_eq_one] at hbez
    rw [Int.modEq_iff_dvd]
    refine ⟨Nat.gcdB E1 q, ?_⟩
    push_cast at hbez
    linarith
  set a_prog : ℤ := -σm * C_v * invE1
  have hgcd_a_q : Int.gcd a_prog (q : ℤ) = 1 := by
    change Nat.Coprime a_prog.natAbs q
    refine Nat.coprime_of_dvd fun r hr hra hrq => ?_
    have hr_a : (r : ℤ) ∣ a_prog := by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]; exact hra
    have hr_q : (r : ℤ) ∣ (q : ℤ) := by exact_mod_cast hrq
    have hEa : (E1 : ℤ) * a_prog ≡ -σm * C_v [ZMOD (q : ℤ)] := by
      have : (E1 : ℤ) * a_prog = -σm * C_v * ((E1 : ℤ) * invE1) := by ring
      rw [this]
      simpa using (Int.ModEq.refl (-σm * C_v)).mul hinvE1
    have hdiff : (q : ℤ) ∣ (-σm * C_v - (E1 : ℤ) * a_prog) := Int.modEq_iff_dvd.mp hEa
    have hr_Cv : (r : ℤ) ∣ -σm * C_v := by
      have hsum := dvd_add (hr_q.trans hdiff) (dvd_mul_of_dvd_right hr_a (E1 : ℤ))
      rwa [sub_add_cancel] at hsum
    have hr_Cv_nat : r ∣ C_v.natAbs := by
      have hσ_abs : σm.natAbs = 1 := by rcases hσm with rfl | rfl <;> decide
      have h1 : r ∣ (-σm * C_v).natAbs := by simpa [← Int.natAbs_dvd_natAbs] using hr_Cv
      simpa [Int.natAbs_mul, Int.natAbs_neg, hσ_abs] using h1
    exact hr.not_dvd_one (by
      have := Nat.dvd_gcd hr_Cv_nat hrq
      rwa [show Nat.gcd C_v.natAbs q = 1 from hcop_q_Cv] at this)
  have hmod_q : ∀ q4'' ∈ T, (g q4'' : ℤ) ≡ a_prog [ZMOD (q : ℤ)] := by
    intro q4'' hq4''
    have hlin := (hT_props q4'' hq4'').2.1
    have hσ2 : σm * σm = 1 := by rcases hσm with rfl | rfl <;> norm_num
    have h1 : (E1 : ℤ) * (g q4'' : ℤ) ≡ -σm * C_v [ZMOD (q : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      have hCq_dvd : (q : ℤ) ∣ C_q := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
      rcases hCq_dvd with ⟨u, hu⟩
      refine ⟨-σm * u * q4'', ?_⟩
      calc -σm * C_v - (E1 : ℤ) * (g q4'' : ℤ)
          = -σm * (C_v + σm * (E1 : ℤ) * (g q4'' : ℤ)) := by
              linear_combination (E1 : ℤ) * (g q4'' : ℤ) * hσ2
        _ = -σm * (C_q * q4'') := by rw [← hlin]; ring
        _ = (q : ℤ) * (-σm * u * q4'') := by rw [hu]; ring
    have h2 : (E1 : ℤ) * invE1 * (g q4'' : ℤ) ≡ a_prog [ZMOD (q : ℤ)] := by
      calc (E1 : ℤ) * invE1 * (g q4'' : ℤ)
          = (E1 : ℤ) * (g q4'' : ℤ) * invE1 := by ring
        _ ≡ (-σm * C_v) * invE1 [ZMOD (q : ℤ)] := h1.mul_right invE1
        _ = a_prog := rfl
    have h3 : (g q4'' : ℤ) ≡ (E1 : ℤ) * invE1 * (g q4'' : ℤ) [ZMOD (q : ℤ)] := by
      simpa using hinvE1.symm.mul_right (g q4'' : ℤ)
    exact h3.trans h2
  have hg_inj : Set.InjOn g (T : Set ℤ) := by
    intro x hx y hy hxy
    have hx' := (hT_props x hx).2.1
    have hy' := (hT_props y hy).2.1
    have hxy' : (g x : ℤ) = (g y : ℤ) := congrArg (Nat.cast : ℕ → ℤ) hxy
    have heq : C_q * x = C_q * y := by rw [hxy'] at hx'; linarith
    exact mul_left_cancel₀ hCq_ne heq
  set M_min : ℝ := min ((b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ)) (b.M : ℝ)
  set L : ℝ := 4 * M_min / (S.Mbad : ℝ)
  have hdiam : ∀ x ∈ T, ∀ y ∈ T, (g x : ℝ) - (g y : ℝ) ≤ L := by
    intro x hx y hy
    have hx_p := hT_props x hx
    have hy_p := hT_props y hy
    have h1 : (g x : ℝ) - (g y : ℝ) ≤ 4 * (b.M : ℝ) / (S.Mbad : ℝ) := by
      have hpos : (0 : ℝ) < (b.M : ℝ) / (S.Mbad : ℝ) := by positivity
      have hhi : (g x : ℝ) < 2 * ((b.M : ℝ) / (S.Mbad : ℝ)) := by
        simpa only [mul_div_assoc] using hx_p.2.2.2.1
      have hlo : (b.M : ℝ) / (S.Mbad : ℝ) ≤ (g y : ℝ) := hy_p.2.2.1
      rw [mul_div_assoc]
      linarith
    have h2 : (g x : ℝ) - (g y : ℝ) ≤
        4 * ((b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ)) / (S.Mbad : ℝ) := by
      have hsub_z : σm * (E1 : ℤ) * ((g x : ℤ) - (g y : ℤ)) = C_q * (x - y) := by
        linarith [hx_p.2.1, hy_p.2.1]
      have hsub_r : (E1 : ℝ) * |(g x : ℝ) - (g y : ℝ)| = (q : ℝ) * |(x : ℝ) - (y : ℝ)| := by
        have habs : (σm * (E1 : ℤ) * ((g x : ℤ) - (g y : ℤ))).natAbs = (C_q * (x - y)).natAbs :=
          congrArg Int.natAbs hsub_z
        have hσa : σm.natAbs = 1 := by rcases hσm with rfl | rfl <;> decide
        rw [Int.natAbs_mul, Int.natAbs_mul, hσa, one_mul, Int.natAbs_natCast, Int.natAbs_mul] at habs
        have hr : (E1 : ℝ) * (((g x : ℤ) - (g y : ℤ)).natAbs : ℝ) =
            (q : ℝ) * ((x - y).natAbs : ℝ) := by exact_mod_cast habs
        rw [natCast_natAbs_real ((g x : ℤ) - (g y : ℤ)), natCast_natAbs_real (x - y),
          Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at hr
        exact hr
      rcases hT_mem x hx with ⟨hx_lo, hx_hi, _⟩
      rcases hT_mem y hy with ⟨hy_lo, hy_hi, _⟩
      have hxy_abs : |(x : ℝ) - (y : ℝ)| ≤ (b.Q4' : ℝ) / ((S.B4 : ℝ) * (d4 : ℝ)) := by
        have hσ4_abs : |(σ4 : ℝ)| = 1 := by rcases hσ4 with rfl | rfl <;> norm_num
        have hx_hi' : (σ4 : ℝ) * (x : ℝ) < 2 * ((b.Q4' : ℝ) / ((S.B4 : ℝ) * (d4 : ℝ))) := by
          simpa only [mul_div_assoc] using hx_hi
        have hy_hi' : (σ4 : ℝ) * (y : ℝ) < 2 * ((b.Q4' : ℝ) / ((S.B4 : ℝ) * (d4 : ℝ))) := by
          simpa only [mul_div_assoc] using hy_hi
        have : |(σ4 : ℝ) * (x : ℝ) - (σ4 : ℝ) * (y : ℝ)| ≤
            (b.Q4' : ℝ) / ((S.B4 : ℝ) * (d4 : ℝ)) := by
          rw [abs_le]; constructor <;> linarith
        simpa [← mul_sub, abs_mul, hσ4_abs] using this
      have hq_ratio : (q : ℝ) / ((E1 : ℝ) * (S.B4 : ℝ) * (d4 : ℝ)) =
          |(q2 : ℝ)| * |(q3 : ℝ)| / (S.Mbad : ℝ) := by
        have h1' : (q : ℝ) * (C0' : ℝ) =
            (S.B4 : ℝ) * (d4 : ℝ) * |(q2 : ℝ)| * |(q3 : ℝ)| := by
          have : ((q * C0' : ℕ) : ℝ) = ((S.B4 * d4 * q2.natAbs * q3.natAbs : ℕ) : ℝ) := by
            rw [hq_mul_C0']
          simpa [Nat.cast_mul, natCast_natAbs_real] using this
        have h2' : (E1 : ℝ) * (C0' : ℝ) = (S.Mbad : ℝ) := by exact_mod_cast hE1_mul_C0'
        rw [div_eq_div_iff (by positivity) (by positivity)]
        calc (q : ℝ) * (S.Mbad : ℝ)
            = (q : ℝ) * ((E1 : ℝ) * (C0' : ℝ)) := by rw [h2']
          _ = ((q : ℝ) * (C0' : ℝ)) * (E1 : ℝ) := by ring
          _ = ((S.B4 : ℝ) * (d4 : ℝ) * |(q2 : ℝ)| * |(q3 : ℝ)|) * (E1 : ℝ) := by rw [h1']
          _ = |(q2 : ℝ)| * |(q3 : ℝ)| * ((E1 : ℝ) * (S.B4 : ℝ) * (d4 : ℝ)) := by ring
      have hq2_hi' : |(q2 : ℝ)| < 2 * (b.Q2' : ℝ) := by
        rw [hq2_eq, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
          abs_mul, abs_mul, abs_of_pos (Nat.cast_pos.mpr hB2_pos),
          abs_of_pos (by positivity : (0 : ℝ) < (d2 : ℝ))]
        exact (lt_div_iff₀' (by positivity : (0 : ℝ) < (S.B2 : ℝ) * (d2 : ℝ))).mp hq2_hi
      have hq3_hi' : |(q3 : ℝ)| < 2 * (b.Q3' : ℝ) := by
        rw [hq3_eq, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
          abs_mul, abs_mul, abs_of_pos (Nat.cast_pos.mpr hB3_pos),
          abs_of_pos (by positivity : (0 : ℝ) < (d3 : ℝ)), hq3''_abs]
        exact (lt_div_iff₀' (by positivity : (0 : ℝ) < (S.B3 : ℝ) * (d3 : ℝ))).mp hq3_hi
      calc (g x : ℝ) - (g y : ℝ)
          ≤ |(g x : ℝ) - (g y : ℝ)| := le_abs_self _
        _ = (q : ℝ) * |(x : ℝ) - (y : ℝ)| / (E1 : ℝ) := by
            rw [eq_div_iff (by positivity : (E1 : ℝ) ≠ 0), mul_comm, hsub_r]
        _ ≤ (q : ℝ) * ((b.Q4' : ℝ) / ((S.B4 : ℝ) * (d4 : ℝ))) / (E1 : ℝ) := by gcongr
        _ = ((q : ℝ) / ((E1 : ℝ) * (S.B4 : ℝ) * (d4 : ℝ))) * (b.Q4' : ℝ) := by ring
        _ = (|(q2 : ℝ)| * |(q3 : ℝ)| / (S.Mbad : ℝ)) * (b.Q4' : ℝ) := by rw [hq_ratio]
        _ ≤ ((2 * (b.Q2' : ℝ)) * (2 * (b.Q3' : ℝ)) / (S.Mbad : ℝ)) * (b.Q4' : ℝ) := by gcongr
        _ = 4 * ((b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ)) / (S.Mbad : ℝ) := by ring
    change _ ≤ 4 * min ((b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ)) (b.M : ℝ) / (S.Mbad : ℝ)
    rcases min_cases ((b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ)) (b.M : ℝ) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact h2
    · rw [h]; exact h1
  have himg_ne : (T.image g).Nonempty := Finset.Nonempty.image ⟨q4''_0, hq4''_0⟩ g
  set nmin : ℕ := (T.image g).min' himg_ne
  rcases Finset.mem_image.mp (Finset.min'_mem _ himg_ne) with ⟨qmin, hqmin, hgnmin_raw⟩
  have hgnmin : g qmin = nmin := hgnmin_raw
  set y'' : ℝ := L + 1
  set x' : ℝ := (nmin : ℝ) - (1 / 2 : ℝ) + y''
  have hmem_Ioc : ∀ q4'' ∈ T,
      g q4'' ∈ (Finset.Ioc (Nat.floor (x' - y'')) (Nat.floor x')).filter
        (fun n : ℕ => (n : ℤ) ≡ a_prog [ZMOD (q : ℤ)]) := by
    intro q4'' hq4''
    rw [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, ?_⟩, hmod_q q4'' hq4''⟩
    · have hge : nmin ≤ g q4'' := Finset.min'_le _ _ (Finset.mem_image_of_mem g hq4'')
      have hpos_min : 1 ≤ nmin := by rw [← hgnmin]; exact (hT_props qmin hqmin).1
      have hfloor_lt : Nat.floor (x' - y'') < nmin := by
        rw [show x' - y'' = (nmin : ℝ) - 1 / 2 by simp [x']]
        exact (Nat.floor_lt' (by omega)).mpr (by linarith)
      omega
    · have hd := hdiam q4'' hq4'' qmin hqmin
      rw [hgnmin] at hd
      exact Nat.le_floor (by simp only [x', y'']; linarith)
  have hMbad_le : (S.Mbad : ℝ) ≤ B ^ (1 / 1000000 : ℝ) := by
    have hA0_ge1 : (1 : ℝ) ≤ (S.A0 : ℝ) := by exact_mod_cast hA0_pos
    calc (S.Mbad : ℝ) = 1 * (S.Mbad : ℝ) := (one_mul _).symm
      _ ≤ (S.A0 : ℝ) * (S.Mbad : ℝ) := by gcongr
      _ ≤ B ^ (1 / 1000000 : ℝ) := hAMbad
  have hB4_le_Mbad : (S.B4 : ℝ) ≤ (S.Mbad : ℝ) := by
    exact_mod_cast (Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p hp =>
      Nat.pow_le_pow_right (hSpr p hp).pos (hSval p hp).b4_le : S.B4 ≤ S.Mbad)
  have hd4_le : (d4 : ℝ) ≤ B ^ (2 / 100 : ℝ) := by
    have hDstar_nat : Dstar ≤ (S.D0 g0) ^ 2 := by
      unfold BadPrimeSpec.D0
      rcases hDstar with rfl | rfl
      · calc g0 ^ 2 = g0 ^ 2 * 1 := (mul_one _).symm
          _ ≤ g0 ^ 2 * S.Eext ^ 2 := Nat.mul_le_mul_left _ (one_le_pow₀ S.Eext_pos)
          _ = (g0 * S.Eext) ^ 2 := (mul_pow _ _ _).symm
      · have h1 : S.gExt ≤ S.Eext := Nat.le_of_dvd S.Eext_pos S.gExt_dvd_Eext
        have h2 : S.Eext ≤ S.Eext ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ S.Eext_pos
        calc g0 ^ 2 * S.gExt ≤ g0 ^ 2 * S.Eext ^ 2 := Nat.mul_le_mul_left _ (h1.trans h2)
          _ = (g0 * S.Eext) ^ 2 := (mul_pow _ _ _).symm
    have h4 : d4 ≤ Dstar := by
      rw [hDstar_eq]; exact Nat.le_mul_of_pos_left d4 (Nat.mul_pos (Nat.mul_pos hd1 hd2) hd3)
    calc (d4 : ℝ) ≤ (Dstar : ℝ) := by exact_mod_cast h4
      _ ≤ ((S.D0 g0 : ℝ)) ^ 2 := by exact_mod_cast hDstar_nat
      _ ≤ (B ^ (1 / 100 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hD0 2
      _ = B ^ (2 / 100 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hBpos.le]; norm_num
  have hq_le_prod : (q : ℝ) ≤ (S.B4 : ℝ) * (d4 : ℝ) * |(q2 : ℝ)| * |(q3 : ℝ)| := by
    have hC0_ge1 : (1 : ℝ) ≤ (C0' : ℝ) := by exact_mod_cast hC0'_pos
    have heq : (q : ℝ) * (C0' : ℝ) = (S.B4 : ℝ) * (d4 : ℝ) * |(q2 : ℝ)| * |(q3 : ℝ)| := by
      have : ((q * C0' : ℕ) : ℝ) = ((S.B4 * d4 * q2.natAbs * q3.natAbs : ℕ) : ℝ) := by
        rw [hq_mul_C0']
      simpa [Nat.cast_mul, natCast_natAbs_real] using this
    nlinarith
  have hnmin_ge1 : (1 : ℝ) ≤ (nmin : ℝ) := by
    have : 1 ≤ nmin := by rw [← hgnmin]; exact (hT_props qmin hqmin).1
    exact_mod_cast this
  have hnmin_lt : (nmin : ℝ) < 2 * (b.M : ℝ) / (S.Mbad : ℝ) := by
    rw [← hgnmin]; exact (hT_props qmin hqmin).2.2.2.1
  have hparams := shiu_param_bounds hB
    (by exact_mod_cast hMbad_pos : (1 : ℝ) ≤ S.Mbad) hMbad_le
    (Nat.cast_nonneg _) hB4_le_Mbad (Nat.cast_nonneg _) hd4_le
    (lt_min hpeak.1 (lt_trans (Real.rpow_lt_rpow_of_exponent_lt hB1 (by norm_num)) hpeak.2))
    (min_le_right _ _) hbM_lt hnmin_ge1 hnmin_lt
    (by exact_mod_cast hq_pos) hq_le_prod
    (abs_nonneg _) hq2_lt_2B (abs_nonneg _) hq3_lt_2B rfl rfl rfl
  rcases hparams with ⟨hy_le_5, hy_ge2, hx_ge_y, hx_ge_exp, hx_half_le_y,
    hq_lt, hq_le_y34, hz_lo, hz_hi, hzx, hlogx_pos⟩
  have hq_ge : ((B0 : ℝ) * (d4 : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ)) /
      ((S.B2 : ℝ) * (S.B3 : ℝ)) ≤ (q : ℝ) := by
    have h2 : (b.Q2' : ℝ) / (S.B2 : ℝ) ≤ (d2 : ℝ) * |(q2'' : ℝ)| := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (S.B2 : ℝ) * (d2 : ℝ))).mp hq2_lo
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (S.B2 : ℝ))]
      linarith
    have h3 : (b.Q3' : ℝ) / (S.B3 : ℝ) ≤ (d3 : ℝ) * |(q3'' : ℝ)| := by
      rw [hq3''_abs]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (S.B3 : ℝ) * (d3 : ℝ))).mp hq3_lo
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (S.B3 : ℝ))]
      linarith
    have hqr : (q : ℝ) = (B0 : ℝ) * (d4 : ℝ) *
        ((d2 : ℝ) * |(q2'' : ℝ)|) * ((d3 : ℝ) * |(q3'' : ℝ)|) := by
      have : (q : ℝ) = (B0 : ℝ) * (d2 : ℝ) * (d3 : ℝ) * (d4 : ℝ) *
          (q2''.natAbs : ℝ) * (q3''.natAbs : ℝ) := by rw [hq_eq]; push_cast; ring
      rw [this, natCast_natAbs_real, natCast_natAbs_real]; ring
    rw [hqr]
    calc ((B0 : ℝ) * (d4 : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ)) / ((S.B2 : ℝ) * (S.B3 : ℝ))
        = (B0 : ℝ) * (d4 : ℝ) * ((b.Q2' : ℝ) / (S.B2 : ℝ)) * ((b.Q3' : ℝ) / (S.B3 : ℝ)) := by ring
      _ ≤ (B0 : ℝ) * (d4 : ℝ) * ((d2 : ℝ) * |(q2'' : ℝ)|) * ((d3 : ℝ) * |(q3'' : ℝ)|) := by gcongr
  have hq_supp : ∀ r : ℕ, r.Prime → r ∣ q → ¬ ((r : ℤ) ∣ q3 * q2 ^ 2) → r ∣ S.Mbad * g0 := by
    intro r hr hrq hnd
    have hq_re : q = B0 * d4 * (d2 * q2''.natAbs) * (d3 * q3''.natAbs) := by rw [hq_eq]; ring
    rw [hq_re, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul] at hrq
    rcases hrq with ((hrB0 | hrd4) | hr2) | hr3
    · have hrS : r ∈ S.primes := by
        rw [hB0_prod, prime_dvd_prod_prime_pow_iff hSpr _ hr] at hrB0; exact hrB0.1
      have hrM : r ∣ S.Mbad := by
        unfold BadPrimeSpec.Mbad
        rw [prime_dvd_prod_prime_pow_iff hSpr _ hr]
        exact ⟨hrS, (hSval r hrS).e_pos⟩
      exact dvd_mul_of_dvd_left hrM _
    · have hrD : r ∣ Dstar := by rw [hDstar_eq]; exact dvd_mul_of_dvd_right hrd4 _
      rcases hDstar with h | h <;> rw [h] at hrD
      · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrD) _
      · rcases hr.dvd_mul.mp hrD with h1 | h2
        · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow h1) _
        · have hrE : r ∣ S.Eext := h2.trans S.gExt_dvd_Eext
          unfold BadPrimeSpec.Eext at hrE
          have hrS : r ∈ S.primes := ((prime_dvd_prod_prime_pow_iff hSpr _ hr).mp hrE).1
          have hrM : r ∣ S.Mbad := by
            unfold BadPrimeSpec.Mbad
            rw [prime_dvd_prod_prime_pow_iff hSpr _ hr]
            exact ⟨hrS, (hSval r hrS).e_pos⟩
          exact dvd_mul_of_dvd_left hrM _
    · exfalso; apply hnd
      have hrq2 : r ∣ q2.natAbs := by
        rw [hq2_eq, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
          mul_assoc]
        exact dvd_mul_of_dvd_right hr2 _
      have hrq2z : (r : ℤ) ∣ q2 := by simpa [← Int.natAbs_dvd_natAbs] using hrq2
      exact dvd_mul_of_dvd_right (dvd_pow hrq2z (by norm_num)) _
    · exfalso; apply hnd
      have hrq3 : r ∣ q3.natAbs := by
        rw [hq3_eq, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
          mul_assoc]
        exact dvd_mul_of_dvd_right hr3 _
      have hrq3z : (r : ℤ) ∣ q3 := by simpa [← Int.natAbs_dvd_natAbs] using hrq3
      exact dvd_mul_of_dvd_left hrq3z _
  have hf_mult := isShiuMult_shiuCubicFn (q3 * q2 ^ 2)
  have hsum_le_shiu :
      (∑ q4'' ∈ T, (rho3Count (g q4'') (q3 * q2 ^ 2) : ℝ)) ≤
        ∑ n ∈ (Finset.Ioc (Nat.floor (x' - y'')) (Nat.floor x')).filter
          (fun n : ℕ => (n : ℤ) ≡ a_prog [ZMOD (q : ℤ)]),
          shiuCubicFn (q3 * q2 ^ 2) n := by
    calc ∑ q4'' ∈ T, (rho3Count (g q4'') (q3 * q2 ^ 2) : ℝ)
        = ∑ q4'' ∈ T, shiuCubicFn (q3 * q2 ^ 2) (g q4'') :=
          Finset.sum_congr rfl fun q4'' hq4'' => (hT_props q4'' hq4'').2.2.2.2
      _ = ∑ n ∈ T.image g, shiuCubicFn (q3 * q2 ^ 2) n :=
          (Finset.sum_image (fun x hx y hy hxy => hg_inj hx hy hxy)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn => by
            rcases Finset.mem_image.mp hn with ⟨q4'', hq4'', rfl⟩
            exact hmem_Ioc q4'' hq4'')
          (fun n _ _ => hf_mult.nonneg n)
  set z : ℝ := (y'' / (q : ℝ)) ^ (1 / 10 : ℝ)
  have hshiu_bd := hShiu (shiuCubicFn (q3 * q2 ^ 2)) hf_mult x' y''
    hy_ge2 hx_ge_y hx_ge_exp hx_half_le_y q a_prog hq_pos hq_le_y34 hgcd_a_q
  have heuler_bd := shiuEulerExp_factor_bound hMert hB hMbad_pos (by omega : 0 < g0) hcop_g0
    hq_pos hz_lo hz_hi hzx hq_lt hq_supp
  have hinv_q : (1 : ℝ) / (q : ℝ) ≤
      ((S.B2 : ℝ) * (S.B3 : ℝ)) / ((B0 : ℝ) * (d4 : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ)) := by
    rw [one_div, show ((S.B2 : ℝ) * (S.B3 : ℝ)) /
        ((B0 : ℝ) * (d4 : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ)) =
        (((B0 : ℝ) * (d4 : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ)) / ((S.B2 : ℝ) * (S.B3 : ℝ)))⁻¹ by
      rw [inv_div]]
    exact inv_anti₀ (by positivity) hq_ge
  have hy_div_q : y'' / (q : ℝ) ≤
      5 * (M_min / (S.Mbad : ℝ)) *
        (((S.B2 : ℝ) * (S.B3 : ℝ)) / ((B0 : ℝ) * (d4 : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ))) := by
    calc y'' / (q : ℝ) = y'' * (1 / (q : ℝ)) := by rw [mul_one_div]
      _ ≤ (5 * M_min / (S.Mbad : ℝ)) *
          (((S.B2 : ℝ) * (S.B3 : ℝ)) / ((B0 : ℝ) * (d4 : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ))) :=
          mul_le_mul hy_le_5 hinv_q (by positivity) (by positivity)
      _ = 5 * (M_min / (S.Mbad : ℝ)) *
          (((S.B2 : ℝ) * (S.B3 : ℝ)) / ((B0 : ℝ) * (d4 : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ))) := by
          ring
  have hq_ne : (q : ℝ) ≠ 0 := by positivity
  have htotq_ne : (Nat.totient q : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq_pos).ne'
  have hfinal_mul :
      C_shiu * (y'' / (q : ℝ)) *
        (((q : ℝ) / (Nat.totient q : ℝ)) *
          (shiuEulerExp (shiuCubicFn (q3 * q2 ^ 2)) z q / Real.log x')) ≤
      C_shiu * (5 * (M_min / (S.Mbad : ℝ)) *
          (((S.B2 : ℝ) * (S.B3 : ℝ)) / ((B0 : ℝ) * (d4 : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ)))) *
        ((Real.exp 4 * (Real.exp 1 * (2 : ℝ) ^ (22 : ℕ)) *
          Real.exp (2 * (Real.log 7 + C_mert))) *
          ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
          ((g0 : ℝ) / (Nat.totient g0 : ℝ)) *
          Real.exp (cubicCharSum B (q3 * q2 ^ 2))) := by
    have hnn : 0 ≤ ((q : ℝ) / (Nat.totient q : ℝ)) *
        (shiuEulerExp (shiuCubicFn (q3 * q2 ^ 2)) z q / Real.log x') := by
      unfold shiuEulerExp; positivity
    refine mul_le_mul (mul_le_mul_of_nonneg_left hy_div_q hCshiu_pos.le) heuler_bd hnn ?_
    have hmin_nn : 0 ≤ M_min := le_min (by positivity) hM_pos.le
    positivity
  calc (∑ q4'' ∈ T, (rho3Count (g q4'') (q3 * q2 ^ 2) : ℝ))
      ≤ C_shiu * (y'' / ((Nat.totient q : ℝ) * Real.log x')) *
          shiuEulerExp (shiuCubicFn (q3 * q2 ^ 2)) z q := hsum_le_shiu.trans hshiu_bd
    _ = C_shiu * (y'' / (q : ℝ)) *
          (((q : ℝ) / (Nat.totient q : ℝ)) *
            (shiuEulerExp (shiuCubicFn (q3 * q2 ^ 2)) z q / Real.log x')) :=
          shiu_mul_div_rearr _ _ _ _ _ _ hq_ne htotq_ne hlogx_pos.ne'
    _ ≤ _ := hfinal_mul
    _ = (C_shiu * 5 * (Real.exp 4 * (Real.exp 1 * (2 : ℝ) ^ (22 : ℕ)) *
          Real.exp (2 * (Real.log 7 + C_mert)))) *
          (M_min / (S.Mbad : ℝ)) *
          (((S.B2 : ℝ) * (S.B3 : ℝ)) / ((B0 : ℝ) * (d4 : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ))) *
          ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
          ((g0 : ℝ) / (Nat.totient g0 : ℝ)) *
          Real.exp (cubicCharSum B (q3 * q2 ^ 2)) := by ring

theorem step3b_inner_q4_sum :
    ∃ C : ℝ, 0 < C ∧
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
        C * (min ((b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ)) (b.M : ℝ) / (S.Mbad : ℝ)) *
          (((S.B2 : ℝ) * (S.B3 : ℝ)) / ((B0 : ℝ) * (d4 : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ))) *
          ((S.Mbad : ℝ) / (Nat.totient S.Mbad : ℝ)) *
          ((g0 : ℝ) / (Nat.totient g0 : ℝ)) *
          Real.exp (cubicCharSum B (q3 * q2 ^ 2)) := by
  rcases shiu_upper_bound with ⟨C_shiu, hCshiu_pos, hShiu⟩
  rcases sum_inv_prime_interval_le with ⟨C_mert, hCmert_pos, hMert⟩
  refine ⟨C_shiu * 5 * (Real.exp 4 * (Real.exp 1 * (2 : ℝ) ^ (22 : ℕ)) *
      Real.exp (2 * (Real.log 7 + C_mert))), by positivity, ?_⟩
  intro B hB box hbox b hb g0 S hg0 hSadm hcop_g0 hAMbad hD0
    Dstar d1 d2 d3 d4 hDstar hd1 hd2 hd3 hd4 hDstar_eq
    σm σ3 σ4 hσm hσ3 hσ4
    v1'' q2'' q3'' _ _ hq2_lo hq2_hi hq3_lo hq3_hi
    v1 q2 q3 C0' B0 hv1_eq hq2_eq hq3_eq hC0'_eq hB0_eq
  have hpeak : B ^ (294 / 100 : ℝ) < (b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ) ∧
      B ^ (298 / 100 : ℝ) < (b.M : ℝ) := by
    cases box with
    | inl b1 =>
      dsimp only at hb hbox
      rw [hb]
      have h := (peak_box_lower_bounds hB).1 b1 hbox.1 hbox.2
      exact ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1⟩
    | inr b2 =>
      dsimp only at hb hbox
      rw [hb]
      have h := (peak_box_lower_bounds hB).2 b2 hbox.1 hbox.2
      exact ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩
  refine step3b_inner_q4_sum_aux hCshiu_pos hShiu hMert hB hpeak
    hg0 hSadm hcop_g0 hAMbad hD0 hDstar hd1 hd2 hd3 hd4 hDstar_eq
    hσm hσ3 hσ4 hq2_lo hq2_hi hq3_lo hq3_hi hv1_eq hq2_eq hq3_eq hC0'_eq hB0_eq _ ?_
  intro q4'' hq4''
  rcases mem_filter_prop hq4'' with ⟨hlo, hhi, p, d, hd_box, hreal, hsign⟩
  clear hq4''
  have hbox_info : (p.D : ℝ) < 2 * B ^ 4 ∧ d.IsNondeg ∧ d.toBoxR1 = b := by
    cases box with
    | inl b1 =>
      dsimp only at hb hd_box
      exact ⟨hd_box.2.1, hd_box.2.2.1, hd_box.2.2.2.1.trans hb.symm⟩
    | inr b2 =>
      dsimp only at hb hd_box
      exact ⟨hd_box.2.1, hd_box.2.2.1, (congrArg BoxR2.toBoxR1 hd_box.2.2.2.1).trans hb.symm⟩
  exact ⟨hlo, hhi, p, d, hbox_info.1, hbox_info.2.1, hbox_info.2.2, hreal, hsign⟩

end Cl3SecondMoment
end
