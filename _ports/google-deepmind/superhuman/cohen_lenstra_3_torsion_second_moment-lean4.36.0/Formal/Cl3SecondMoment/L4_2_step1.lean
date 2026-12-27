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
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_m1_zero_quartic
import Formal.Cl3SecondMoment.L3_2_exists
import Formal.Cl3SecondMoment.L3_2_ids
import Formal.Cl3SecondMoment.L3_2_quad
import Formal.Cl3SecondMoment.L3_3
import Formal.Cl3SecondMoment.L4_2_cube_ratio
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma isPrimVec3_iff (a b c : ℤ) :
    IsPrimVec ![a, b, c] ↔ Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1 := by
  unfold IsPrimVec
  have h : Finset.gcd Finset.univ (fun i : Fin 3 => (![a, b, c] i).natAbs) =
      Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs := by
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd
      · apply Nat.dvd_gcd
        · exact Finset.gcd_dvd (Finset.mem_univ (0 : Fin 3))
        · exact Finset.gcd_dvd (Finset.mem_univ (1 : Fin 3))
      · exact Finset.gcd_dvd (Finset.mem_univ (2 : Fin 3))
    · apply Finset.dvd_gcd
      intro i _
      fin_cases i
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      · exact Nat.gcd_dvd_right _ _
  rw [h]

private lemma span_intCast_eq_span_natAbs {R : Type*} [CommRing R] (z : ℤ) :
    Ideal.span {(z : R)} = Ideal.span {(z.natAbs : R)} := by
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    simp
  · conv_lhs => rw [h]
    simp [Ideal.span_singleton_neg]

private lemma imagQuad_intCast (D : ℕ) (z : ℤ) :
    (z : ImagQuadField D) = ⟨(z : ℚ), 0⟩ := by
  ext <;> simp

private lemma ringOfIntegers_coe_natCast (D : ℕ) [Fact (IsNegFundDisc D)] (n : ℕ) :
    ((n : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) =
      (n : ImagQuadField D) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact congrArg (· + 1) ih

private lemma ringOfIntegers_coe_intCast (D : ℕ) [Fact (IsNegFundDisc D)] (z : ℤ) :
    ((z : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) =
      (z : ImagQuadField D) := by
  cases z with
  | ofNat n =>
    have h : Int.ofNat n = (n : ℤ) := rfl
    rw [h, Int.cast_natCast, Int.cast_natCast]
    exact ringOfIntegers_coe_natCast D n
  | negSucc n =>
    rw [Int.cast_negSucc, Int.cast_negSucc]
    exact congrArg Neg.neg (ringOfIntegers_coe_natCast D (n + 1))

private lemma datum_a2_ne_a3 {p : Rank2Pair} (d : Rank2Datum p) : d.a2 ≠ d.a3 := by
  classical
  intro h23
  have hc2_eq : d.c2 = d.c1 * d.c2 :=
    calc d.c2 = ClassGroup.mk0 ⟨d.a2, ideal_mem_nonZeroDivisors_of_ne_bot d.ha2_prim.1⟩ :=
          d.ha2_class.symm
      _ = ClassGroup.mk0 ⟨d.a3, ideal_mem_nonZeroDivisors_of_ne_bot d.ha3_prim.1⟩ := by
          congr 1
          exact Subtype.ext h23
      _ = d.c1 * d.c2 := d.ha3_class
  have hc1_one : d.c1 = 1 := by
    have h := congrArg (· * d.c2⁻¹) hc2_eq
    simpa [mul_assoc] using h.symm
  have hc2_3 : d.c2 ^ 3 = 1 := p.pow_three_eq_one d.hc2
  have hmem : ∀ x ∈ p.H, x = 1 ∨ x = d.c2 ∨ x = d.c2 ^ 2 := by
    intro x hx
    rw [d.hH_gen] at hx
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · rintro y (rfl | rfl)
      · exact Or.inl hc1_one
      · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · rintro y z _ _ (rfl | rfl | rfl) (rfl | rfl | rfl)
      · exact Or.inl (one_mul 1)
      · exact Or.inr (Or.inl (one_mul _))
      · exact Or.inr (Or.inr (one_mul _))
      · exact Or.inr (Or.inl (mul_one _))
      · exact Or.inr (Or.inr (sq d.c2).symm)
      · exact Or.inl (by rw [← pow_succ', hc2_3])
      · exact Or.inr (Or.inr (mul_one _))
      · exact Or.inl (by rw [← pow_succ, hc2_3])
      · refine Or.inr (Or.inl ?_)
        calc d.c2 ^ 2 * d.c2 ^ 2 = d.c2 ^ 2 * (d.c2 * d.c2) := by rw [sq]
          _ = (d.c2 ^ 2 * d.c2) * d.c2 := (mul_assoc _ _ _).symm
          _ = d.c2 ^ 3 * d.c2 := by rw [← pow_succ]
          _ = 1 * d.c2 := by rw [hc2_3]
          _ = d.c2 := one_mul _
    · rintro y _ (rfl | rfl | rfl)
      · exact Or.inl inv_one
      · exact Or.inr (Or.inr (inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hc2_3])))
      · exact Or.inr (Or.inl (inv_eq_of_mul_eq_one_right (by rw [← pow_succ, hc2_3])))
  let f : p.H → Fin 3 := fun x =>
    if x.1 = 1 then 0 else if x.1 = d.c2 then 1 else 2
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    rcases hmem x.1 x.2 with hx1 | hx2 | hx3 <;>
    rcases hmem y.1 y.2 with hy1 | hy2 | hy3
    · rw [hx1, hy1]
    · simp only [f, hx1, hy2, ↓reduceIte] at hxy
      split_ifs at hxy with h <;> simp_all
    · simp only [f, hx1, hy3, ↓reduceIte] at hxy
      split_ifs at hxy with h1 h2 <;> simp_all
    · simp only [f, hx2, hy1, ↓reduceIte] at hxy
      split_ifs at hxy with h <;> simp_all
    · rw [hx2, hy2]
    · simp only [f, hx2, hy3, ↓reduceIte] at hxy
      split_ifs at hxy with h1 h2 h3 <;> simp_all
    · simp only [f, hx3, hy1, ↓reduceIte] at hxy
      split_ifs at hxy with h1 h2 <;> simp_all
    · simp only [f, hx3, hy2, ↓reduceIte] at hxy
      split_ifs at hxy with h1 h2 h3 <;> simp_all
    · rw [hx3, hy3]
  have hle : Nat.card p.H ≤ Nat.card (Fin 3) :=
    Nat.card_le_card_of_injective f hf
  rw [p.natCard_eq_nine, Nat.card_fin] at hle
  omega

private lemma datum_not_vw_eq_suq {p : Rank2Pair} (d : Rank2Datum p) (hv1 : 1 ≤ d.v1)
    (s : ℤ) (hw2 : d.v1 * d.w2 = s * d.u1 * d.q2) (hw3 : d.v1 * d.w3 = s * d.u1 * d.q3) :
    False := by
  have hq2_ne : d.q2 ≠ 0 := (datum_q_ne_zero_and_gcd d 0).1
  have hq3_ne : d.q3 ≠ 0 := (datum_q_ne_zero_and_gcd d 1).1
  have hfield1 :
      (d.q3 : ImagQuadField p.D) * (d.v1 : ImagQuadField p.D) * (d.alpha2 : ImagQuadField p.D) =
      (d.q2 : ImagQuadField p.D) * (d.v1 : ImagQuadField p.D) * (d.alpha3 : ImagQuadField p.D) := by
    rw [d.halpha2_eq, d.halpha3_eq, imagQuad_intCast, imagQuad_intCast, imagQuad_intCast]
    have hw2q : (d.v1 : ℚ) * (d.w2 : ℚ) = (s : ℚ) * (d.u1 : ℚ) * (d.q2 : ℚ) := by
      exact_mod_cast hw2
    have hw3q : (d.v1 : ℚ) * (d.w3 : ℚ) = (s : ℚ) * (d.u1 : ℚ) * (d.q3 : ℚ) := by
      exact_mod_cast hw3
    ext
    · simp only [ImagQuadField.mkHalf, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        mul_zero, zero_mul, add_zero]
      linear_combination ((d.q3 : ℚ) / 2) * hw2q - ((d.q2 : ℚ) / 2) * hw3q
    · simp only [ImagQuadField.mkHalf, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        mul_zero, zero_mul, add_zero]
      ring
  have hv1_ne : (d.v1 : ImagQuadField p.D) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hfield2 :
      (d.q3 : ImagQuadField p.D) * (d.alpha2 : ImagQuadField p.D) =
      (d.q2 : ImagQuadField p.D) * (d.alpha3 : ImagQuadField p.D) := by
    apply mul_left_cancel₀ hv1_ne
    linear_combination hfield1
  have hring :
      (d.q3 : NumberField.RingOfIntegers (ImagQuadField p.D)) * d.alpha2 =
      (d.q2 : NumberField.RingOfIntegers (ImagQuadField p.D)) * d.alpha3 := by
    apply Subtype.ext
    change ((d.q3 : NumberField.RingOfIntegers (ImagQuadField p.D)) : ImagQuadField p.D) *
        (d.alpha2 : ImagQuadField p.D) =
      ((d.q2 : NumberField.RingOfIntegers (ImagQuadField p.D)) : ImagQuadField p.D) *
        (d.alpha3 : ImagQuadField p.D)
    rw [ringOfIntegers_coe_intCast, ringOfIntegers_coe_intCast]
    exact hfield2
  have hspan :
      Ideal.span {(d.q3.natAbs : NumberField.RingOfIntegers (ImagQuadField p.D))} * d.a2 ^ 3 =
      Ideal.span {(d.q2.natAbs : NumberField.RingOfIntegers (ImagQuadField p.D))} * d.a3 ^ 3 := by
    rw [← d.halpha2_span, ← d.halpha3_span, ← span_intCast_eq_span_natAbs d.q3,
      ← span_intCast_eq_span_natAbs d.q2,
      Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton, hring]
  have h23 := primitive_ideal_cube_ratio_eq d.ha2_prim d.ha3_prim
    (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hq2_ne))
    (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hq3_ne)) hspan
  exact datum_a2_ne_a3 d h23

private lemma coprime_y_r_of_q_eq {pair : Rank2Pair} (d : Rank2Datum pair) (i : Fin 3)
    (g : ℕ) (r : ℤ) (hq : d.qF i = (g : ℤ) * r ^ 3) :
    Nat.Coprime (d.yF i) r.natAbs := by
  have hL3 := datum_q_ne_zero_and_gcd d i
  have hq_ne : (d.qF i).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hL3.1
  have hq_abs : (d.qF i).natAbs = g * r.natAbs ^ 3 := by
    rw [hq, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra h
  rcases Nat.exists_prime_and_dvd h with ⟨q, hqp, hqd⟩
  have hqy : q ∣ d.yF i := dvd_trans hqd (Nat.gcd_dvd_left _ _)
  have hqr : q ∣ r.natAbs := dvd_trans hqd (Nat.gcd_dvd_right _ _)
  have hq3 : q ^ 3 ∣ (d.qF i).natAbs := by
    rw [hq_abs]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqr 3) g
  have hfac_ge : 3 ≤ (d.qF i).natAbs.factorization q :=
    (hqp.pow_dvd_iff_le_factorization hq_ne).mp hq3
  have hcases := hL3.2.2.2.2.2.2 q hqp hqy
  by_cases hD : q ∣ pair.D
  · have := (hcases.2 hD).2
    omega
  · have := hcases.1 hD
    omega

private lemma r_abs_lt_cbrt_two_B {B : ℝ} {g : ℕ} (hg : 1 ≤ g) {r q : ℤ}
    (hq : q = (g : ℤ) * r ^ 3) (hq_lt : |(q : ℝ)| < 2 * B) :
    |(r : ℝ)| < (2 * B) ^ ((1 : ℝ) / 3) := by
  have hg_ge : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hq_abs : |(q : ℝ)| = (g : ℝ) * |(r : ℝ)| ^ 3 := by
    rw [hq]
    push_cast
    rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (g : ℝ))]
  have hr3_lt : |(r : ℝ)| ^ 3 < 2 * B := by
    have hle : |(r : ℝ)| ^ 3 ≤ (g : ℝ) * |(r : ℝ)| ^ 3 :=
      le_mul_of_one_le_left (by positivity) hg_ge
    linarith only [hle, hq_abs, hq_lt]
  have hlt : (|(r : ℝ)| ^ 3) ^ ((1 : ℝ) / 3) < (2 * B) ^ ((1 : ℝ) / 3) :=
    Real.rpow_lt_rpow (by positivity) hr3_lt (by norm_num)
  have hpow : (|(r : ℝ)| ^ 3) ^ ((1 : ℝ) / 3) = |(r : ℝ)| := by
    rw [← Real.rpow_natCast |(r : ℝ)| 3, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  rwa [hpow] at hlt

private lemma coprime_pair_of_m1_zero (a b c ya yb yc d' : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hya : 1 ≤ ya) (hyb : 1 ≤ yb)
    (hprim : Nat.gcd (Nat.gcd a b) c = 1)
    (hca : Nat.Coprime ya a) (hcb : Nat.Coprime yb b)
    (hd'_sq : d' ^ 2 = b ^ 2 * c ^ 2 * ya + a ^ 2 * c ^ 2 * yb + a ^ 2 * b ^ 2 * yc)
    (hdvd : d' * (a * b * c) ^ 2 ∣
      (b ^ 2 * c ^ 2 * ya) * (a ^ 2 * c ^ 2 * yb) +
      (b ^ 2 * c ^ 2 * ya) * (a ^ 2 * b ^ 2 * yc) +
      (a ^ 2 * c ^ 2 * yb) * (a ^ 2 * b ^ 2 * yc)) :
    Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra h
  rcases Nat.exists_prime_and_dvd h with ⟨q, hqp, hqd⟩
  have hqa : q ∣ a := dvd_trans hqd (Nat.gcd_dvd_left _ _)
  have hqb : q ∣ b := dvd_trans hqd (Nat.gcd_dvd_right _ _)
  have hqc : ¬ q ∣ c := by
    intro hqc
    have : q ∣ Nat.gcd (Nat.gcd a b) c := Nat.dvd_gcd (Nat.dvd_gcd hqa hqb) hqc
    rw [hprim] at this
    exact hqp.not_dvd_one this
  have hqya : ¬ q ∣ ya := by
    intro hqya
    have : q ∣ Nat.gcd ya a := Nat.dvd_gcd hqya hqa
    rw [hca.gcd_eq_one] at this
    exact hqp.not_dvd_one this
  have hqyb : ¬ q ∣ yb := by
    intro hqyb
    have : q ∣ Nat.gcd yb b := Nat.dvd_gcd hqyb hqb
    rw [hcb.gcd_eq_one] at this
    exact hqp.not_dvd_one this
  have hqd' : q ∣ d' := by
    have hq_sq : q ∣ d' ^ 2 := by
      rw [hd'_sq]
      refine dvd_add (dvd_add ?_ ?_) ?_
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow hqb (by norm_num)) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow hqa (by norm_num)) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow hqa (by norm_num)) _) _
    exact hqp.dvd_of_dvd_pow hq_sq
  set e1 := a.factorization q
  set e2 := b.factorization q
  have he1 : 1 ≤ e1 := (hqp.dvd_iff_one_le_factorization (by omega)).mp hqa
  have he2 : 1 ≤ e2 := (hqp.dvd_iff_one_le_factorization (by omega)).mp hqb
  have hqe1 : q ^ e1 ∣ a := Nat.ordProj_dvd a q
  have hqe2 : q ^ e2 ∣ b := Nat.ordProj_dvd b q
  have hq_lhs : q ^ (2 * e1 + 2 * e2 + 1) ∣ d' * (a * b * c) ^ 2 := by
    have h1 : q ^ (2 * e1 + 2 * e2) ∣ (a * b * c) ^ 2 := by
      rw [show (a * b * c) ^ 2 = a ^ 2 * b ^ 2 * c ^ 2 by ring, pow_add]
      refine dvd_mul_of_dvd_left (mul_dvd_mul ?_ ?_) _
      · rw [mul_comm, pow_mul]
        exact pow_dvd_pow_of_dvd hqe1 2
      · rw [mul_comm, pow_mul]
        exact pow_dvd_pow_of_dvd hqe2 2
    rw [pow_succ']
    exact mul_dvd_mul hqd' h1
  have hq_S : q ^ (2 * e1 + 2 * e2 + 1) ∣
      (b ^ 2 * c ^ 2 * ya) * (a ^ 2 * c ^ 2 * yb) +
      ((b ^ 2 * c ^ 2 * ya) * (a ^ 2 * b ^ 2 * yc) +
      (a ^ 2 * c ^ 2 * yb) * (a ^ 2 * b ^ 2 * yc)) :=
    dvd_trans hq_lhs (by rwa [add_assoc] at hdvd)
  have hq_t2 : q ^ (2 * e1 + 2 * e2 + 1) ∣ (b ^ 2 * c ^ 2 * ya) * (a ^ 2 * b ^ 2 * yc) := by
    rw [show (b ^ 2 * c ^ 2 * ya) * (a ^ 2 * b ^ 2 * yc) =
        (a ^ 2 * b ^ 4) * (c ^ 2 * ya * yc) by ring]
    refine dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow q (by omega : 2 * e1 + 2 * e2 + 1 ≤
        2 * e1 + 4 * e2)) ?_) _
    rw [pow_add]
    exact mul_dvd_mul
      (by rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hqe1 2)
      (by rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hqe2 4)
  have hq_t3 : q ^ (2 * e1 + 2 * e2 + 1) ∣ (a ^ 2 * c ^ 2 * yb) * (a ^ 2 * b ^ 2 * yc) := by
    rw [show (a ^ 2 * c ^ 2 * yb) * (a ^ 2 * b ^ 2 * yc) =
        (a ^ 4 * b ^ 2) * (c ^ 2 * yb * yc) by ring]
    refine dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow q (by omega : 2 * e1 + 2 * e2 + 1 ≤
        4 * e1 + 2 * e2)) ?_) _
    rw [pow_add]
    exact mul_dvd_mul
      (by rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hqe1 4)
      (by rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hqe2 2)
  have hq_t1 : q ^ (2 * e1 + 2 * e2 + 1) ∣ (b ^ 2 * c ^ 2 * ya) * (a ^ 2 * c ^ 2 * yb) :=
    (Nat.dvd_add_left (dvd_add hq_t2 hq_t3)).mp hq_S
  have ht1_ne : (b ^ 2 * c ^ 2 * ya) * (a ^ 2 * c ^ 2 * yb) ≠ 0 := by positivity
  have hle : 2 * e1 + 2 * e2 + 1 ≤
      ((b ^ 2 * c ^ 2 * ya) * (a ^ 2 * c ^ 2 * yb)).factorization q :=
    (hqp.pow_dvd_iff_le_factorization ht1_ne).mp hq_t1
  have hfc : c.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqc
  have hfya : ya.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqya
  have hfyb : yb.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqyb
  have hval : ((b ^ 2 * c ^ 2 * ya) * (a ^ 2 * c ^ 2 * yb)).factorization q = 2 * e1 + 2 * e2 := by
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hfc, hfya, hfyb, mul_zero, add_zero]
    change 2 * e2 + 2 * e1 = 2 * e1 + 2 * e2
    ring
  omega

private lemma coprime_d'_of_m1_zero (a b c ya yb yc d' : ℕ)
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hya : Nat.Coprime ya a)
    (hd'_sq : d' ^ 2 = b ^ 2 * c ^ 2 * ya + a ^ 2 * c ^ 2 * yb + a ^ 2 * b ^ 2 * yc) :
    Nat.Coprime d' a := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra h
  rcases Nat.exists_prime_and_dvd h with ⟨q, hqp, hqd⟩
  have hqd' : q ∣ d' := dvd_trans hqd (Nat.gcd_dvd_left _ _)
  have hqa : q ∣ a := dvd_trans hqd (Nat.gcd_dvd_right _ _)
  have hq_sq : q ∣ b ^ 2 * c ^ 2 * ya + (a ^ 2 * c ^ 2 * yb + a ^ 2 * b ^ 2 * yc) := by
    rw [← add_assoc, ← hd'_sq]
    exact dvd_pow hqd' (by norm_num)
  have hq_rest : q ∣ a ^ 2 * c ^ 2 * yb + a ^ 2 * b ^ 2 * yc :=
    dvd_add
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow hqa (by norm_num)) _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow hqa (by norm_num)) _) _)
  have hq_za : q ∣ b ^ 2 * c ^ 2 * ya := (Nat.dvd_add_left hq_rest).mp hq_sq
  rcases hqp.dvd_mul.mp hq_za with hqbc | hqya
  · rcases hqp.dvd_mul.mp hqbc with hqb2 | hqc2
    · have hqb : q ∣ b := hqp.dvd_of_dvd_pow hqb2
      exact hqp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hqa hqb)
    · have hqc : q ∣ c := hqp.dvd_of_dvd_pow hqc2
      exact hqp.not_dvd_one (hac.gcd_eq_one ▸ Nat.dvd_gcd hqa hqc)
  · exact hqp.not_dvd_one (hya.gcd_eq_one ▸ Nat.dvd_gcd hqya hqa)

set_option maxHeartbeats 400000 in
theorem m1_zero_step1_reduction
    {p : Rank2Pair} (d : Rank2Datum p) {B : ℝ}
    (hB : 2 ≤ B)
    (hD_ge : B ^ 4 ≤ (p.D : ℝ))
    (hD_lt : (p.D : ℝ) < 2 * B ^ 4)
    (hv1 : 1 ≤ d.v1)
    (hM1 : d.M1 = 0) :
    ∃! x : ℤ × ℤ × ℤ × ℕ × ℕ × ℤ,
      ∃ (r2 r3 r4 : ℤ) (g d' : ℕ) (σ : ℤ),
        x = (r2, r3, r4, g, d', σ) ∧
        ∃ Z2 Z3 Z4 S2 : ℤ,
          Z2 = r3 ^ 2 * r4 ^ 2 * (d.y2 : ℤ) ∧
          Z3 = r2 ^ 2 * r4 ^ 2 * (d.y3 : ℤ) ∧
          Z4 = r2 ^ 2 * r3 ^ 2 * (d.y4 : ℤ) ∧
          S2 = Z2 * Z3 + Z2 * Z4 + Z3 * Z4 ∧
          (IsPrimVec ![r2, r3, r4] ∧
            0 < r2 * r3 * r4 ∧
            1 ≤ g ∧
            1 ≤ d' ∧
            (σ = 1 ∨ σ = -1)) ∧
          IsM1ZeroTuple B (M1ZeroTuple.mk r2 r3 r4 d' d.y2 d.y3 p.D g) ∧
          (1 ≤ Z2 ∧ 1 ≤ Z3 ∧ 1 ≤ Z4) ∧
          (d.v1 = (g : ℤ) * r2 * r3 * r4 ∧
            d.q2 = (g : ℤ) * r2 ^ 3 ∧
            d.q3 = (g : ℤ) * r3 ^ 3 ∧
            d.q4 = (g : ℤ) * r4 ^ 3 ∧
            d.n2 = σ * (g : ℤ) * (d' : ℤ) * r2 ∧
            d.n3 = σ * (g : ℤ) * (d' : ℤ) * r3 ∧
            d.n4 = σ * (g : ℤ) * (d' : ℤ) * r4 ∧
            1 ≤ g ∧ (g : ℝ) < 2 * B ∧
            1 ≤ |r2| ∧ |(r2 : ℝ)| < (2 * B) ^ ((1 : ℝ) / 3) ∧
            1 ≤ |r3| ∧ |(r3 : ℝ)| < (2 * B) ^ ((1 : ℝ) / 3) ∧
            1 ≤ |r4| ∧ |(r4 : ℝ)| < (2 * B) ^ ((1 : ℝ) / 3)) ∧
          (Nat.Coprime r2.natAbs r3.natAbs ∧
            Nat.Coprime r2.natAbs r4.natAbs ∧
            Nat.Coprime r3.natAbs r4.natAbs ∧
            Nat.Coprime d.y2 r2.natAbs ∧
            Nat.Coprime d.y3 r3.natAbs ∧
            Nat.Coprime d.y4 r4.natAbs ∧
            Nat.Coprime d' (r2 * r3 * r4).natAbs) ∧
          ((d' : ℤ) ^ 2 = Z2 + Z3 + Z4 ∧
            σ * (d' : ℤ) * (r2 * r3 * r4) ^ 2 * d.u1 = -S2 ∧
            (p.D : ℤ) * (g : ℤ) ^ 2 * (r2 * r3 * r4) ^ 6 * (d' : ℤ) ^ 2 =
              4 * (d' : ℤ) ^ 2 * Z2 * Z3 * Z4 - S2 ^ 2) := by
  have hids := datum_syzygy_and_norms d
  have hnorm_beta1 : d.u1 ^ 2 + (p.D : ℤ) * d.v1 ^ 2 =
      4 * (d.y2 : ℤ) * (d.y3 : ℤ) * (d.y4 : ℤ) := hids.2.1.1.1
  have hnorm_a2 : d.w2 ^ 2 + (p.D : ℤ) * d.q2 ^ 2 = 4 * (d.y2 : ℤ) ^ 3 := hids.2.1.2.1.1
  have hnorm_a3 : d.w3 ^ 2 + (p.D : ℤ) * d.q3 ^ 2 = 4 * (d.y3 : ℤ) ^ 3 := hids.2.1.2.1.2.1
  have hnorm_a4 : d.w4 ^ 2 + (p.D : ℤ) * d.q4 ^ 2 = 4 * (d.y4 : ℤ) ^ 3 := hids.2.1.2.1.2.2
  have hcross_n2 : 2 * (d.y2 : ℤ) * d.n2 = d.v1 * d.w2 - d.u1 * d.q2 := hids.2.2.1.2.1.1
  have hcross_n3 : 2 * (d.y3 : ℤ) * d.n3 = d.v1 * d.w3 - d.u1 * d.q3 := hids.2.2.1.2.1.2.1
  have hq0 := datum_norm_and_quad_eq d 0 1 2 (by decide) (by decide) (by decide)
  have hq1 := datum_norm_and_quad_eq d 1 0 2 (by decide) (by decide) (by decide)
  have hq2 := datum_norm_and_quad_eq d 2 0 1 (by decide) (by decide) (by decide)
  simp only [Rank2Datum.nF_zero, Rank2Datum.nF_one, Rank2Datum.nF_two,
    Rank2Datum.yF_zero, Rank2Datum.yF_one, Rank2Datum.yF_two,
    Rank2Datum.qF_zero, Rank2Datum.qF_one, Rank2Datum.qF_two, hM1, mul_zero] at hq0 hq1 hq2
  have hqn2 : d.q2 * d.n3 * d.n4 = d.v1 * d.n2 ^ 2 := sub_eq_zero.mp hq0.2
  have hqn3 : d.q3 * d.n2 * d.n4 = d.v1 * d.n3 ^ 2 := sub_eq_zero.mp hq1.2
  have hqn4 : d.q4 * d.n2 * d.n3 = d.v1 * d.n4 ^ 2 := sub_eq_zero.mp hq2.2
  -- Step 1: Nonvanishing of n2, n3, n4
  have hv1_ne0 : d.v1 ≠ 0 := by omega
  have hn_ne : d.n2 ≠ 0 ∧ d.n3 ≠ 0 ∧ d.n4 ≠ 0 := by
    have hnot23 : ¬ (d.n2 = 0 ∧ d.n3 = 0) := by
      rintro ⟨h2, h3⟩
      rw [h2, mul_zero] at hcross_n2
      rw [h3, mul_zero] at hcross_n3
      exact datum_not_vw_eq_suq d hv1 1
        (by linear_combination -hcross_n2) (by linear_combination -hcross_n3)
    refine ⟨?_, ?_, ?_⟩
    · intro h2
      have h3 : d.n3 = 0 := by
        rw [h2, mul_zero, zero_mul] at hqn3
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hqn3.symm).resolve_left hv1_ne0)
      exact hnot23 ⟨h2, h3⟩
    · intro h3
      have h2 : d.n2 = 0 := by
        rw [h3, mul_zero, zero_mul] at hqn2
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hqn2.symm).resolve_left hv1_ne0)
      exact hnot23 ⟨h2, h3⟩
    · intro h4
      have h2 : d.n2 = 0 := by
        rw [h4, mul_zero] at hqn2
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hqn2.symm).resolve_left hv1_ne0)
      have h3 : d.n3 = 0 := by
        rw [h4, mul_zero] at hqn3
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hqn3.symm).resolve_left hv1_ne0)
      exact hnot23 ⟨h2, h3⟩
  rcases hn_ne with ⟨hn2_ne, hn3_ne, hn4_ne⟩
  -- Step 2: Primitive factorization n_j = d0 * r_j with r2 * r3 * r4 > 0
  let c : ℕ := Nat.gcd (Nat.gcd d.n2.natAbs d.n3.natAbs) d.n4.natAbs
  have hc_pos : 0 < c := Nat.gcd_pos_of_pos_left _
    (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hn2_ne))
  have hc_dvd2 : (c : ℤ) ∣ d.n2 :=
    Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
  have hc_dvd3 : (c : ℤ) ∣ d.n3 :=
    Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  have hc_dvd4 : (c : ℤ) ∣ d.n4 :=
    Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  rcases hc_dvd2 with ⟨s2, hs2⟩
  rcases hc_dvd3 with ⟨s3, hs3⟩
  rcases hc_dvd4 with ⟨s4, hs4⟩
  have hs_gcd : Nat.gcd (Nat.gcd s2.natAbs s3.natAbs) s4.natAbs = 1 := by
    have h := calc c = Nat.gcd (Nat.gcd d.n2.natAbs d.n3.natAbs) d.n4.natAbs := rfl
      _ = Nat.gcd (Nat.gcd (c * s2.natAbs) (c * s3.natAbs)) (c * s4.natAbs) := by
          rw [hs2, hs3, hs4, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
      _ = c * Nat.gcd (Nat.gcd s2.natAbs s3.natAbs) s4.natAbs := by
          rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
    exact Nat.eq_of_mul_eq_mul_left hc_pos (by rw [mul_one]; exact h.symm)
  have hs2_ne : s2 ≠ 0 := by intro h; rw [h, mul_zero] at hs2; exact hn2_ne hs2
  have hs3_ne : s3 ≠ 0 := by intro h; rw [h, mul_zero] at hs3; exact hn3_ne hs3
  have hs4_ne : s4 ≠ 0 := by intro h; rw [h, mul_zero] at hs4; exact hn4_ne hs4
  have hs_prod_ne : s2 * s3 * s4 ≠ 0 := mul_ne_zero (mul_ne_zero hs2_ne hs3_ne) hs4_ne
  let sgn : ℤ := if 0 < s2 * s3 * s4 then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by simp only [sgn]; split_ifs <;> norm_num
  have hsgn_abs : sgn.natAbs = 1 := by simp only [sgn]; split_ifs <;> decide
  let d0 : ℤ := sgn * (c : ℤ)
  let r2 : ℤ := sgn * s2
  let r3 : ℤ := sgn * s3
  let r4 : ℤ := sgn * s4
  have hn2_eq : d.n2 = d0 * r2 := by
    dsimp only [d0, r2]
    calc d.n2 = (c : ℤ) * s2 := hs2
      _ = sgn ^ 2 * ((c : ℤ) * s2) := by rw [hsgn_sq, one_mul]
      _ = sgn * (c : ℤ) * (sgn * s2) := by ring
  have hn3_eq : d.n3 = d0 * r3 := by
    dsimp only [d0, r3]
    calc d.n3 = (c : ℤ) * s3 := hs3
      _ = sgn ^ 2 * ((c : ℤ) * s3) := by rw [hsgn_sq, one_mul]
      _ = sgn * (c : ℤ) * (sgn * s3) := by ring
  have hn4_eq : d.n4 = d0 * r4 := by
    dsimp only [d0, r4]
    calc d.n4 = (c : ℤ) * s4 := hs4
      _ = sgn ^ 2 * ((c : ℤ) * s4) := by rw [hsgn_sq, one_mul]
      _ = sgn * (c : ℤ) * (sgn * s4) := by ring
  have hr_prod_pos : 0 < r2 * r3 * r4 := by
    have hprod : r2 * r3 * r4 = sgn * (s2 * s3 * s4) := by
      dsimp only [r2, r3, r4]
      calc sgn * s2 * (sgn * s3) * (sgn * s4) = sgn ^ 2 * (sgn * (s2 * s3 * s4)) := by ring
        _ = sgn * (s2 * s3 * s4) := by rw [hsgn_sq, one_mul]
    rw [hprod]
    simp only [sgn]
    split_ifs with h
    · linarith only [h]
    · have : s2 * s3 * s4 < 0 := lt_of_le_of_ne (not_lt.mp h) hs_prod_ne
      linarith only [this]
  have hd0_ne : d0 ≠ 0 := by
    intro h; rw [h, zero_mul] at hn2_eq; exact hn2_ne hn2_eq
  have hr2_ne : r2 ≠ 0 := by intro h; rw [h, zero_mul, zero_mul] at hr_prod_pos; omega
  have hr3_ne : r3 ≠ 0 := by intro h; rw [h, mul_zero, zero_mul] at hr_prod_pos; omega
  have hr4_ne : r4 ≠ 0 := by intro h; rw [h, mul_zero] at hr_prod_pos; omega
  have hr_gcd : Nat.gcd (Nat.gcd r2.natAbs r3.natAbs) r4.natAbs = 1 := by
    dsimp only [r2, r3, r4]
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, hsgn_abs, one_mul, one_mul, one_mul]
    exact hs_gcd
  have hr_prim : IsPrimVec ![r2, r3, r4] := (isPrimVec3_iff r2 r3 r4).mpr hr_gcd
  -- Step 3: q_j * r_k * r_l = v1 * r_j ^ 2 and g := v1 / (r2 * r3 * r4)
  have hqr2 : d.q2 * r3 * r4 = d.v1 * r2 ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd0_ne)
    calc d0 ^ 2 * (d.q2 * r3 * r4) = d.q2 * (d0 * r3) * (d0 * r4) := by ring
      _ = d.q2 * d.n3 * d.n4 := by rw [← hn3_eq, ← hn4_eq]
      _ = d.v1 * d.n2 ^ 2 := hqn2
      _ = d.v1 * (d0 * r2) ^ 2 := by rw [hn2_eq]
      _ = d0 ^ 2 * (d.v1 * r2 ^ 2) := by ring
  have hqr3 : d.q3 * r2 * r4 = d.v1 * r3 ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd0_ne)
    calc d0 ^ 2 * (d.q3 * r2 * r4) = d.q3 * (d0 * r2) * (d0 * r4) := by ring
      _ = d.q3 * d.n2 * d.n4 := by rw [← hn2_eq, ← hn4_eq]
      _ = d.v1 * d.n3 ^ 2 := hqn3
      _ = d.v1 * (d0 * r3) ^ 2 := by rw [hn3_eq]
      _ = d0 ^ 2 * (d.v1 * r3 ^ 2) := by ring
  have hqr4 : d.q4 * r2 * r3 = d.v1 * r4 ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd0_ne)
    calc d0 ^ 2 * (d.q4 * r2 * r3) = d.q4 * (d0 * r2) * (d0 * r3) := by ring
      _ = d.q4 * d.n2 * d.n3 := by rw [← hn2_eq, ← hn3_eq]
      _ = d.v1 * d.n4 ^ 2 := hqn4
      _ = d.v1 * (d0 * r4) ^ 2 := by rw [hn4_eq]
      _ = d0 ^ 2 * (d.v1 * r4 ^ 2) := by ring
  have hq2_ne : d.q2 ≠ 0 := (datum_q_ne_zero_and_gcd d 0).1
  have hq3_ne : d.q3 ≠ 0 := (datum_q_ne_zero_and_gcd d 1).1
  have hq4_ne : d.q4 ≠ 0 := (datum_q_ne_zero_and_gcd d 2).1
  have hr_dvd_v1_nat : (r2 * r3 * r4).natAbs ∣ d.v1.natAbs := by
    have hprod_abs : (r2 * r3 * r4).natAbs = r2.natAbs * r3.natAbs * r4.natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul]
    rw [hprod_abs]
    have hne1 : r2.natAbs * r3.natAbs * r4.natAbs ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Int.natAbs_ne_zero.mpr hr2_ne) (Int.natAbs_ne_zero.mpr hr3_ne))
        (Int.natAbs_ne_zero.mpr hr4_ne)
    have hne2 : d.v1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hv1_ne0
    rw [← Nat.factorization_le_iff_dvd hne1 hne2]
    intro q
    by_cases hqp : q.Prime
    · have hnotall : ¬ (q ∣ r2.natAbs ∧ q ∣ r3.natAbs ∧ q ∣ r4.natAbs) := by
        rintro ⟨h2, h3, h4⟩
        have : q ∣ Nat.gcd (Nat.gcd r2.natAbs r3.natAbs) r4.natAbs :=
          Nat.dvd_gcd (Nat.dvd_gcd h2 h3) h4
        rw [hr_gcd] at this
        exact hqp.not_dvd_one this
      have hfac_lhs : (r2.natAbs * r3.natAbs * r4.natAbs).factorization q =
          r2.natAbs.factorization q + r3.natAbs.factorization q + r4.natAbs.factorization q := by
        rw [Nat.factorization_mul (mul_ne_zero (Int.natAbs_ne_zero.mpr hr2_ne)
              (Int.natAbs_ne_zero.mpr hr3_ne)) (Int.natAbs_ne_zero.mpr hr4_ne),
          Nat.factorization_mul (Int.natAbs_ne_zero.mpr hr2_ne) (Int.natAbs_ne_zero.mpr hr3_ne)]
        rfl
      rw [hfac_lhs]
      by_cases h2 : q ∣ r2.natAbs
      · by_cases h3 : q ∣ r3.natAbs
        · have h4 : ¬ q ∣ r4.natAbs := fun h4 => hnotall ⟨h2, h3, h4⟩
          have hf4 : r4.natAbs.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd h4
          have heq : d.q4.natAbs * r2.natAbs * r3.natAbs = d.v1.natAbs * r4.natAbs ^ 2 := by
            have := congrArg Int.natAbs hqr4
            simpa only [Int.natAbs_mul, Int.natAbs_pow] using this
          have hfv := congrArg (fun n => n.factorization q) heq
          rw [Nat.factorization_mul (mul_ne_zero (Int.natAbs_ne_zero.mpr hq4_ne)
                (Int.natAbs_ne_zero.mpr hr2_ne)) (Int.natAbs_ne_zero.mpr hr3_ne),
            Nat.factorization_mul (Int.natAbs_ne_zero.mpr hq4_ne) (Int.natAbs_ne_zero.mpr hr2_ne),
            Nat.factorization_mul hne2 (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hr4_ne)),
            Nat.factorization_pow] at hfv
          simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            hf4, mul_zero, add_zero] at hfv ⊢
          omega
        · have hf3 : r3.natAbs.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd h3
          have heq : d.q3.natAbs * r2.natAbs * r4.natAbs = d.v1.natAbs * r3.natAbs ^ 2 := by
            have := congrArg Int.natAbs hqr3
            simpa only [Int.natAbs_mul, Int.natAbs_pow] using this
          have hfv := congrArg (fun n => n.factorization q) heq
          rw [Nat.factorization_mul (mul_ne_zero (Int.natAbs_ne_zero.mpr hq3_ne)
                (Int.natAbs_ne_zero.mpr hr2_ne)) (Int.natAbs_ne_zero.mpr hr4_ne),
            Nat.factorization_mul (Int.natAbs_ne_zero.mpr hq3_ne) (Int.natAbs_ne_zero.mpr hr2_ne),
            Nat.factorization_mul hne2 (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hr3_ne)),
            Nat.factorization_pow] at hfv
          simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            hf3, mul_zero, add_zero] at hfv ⊢
          omega
      · have hf2 : r2.natAbs.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd h2
        have heq : d.q2.natAbs * r3.natAbs * r4.natAbs = d.v1.natAbs * r2.natAbs ^ 2 := by
          have := congrArg Int.natAbs hqr2
          simpa only [Int.natAbs_mul, Int.natAbs_pow] using this
        have hfv := congrArg (fun n => n.factorization q) heq
        rw [Nat.factorization_mul (mul_ne_zero (Int.natAbs_ne_zero.mpr hq2_ne)
              (Int.natAbs_ne_zero.mpr hr3_ne)) (Int.natAbs_ne_zero.mpr hr4_ne),
          Nat.factorization_mul (Int.natAbs_ne_zero.mpr hq2_ne) (Int.natAbs_ne_zero.mpr hr3_ne),
          Nat.factorization_mul hne2 (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hr2_ne)),
          Nat.factorization_pow] at hfv
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hf2, mul_zero, add_zero] at hfv ⊢
        omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hqp]
  rcases hr_dvd_v1_nat with ⟨g, hg_nat⟩
  have hv1_eq : d.v1 = (g : ℤ) * r2 * r3 * r4 := by
    have h1 : (d.v1.natAbs : ℤ) = d.v1 := Int.natAbs_of_nonneg (by omega)
    have h2 : ((r2 * r3 * r4).natAbs : ℤ) = r2 * r3 * r4 := Int.natAbs_of_nonneg (by omega)
    have h3 : (d.v1.natAbs : ℤ) = ((r2 * r3 * r4).natAbs : ℤ) * (g : ℤ) := by
      exact_mod_cast hg_nat
    rw [h1, h2] at h3
    linear_combination h3
  have hg_pos : 1 ≤ g := by
    by_contra h
    have hg0 : g = 0 := by omega
    rw [hg0, Nat.cast_zero, zero_mul, zero_mul, zero_mul] at hv1_eq
    omega
  have hq2_eq : d.q2 = (g : ℤ) * r2 ^ 3 := by
    apply mul_right_cancel₀ (mul_ne_zero hr3_ne hr4_ne)
    calc d.q2 * (r3 * r4) = d.q2 * r3 * r4 := by ring
      _ = d.v1 * r2 ^ 2 := hqr2
      _ = ((g : ℤ) * r2 * r3 * r4) * r2 ^ 2 := by rw [hv1_eq]
      _ = (g : ℤ) * r2 ^ 3 * (r3 * r4) := by ring
  have hq3_eq : d.q3 = (g : ℤ) * r3 ^ 3 := by
    apply mul_right_cancel₀ (mul_ne_zero hr2_ne hr4_ne)
    calc d.q3 * (r2 * r4) = d.q3 * r2 * r4 := by ring
      _ = d.v1 * r3 ^ 2 := hqr3
      _ = ((g : ℤ) * r2 * r3 * r4) * r3 ^ 2 := by rw [hv1_eq]
      _ = (g : ℤ) * r3 ^ 3 * (r2 * r4) := by ring
  have hq4_eq : d.q4 = (g : ℤ) * r4 ^ 3 := by
    apply mul_right_cancel₀ (mul_ne_zero hr2_ne hr3_ne)
    calc d.q4 * (r2 * r3) = d.q4 * r2 * r3 := by ring
      _ = d.v1 * r4 ^ 2 := hqr4
      _ = ((g : ℤ) * r2 * r3 * r4) * r4 ^ 2 := by rw [hv1_eq]
      _ = (g : ℤ) * r4 ^ 3 * (r2 * r3) := by ring
  -- Step 4: Archimedean bounds on y_j, q_j, g, r_j
  have hy_lt : ∀ y : ℕ, 3 * y ^ 2 ≤ p.D → (y : ℝ) < B ^ 2 := by
    intro y hy
    have hyR : 3 * (y : ℝ) ^ 2 ≤ (p.D : ℝ) := by exact_mod_cast hy
    have hB4 : (0 : ℝ) < B ^ 4 := by positivity
    have hsq : (y : ℝ) ^ 2 < (B ^ 2) ^ 2 := by nlinarith only [hyR, hD_lt, hB4]
    nlinarith only [hsq, show (0 : ℝ) ≤ (y : ℝ) by positivity, show (0 : ℝ) < B ^ 2 by positivity]
  have hy2_lt : (d.y2 : ℝ) < B ^ 2 := hy_lt d.y2 d.hy2_sq
  have hy3_lt : (d.y3 : ℝ) < B ^ 2 := hy_lt d.y3 d.hy3_sq
  have hy4_lt : (d.y4 : ℝ) < B ^ 2 := hy_lt d.y4 d.hy4_sq
  have hq_lt_aux : ∀ (w q : ℤ) (y : ℕ),
      w ^ 2 + (p.D : ℤ) * q ^ 2 = 4 * (y : ℤ) ^ 3 → (y : ℝ) < B ^ 2 → |(q : ℝ)| < 2 * B := by
    intro w q y hnorm hy
    have hnormR : (w : ℝ) ^ 2 + (p.D : ℝ) * (q : ℝ) ^ 2 = 4 * (y : ℝ) ^ 3 := by
      exact_mod_cast hnorm
    have hDq2 : (p.D : ℝ) * (q : ℝ) ^ 2 ≤ 4 * (y : ℝ) ^ 3 := by
      linarith only [hnormR, sq_nonneg (w : ℝ)]
    have hy3 : (y : ℝ) ^ 3 < (B ^ 2) ^ 3 := pow_lt_pow_left₀ hy (by positivity) (by norm_num)
    have hB4q2 : B ^ 4 * (q : ℝ) ^ 2 < B ^ 4 * (2 * B) ^ 2 := by
      have hle : B ^ 4 * (q : ℝ) ^ 2 ≤ (p.D : ℝ) * (q : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hD_ge (sq_nonneg _)
      have heqB : 4 * (B ^ 2) ^ 3 = B ^ 4 * (2 * B) ^ 2 := by ring
      linarith only [hle, hDq2, hy3, heqB]
    have hq2 : (q : ℝ) ^ 2 < (2 * B) ^ 2 := lt_of_mul_lt_mul_left hB4q2 (by positivity)
    rw [← sq_abs (q : ℝ)] at hq2
    nlinarith only [hq2, abs_nonneg (q : ℝ), hB]
  have hq2_lt : |(d.q2 : ℝ)| < 2 * B := hq_lt_aux d.w2 d.q2 d.y2 hnorm_a2 hy2_lt
  have hq3_lt : |(d.q3 : ℝ)| < 2 * B := hq_lt_aux d.w3 d.q3 d.y3 hnorm_a3 hy3_lt
  have hq4_lt : |(d.q4 : ℝ)| < 2 * B := hq_lt_aux d.w4 d.q4 d.y4 hnorm_a4 hy4_lt
  have hr2_ge : 1 ≤ |r2| := Int.one_le_abs hr2_ne
  have hr3_ge : 1 ≤ |r3| := Int.one_le_abs hr3_ne
  have hr4_ge : 1 ≤ |r4| := Int.one_le_abs hr4_ne
  have hg_lt : (g : ℝ) < 2 * B := by
    have hr2R : (1 : ℝ) ≤ |(r2 : ℝ)| := by exact_mod_cast hr2_ge
    have hr23 : (1 : ℝ) ≤ |(r2 : ℝ)| ^ 3 := one_le_pow₀ hr2R
    have hq2_abs : |(d.q2 : ℝ)| = (g : ℝ) * |(r2 : ℝ)| ^ 3 := by
      rw [hq2_eq]; push_cast
      rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (g : ℝ))]
    have hle : (g : ℝ) ≤ (g : ℝ) * |(r2 : ℝ)| ^ 3 := le_mul_of_one_le_right (by positivity) hr23
    linarith only [hle, hq2_abs, hq2_lt]
  have hr2_lt : |(r2 : ℝ)| < (2 * B) ^ ((1 : ℝ) / 3) :=
    r_abs_lt_cbrt_two_B hg_pos hq2_eq hq2_lt
  have hr3_lt : |(r3 : ℝ)| < (2 * B) ^ ((1 : ℝ) / 3) :=
    r_abs_lt_cbrt_two_B hg_pos hq3_eq hq3_lt
  have hr4_lt : |(r4 : ℝ)| < (2 * B) ^ ((1 : ℝ) / 3) :=
    r_abs_lt_cbrt_two_B hg_pos hq4_eq hq4_lt
  -- Step 5: Coprimality of y_j and |r_j|
  have hcop_y2_r2 : Nat.Coprime d.y2 r2.natAbs := coprime_y_r_of_q_eq d 0 g r2 hq2_eq
  have hcop_y3_r3 : Nat.Coprime d.y3 r3.natAbs := coprime_y_r_of_q_eq d 1 g r3 hq3_eq
  have hcop_y4_r4 : Nat.Coprime d.y4 r4.natAbs := coprime_y_r_of_q_eq d 2 g r4 hq4_eq
  -- Step 6: Z_j equations and exclusion of Z2 = Z3 = Z4
  let Z2 : ℤ := r3 ^ 2 * r4 ^ 2 * (d.y2 : ℤ)
  let Z3 : ℤ := r2 ^ 2 * r4 ^ 2 * (d.y3 : ℤ)
  let Z4 : ℤ := r2 ^ 2 * r3 ^ 2 * (d.y4 : ℤ)
  let S2 : ℤ := Z2 * Z3 + Z2 * Z4 + Z3 * Z4
  have hr2_sq_ge : 1 ≤ r2 ^ 2 := by nlinarith only [hr2_ge, sq_abs r2]
  have hr3_sq_ge : 1 ≤ r3 ^ 2 := by nlinarith only [hr3_ge, sq_abs r3]
  have hr4_sq_ge : 1 ≤ r4 ^ 2 := by nlinarith only [hr4_ge, sq_abs r4]
  have hZ2_pos : 1 ≤ Z2 := by
    have h34 : 1 ≤ r3 ^ 2 * r4 ^ 2 := by nlinarith only [hr3_sq_ge, hr4_sq_ge]
    have hy : 1 ≤ (d.y2 : ℤ) := by have := d.hy2_gt; omega
    dsimp only [Z2]
    nlinarith only [h34, hy]
  have hZ3_pos : 1 ≤ Z3 := by
    have h24 : 1 ≤ r2 ^ 2 * r4 ^ 2 := by nlinarith only [hr2_sq_ge, hr4_sq_ge]
    have hy : 1 ≤ (d.y3 : ℤ) := by have := d.hy3_gt; omega
    dsimp only [Z3]
    nlinarith only [h24, hy]
  have hZ4_pos : 1 ≤ Z4 := by
    have h23 : 1 ≤ r2 ^ 2 * r3 ^ 2 := by nlinarith only [hr2_sq_ge, hr3_sq_ge]
    have hy : 1 ≤ (d.y4 : ℤ) := by have := d.hy4_gt; omega
    dsimp only [Z4]
    nlinarith only [h23, hy]
  have hZ2_eq : d0 ^ 2 * Z2 + d0 * (g : ℤ) * (r2 * r3 * r4) ^ 2 * d.u1 +
      (g : ℤ) ^ 2 * Z3 * Z4 = (g : ℤ) ^ 2 * Z2 ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hr2_ne)
    have h := congrArg (· * (r3 ^ 2 * r4 ^ 2)) hq0.1
    rw [hn2_eq, hq2_eq, hv1_eq] at h
    dsimp only [Z2, Z3, Z4]
    linear_combination h
  have hZ3_eq : d0 ^ 2 * Z3 + d0 * (g : ℤ) * (r2 * r3 * r4) ^ 2 * d.u1 +
      (g : ℤ) ^ 2 * Z2 * Z4 = (g : ℤ) ^ 2 * Z3 ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hr3_ne)
    have h := congrArg (· * (r2 ^ 2 * r4 ^ 2)) hq1.1
    rw [hn3_eq, hq3_eq, hv1_eq] at h
    dsimp only [Z2, Z3, Z4]
    linear_combination h
  have hZ4_eq : d0 ^ 2 * Z4 + d0 * (g : ℤ) * (r2 * r3 * r4) ^ 2 * d.u1 +
      (g : ℤ) ^ 2 * Z2 * Z3 = (g : ℤ) ^ 2 * Z4 ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hr4_ne)
    have h := congrArg (· * (r2 ^ 2 * r3 ^ 2)) hq2.1
    rw [hn4_eq, hq4_eq, hv1_eq] at h
    dsimp only [Z2, Z3, Z4]
    linear_combination h
  have hsub23 : (Z2 - Z3) * (d0 ^ 2 - (g : ℤ) ^ 2 * (Z2 + Z3 + Z4)) = 0 := by
    linear_combination hZ2_eq - hZ3_eq
  have hsub24 : (Z2 - Z4) * (d0 ^ 2 - (g : ℤ) ^ 2 * (Z2 + Z3 + Z4)) = 0 := by
    linear_combination hZ2_eq - hZ4_eq
  have hd0_sq : d0 ^ 2 = (g : ℤ) ^ 2 * (Z2 + Z3 + Z4) := by
    by_contra hne
    have hne' : d0 ^ 2 - (g : ℤ) ^ 2 * (Z2 + Z3 + Z4) ≠ 0 := sub_ne_zero.mpr hne
    have hZ23 : Z2 = Z3 := sub_eq_zero.mp ((mul_eq_zero.mp hsub23).resolve_right hne')
    have hZ24 : Z2 = Z4 := sub_eq_zero.mp ((mul_eq_zero.mp hsub24).resolve_right hne')
    have heq23 : r3 ^ 2 * (d.y2 : ℤ) = r2 ^ 2 * (d.y3 : ℤ) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hr4_ne)
      dsimp only [Z2, Z3] at hZ23
      linear_combination hZ23
    have heq24 : r4 ^ 2 * (d.y2 : ℤ) = r2 ^ 2 * (d.y4 : ℤ) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hr3_ne)
      dsimp only [Z2, Z4] at hZ24
      linear_combination hZ24
    have heq23_nat : r3.natAbs ^ 2 * d.y2 = r2.natAbs ^ 2 * d.y3 := by
      have := congrArg Int.natAbs heq23
      simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
    have heq24_nat : r4.natAbs ^ 2 * d.y2 = r2.natAbs ^ 2 * d.y4 := by
      have := congrArg Int.natAbs heq24
      simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
    have hr2_dvd_r3 : r2.natAbs ∣ r3.natAbs := by
      have h1 : r2.natAbs ^ 2 ∣ r3.natAbs ^ 2 * d.y2 := ⟨d.y3, heq23_nat⟩
      have h2 : r2.natAbs ^ 2 ∣ r3.natAbs ^ 2 :=
        (hcop_y2_r2.symm.pow_left 2).dvd_of_dvd_mul_right h1
      exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp h2
    have hr2_dvd_r4 : r2.natAbs ∣ r4.natAbs := by
      have h1 : r2.natAbs ^ 2 ∣ r4.natAbs ^ 2 * d.y2 := ⟨d.y4, heq24_nat⟩
      have h2 : r2.natAbs ^ 2 ∣ r4.natAbs ^ 2 :=
        (hcop_y2_r2.symm.pow_left 2).dvd_of_dvd_mul_right h1
      exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp h2
    have hr2_abs1 : r2.natAbs = 1 := by
      have h1 : r2.natAbs ∣ Nat.gcd (Nat.gcd r2.natAbs r3.natAbs) r4.natAbs :=
        Nat.dvd_gcd (Nat.dvd_gcd dvd_rfl hr2_dvd_r3) hr2_dvd_r4
      rw [hr_gcd] at h1
      exact Nat.dvd_one.mp h1
    have hr3_abs1 : r3.natAbs = 1 := by
      have h1 : r3.natAbs ^ 2 ∣ r2.natAbs ^ 2 * d.y3 := ⟨d.y2, heq23_nat.symm⟩
      have h2 : r3.natAbs ^ 2 ∣ r2.natAbs ^ 2 :=
        (hcop_y3_r3.symm.pow_left 2).dvd_of_dvd_mul_right h1
      rw [hr2_abs1] at h2
      exact Nat.dvd_one.mp ((Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp h2)
    have hr4_abs1 : r4.natAbs = 1 := by
      have h1 : r4.natAbs ^ 2 ∣ r2.natAbs ^ 2 * d.y4 := ⟨d.y2, heq24_nat.symm⟩
      have h2 : r4.natAbs ^ 2 ∣ r2.natAbs ^ 2 :=
        (hcop_y4_r4.symm.pow_left 2).dvd_of_dvd_mul_right h1
      rw [hr2_abs1] at h2
      exact Nat.dvd_one.mp ((Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp h2)
    have hr2_sq1 : r2 ^ 2 = 1 := by
      rcases Int.natAbs_eq r2 with h | h <;> rw [h, hr2_abs1] <;> norm_num
    have hr3_sq1 : r3 ^ 2 = 1 := by
      rcases Int.natAbs_eq r3 with h | h <;> rw [h, hr3_abs1] <;> norm_num
    have hr4_sq1 : r4 ^ 2 = 1 := by
      rcases Int.natAbs_eq r4 with h | h <;> rw [h, hr4_abs1] <;> norm_num
    have hy23 : (d.y2 : ℤ) = (d.y3 : ℤ) := by
      rw [hr2_sq1, hr3_sq1, one_mul, one_mul] at heq23; exact heq23
    have hZ2_val : Z2 = (d.y2 : ℤ) := by
      dsimp only [Z2]; rw [hr3_sq1, hr4_sq1]; ring
    have hd0_y2 : d0 * (d.y2 : ℤ) = -(g : ℤ) * d.u1 := by
      have hprod_sq : (r2 * r3 * r4) ^ 2 = 1 := by
        calc (r2 * r3 * r4) ^ 2 = r2 ^ 2 * r3 ^ 2 * r4 ^ 2 := by ring
          _ = 1 := by rw [hr2_sq1, hr3_sq1, hr4_sq1]; norm_num
      have h := hZ2_eq
      rw [← hZ23, ← hZ24, hZ2_val, hprod_sq] at h
      have h0 : d0 * (d0 * (d.y2 : ℤ) + (g : ℤ) * d.u1) = 0 := by linear_combination h
      have hsum : d0 * (d.y2 : ℤ) + (g : ℤ) * d.u1 = 0 := (mul_eq_zero.mp h0).resolve_left hd0_ne
      linarith only [hsum]
    have hw2_eq : d.v1 * d.w2 = (-1) * d.u1 * d.q2 := by
      have hq2_lin : d.q2 = (g : ℤ) * r2 := by
        calc d.q2 = (g : ℤ) * r2 ^ 3 := hq2_eq
          _ = (g : ℤ) * r2 * r2 ^ 2 := by ring
          _ = (g : ℤ) * r2 := by rw [hr2_sq1, mul_one]
      have h2 : 2 * (d.y2 : ℤ) * d.n2 = -2 * d.u1 * d.q2 := by
        rw [hn2_eq, hq2_lin]
        linear_combination 2 * r2 * hd0_y2
      linarith only [hcross_n2, h2]
    have hw3_eq : d.v1 * d.w3 = (-1) * d.u1 * d.q3 := by
      have hq3_lin : d.q3 = (g : ℤ) * r3 := by
        calc d.q3 = (g : ℤ) * r3 ^ 3 := hq3_eq
          _ = (g : ℤ) * r3 * r3 ^ 2 := by ring
          _ = (g : ℤ) * r3 := by rw [hr3_sq1, mul_one]
      have h3 : 2 * (d.y3 : ℤ) * d.n3 = -2 * d.u1 * d.q3 := by
        rw [← hy23, hn3_eq, hq3_lin]
        linear_combination 2 * r3 * hd0_y2
      linarith only [hcross_n3, h3]
    exact datum_not_vw_eq_suq d hv1 (-1) hw2_eq hw3_eq
  -- Step 7: Factor d0 = σ * g * d' and derive the three equations in (3)
  have hZsum_nonneg : 0 ≤ Z2 + Z3 + Z4 := by linarith only [hZ2_pos, hZ3_pos, hZ4_pos]
  have hd0_abs_sq : d0.natAbs ^ 2 = g ^ 2 * (Z2 + Z3 + Z4).natAbs := by
    have := congrArg Int.natAbs hd0_sq
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
  have hg_dvd_d0 : g ∣ d0.natAbs :=
    (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp ⟨(Z2 + Z3 + Z4).natAbs, hd0_abs_sq⟩
  rcases hg_dvd_d0 with ⟨d', hd'_def⟩
  have hd'_pos : 1 ≤ d' := by
    by_contra h
    have h0 : d' = 0 := by omega
    rw [h0, mul_zero] at hd'_def
    exact Int.natAbs_ne_zero.mpr hd0_ne hd'_def
  have hd'_sq_nat : d' ^ 2 = (Z2 + Z3 + Z4).natAbs := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < g ^ 2)
    calc g ^ 2 * d' ^ 2 = (g * d') ^ 2 := by ring
      _ = d0.natAbs ^ 2 := by rw [← hd'_def]
      _ = g ^ 2 * (Z2 + Z3 + Z4).natAbs := hd0_abs_sq
  have hd'_sq : (d' : ℤ) ^ 2 = Z2 + Z3 + Z4 := by
    have h1 : ((d' ^ 2 : ℕ) : ℤ) = ((Z2 + Z3 + Z4).natAbs : ℤ) := by exact_mod_cast hd'_sq_nat
    rw [Int.natAbs_of_nonneg hZsum_nonneg] at h1
    simpa only [Nat.cast_pow] using h1
  let σ : ℤ := if 0 < d0 then 1 else -1
  have hσ_pm : σ = 1 ∨ σ = -1 := by
    dsimp only [σ]; split_ifs <;> simp
  have hσ_sq : σ ^ 2 = 1 := by
    rcases hσ_pm with h | h <;> rw [h] <;> norm_num
  have hd0_eq : d0 = σ * (g : ℤ) * (d' : ℤ) := by
    have hcast : (d0.natAbs : ℤ) = (g : ℤ) * (d' : ℤ) := by exact_mod_cast hd'_def
    dsimp only [σ]
    split_ifs with h
    · rw [Int.natAbs_of_nonneg (by omega)] at hcast
      linarith only [hcast]
    · have hlt : d0 < 0 := lt_of_le_of_ne (not_lt.mp h) hd0_ne
      have habs : (d0.natAbs : ℤ) = -d0 := by
        rcases Int.natAbs_eq d0 with h1 | h1 <;> omega
      linarith only [hcast, habs]
  have hn2_final : d.n2 = σ * (g : ℤ) * (d' : ℤ) * r2 := by rw [hn2_eq, hd0_eq]
  have hn3_final : d.n3 = σ * (g : ℤ) * (d' : ℤ) * r3 := by rw [hn3_eq, hd0_eq]
  have hn4_final : d.n4 = σ * (g : ℤ) * (d' : ℤ) * r4 := by rw [hn4_eq, hd0_eq]
  have hu1_eq : σ * (d' : ℤ) * (r2 * r3 * r4) ^ 2 * d.u1 = -S2 := by
    have h := hZ2_eq
    rw [hd0_sq, hd0_eq] at h
    have hmul : (g : ℤ) ^ 2 * (σ * (d' : ℤ) * (r2 * r3 * r4) ^ 2 * d.u1 + S2) = 0 := by
      dsimp only [S2]
      linear_combination h
    have hg2_ne : (g : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
    have hsum := (mul_eq_zero.mp hmul).resolve_left hg2_ne
    linarith only [hsum]
  have hdisc_eq : (p.D : ℤ) * (g : ℤ) ^ 2 * (r2 * r3 * r4) ^ 6 * (d' : ℤ) ^ 2 =
      4 * (d' : ℤ) ^ 2 * Z2 * Z3 * Z4 - S2 ^ 2 := by
    have hS2_sq : S2 ^ 2 = (d' : ℤ) ^ 2 * (r2 * r3 * r4) ^ 4 * d.u1 ^ 2 := by
      calc S2 ^ 2 = (-S2) ^ 2 := by ring
        _ = (σ * (d' : ℤ) * (r2 * r3 * r4) ^ 2 * d.u1) ^ 2 := by rw [hu1_eq]
        _ = σ ^ 2 * ((d' : ℤ) ^ 2 * (r2 * r3 * r4) ^ 4 * d.u1 ^ 2) := by ring
        _ = (d' : ℤ) ^ 2 * (r2 * r3 * r4) ^ 4 * d.u1 ^ 2 := by rw [hσ_sq, one_mul]
    rw [hS2_sq]
    have h := congrArg (· * ((d' : ℤ) ^ 2 * (r2 * r3 * r4) ^ 4)) hnorm_beta1
    rw [hv1_eq] at h
    dsimp only [Z2, Z3, Z4]
    linear_combination h
  have hdvd_S2 : (d' : ℤ) * (r2 * r3 * r4) ^ 2 ∣ S2 :=
    ⟨-σ * d.u1, by linear_combination hu1_eq⟩
  -- Step 8: Pairwise coprimality of r2, r3, r4 and coprimality of d' with r2 * r3 * r4
  have hr2_sq_cast : r2 ^ 2 = ((r2.natAbs ^ 2 : ℕ) : ℤ) := by
    rcases Int.natAbs_eq r2 with h | h
    · conv_lhs => rw [h]
      push_cast; ring
    · conv_lhs => rw [h]
      push_cast; ring
  have hr3_sq_cast : r3 ^ 2 = ((r3.natAbs ^ 2 : ℕ) : ℤ) := by
    rcases Int.natAbs_eq r3 with h | h
    · conv_lhs => rw [h]
      push_cast; ring
    · conv_lhs => rw [h]
      push_cast; ring
  have hr4_sq_cast : r4 ^ 2 = ((r4.natAbs ^ 2 : ℕ) : ℤ) := by
    rcases Int.natAbs_eq r4 with h | h
    · conv_lhs => rw [h]
      push_cast; ring
    · conv_lhs => rw [h]
      push_cast; ring
  have hZ2_cast : Z2 = ((r3.natAbs ^ 2 * r4.natAbs ^ 2 * d.y2 : ℕ) : ℤ) := by
    dsimp only [Z2]; rw [hr3_sq_cast, hr4_sq_cast]; push_cast; ring
  have hZ3_cast : Z3 = ((r2.natAbs ^ 2 * r4.natAbs ^ 2 * d.y3 : ℕ) : ℤ) := by
    dsimp only [Z3]; rw [hr2_sq_cast, hr4_sq_cast]; push_cast; ring
  have hZ4_cast : Z4 = ((r2.natAbs ^ 2 * r3.natAbs ^ 2 * d.y4 : ℕ) : ℤ) := by
    dsimp only [Z4]; rw [hr2_sq_cast, hr3_sq_cast]; push_cast; ring
  have hd'_sq_nat_eq : d' ^ 2 =
      r3.natAbs ^ 2 * r4.natAbs ^ 2 * d.y2 +
      r2.natAbs ^ 2 * r4.natAbs ^ 2 * d.y3 +
      r2.natAbs ^ 2 * r3.natAbs ^ 2 * d.y4 := by
    have h := hd'_sq
    rw [hZ2_cast, hZ3_cast, hZ4_cast] at h
    exact_mod_cast h
  have hdvd_S2_nat : d' * (r2.natAbs * r3.natAbs * r4.natAbs) ^ 2 ∣
      (r3.natAbs ^ 2 * r4.natAbs ^ 2 * d.y2) * (r2.natAbs ^ 2 * r4.natAbs ^ 2 * d.y3) +
      (r3.natAbs ^ 2 * r4.natAbs ^ 2 * d.y2) * (r2.natAbs ^ 2 * r3.natAbs ^ 2 * d.y4) +
      (r2.natAbs ^ 2 * r4.natAbs ^ 2 * d.y3) * (r2.natAbs ^ 2 * r3.natAbs ^ 2 * d.y4) := by
    apply Int.natCast_dvd_natCast.mp
    have hlhs : ((d' * (r2.natAbs * r3.natAbs * r4.natAbs) ^ 2 : ℕ) : ℤ) =
        (d' : ℤ) * (r2 * r3 * r4) ^ 2 := by
      have hprod : (r2 * r3 * r4) ^ 2 = r2 ^ 2 * r3 ^ 2 * r4 ^ 2 := by ring
      rw [hprod, hr2_sq_cast, hr3_sq_cast, hr4_sq_cast]
      push_cast; ring
    have hrhs : (((r3.natAbs ^ 2 * r4.natAbs ^ 2 * d.y2) * (r2.natAbs ^ 2 * r4.natAbs ^ 2 * d.y3) +
        (r3.natAbs ^ 2 * r4.natAbs ^ 2 * d.y2) * (r2.natAbs ^ 2 * r3.natAbs ^ 2 * d.y4) +
        (r2.natAbs ^ 2 * r4.natAbs ^ 2 * d.y3) * (r2.natAbs ^ 2 * r3.natAbs ^ 2 * d.y4) : ℕ) : ℤ) =
        S2 := by
      dsimp only [S2]; rw [hZ2_cast, hZ3_cast, hZ4_cast]; push_cast; ring
    rw [hlhs, hrhs]
    exact hdvd_S2
  have hr2_abs_pos : 1 ≤ r2.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hr2_ne)
  have hr3_abs_pos : 1 ≤ r3.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hr3_ne)
  have hr4_abs_pos : 1 ≤ r4.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hr4_ne)
  have hcop_r2_r3 : Nat.Coprime r2.natAbs r3.natAbs :=
    coprime_pair_of_m1_zero r2.natAbs r3.natAbs r4.natAbs d.y2 d.y3 d.y4 d'
      hr2_abs_pos hr3_abs_pos hr4_abs_pos
      (by have := d.hy2_gt; omega) (by have := d.hy3_gt; omega)
      hr_gcd hcop_y2_r2 hcop_y3_r3 hd'_sq_nat_eq hdvd_S2_nat
  have hcop_r2_r4 : Nat.Coprime r2.natAbs r4.natAbs :=
    coprime_pair_of_m1_zero r2.natAbs r4.natAbs r3.natAbs d.y2 d.y4 d.y3 d'
      hr2_abs_pos hr4_abs_pos hr3_abs_pos
      (by have := d.hy2_gt; omega) (by have := d.hy4_gt; omega)
      (by rw [Nat.gcd_right_comm]; exact hr_gcd)
      hcop_y2_r2 hcop_y4_r4
      (by rw [hd'_sq_nat_eq]; ring)
      (by convert hdvd_S2_nat using 1 <;> ring)
  have hcop_r3_r4 : Nat.Coprime r3.natAbs r4.natAbs :=
    coprime_pair_of_m1_zero r3.natAbs r4.natAbs r2.natAbs d.y3 d.y4 d.y2 d'
      hr3_abs_pos hr4_abs_pos hr2_abs_pos
      (by have := d.hy3_gt; omega) (by have := d.hy4_gt; omega)
      (by rw [Nat.gcd_comm, ← Nat.gcd_assoc]; exact hr_gcd)
      hcop_y3_r3 hcop_y4_r4
      (by rw [hd'_sq_nat_eq]; ring)
      (by convert hdvd_S2_nat using 1 <;> ring)
  have hcop_d'_r2 : Nat.Coprime d' r2.natAbs :=
    coprime_d'_of_m1_zero r2.natAbs r3.natAbs r4.natAbs d.y2 d.y3 d.y4 d'
      hcop_r2_r3 hcop_r2_r4 hcop_y2_r2 hd'_sq_nat_eq
  have hcop_d'_r3 : Nat.Coprime d' r3.natAbs :=
    coprime_d'_of_m1_zero r3.natAbs r2.natAbs r4.natAbs d.y3 d.y2 d.y4 d'
      hcop_r2_r3.symm hcop_r3_r4 hcop_y3_r3 (by rw [hd'_sq_nat_eq]; ring)
  have hcop_d'_r4 : Nat.Coprime d' r4.natAbs :=
    coprime_d'_of_m1_zero r4.natAbs r2.natAbs r3.natAbs d.y4 d.y2 d.y3 d'
      hcop_r2_r4.symm hcop_r3_r4.symm hcop_y4_r4 (by rw [hd'_sq_nat_eq]; ring)
  have hcop_d'_r : Nat.Coprime d' (r2 * r3 * r4).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_mul]
    exact (hcop_d'_r2.mul_right hcop_d'_r3).mul_right hcop_d'_r4
  -- Step 9: Assemble IsM1ZeroTuple, existence, and uniqueness
  let t : M1ZeroTuple := M1ZeroTuple.mk r2 r3 r4 d' d.y2 d.y3 p.D g
  have htZ2 : t.Z2 = Z2 := rfl
  have htZ3 : t.Z3 = Z3 := rfl
  have htZ4 : t.Z4 = Z4 := by
    change (d' : ℤ) ^ 2 - Z2 - Z3 = Z4
    linarith only [hd'_sq]
  have htS2 : t.S2 = S2 := by
    change t.Z2 * t.Z3 + t.Z2 * t.Z4 + t.Z3 * t.Z4 = S2
    rw [htZ2, htZ3, htZ4]
  have htup : IsM1ZeroTuple B t :=
    { r_prim := hr_prim
      r_prod_pos := hr_prod_pos
      coprime_r2_r3 := hcop_r2_r3
      coprime_r2_r4 := hcop_r2_r4
      coprime_r3_r4 := hcop_r3_r4
      r2_abs_ge_one := hr2_ge
      r2_abs_lt := hr2_lt
      r3_abs_ge_one := hr3_ge
      r3_abs_lt := hr3_lt
      r4_abs_ge_one := hr4_ge
      r4_abs_lt := hr4_lt
      d'_pos := hd'_pos
      coprime_d'_r := hcop_d'_r
      g_pos := hg_pos
      g_lt := hg_lt
      isNegFundDisc := p.hD
      D_ge := hD_ge
      D_lt := hD_lt
      y2_gt_one := d.hy2_gt
      y2_lt := hy2_lt
      y3_gt_one := d.hy3_gt
      y3_lt := hy3_lt
      coprime_y2_r2 := hcop_y2_r2
      coprime_y3_r3 := hcop_y3_r3
      exists_y4 := ⟨d.y4, d.hy4_gt, hy4_lt, htZ4, hcop_y4_r4⟩
      dvd_S2 := by rw [htS2]; exact hdvd_S2
      disc_eq := by rw [htZ2, htZ3, htZ4, htS2]; exact hdisc_eq }
  refine ⟨(r2, r3, r4, g, d', σ), ?_, ?_⟩
  · refine ⟨r2, r3, r4, g, d', σ, rfl, Z2, Z3, Z4, S2, rfl, rfl, rfl, rfl,
      ⟨hr_prim, hr_prod_pos, hg_pos, hd'_pos, hσ_pm⟩,
      htup,
      ⟨hZ2_pos, hZ3_pos, hZ4_pos⟩,
      ⟨hv1_eq, hq2_eq, hq3_eq, hq4_eq, hn2_final, hn3_final, hn4_final,
        hg_pos, hg_lt, hr2_ge, hr2_lt, hr3_ge, hr3_lt, hr4_ge, hr4_lt⟩,
      ⟨hcop_r2_r3, hcop_r2_r4, hcop_r3_r4, hcop_y2_r2, hcop_y3_r3, hcop_y4_r4, hcop_d'_r⟩,
      ⟨hd'_sq, hu1_eq, hdisc_eq⟩⟩
  · rintro x' ⟨r2', r3', r4', g', d'', σ', hx', _, _, _, _, _, _, _, _,
      ⟨hr_prim', hr_prod_pos', _, _, hσ'_pm⟩,
      _, _,
      ⟨hv1_eq', _, _, _, hn2_eq', hn3_eq', hn4_eq', _⟩,
      _, _⟩
    have hr_gcd' : Nat.gcd (Nat.gcd r2'.natAbs r3'.natAbs) r4'.natAbs = 1 :=
      (isPrimVec3_iff r2' r3' r4').mp hr_prim'
    have hσ_abs : σ.natAbs = 1 := by rcases hσ_pm with h | h <;> rw [h] <;> decide
    have hσ'_abs : σ'.natAbs = 1 := by rcases hσ'_pm with h | h <;> rw [h] <;> decide
    have hgd_eq : g' * d'' = g * d' := by
      have h1 : Nat.gcd (Nat.gcd d.n2.natAbs d.n3.natAbs) d.n4.natAbs = g * d' := by
        rw [hn2_final, hn3_final, hn4_final]
        simp only [Int.natAbs_mul, Int.natAbs_natCast, hσ_abs, one_mul]
        rw [Nat.gcd_mul_left, Nat.gcd_mul_left, hr_gcd, mul_one]
      have h2 : Nat.gcd (Nat.gcd d.n2.natAbs d.n3.natAbs) d.n4.natAbs = g' * d'' := by
        rw [hn2_eq', hn3_eq', hn4_eq']
        simp only [Int.natAbs_mul, Int.natAbs_natCast, hσ'_abs, one_mul]
        rw [Nat.gcd_mul_left, Nat.gcd_mul_left, hr_gcd', mul_one]
      omega
    have hgd_cast : (g' : ℤ) * (d'' : ℤ) = (g : ℤ) * (d' : ℤ) := by exact_mod_cast hgd_eq
    have hgd_ne : (g : ℤ) * (d' : ℤ) ≠ 0 := by positivity
    have hsr2 : σ' * r2' = σ * r2 := by
      apply mul_left_cancel₀ hgd_ne
      calc (g : ℤ) * (d' : ℤ) * (σ' * r2') = σ' * ((g' : ℤ) * (d'' : ℤ)) * r2' := by
            rw [hgd_cast]; ring
        _ = d.n2 := by rw [hn2_eq']; ring
        _ = (g : ℤ) * (d' : ℤ) * (σ * r2) := by rw [hn2_final]; ring
    have hsr3 : σ' * r3' = σ * r3 := by
      apply mul_left_cancel₀ hgd_ne
      calc (g : ℤ) * (d' : ℤ) * (σ' * r3') = σ' * ((g' : ℤ) * (d'' : ℤ)) * r3' := by
            rw [hgd_cast]; ring
        _ = d.n3 := by rw [hn3_eq']; ring
        _ = (g : ℤ) * (d' : ℤ) * (σ * r3) := by rw [hn3_final]; ring
    have hsr4 : σ' * r4' = σ * r4 := by
      apply mul_left_cancel₀ hgd_ne
      calc (g : ℤ) * (d' : ℤ) * (σ' * r4') = σ' * ((g' : ℤ) * (d'' : ℤ)) * r4' := by
            rw [hgd_cast]; ring
        _ = d.n4 := by rw [hn4_eq']; ring
        _ = (g : ℤ) * (d' : ℤ) * (σ * r4) := by rw [hn4_final]; ring
    have hσ_eq : σ' = σ := by
      have hprod : σ' ^ 3 * (r2' * r3' * r4') = σ ^ 3 * (r2 * r3 * r4) := by
        calc σ' ^ 3 * (r2' * r3' * r4') = (σ' * r2') * (σ' * r3') * (σ' * r4') := by ring
          _ = (σ * r2) * (σ * r3) * (σ * r4) := by rw [hsr2, hsr3, hsr4]
          _ = σ ^ 3 * (r2 * r3 * r4) := by ring
      rcases hσ'_pm with h1 | h1 <;> rcases hσ_pm with h2 | h2
      · rw [h1, h2]
      · rw [h1, h2] at hprod; nlinarith only [hprod, hr_prod_pos, hr_prod_pos']
      · rw [h1, h2] at hprod; nlinarith only [hprod, hr_prod_pos, hr_prod_pos']
      · rw [h1, h2]
    have hσ_ne : σ ≠ 0 := by rcases hσ_pm with h | h <;> omega
    have hr2_eq : r2' = r2 := mul_left_cancel₀ hσ_ne (by rwa [hσ_eq] at hsr2)
    have hr3_eq : r3' = r3 := mul_left_cancel₀ hσ_ne (by rwa [hσ_eq] at hsr3)
    have hr4_eq : r4' = r4 := mul_left_cancel₀ hσ_ne (by rwa [hσ_eq] at hsr4)
    have hg_eq : g' = g := by
      have hv : (g' : ℤ) * (r2 * r3 * r4) = (g : ℤ) * (r2 * r3 * r4) := by
        calc (g' : ℤ) * (r2 * r3 * r4) = (g' : ℤ) * r2' * r3' * r4' := by
              rw [hr2_eq, hr3_eq, hr4_eq]; ring
          _ = d.v1 := hv1_eq'.symm
          _ = (g : ℤ) * r2 * r3 * r4 := hv1_eq
          _ = (g : ℤ) * (r2 * r3 * r4) := by ring
      have hgi : (g' : ℤ) = (g : ℤ) := mul_right_cancel₀ (by omega : r2 * r3 * r4 ≠ 0) hv
      exact_mod_cast hgi
    have hd'_eq : d'' = d' := by
      rw [hg_eq] at hgd_eq
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) hgd_eq
    rw [hx', hr2_eq, hr3_eq, hr4_eq, hg_eq, hd'_eq, hσ_eq]

end Cl3SecondMoment
end
