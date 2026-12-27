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
import Formal.Cl3SecondMoment.D_P12

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

theorem polyP12_no_linear_factor
    {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} [CharP K p] (hp : 7 ≤ p)
    {V1 Q2 Q3 Q4 : K} (hV1 : V1 ≠ 0) (hQ2 : Q2 ≠ 0) (hQ3 : Q3 ≠ 0) (hQ4 : Q4 ≠ 0)
    (hneq : Q2 * Q3 * Q4 ≠ V1 ^ 3) :
    (polyP12 (MvPolynomial.C V1) (MvPolynomial.C Q2) (MvPolynomial.C Q3) (MvPolynomial.C Q4)
      (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) : MvPolynomial (Fin 3) K) ≠ 0 ∧
    ∀ L : MvPolynomial (Fin 3) K, L.totalDegree = 1 →
      ¬ L ∣ polyP12 (MvPolynomial.C V1) (MvPolynomial.C Q2) (MvPolynomial.C Q3) (MvPolynomial.C Q4)
        (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) := by
  let P : MvPolynomial (Fin 3) K :=
    polyP12 (MvPolynomial.C V1) (MvPolynomial.C Q2) (MvPolynomial.C Q3) (MvPolynomial.C Q4)
      (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : K) = 0 := by simpa using h
    rw [CharP.cast_eq_zero_iff K p 2] at h'
    exact absurd (Nat.le_of_dvd (by omega) h') (by omega)
  have h3 : (3 : K) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : K) = 0 := by simpa using h
    rw [CharP.cast_eq_zero_iff K p 3] at h'
    exact absurd (Nat.le_of_dvd (by omega) h') (by omega)
  have heval_P : ∀ x2 x3 x4 : K,
      MvPolynomial.eval (fun i : Fin 3 => if i = 0 then x2 else if i = 1 then x3 else x4) P =
        polyP12 V1 Q2 Q3 Q4 x2 x3 x4 := by
    intro x2 x3 x4
    simp only [P, polyP12, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    simp
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 : polyP12 V1 Q2 Q3 Q4 1 0 0 = 0 := by
      rw [← heval_P, h0, map_zero]
    have hq : Q3 ^ 2 * Q4 ^ 2 = 0 := by
      unfold polyP12 at h1
      linear_combination h1
    exact mul_ne_zero (pow_ne_zero 2 hQ3) (pow_ne_zero 2 hQ4) hq
  refine ⟨hP_ne, ?_⟩
  intro L hdeg hdvd
  rcases hdvd with ⟨R, hPR⟩
  let c : K := L.coeff 0
  let c0 : K := L.coeff (Finsupp.single 0 1)
  let c1 : K := L.coeff (Finsupp.single 1 1)
  let c2 : K := L.coeff (Finsupp.single 2 1)
  have hL_eq : L = MvPolynomial.C c + MvPolynomial.C c0 * MvPolynomial.X 0 +
      MvPolynomial.C c1 * MvPolynomial.X 1 + MvPolynomial.C c2 * MvPolynomial.X 2 := by
    ext d
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X]
    by_cases hd0 : d = 0
    · subst hd0
      have h01 : Finsupp.single (0 : Fin 3) 1 ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
      have h11 : Finsupp.single (1 : Fin 3) 1 ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
      have h21 : Finsupp.single (2 : Fin 3) 1 ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
      simp [c, h01, h01.symm, h11, h11.symm, h21, h21.symm]
    · by_cases hd1 : d = Finsupp.single 0 1
      · subst hd1
        have h0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 0 1 :=
          (Finsupp.single_ne_zero.mpr one_ne_zero).symm
        have h1 : Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.single 0 1 := by
          intro h; have := congrArg (fun f => f 1) h; simp at this
        have h2' : Finsupp.single (2 : Fin 3) 1 ≠ Finsupp.single 0 1 := by
          intro h; have := congrArg (fun f => f 2) h; simp at this
        simp [c0, h0, h0.symm, h1, h1.symm, h2', h2'.symm]
      · by_cases hd2 : d = Finsupp.single 1 1
        · subst hd2
          have h0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 1 1 :=
            (Finsupp.single_ne_zero.mpr one_ne_zero).symm
          have h1 : Finsupp.single (0 : Fin 3) 1 ≠ Finsupp.single 1 1 := by
            intro h; have := congrArg (fun f => f 0) h; simp at this
          have h2' : Finsupp.single (2 : Fin 3) 1 ≠ Finsupp.single 1 1 := by
            intro h; have := congrArg (fun f => f 2) h; simp at this
          simp [c1, h0, h0.symm, h1, h1.symm, h2', h2'.symm]
        · by_cases hd3 : d = Finsupp.single 2 1
          · subst hd3
            have h0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 :=
              (Finsupp.single_ne_zero.mpr one_ne_zero).symm
            have h1 : Finsupp.single (0 : Fin 3) 1 ≠ Finsupp.single 2 1 := by
              intro h; have := congrArg (fun f => f 0) h; simp at this
            have h2' : Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.single 2 1 := by
              intro h; have := congrArg (fun f => f 1) h; simp at this
            simp [c2, h0, h0.symm, h1, h1.symm, h2', h2'.symm]
          · have hzero : L.coeff d = 0 := by
              by_contra hne
              have hmem : d ∈ L.support := MvPolynomial.mem_support_iff.mpr hne
              have hle : d.sum (fun _ e => e) ≤ L.totalDegree :=
                Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ e => e) hmem
              rw [hdeg, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hle
              have hcases : (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0) ∨
                  (d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 0) ∨
                  (d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 0) ∨
                  (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 1) := by omega
              rcases hcases with ⟨h0, h1, h2'⟩ | ⟨h0, h1, h2'⟩ | ⟨h0, h1, h2'⟩ | ⟨h0, h1, h2'⟩
              · exact hd0 (by ext i; fin_cases i <;> simp [h0, h1, h2'])
              · exact hd1 (by ext i; fin_cases i <;> simp [h0, h1, h2'])
              · exact hd2 (by ext i; fin_cases i <;> simp [h0, h1, h2'])
              · exact hd3 (by ext i; fin_cases i <;> simp [h0, h1, h2'])
            simp [hzero, hd0, Ne.symm hd0, hd1, Ne.symm hd1, hd2, Ne.symm hd2, hd3, Ne.symm hd3]
  have hlin_nz : c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0 := by
    by_contra h
    have h0 : c0 = 0 := by by_contra hc; exact h (Or.inl hc)
    have h1 : c1 = 0 := by by_contra hc; exact h (Or.inr (Or.inl hc))
    have h2' : c2 = 0 := by by_contra hc; exact h (Or.inr (Or.inr hc))
    rw [h0, h1, h2'] at hL_eq
    have hL_C : L = MvPolynomial.C c := by simpa using hL_eq
    rw [hL_C, MvPolynomial.totalDegree_C] at hdeg
    exact zero_ne_one hdeg
  have hvanish : ∀ x2 x3 x4 : K,
      c + c0 * x2 + c1 * x3 + c2 * x4 = 0 → polyP12 V1 Q2 Q3 Q4 x2 x3 x4 = 0 := by
    intro x2 x3 x4 hlin
    let v : Fin 3 → K := fun i => if i = 0 then x2 else if i = 1 then x3 else x4
    have h := congrArg (MvPolynomial.eval v) hPR
    rw [heval_P] at h
    have hLv : MvPolynomial.eval v L = 0 := by
      rw [hL_eq]
      simp only [v, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      simpa using hlin
    rw [map_mul, hLv, zero_mul] at h
    exact h
  have hc_zero : c = 0 := by
    rcases hlin_nz with h0 | h1 | h2'
    · have hp0 := hvanish (-c / c0) 0 0 (by field_simp [h0]; ring)
      unfold polyP12 at hp0
      have hq : (-c / c0) ^ 6 * Q3 ^ 2 * Q4 ^ 2 = 0 := by linear_combination hp0
      have hdiv : -c / c0 = 0 := by
        by_contra hne
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hne) (pow_ne_zero 2 hQ3))
          (pow_ne_zero 2 hQ4) hq
      have hneg : -c = 0 := (div_eq_zero_iff.mp hdiv).resolve_right h0
      exact neg_eq_zero.mp hneg
    · have hp0 := hvanish 0 (-c / c1) 0 (by field_simp [h1]; ring)
      unfold polyP12 at hp0
      have hq : (-c / c1) ^ 6 * Q2 ^ 2 * Q4 ^ 2 = 0 := by linear_combination hp0
      have hdiv : -c / c1 = 0 := by
        by_contra hne
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hne) (pow_ne_zero 2 hQ2))
          (pow_ne_zero 2 hQ4) hq
      have hneg : -c = 0 := (div_eq_zero_iff.mp hdiv).resolve_right h1
      exact neg_eq_zero.mp hneg
    · have hp0 := hvanish 0 0 (-c / c2) (by field_simp [h2']; ring)
      unfold polyP12 at hp0
      have hq : (-c / c2) ^ 6 * Q2 ^ 2 * Q3 ^ 2 = 0 := by linear_combination hp0
      have hdiv : -c / c2 = 0 := by
        by_contra hne
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hne) (pow_ne_zero 2 hQ2))
          (pow_ne_zero 2 hQ3) hq
      have hneg : -c = 0 := (div_eq_zero_iff.mp hdiv).resolve_right h2'
      exact neg_eq_zero.mp hneg
  have hc0 : c0 ≠ 0 := by
    intro h
    have hp0 := hvanish 1 0 0 (by rw [hc_zero, h]; ring)
    unfold polyP12 at hp0
    have hq : Q3 ^ 2 * Q4 ^ 2 = 0 := by linear_combination hp0
    exact mul_ne_zero (pow_ne_zero 2 hQ3) (pow_ne_zero 2 hQ4) hq
  have hc1 : c1 ≠ 0 := by
    intro h
    have hp0 := hvanish 0 1 0 (by rw [hc_zero, h]; ring)
    unfold polyP12 at hp0
    have hq : Q2 ^ 2 * Q4 ^ 2 = 0 := by linear_combination hp0
    exact mul_ne_zero (pow_ne_zero 2 hQ2) (pow_ne_zero 2 hQ4) hq
  have hc2 : c2 ≠ 0 := by
    intro h
    have hp0 := hvanish 0 0 1 (by rw [hc_zero, h]; ring)
    unfold polyP12 at hp0
    have hq : Q2 ^ 2 * Q3 ^ 2 = 0 := by linear_combination hp0
    exact mul_ne_zero (pow_ne_zero 2 hQ2) (pow_ne_zero 2 hQ3) hq
  let a : K := -c0 / c2
  let b : K := -c1 / c2
  have ha : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc0) hc2
  have hb : b ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc1) hc2
  have hE1 : Q3 ^ 2 * Q4 ^ 2 + a ^ 6 * Q2 ^ 2 * Q3 ^ 2 +
      (-2 * Q2 * Q3 * Q4 + 4 * V1 ^ 3) * a ^ 3 * Q3 = 0 := by
    have hp0 := hvanish 1 0 a (by dsimp [a]; rw [hc_zero]; field_simp [hc2]; ring)
    unfold polyP12 at hp0
    linear_combination hp0
  have hE2 : Q2 ^ 2 * Q4 ^ 2 + b ^ 6 * Q2 ^ 2 * Q3 ^ 2 +
      (-2 * Q2 * Q3 * Q4 + 4 * V1 ^ 3) * b ^ 3 * Q2 = 0 := by
    have hp0 := hvanish 0 1 b (by dsimp [b]; rw [hc_zero]; field_simp [hc2]; ring)
    unfold polyP12 at hp0
    linear_combination hp0
  have hE3 : b ^ 6 * Q3 ^ 2 * Q4 ^ 2 + a ^ 6 * Q2 ^ 2 * Q4 ^ 2 -
      (-2 * Q2 * Q3 * Q4 + 4 * V1 ^ 3) * a ^ 3 * b ^ 3 * Q4 = 0 := by
    have hp0 := hvanish b (-a) 0 (by dsimp [a, b]; rw [hc_zero]; field_simp [hc2]; ring)
    unfold polyP12 at hp0
    linear_combination hp0
  let fpoly : Fin 3 → Polynomial K :=
    fun i => if i = 0 then 1 else if i = 1 then Polynomial.X
      else Polynomial.C a + Polynomial.C b * Polynomial.X
  have hf0 : fpoly 0 = 1 := by simp [fpoly]
  have hf1 : fpoly 1 = Polynomial.X := by simp [fpoly]
  have hf2 : fpoly 2 = Polynomial.C a + Polynomial.C b * Polynomial.X := by simp [fpoly]
  have hphi_L : MvPolynomial.aeval fpoly L = 0 := by
    rw [hL_eq, hc_zero]
    simp only [map_add, map_mul, map_zero, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Polynomial.algebraMap_eq, hf0, hf1, hf2]
    have hca : c0 + c2 * a = 0 := by dsimp [a]; field_simp [hc2]; ring
    have hcb : c1 + c2 * b = 0 := by dsimp [b]; field_simp [hc2]; ring
    calc
      0 + Polynomial.C c0 * 1 + Polynomial.C c1 * Polynomial.X +
          Polynomial.C c2 * (Polynomial.C a + Polynomial.C b * Polynomial.X)
        = Polynomial.C (c0 + c2 * a) + Polynomial.C (c1 + c2 * b) * Polynomial.X := by
          simp only [map_add, map_mul]; ring
      _ = 0 := by rw [hca, hcb]; simp
  have hpoly : polyP12 (Polynomial.C V1) (Polynomial.C Q2) (Polynomial.C Q3) (Polynomial.C Q4)
      (1 : Polynomial K) Polynomial.X (Polynomial.C a + Polynomial.C b * Polynomial.X) = 0 := by
    have h := congrArg (MvPolynomial.aeval fpoly) hPR
    rw [map_mul, hphi_L, zero_mul] at h
    simpa only [P, polyP12, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, Polynomial.algebraMap_eq, hf0, hf1, hf2] using h
  have hE4 : 6 * a ^ 5 * b * Q2 ^ 2 * Q3 ^ 2 - 6 * a * V1 ^ 2 * (Q3 * Q4 + a ^ 3 * Q2 * Q3) +
      3 * (-2 * Q2 * Q3 * Q4 + 4 * V1 ^ 3) * a ^ 2 * b * Q3 = 0 := by
    have hderiv := congrArg (fun q => Polynomial.eval 0 (Polynomial.derivative q)) hpoly
    simp [polyP12, Polynomial.derivative_pow] at hderiv
    linear_combination hderiv
  let A : K := a ^ 3 * Q2 / Q4
  let B : K := b ^ 3 * Q3 / Q4
  let r : K := V1 ^ 3 / (Q2 * Q3 * Q4)
  let s : K := 2 - 4 * r
  have hA0 : A ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 3 ha) hQ2) hQ4
  have hQ234 : Q2 * Q3 * Q4 ≠ 0 := mul_ne_zero (mul_ne_zero hQ2 hQ3) hQ4
  have hr1 : r ≠ 1 := by
    intro h
    apply hneq
    dsimp [r] at h
    exact ((div_eq_one_iff_eq hQ234).mp h).symm
  have hs_ne : s ≠ -2 := by
    intro h
    apply hr1
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    have h4r : 4 * (r - 1) = 0 := by
      dsimp [s] at h; linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h4r).resolve_left h4)
  have hA_eq : A ^ 2 - s * A + 1 = 0 := by
    have hmul : Q3 ^ 2 * Q4 ^ 2 * (A ^ 2 - s * A + 1) = 0 := by
      dsimp [A, s, r]
      have hclear : Q3 ^ 2 * Q4 ^ 2 *
            ((a ^ 3 * Q2 / Q4) ^ 2 -
              (2 - 4 * (V1 ^ 3 / (Q2 * Q3 * Q4))) * (a ^ 3 * Q2 / Q4) + 1) =
          Q3 ^ 2 * Q4 ^ 2 + a ^ 6 * Q2 ^ 2 * Q3 ^ 2 +
            (-2 * Q2 * Q3 * Q4 + 4 * V1 ^ 3) * a ^ 3 * Q3 := by
        field_simp [hQ2, hQ3, hQ4]; ring
      rw [hclear, hE1]
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (pow_ne_zero 2 hQ3) (pow_ne_zero 2 hQ4))
  have hB_eq : B ^ 2 - s * B + 1 = 0 := by
    have hmul : Q2 ^ 2 * Q4 ^ 2 * (B ^ 2 - s * B + 1) = 0 := by
      dsimp [B, s, r]
      have hclear : Q2 ^ 2 * Q4 ^ 2 *
            ((b ^ 3 * Q3 / Q4) ^ 2 -
              (2 - 4 * (V1 ^ 3 / (Q2 * Q3 * Q4))) * (b ^ 3 * Q3 / Q4) + 1) =
          Q2 ^ 2 * Q4 ^ 2 + b ^ 6 * Q2 ^ 2 * Q3 ^ 2 +
            (-2 * Q2 * Q3 * Q4 + 4 * V1 ^ 3) * b ^ 3 * Q2 := by
        field_simp [hQ2, hQ3, hQ4]; ring
      rw [hclear, hE2]
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (pow_ne_zero 2 hQ2) (pow_ne_zero 2 hQ4))
  have hAB_eq : A ^ 2 + B ^ 2 + s * A * B = 0 := by
    have hmul : Q4 ^ 4 * (A ^ 2 + B ^ 2 + s * A * B) = 0 := by
      dsimp [A, B, s, r]
      have hclear : Q4 ^ 4 *
            ((a ^ 3 * Q2 / Q4) ^ 2 + (b ^ 3 * Q3 / Q4) ^ 2 +
              (2 - 4 * (V1 ^ 3 / (Q2 * Q3 * Q4))) * (a ^ 3 * Q2 / Q4) * (b ^ 3 * Q3 / Q4)) =
          b ^ 6 * Q3 ^ 2 * Q4 ^ 2 + a ^ 6 * Q2 ^ 2 * Q4 ^ 2 -
            (-2 * Q2 * Q3 * Q4 + 4 * V1 ^ 3) * a ^ 3 * b ^ 3 * Q4 := by
        field_simp [hQ2, hQ3, hQ4]; ring
      rw [hclear, hE3]
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 hQ4)
  have hAB_sum : A + B = s := by
    have hfac : (A - B) * (A + B - s) = 0 := by linear_combination hA_eq - hB_eq
    rcases mul_eq_zero.mp hfac with hAB | hsum
    · have hEq : A = B := sub_eq_zero.mp hAB
      have hsA : (s + 2) * A ^ 2 = 0 := by
        rw [← hEq] at hAB_eq
        linear_combination hAB_eq
      have hs2 : s + 2 = 0 := (mul_eq_zero.mp hsA).resolve_right (pow_ne_zero 2 hA0)
      exact absurd (eq_neg_of_add_eq_zero_left hs2) hs_ne
    · exact sub_eq_zero.mp hsum
  have hAB_prod : A * B = 1 := by
    linear_combination -hA_eq + A * hAB_sum
  have hs1 : s = 1 := by
    have hfac : (s + 2) * (s - 1) = 0 := by
      linear_combination hAB_eq - hA_eq - hB_eq - s * hAB_sum - s * hAB_prod
    rcases mul_eq_zero.mp hfac with hs2 | hs1'
    · exact absurd (eq_neg_of_add_eq_zero_left hs2) hs_ne
    · exact sub_eq_zero.mp hs1'
  have h4V1 : 4 * V1 ^ 3 = Q2 * Q3 * Q4 := by
    have hr4 : 4 * r = 1 := by dsimp [s] at hs1; linear_combination -hs1
    dsimp [r] at hr4
    have hmul := congrArg (· * (Q2 * Q3 * Q4)) hr4
    field_simp [hQ2, hQ3, hQ4] at hmul
    linear_combination hmul
  have hab3 : a ^ 3 * b ^ 3 * Q2 * Q3 = Q4 ^ 2 := by
    dsimp [A, B] at hAB_prod
    have hmul := congrArg (· * Q4 ^ 2) hAB_prod
    field_simp [hQ4] at hmul
    linear_combination hmul
  have hA2 : A ^ 2 - A + 1 = 0 := by
    rw [hs1] at hA_eq
    linear_combination hA_eq
  have hab_lin : a * b * Q2 * Q3 * (2 * A - 1) = 2 * V1 ^ 2 * (1 + A) := by
    have hmul : 3 * a * Q3 * Q4 *
        (a * b * Q2 * Q3 * (2 * A - 1) - 2 * V1 ^ 2 * (1 + A)) = 0 := by
      dsimp [A]
      have hclear : 3 * a * Q3 * Q4 *
            (a * b * Q2 * Q3 * (2 * (a ^ 3 * Q2 / Q4) - 1) -
              2 * V1 ^ 2 * (1 + a ^ 3 * Q2 / Q4)) =
          (6 * a ^ 5 * b * Q2 ^ 2 * Q3 ^ 2 - 6 * a * V1 ^ 2 * (Q3 * Q4 + a ^ 3 * Q2 * Q3) +
            3 * (-2 * Q2 * Q3 * Q4 + 4 * V1 ^ 3) * a ^ 2 * b * Q3) -
          3 * (4 * V1 ^ 3 - Q2 * Q3 * Q4) * a ^ 2 * b * Q3 := by
        field_simp [hQ4]; ring
      rw [hclear, hE4, h4V1]
      ring
    have hfac_ne : 3 * a * Q3 * Q4 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero h3 ha) hQ3) hQ4
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hfac_ne)
  have hcube : 2 * (2 * A - 1) ^ 3 = (1 + A) ^ 3 := by
    have h3eq := congrArg (fun x : K => 2 * x ^ 3) hab_lin
    have hQ234_sq : (Q2 * Q3 * Q4) ^ 2 ≠ 0 := pow_ne_zero 2 hQ234
    have hmul : (Q2 * Q3 * Q4) ^ 2 * (2 * (2 * A - 1) ^ 3 - (1 + A) ^ 3) = 0 := by
      linear_combination h3eq - 2 * Q2 ^ 2 * Q3 ^ 2 * (2 * A - 1) ^ 3 * hab3 +
        (4 * V1 ^ 3 + Q2 * Q3 * Q4) * (1 + A) ^ 3 * h4V1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hQ234_sq)
  have h2A1 : 2 * A - 1 = 0 := by
    have h9 : (3 * 3 : K) * (2 * A - 1) = 0 := by
      linear_combination (15 * A - 12) * hA2 - hcube
    exact (mul_eq_zero.mp h9).resolve_left (mul_ne_zero h3 h3)
  have h3zero : (3 : K) = 0 := by
    linear_combination 4 * hA2 - (2 * A - 1) * h2A1
  exact h3 h3zero

end Cl3SecondMoment
end
