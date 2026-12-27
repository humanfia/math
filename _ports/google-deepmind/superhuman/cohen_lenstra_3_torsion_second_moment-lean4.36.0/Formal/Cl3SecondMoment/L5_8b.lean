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

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma nat_cast_ne_zero_of_lt_seven {K : Type*} [Field K] {p : ℕ} [CharP K p]
    (hp : 7 ≤ p) (n : ℕ) (hpos : 0 < n) (hlt : n < 7) : (n : K) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff K p] at h
  have := Nat.le_of_dvd hpos h
  omega

private lemma linear_form_decomp {K : Type*} [Field K] (L : MvPolynomial (Fin 3) K)
    (hL : L.totalDegree = 1) :
    ∃ c a₀ a₁ a₂ : K, (a₀ ≠ 0 ∨ a₁ ≠ 0 ∨ a₂ ≠ 0) ∧
      L = MvPolynomial.C c + MvPolynomial.C a₀ * MvPolynomial.X 0 +
          MvPolynomial.C a₁ * MvPolynomial.X 1 + MvPolynomial.C a₂ * MvPolynomial.X 2 := by
  let c := L.coeff 0
  let a₀ := L.coeff (Finsupp.single 0 1)
  let a₁ := L.coeff (Finsupp.single 1 1)
  let a₂ := L.coeff (Finsupp.single 2 1)
  have hne01 : Finsupp.single (0 : Fin 3) (1 : ℕ) ≠ Finsupp.single 1 1 := by
    intro h; have := DFunLike.congr_fun h 0; simp at this
  have hne02 : Finsupp.single (0 : Fin 3) (1 : ℕ) ≠ Finsupp.single 2 1 := by
    intro h; have := DFunLike.congr_fun h 0; simp at this
  have hne12 : Finsupp.single (1 : Fin 3) (1 : ℕ) ≠ Finsupp.single 2 1 := by
    intro h; have := DFunLike.congr_fun h 1; simp at this
  have hne0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro h; have := DFunLike.congr_fun h 0; simp at this
  have hne1 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro h; have := DFunLike.congr_fun h 1; simp at this
  have hne2 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := by
    intro h; have := DFunLike.congr_fun h 2; simp at this
  have hEq : L = MvPolynomial.C c + MvPolynomial.C a₀ * MvPolynomial.X 0 +
      MvPolynomial.C a₁ * MvPolynomial.X 1 + MvPolynomial.C a₂ * MvPolynomial.X 2 := by
    ext d
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C,
      MvPolynomial.coeff_X]
    by_cases hsum : d 0 + d 1 + d 2 ≤ 1
    · have hcases : d = 0 ∨ d = Finsupp.single 0 1 ∨
          d = Finsupp.single 1 1 ∨ d = Finsupp.single 2 1 := by
        by_cases h0 : d 0 = 1
        · right; left; ext i; fin_cases i <;> simp <;> omega
        · by_cases h1 : d 1 = 1
          · right; right; left; ext i; fin_cases i <;> simp <;> omega
          · by_cases h2 : d 2 = 1
            · right; right; right; ext i; fin_cases i <;> simp <;> omega
            · left; ext i; fin_cases i <;> simp <;> omega
      rcases hcases with rfl | rfl | rfl | rfl
      · simp [c, hne0.symm, hne1.symm, hne2.symm]
      · simp [a₀, hne0, hne01.symm, hne02.symm]
      · simp [a₁, hne1, hne01, hne12.symm]
      · simp [a₂, hne2, hne02, hne12]
    · have hLd : L.coeff d = 0 := by
        by_contra hnz
        have hmem : d ∈ L.support := MvPolynomial.mem_support_iff.mpr hnz
        have hle : d.sum (fun _ e => e) ≤ L.totalDegree := MvPolynomial.le_totalDegree hmem
        rw [hL, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hle
        omega
      have hd0 : (0 : Fin 3 →₀ ℕ) ≠ d := by
        rintro rfl; simp at hsum
      have hd1 : Finsupp.single (0 : Fin 3) 1 ≠ d := by
        rintro rfl; simp at hsum
      have hd2 : Finsupp.single (1 : Fin 3) 1 ≠ d := by
        rintro rfl; simp at hsum
      have hd3 : Finsupp.single (2 : Fin 3) 1 ≠ d := by
        rintro rfl; simp at hsum
      simp [hLd, hd0, hd1, hd2, hd3]
  refine ⟨c, a₀, a₁, a₂, ?_, hEq⟩
  by_contra h
  push Not at h
  rcases h with ⟨ha₀, ha₁, ha₂⟩
  rw [ha₀, ha₁, ha₂] at hEq
  simp only [map_zero, zero_mul, add_zero] at hEq
  have : L.totalDegree = 0 := by rw [hEq, MvPolynomial.totalDegree_C]
  omega

private lemma poly_coeff4_quartic {K : Type*} [CommRing K] (a b c1 c2 c3 d x y z : K) :
    (Polynomial.C a * (Polynomial.C d + Polynomial.C z * Polynomial.X) ^ 4 -
     Polynomial.C b * (Polynomial.C x * Polynomial.X) * (Polynomial.C y * Polynomial.X) *
       (Polynomial.C d + Polynomial.C z * Polynomial.X) ^ 2 +
     Polynomial.C c1 * (Polynomial.C y * Polynomial.X) ^ 3 *
       (Polynomial.C d + Polynomial.C z * Polynomial.X) +
     Polynomial.C c2 * (Polynomial.C x * Polynomial.X) ^ 3 *
       (Polynomial.C d + Polynomial.C z * Polynomial.X) -
     Polynomial.C c3 * (Polynomial.C x * Polynomial.X) ^ 2 *
       (Polynomial.C y * Polynomial.X) ^ 2).coeff 4 =
    a * z ^ 4 - b * x * y * z ^ 2 + c1 * y ^ 3 * z + c2 * x ^ 3 * z - c3 * x ^ 2 * y ^ 2 := by
  have h :
      Polynomial.C a * (Polynomial.C d + Polynomial.C z * Polynomial.X) ^ 4 -
        Polynomial.C b * (Polynomial.C x * Polynomial.X) * (Polynomial.C y * Polynomial.X) *
          (Polynomial.C d + Polynomial.C z * Polynomial.X) ^ 2 +
        Polynomial.C c1 * (Polynomial.C y * Polynomial.X) ^ 3 *
          (Polynomial.C d + Polynomial.C z * Polynomial.X) +
        Polynomial.C c2 * (Polynomial.C x * Polynomial.X) ^ 3 *
          (Polynomial.C d + Polynomial.C z * Polynomial.X) -
        Polynomial.C c3 * (Polynomial.C x * Polynomial.X) ^ 2 *
          (Polynomial.C y * Polynomial.X) ^ 2 =
      Polynomial.C (a * d ^ 4) +
        Polynomial.C (4 * a * d ^ 3 * z) * Polynomial.X +
        Polynomial.C (6 * a * d ^ 2 * z ^ 2 - b * x * y * d ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C
          (4 * a * d * z ^ 3 - 2 * b * x * y * d * z + c1 * y ^ 3 * d + c2 * x ^ 3 * d) *
          Polynomial.X ^ 3 +
        Polynomial.C
          (a * z ^ 4 - b * x * y * z ^ 2 + c1 * y ^ 3 * z + c2 * x ^ 3 * z - c3 * x ^ 2 * y ^ 2) *
          Polynomial.X ^ 4 := by
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [h]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  simp

theorem family3_deg2_deg4_no_linear_factor
    {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} [CharP K p] (hp : 7 ≤ p)
    (V₁ Q₂ Q₃ : K) (hV₁ : V₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) (hQ₃ : Q₃ ≠ 0) :
    ((4 * MvPolynomial.C Q₂ * MvPolynomial.X (1 : Fin 3) * MvPolynomial.X (2 : Fin 3) -
        3 * MvPolynomial.C V₁ * MvPolynomial.X (0 : Fin 3) ^ 2 : MvPolynomial (Fin 3) K) ≠ 0 ∧
      ∀ L : MvPolynomial (Fin 3) K, L.totalDegree = 1 →
        ¬ L ∣ (4 * MvPolynomial.C Q₂ * MvPolynomial.X (1 : Fin 3) * MvPolynomial.X (2 : Fin 3) -
          3 * MvPolynomial.C V₁ * MvPolynomial.X (0 : Fin 3) ^ 2)) ∧
    ((MvPolynomial.C Q₂ ^ 2 * MvPolynomial.C Q₃ ^ 2 * MvPolynomial.X (2 : Fin 3) ^ 4 -
        6 * MvPolynomial.C Q₂ * MvPolynomial.C Q₃ * MvPolynomial.C V₁ ^ 2 *
          MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (1 : Fin 3) * MvPolynomial.X (2 : Fin 3) ^ 2 +
        4 * MvPolynomial.C Q₂ * MvPolynomial.C V₁ ^ 3 *
          MvPolynomial.X (1 : Fin 3) ^ 3 * MvPolynomial.X (2 : Fin 3) +
        4 * MvPolynomial.C Q₃ * MvPolynomial.C V₁ ^ 3 *
          MvPolynomial.X (0 : Fin 3) ^ 3 * MvPolynomial.X (2 : Fin 3) -
        3 * MvPolynomial.C V₁ ^ 4 *
          MvPolynomial.X (0 : Fin 3) ^ 2 * MvPolynomial.X (1 : Fin 3) ^ 2 :
        MvPolynomial (Fin 3) K) ≠ 0 ∧
      ∀ L : MvPolynomial (Fin 3) K, L.totalDegree = 1 →
        ¬ L ∣ (MvPolynomial.C Q₂ ^ 2 * MvPolynomial.C Q₃ ^ 2 * MvPolynomial.X (2 : Fin 3) ^ 4 -
          6 * MvPolynomial.C Q₂ * MvPolynomial.C Q₃ * MvPolynomial.C V₁ ^ 2 *
            MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (1 : Fin 3) * MvPolynomial.X (2 : Fin 3) ^ 2 +
          4 * MvPolynomial.C Q₂ * MvPolynomial.C V₁ ^ 3 *
            MvPolynomial.X (1 : Fin 3) ^ 3 * MvPolynomial.X (2 : Fin 3) +
          4 * MvPolynomial.C Q₃ * MvPolynomial.C V₁ ^ 3 *
            MvPolynomial.X (0 : Fin 3) ^ 3 * MvPolynomial.X (2 : Fin 3) -
          3 * MvPolynomial.C V₁ ^ 4 *
            MvPolynomial.X (0 : Fin 3) ^ 2 * MvPolynomial.X (1 : Fin 3) ^ 2)) := by
  have h2 : (2 : K) ≠ 0 := by simpa using nat_cast_ne_zero_of_lt_seven hp 2 (by omega) (by omega)
  have h3 : (3 : K) ≠ 0 := by simpa using nat_cast_ne_zero_of_lt_seven hp 3 (by omega) (by omega)
  have h4 : (4 : K) ≠ 0 := by simpa using nat_cast_ne_zero_of_lt_seven hp 4 (by omega) (by omega)
  have h6 : (6 : K) ≠ 0 := by simpa using nat_cast_ne_zero_of_lt_seven hp 6 (by omega) (by omega)
  constructor
  · -- Part 1: degree-2 form
    set F₁ : MvPolynomial (Fin 3) K :=
      4 * MvPolynomial.C Q₂ * MvPolynomial.X 1 * MvPolynomial.X 2 -
        3 * MvPolynomial.C V₁ * MvPolynomial.X 0 ^ 2
    constructor
    · intro hF₁
      have h := congrArg (MvPolynomial.eval ![1, 0, 0]) hF₁
      simp [F₁, h3, hV₁] at h
    · intro L hL ⟨H, hH⟩
      have heval : ∀ v : Fin 3 → K, MvPolynomial.eval v L = 0 → MvPolynomial.eval v F₁ = 0 := by
        intro v hv
        rw [hH, map_mul, hv, zero_mul]
      obtain ⟨c, a₀, a₁, a₂, ha, hL_eq⟩ := linear_form_decomp L hL
      by_cases ha₁ : a₁ = 0
      · by_cases ha₂ : a₂ = 0
        · have ha₀ : a₀ ≠ 0 := by rcases ha with h | h | h <;> simp_all
          set x := -c / a₀
          have h00 := heval ![x, 0, 0] (by
            rw [hL_eq, ha₁, ha₂]; simp [x]; field_simp; ring)
          have h11 := heval ![x, 1, 1] (by
            rw [hL_eq, ha₁, ha₂]; simp [x]; field_simp; ring)
          simp [F₁, h3, hV₁] at h00
          rw [h00] at h11
          simp [F₁, h4, hQ₂] at h11
        · have hzero := heval ![1, 0, -(c + a₀) / a₂] (by
            rw [hL_eq]; simp; field_simp; ring)
          simp [F₁, h3, hV₁] at hzero
      · have hzero := heval ![1, -(c + a₀) / a₁, 0] (by
          rw [hL_eq]; simp; field_simp; ring)
        simp [F₁, h3, hV₁] at hzero
  · -- Part 2: degree-4 form
    set G : MvPolynomial (Fin 3) K :=
      MvPolynomial.C Q₂ ^ 2 * MvPolynomial.C Q₃ ^ 2 * MvPolynomial.X 2 ^ 4 -
        6 * MvPolynomial.C Q₂ * MvPolynomial.C Q₃ * MvPolynomial.C V₁ ^ 2 *
          MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 +
        4 * MvPolynomial.C Q₂ * MvPolynomial.C V₁ ^ 3 *
          MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 +
        4 * MvPolynomial.C Q₃ * MvPolynomial.C V₁ ^ 3 *
          MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2 -
        3 * MvPolynomial.C V₁ ^ 4 *
          MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2
    constructor
    · intro hG
      have h := congrArg (MvPolynomial.eval ![0, 0, 1]) hG
      simp [G, hQ₂, hQ₃] at h
    · intro L hL ⟨H, hH⟩
      obtain ⟨c, a₀, a₁, a₂, ha, hL_eq⟩ := linear_form_decomp L hL
      by_cases ha₂ : a₂ = 0
      · have hxy : ∃ x y : K, c + a₀ * x + a₁ * y = 0 := by
          by_cases ha₀ : a₀ = 0
          · have ha₁ : a₁ ≠ 0 := by rcases ha with h | h | h <;> simp_all
            exact ⟨0, -c / a₁, by field_simp; ring⟩
          · exact ⟨-c / a₀, 0, by field_simp; ring⟩
        obtain ⟨x, y, hxy⟩ := hxy
        let φ : MvPolynomial (Fin 3) K →ₐ[K] Polynomial K :=
          MvPolynomial.aeval ![Polynomial.C x, Polynomial.C y, Polynomial.X]
        have hφL : φ L = 0 := by
          rw [hL_eq, ha₂]
          simp only [φ, map_add, map_mul, map_zero, zero_mul, add_zero, MvPolynomial.aeval_C,
            MvPolynomial.aeval_X, Polynomial.algebraMap_eq, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
          calc
            Polynomial.C c + Polynomial.C a₀ * Polynomial.C x + Polynomial.C a₁ * Polynomial.C y
                = Polynomial.C (c + a₀ * x + a₁ * y) := by simp only [map_add, map_mul]
            _ = 0 := by rw [hxy, map_zero]
        have hφG : φ G = 0 := by rw [hH, map_mul, hφL, zero_mul]
        have hφG_eq : φ G =
            Polynomial.C (Q₂ ^ 2 * Q₃ ^ 2) * Polynomial.X ^ 4 -
            Polynomial.C (6 * Q₂ * Q₃ * V₁ ^ 2 * x * y) * Polynomial.X ^ 2 +
            Polynomial.C (4 * Q₂ * V₁ ^ 3 * y ^ 3) * Polynomial.X +
            Polynomial.C (4 * Q₃ * V₁ ^ 3 * x ^ 3) * Polynomial.X -
            Polynomial.C (3 * V₁ ^ 4 * x ^ 2 * y ^ 2) := by
          simp only [φ, G, map_sub, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_C,
            MvPolynomial.aeval_X, Polynomial.algebraMap_eq, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
        have hcoeff := congrArg (fun f : Polynomial K => f.coeff 4) (hφG_eq.symm.trans hφG)
        simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
          Polynomial.coeff_zero] at hcoeff
        norm_num at hcoeff
        simp [hQ₂, hQ₃] at hcoeff
      · set d := -c / a₂
        set r := -a₀ / a₂
        set s := -a₁ / a₂
        have hd : c + a₂ * d = 0 := by simp [d]; field_simp; ring
        have hr_eq : a₀ + a₂ * r = 0 := by simp [r]; field_simp; ring
        have hs_eq : a₁ + a₂ * s = 0 := by simp [s]; field_simp; ring
        let P : K → K → K := fun x y =>
          Q₂ ^ 2 * Q₃ ^ 2 * (r * x + s * y) ^ 4 -
          6 * Q₂ * Q₃ * V₁ ^ 2 * x * y * (r * x + s * y) ^ 2 +
          4 * Q₂ * V₁ ^ 3 * y ^ 3 * (r * x + s * y) +
          4 * Q₃ * V₁ ^ 3 * x ^ 3 * (r * x + s * y) -
          3 * V₁ ^ 4 * x ^ 2 * y ^ 2
        have hP : ∀ x y : K, P x y = 0 := by
          intro x y
          let ψ : MvPolynomial (Fin 3) K →ₐ[K] Polynomial K :=
            MvPolynomial.aeval ![Polynomial.C x * Polynomial.X, Polynomial.C y * Polynomial.X,
              Polynomial.C d + Polynomial.C (r * x + s * y) * Polynomial.X]
          have hψL : ψ L = 0 := by
            rw [hL_eq]
            simp only [ψ, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
              Polynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            have h0 : Polynomial.C (c + a₂ * d) +
                Polynomial.C ((a₀ + a₂ * r) * x + (a₁ + a₂ * s) * y) * Polynomial.X = 0 := by
              rw [hd, hr_eq, hs_eq]
              simp
            rw [← h0]
            simp only [map_add, map_mul]
            ring
          have hψG : ψ G = 0 := by rw [hH, map_mul, hψL, zero_mul]
          have hψG_eq : ψ G =
              Polynomial.C (Q₂ ^ 2 * Q₃ ^ 2) *
                (Polynomial.C d + Polynomial.C (r * x + s * y) * Polynomial.X) ^ 4 -
              Polynomial.C (6 * Q₂ * Q₃ * V₁ ^ 2) *
                (Polynomial.C x * Polynomial.X) * (Polynomial.C y * Polynomial.X) *
                (Polynomial.C d + Polynomial.C (r * x + s * y) * Polynomial.X) ^ 2 +
              Polynomial.C (4 * Q₂ * V₁ ^ 3) * (Polynomial.C y * Polynomial.X) ^ 3 *
                (Polynomial.C d + Polynomial.C (r * x + s * y) * Polynomial.X) +
              Polynomial.C (4 * Q₃ * V₁ ^ 3) * (Polynomial.C x * Polynomial.X) ^ 3 *
                (Polynomial.C d + Polynomial.C (r * x + s * y) * Polynomial.X) -
              Polynomial.C (3 * V₁ ^ 4) * (Polynomial.C x * Polynomial.X) ^ 2 *
                (Polynomial.C y * Polynomial.X) ^ 2 := by
            simp only [ψ, G, map_sub, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_C,
              MvPolynomial.aeval_X, Polynomial.algebraMap_eq, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val]
          have hcoeff := congrArg (fun f : Polynomial K => f.coeff 4) (hψG_eq.symm.trans hψG)
          rw [poly_coeff4_quartic, Polynomial.coeff_zero] at hcoeff
          simpa [P] using hcoeff
        set A := Q₂ ^ 2 * Q₃ ^ 2 * r ^ 4 + 4 * Q₃ * V₁ ^ 3 * r
        set B := 4 * Q₂ ^ 2 * Q₃ ^ 2 * r ^ 3 * s - 6 * Q₂ * Q₃ * V₁ ^ 2 * r ^ 2 +
          4 * Q₃ * V₁ ^ 3 * s
        set C₀ := 6 * Q₂ ^ 2 * Q₃ ^ 2 * r ^ 2 * s ^ 2 - 12 * Q₂ * Q₃ * V₁ ^ 2 * r * s -
          3 * V₁ ^ 4
        set D := 4 * Q₂ ^ 2 * Q₃ ^ 2 * r * s ^ 3 - 6 * Q₂ * Q₃ * V₁ ^ 2 * s ^ 2 +
          4 * Q₂ * V₁ ^ 3 * r
        set E := Q₂ ^ 2 * Q₃ ^ 2 * s ^ 4 + 4 * Q₂ * V₁ ^ 3 * s
        have hP10 := hP 1 0
        have hP01 := hP 0 1
        have hP11 := hP 1 1
        have hP1m1 := hP 1 (-1)
        have hP21 := hP 2 1
        have hA : A = 0 := by
          dsimp only [A, P] at *
          linear_combination hP10
        have hE : E = 0 := by
          dsimp only [E, P] at *
          linear_combination hP01
        have hC₀ : C₀ = 0 := by
          have h2C : 2 * C₀ = 0 := by
            dsimp only [C₀, P] at *
            linear_combination hP11 + hP1m1 - 2 * hP10 - 2 * hP01
          exact (mul_eq_zero.mp h2C).resolve_left h2
        have hB : B = 0 := by
          have h6B : 6 * B = 0 := by
            dsimp only [B, C₀, P] at *
            linear_combination hP21 - hP11 + hP1m1 - 16 * hP10 - hP01 - 4 * hC₀
          exact (mul_eq_zero.mp h6B).resolve_left h6
        have hD : D = 0 := by
          have h2D : 2 * D = 0 := by
            dsimp only [D, B, P] at *
            linear_combination hP11 - hP1m1 - 2 * hB
          exact (mul_eq_zero.mp h2D).resolve_left h2
        by_cases hr : r = 0
        · by_cases hs : s = 0
          · have h3V : 3 * V₁ ^ 4 = 0 := by
              dsimp only [C₀] at hC₀
              rw [hr, hs] at hC₀
              linear_combination -hC₀
            exact mul_ne_zero h3 (pow_ne_zero 4 hV₁) h3V
          · have h4Q : 4 * Q₃ * V₁ ^ 3 * s = 0 := by
              dsimp only [B] at hB
              rw [hr] at hB
              linear_combination hB
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero h4 hQ₃) (pow_ne_zero 3 hV₁)) hs h4Q
        · by_cases hs : s = 0
          · have h4Q : 4 * Q₂ * V₁ ^ 3 * r = 0 := by
              dsimp only [D] at hD
              rw [hs] at hD
              linear_combination hD
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero h4 hQ₂) (pow_ne_zero 3 hV₁)) hr h4Q
          · have h1 : Q₂ ^ 2 * Q₃ * r ^ 3 + 4 * V₁ ^ 3 = 0 := by
              have hfac : Q₃ * r * (Q₂ ^ 2 * Q₃ * r ^ 3 + 4 * V₁ ^ 3) = 0 := by
                dsimp only [A] at hA; linear_combination hA
              exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hQ₃ hr)
            have h2' : Q₂ * Q₃ ^ 2 * s ^ 3 + 4 * V₁ ^ 3 = 0 := by
              have hfac : Q₂ * s * (Q₂ * Q₃ ^ 2 * s ^ 3 + 4 * V₁ ^ 3) = 0 := by
                dsimp only [E] at hE; linear_combination hE
              exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hQ₂ hs)
            have h3' : Q₂ * r ^ 2 + 2 * V₁ * s = 0 := by
              have hfac : 6 * Q₃ * V₁ ^ 2 * (Q₂ * r ^ 2 + 2 * V₁ * s) = 0 := by
                dsimp only [B] at hB
                linear_combination -hB + 4 * Q₃ * s * h1
              exact (mul_eq_zero.mp hfac).resolve_left
                (mul_ne_zero (mul_ne_zero h6 hQ₃) (pow_ne_zero 2 hV₁))
            have h4' : Q₃ * s ^ 2 + 2 * V₁ * r = 0 := by
              have hfac : 6 * Q₂ * V₁ ^ 2 * (Q₃ * s ^ 2 + 2 * V₁ * r) = 0 := by
                dsimp only [D] at hD
                linear_combination -hD + 4 * Q₂ * r * h2'
              exact (mul_eq_zero.mp hfac).resolve_left
                (mul_ne_zero (mul_ne_zero h6 hQ₂) (pow_ne_zero 2 hV₁))
            have hzero : 4 * V₁ ^ 3 * r = 0 := by
              linear_combination -r * h1 + Q₃ * (Q₂ * r ^ 2 - 2 * V₁ * s) * h3' +
                4 * V₁ ^ 2 * h4'
            exact mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 3 hV₁)) hr hzero

end Cl3SecondMoment
end
