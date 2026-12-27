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
namespace Cl3DhN2Lattice

private lemma padicInt_norm_p_pow {p : ℕ} [Fact p.Prime] (k : ℕ) :
    ‖(p : PadicInt p) ^ k‖ = (p : ℝ) ^ (-(k : ℤ)) := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, ← PadicInt.norm_p]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, norm_mul, ih]

private lemma padicInt_norm_unit {p : ℕ} [Fact p.Prime] (u : (PadicInt p)ˣ) :
    ‖(u : PadicInt p)‖ = 1 := by
  apply le_antisymm (PadicInt.norm_le_one _)
  have h1 : ‖(u : PadicInt p)‖ * ‖((u⁻¹ : (PadicInt p)ˣ) : PadicInt p)‖ = 1 := by
    rw [← norm_mul]
    simp
  have h2 : ‖((u⁻¹ : (PadicInt p)ˣ) : PadicInt p)‖ ≤ 1 := PadicInt.norm_le_one _
  nlinarith [norm_nonneg (u : PadicInt p)]

private lemma padicInt_norm_eq_zpow_neg_val {p : ℕ} [Fact p.Prime] {x : PadicInt p}
    (hx : x ≠ 0) : ‖x‖ = (p : ℝ) ^ (-(PadicInt.valuation x : ℤ)) := by
  have h := congr_arg norm (PadicInt.unitCoeff_spec hx)
  rw [← padicInt_norm_p_pow]
  simp [padicInt_norm_unit] at h ⊢
  first | exact h | exact h.symm

private lemma padicInt_dvd_of_norm_le {p : ℕ} [Fact p.Prime] {x y : PadicInt p}
    (h : ‖y‖ ≤ ‖x‖) : x ∣ y := by
  by_cases hx : x = 0
  · subst hx
    have hy : y = 0 := norm_le_zero_iff.mp (by simpa using h)
    simp [hy]
  · have hx' : (x : Padic p) ≠ 0 := fun h0 => hx (Subtype.ext h0)
    have hx_pos : 0 < ‖(x : Padic p)‖ := norm_pos_iff.mpr hx'
    have hq : ‖(y : Padic p) / (x : Padic p)‖ ≤ 1 := by
      rw [norm_div, div_le_one hx_pos]
      exact h
    refine ⟨⟨(y : Padic p) / (x : Padic p), hq⟩, ?_⟩
    apply Subtype.ext
    change (y : Padic p) = (x : Padic p) * ((y : Padic p) / (x : Padic p))
    exact (mul_div_cancel₀ _ hx').symm

private lemma padicInt_eq_p_pow_mul_unit {p : ℕ} [Fact p.Prime] {x : PadicInt p} (hx : x ≠ 0) :
    ∃ (k : ℕ) (u : (PadicInt p)ˣ), x = (p : PadicInt p) ^ k * (u : PadicInt p) := by
  set k : ℕ := PadicInt.valuation x
  have hnpk : ‖(p : PadicInt p) ^ k‖ = ‖x‖ := by
    rw [padicInt_norm_eq_zpow_neg_val hx, padicInt_norm_p_pow]
  obtain ⟨a, ha⟩ := padicInt_dvd_of_norm_le hnpk.symm.le
  obtain ⟨b, hb⟩ := padicInt_dvd_of_norm_le hnpk.le
  have hpk_ne : (p : PadicInt p) ^ k ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at ha
    exact hx ha
  have hab : a * b = 1 := by
    apply mul_left_cancel₀ hpk_ne
    calc (p : PadicInt p) ^ k * (a * b)
        = ((p : PadicInt p) ^ k * a) * b := by ring
      _ = x * b := by rw [← ha]
      _ = (p : PadicInt p) ^ k := hb.symm
      _ = (p : PadicInt p) ^ k * 1 := (mul_one _).symm
  exact ⟨k, ⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩

private def permMat {R : Type*} [CommRing R] {n : Type*} [DecidableEq n] (σ : Equiv.Perm n) :
    Matrix n n R :=
  Matrix.of fun i j => if σ i = j then 1 else 0

private lemma permMat_mul {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) (A : Matrix n n R) (i j : n) :
    (permMat (R := R) σ * A) i j = A (σ i) j := by
  simp [permMat, Matrix.mul_apply]

private lemma mul_permMat {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (σ : Equiv.Perm n) (i j : n) :
    (A * permMat (R := R) σ) i j = A i (σ⁻¹ j) := by
  rw [Matrix.mul_apply]
  have hiff : ∀ l : n, σ l = j ↔ l = σ⁻¹ j := fun l => by
    constructor
    · rintro rfl; simp
    · rintro rfl; simp
  simp [permMat, hiff]

private def permUnit {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) : Matrix.GeneralLinearGroup n R where
  val := permMat σ
  inv := permMat σ⁻¹
  val_inv := by
    ext i j
    rw [permMat_mul]
    simp [permMat, Matrix.one_apply]
  inv_val := by
    ext i j
    rw [permMat_mul]
    simp [permMat, Matrix.one_apply]

private def diagUnit {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (w : n → Rˣ) : Matrix.GeneralLinearGroup n R where
  val := Matrix.diagonal fun i => (w i : R)
  inv := Matrix.diagonal fun i => (((w i)⁻¹ : Rˣ) : R)
  val_inv := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  inv_val := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]

private def colAddMat {R : Type*} [CommRing R] {d : ℕ} (q : Fin (d + 1) → R) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.of fun i j => (if i = j then 1 else 0) + if i ≠ 0 ∧ j = 0 then q i else 0

private lemma colAddMat_zero {R : Type*} [CommRing R] {d : ℕ} :
    colAddMat (0 : Fin (d + 1) → R) = 1 := by
  ext i j
  simp [colAddMat, Matrix.one_apply]

private lemma colAddMat_mul {R : Type*} [CommRing R] {d : ℕ}
    (q : Fin (d + 1) → R) (B : Matrix (Fin (d + 1)) (Fin (d + 1)) R) (i j : Fin (d + 1)) :
    (colAddMat q * B) i j = B i j + if i ≠ 0 then q i * B 0 j else 0 := by
  rw [Matrix.mul_apply]
  simp only [colAddMat, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · simp
  · by_cases hi : i = 0
    · simp [hi]
    · simp [hi]

private lemma mul_colAddMat_transpose {R : Type*} [CommRing R] {d : ℕ}
    (B : Matrix (Fin (d + 1)) (Fin (d + 1)) R) (r : Fin (d + 1) → R) (i j : Fin (d + 1)) :
    (B * (colAddMat r).transpose) i j = B i j + if j ≠ 0 then B i 0 * r j else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, colAddMat, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · simp
  · by_cases hj : j = 0
    · simp [hj]
    · simp [hj]

private lemma colAddMat_mul_colAddMat {R : Type*} [CommRing R] {d : ℕ}
    (q r : Fin (d + 1) → R) :
    colAddMat q * colAddMat r = colAddMat (q + r) := by
  ext i j
  rw [colAddMat_mul]
  simp only [colAddMat, Matrix.of_apply, Pi.add_apply]
  by_cases hi : i = 0
  · subst hi; simp
  · by_cases hj : j = 0
    · subst hj; simp [hi, add_comm]
    · simp [hi, hj, Ne.symm hj]

private def colAddUnit {R : Type*} [CommRing R] {d : ℕ} (q : Fin (d + 1) → R) :
    Matrix.GeneralLinearGroup (Fin (d + 1)) R where
  val := colAddMat q
  inv := colAddMat (-q)
  val_inv := by rw [colAddMat_mul_colAddMat, add_neg_cancel, colAddMat_zero]
  inv_val := by rw [colAddMat_mul_colAddMat, neg_add_cancel, colAddMat_zero]

private def rowAddUnit {R : Type*} [CommRing R] {d : ℕ} (r : Fin (d + 1) → R) :
    Matrix.GeneralLinearGroup (Fin (d + 1)) R where
  val := (colAddMat r).transpose
  inv := (colAddMat (-r)).transpose
  val_inv := by
    rw [← Matrix.transpose_mul, colAddMat_mul_colAddMat, neg_add_cancel, colAddMat_zero,
      Matrix.transpose_one]
  inv_val := by
    rw [← Matrix.transpose_mul, colAddMat_mul_colAddMat, add_neg_cancel, colAddMat_zero,
      Matrix.transpose_one]

private def blockDiag1 {R : Type*} [CommRing R] {d : ℕ}
    (a : R) (W : Matrix (Fin d) (Fin d) R) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases a (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => W i' j') j) i

private lemma blockDiag1_one {R : Type*} [CommRing R] {d : ℕ} :
    blockDiag1 (1 : R) (1 : Matrix (Fin d) (Fin d) R) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [blockDiag1, Matrix.one_apply]
  · simp [blockDiag1, Matrix.one_apply, (Fin.succ_ne_zero j').symm]
  · simp [blockDiag1, Matrix.one_apply]
  · simp [blockDiag1, Matrix.one_apply]

private lemma blockDiag1_mul {R : Type*} [CommRing R] {d : ℕ}
    (a₁ a₂ : R) (W₁ W₂ : Matrix (Fin d) (Fin d) R) :
    blockDiag1 a₁ W₁ * blockDiag1 a₂ W₂ = blockDiag1 (a₁ * a₂) (W₁ * W₂) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [blockDiag1, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma blockDiag1_diagonal {R : Type*} [CommRing R] {d : ℕ}
    (a : R) (f : Fin d → R) :
    blockDiag1 a (Matrix.diagonal f) = Matrix.diagonal (Fin.cases a f) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [blockDiag1, Matrix.diagonal_apply]
  · simp [blockDiag1, Matrix.diagonal_apply, (Fin.succ_ne_zero j').symm]
  · simp [blockDiag1, Matrix.diagonal_apply]
  · simp [blockDiag1, Matrix.diagonal_apply]

private lemma blockDiag1_det {R : Type*} [CommRing R] {d : ℕ}
    (a : R) (W : Matrix (Fin d) (Fin d) R) :
    (blockDiag1 a W).det = a * W.det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hsub : (blockDiag1 a W).submatrix (Fin.succAbove 0) Fin.succ = W := by
    ext i j
    simp [blockDiag1]
  rw [hsub]
  simp [blockDiag1]

private def liftUnit {R : Type*} [CommRing R] {d : ℕ}
    (W : Matrix.GeneralLinearGroup (Fin d) R) :
    Matrix.GeneralLinearGroup (Fin (d + 1)) R where
  val := blockDiag1 1 W.val
  inv := blockDiag1 1 W.inv
  val_inv := by rw [blockDiag1_mul, one_mul, W.val_inv, blockDiag1_one]
  inv_val := by rw [blockDiag1_mul, one_mul, W.inv_val, blockDiag1_one]

private lemma exists_smith_normal {p : ℕ} [Fact p.Prime] :
    ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) (PadicInt p)), A.det ≠ 0 →
      ∃ (U V : Matrix.GeneralLinearGroup (Fin d) (PadicInt p)) (k : Fin d → ℕ),
        (U : Matrix (Fin d) (Fin d) (PadicInt p)) * A *
          (V : Matrix (Fin d) (Fin d) (PadicInt p)) =
          Matrix.diagonal (fun i => (p : PadicInt p) ^ k i)
  | 0, _, _ => by
      refine ⟨1, 1, Fin.elim0, ?_⟩
      ext i
      exact Fin.elim0 i
  | d + 1, A, hA => by
      have hne : (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).Nonempty :=
        ⟨(0, 0), Finset.mem_univ _⟩
      obtain ⟨⟨i₀, j₀⟩, _, hmax⟩ :=
        Finset.exists_max_image Finset.univ
          (fun ij : Fin (d + 1) × Fin (d + 1) => ‖A ij.1 ij.2‖) hne
      have hAij_ne : A i₀ j₀ ≠ 0 := by
        intro h0
        have hAzero : A = 0 := by
          ext i j
          have hle : ‖A i j‖ ≤ 0 := by
            have := hmax (i, j) (Finset.mem_univ _)
            simpa [h0] using this
          exact norm_le_zero_iff.mp hle
        simp [hAzero] at hA
      obtain ⟨k₁, u, hu⟩ := padicInt_eq_p_pow_mul_unit hAij_ne
      let PL := permUnit (R := PadicInt p) (Equiv.swap (0 : Fin (d + 1)) i₀)
      let PR := permUnit (R := PadicInt p) (Equiv.swap (0 : Fin (d + 1)) j₀)
      let A₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) (PadicInt p) := PL.val * A * PR.val
      have hA₁_apply : ∀ i j, A₁ i j = A (Equiv.swap 0 i₀ i) (Equiv.swap 0 j₀ j) := by
        intro i j
        dsimp only [A₁, PL, PR, permUnit]
        rw [mul_permMat, permMat_mul]
        simp
      let S := diagUnit (R := PadicInt p) fun i : Fin (d + 1) => if i = 0 then u⁻¹ else 1
      let B : Matrix (Fin (d + 1)) (Fin (d + 1)) (PadicInt p) := S.val * A₁
      have hB00 : B 0 0 = (p : PadicInt p) ^ k₁ := by
        dsimp only [B, S, diagUnit]
        rw [Matrix.diagonal_mul]
        simp only [↓reduceIte, hA₁_apply, Equiv.swap_apply_left, hu]
        rw [mul_left_comm, Units.inv_mul, mul_one]
      have hBdvd : ∀ i j, (p : PadicInt p) ^ k₁ ∣ B i j := by
        intro i j
        have hle : ‖A₁ i j‖ ≤ ‖A i₀ j₀‖ := by
          rw [hA₁_apply]
          exact hmax (Equiv.swap 0 i₀ i, Equiv.swap 0 j₀ j) (Finset.mem_univ _)
        have hdvd1 : A i₀ j₀ ∣ A₁ i j := padicInt_dvd_of_norm_le hle
        have hdvd2 : (p : PadicInt p) ^ k₁ ∣ A i₀ j₀ := ⟨(u : PadicInt p), hu⟩
        have hdvd3 : (p : PadicInt p) ^ k₁ ∣ A₁ i j := dvd_trans hdvd2 hdvd1
        dsimp only [B, S, diagUnit]
        rw [Matrix.diagonal_mul]
        exact dvd_mul_of_dvd_right hdvd3 _
      have hq_ex : ∀ i : Fin (d + 1), ∃ c : PadicInt p, B i 0 = (p : PadicInt p) ^ k₁ * c :=
        fun i => hBdvd i 0
      choose c hc using hq_ex
      have hr_ex : ∀ j : Fin (d + 1), ∃ e : PadicInt p, B 0 j = (p : PadicInt p) ^ k₁ * e :=
        fun j => hBdvd 0 j
      choose e he using hr_ex
      let EL := colAddUnit (R := PadicInt p) fun i => -c i
      let ER := rowAddUnit (R := PadicInt p) fun j => -e j
      let C : Matrix (Fin (d + 1)) (Fin (d + 1)) (PadicInt p) := EL.val * B
      let M : Matrix (Fin (d + 1)) (Fin (d + 1)) (PadicInt p) := C * ER.val
      have hC0 : ∀ j, C 0 j = B 0 j := by
        intro j
        dsimp only [C, EL, colAddUnit]
        rw [colAddMat_mul]
        simp
      have hCi0 : ∀ i : Fin d, C i.succ 0 = 0 := by
        intro i
        dsimp only [C, EL, colAddUnit]
        rw [colAddMat_mul, if_pos (Fin.succ_ne_zero i), hB00, hc i.succ]
        ring
      have hM00 : M 0 0 = (p : PadicInt p) ^ k₁ := by
        dsimp only [M, ER, rowAddUnit]
        rw [mul_colAddMat_transpose]
        simp [hC0, hB00]
      have hMi0 : ∀ i : Fin d, M i.succ 0 = 0 := by
        intro i
        dsimp only [M, ER, rowAddUnit]
        rw [mul_colAddMat_transpose]
        simp [hCi0]
      have hM0j : ∀ j : Fin d, M 0 j.succ = 0 := by
        intro j
        dsimp only [M, ER, rowAddUnit]
        rw [mul_colAddMat_transpose, if_pos (Fin.succ_ne_zero j), hC0 j.succ, hC0 0, hB00,
          he j.succ]
        ring
      let A' : Matrix (Fin d) (Fin d) (PadicInt p) := Matrix.of fun i j => M i.succ j.succ
      have hM_eq : M = blockDiag1 ((p : PadicInt p) ^ k₁) A' := by
        ext i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [blockDiag1, hM00]
        · simp [blockDiag1, hM0j]
        · simp [blockDiag1, hMi0]
        · simp [blockDiag1, A']
      let U₁ := EL * S * PL
      let V₁ := PR * ER
      have hU₁AV₁ : U₁.val * A * V₁.val = M := by
        simp only [U₁, V₁, Units.val_mul, M, C, B, A₁, Matrix.mul_assoc]
      have hA'_det : A'.det ≠ 0 := by
        intro h0
        have hMdet : M.det = 0 := by
          rw [hM_eq, blockDiag1_det, h0, mul_zero]
        have hA_eq : A = U₁.inv * M * V₁.inv := by
          rw [← hU₁AV₁]
          calc A = 1 * A * 1 := by simp
            _ = (U₁.inv * U₁.val) * A * (V₁.val * V₁.inv) := by rw [U₁.inv_val, V₁.val_inv]
            _ = U₁.inv * (U₁.val * A * V₁.val) * V₁.inv := by simp only [Matrix.mul_assoc]
        apply hA
        rw [hA_eq, Matrix.det_mul, Matrix.det_mul, hMdet, mul_zero, zero_mul]
      obtain ⟨U', V', k', hdiag'⟩ := exists_smith_normal d A' hA'_det
      refine ⟨liftUnit U' * U₁, V₁ * liftUnit V', Fin.cases k₁ k', ?_⟩
      calc ((liftUnit U' * U₁ : Matrix.GeneralLinearGroup (Fin (d + 1)) (PadicInt p)) :
              Matrix (Fin (d + 1)) (Fin (d + 1)) (PadicInt p)) * A *
            ((V₁ * liftUnit V' : Matrix.GeneralLinearGroup (Fin (d + 1)) (PadicInt p)) :
              Matrix (Fin (d + 1)) (Fin (d + 1)) (PadicInt p))
          = (liftUnit U').val * (U₁.val * A * V₁.val) * (liftUnit V').val := by
              simp only [Units.val_mul, Matrix.mul_assoc]
        _ = blockDiag1 1 U'.val * blockDiag1 ((p : PadicInt p) ^ k₁) A' * blockDiag1 1 V'.val := by
              rw [hU₁AV₁, hM_eq]; rfl
        _ = blockDiag1 (1 * (p : PadicInt p) ^ k₁ * 1) (U'.val * A' * V'.val) := by
              rw [blockDiag1_mul, blockDiag1_mul]
        _ = blockDiag1 ((p : PadicInt p) ^ k₁)
              (Matrix.diagonal fun i => (p : PadicInt p) ^ k' i) := by
              rw [one_mul, mul_one, hdiag']
        _ = Matrix.diagonal (Fin.cases ((p : PadicInt p) ^ k₁)
              (fun i => (p : PadicInt p) ^ k' i)) :=
              blockDiag1_diagonal _ _
        _ = Matrix.diagonal (fun i => (p : PadicInt p) ^ Fin.cases k₁ k' i) := by
              congr 1
              ext i
              refine Fin.cases ?_ (fun i' => ?_) i <;> simp

theorem padicInt_matrix_smith_normal {p : ℕ} [Fact p.Prime] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) (PadicInt p)) (hA : A.det ≠ 0) :
    ∃ (U V : Matrix.GeneralLinearGroup (Fin d) (PadicInt p)) (k : Fin d → ℕ),
      (U : Matrix (Fin d) (Fin d) (PadicInt p)) * A * (V : Matrix (Fin d) (Fin d) (PadicInt p)) =
        Matrix.diagonal (fun i => (p : PadicInt p) ^ k i) ∧
      ((∑ i : Fin d, k i : ℕ) : ℤ) = PadicInt.valuation A.det ∧
      ‖A.det‖ = (p : ℝ) ^ (-((∑ i : Fin d, k i : ℕ) : ℤ)) := by
  obtain ⟨U, V, k, hdiag⟩ := exists_smith_normal d A hA
  have hdet : U.val.det * A.det * V.val.det = (p : PadicInt p) ^ (∑ i : Fin d, k i) := by
    have h := congr_arg Matrix.det hdiag
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum] at h
    exact h
  have hdet_unit : ∀ W : Matrix.GeneralLinearGroup (Fin d) (PadicInt p), ‖W.val.det‖ = 1 := by
    intro W
    let u : (PadicInt p)ˣ :=
      { val := W.val.det
        inv := W.inv.det
        val_inv := by rw [← Matrix.det_mul, W.val_inv, Matrix.det_one]
        inv_val := by rw [← Matrix.det_mul, W.inv_val, Matrix.det_one] }
    exact padicInt_norm_unit u
  have hnorm : ‖A.det‖ = (p : ℝ) ^ (-((∑ i : Fin d, k i : ℕ) : ℤ)) := by
    have h := congr_arg norm hdet
    rw [norm_mul, norm_mul, hdet_unit U, hdet_unit V, one_mul, mul_one,
      padicInt_norm_p_pow] at h
    exact h
  have hval : ((∑ i : Fin d, k i : ℕ) : ℤ) = PadicInt.valuation A.det := by
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have heq : (p : ℝ) ^ (-((∑ i : Fin d, k i : ℕ) : ℤ)) =
        (p : ℝ) ^ (-(PadicInt.valuation A.det : ℤ)) := by
      rw [← hnorm, padicInt_norm_eq_zpow_neg_val hA]
    have hle1 : -((∑ i : Fin d, k i : ℕ) : ℤ) ≤ -(PadicInt.valuation A.det : ℤ) :=
      (zpow_le_zpow_iff_right₀ hp1).mp heq.le
    have hle2 : -(PadicInt.valuation A.det : ℤ) ≤ -((∑ i : Fin d, k i : ℕ) : ℤ) :=
      (zpow_le_zpow_iff_right₀ hp1).mp heq.ge
    omega
  exact ⟨U, V, k, hdiag, hval, hnorm⟩

end Cl3DhN2Lattice
end
