import Mathlib

open Topology Filter Set Matrix

/--
Let $Q$ be an $n$-by-$n$ real orthogonal matrix, and let $u \in \mathbb{R}^n$ be a unit column vector (that is, $u^T u = 1$). Let $P = I - 2uu^T$, where $I$ is the $n$-by-$n$ identity matrix. Show that if $1$ is not an eigenvalue of $Q$, then $1$ is an eigenvalue of $PQ$.
-/
theorem putnam_2019_b3
(n : ℕ)
(hn : n > 0)
(Q : Matrix (Fin n) (Fin n) ℝ)
(hQ0 : ∀ i j : Fin n, i ≠ j → dotProduct (Q i) (Q j) = 0 ∧ dotProduct (Qᵀ i) (Qᵀ j) = 0)
(hQ1 : ∀ i : Fin n, dotProduct (Q i) (Q i) = 1 ∧ dotProduct (Qᵀ i) (Qᵀ i) = 1)
(u : Matrix (Fin n) (Fin 1) ℝ)
(hu : uᵀ*u = 1)
(P : Matrix (Fin n) (Fin n) ℝ)
(hP : P = 1 - 2 * (u * uᵀ))
: (Q - 1).det ≠ 0 → (P * Q - 1).det = 0 :=
by
  classical
  have _ : n > 0 := hn
  intro hdet_ne
  have hQtQ : Qᵀ * Q = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simpa [Matrix.mul_apply, dotProduct] using (hQ1 i).2
    · have hcol : (∑ x, Q x i * Q x j) = 0 := by
        simpa [dotProduct] using (hQ0 i j hij).2
      simpa [Matrix.mul_apply, hij] using hcol
  have hA_idem : (u * uᵀ) * (u * uᵀ) = u * uᵀ := by
    calc
      (u * uᵀ) * (u * uᵀ) = u * ((uᵀ * u) * uᵀ) := by
        rw [Matrix.mul_assoc u uᵀ (u * uᵀ)]
        rw [← Matrix.mul_assoc uᵀ u uᵀ]
      _ = u * uᵀ := by
        rw [hu]
        simp
  have hPsmul : P = 1 - (2 : ℝ) • (u * uᵀ) := by
    rw [hP, two_mul, two_smul]
  have hPsymm : Pᵀ = P := by
    rw [hPsmul]
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [Matrix.mul_apply, hij, Ne.symm hij]
      ring
  have hP2 : P * P = 1 := by
    rw [hPsmul]
    rw [Matrix.sub_mul]
    rw [Matrix.mul_sub]
    rw [Matrix.one_mul]
    rw [Matrix.mul_sub]
    rw [Matrix.one_mul]
    rw [Matrix.mul_one]
    rw [Matrix.smul_mul, Matrix.mul_smul, hA_idem]
    ext i j
    simp
    ring
  have hdetP : P.det = -1 := by
    rw [hPsmul]
    calc
      (1 - (2 : ℝ) • (u * uᵀ) : Matrix (Fin n) (Fin n) ℝ).det
          = (1 - ((2 : ℝ) • u) * uᵀ : Matrix (Fin n) (Fin n) ℝ).det := by
        rw [Matrix.smul_mul]
      _ = (1 - uᵀ * ((2 : ℝ) • u) : Matrix (Fin 1) (Fin 1) ℝ).det := by
        rw [Matrix.det_one_sub_mul_comm]
      _ = -1 := by
        rw [Matrix.mul_smul, hu]
        norm_num [Matrix.det_fin_one]
  let s : ℝ := (-1 : ℝ) ^ Fintype.card (Fin n)
  have hdetQ : Q.det = s := by
    have htrans :
        (Qᵀ - 1 : Matrix (Fin n) (Fin n) ℝ) = -(Qᵀ * (Q - 1)) := by
      rw [Matrix.mul_sub, hQtQ, Matrix.mul_one]
      ext i j
      simp
    have hdet_rel : (Q - 1).det = (s * Q.det) * (Q - 1).det := by
      calc
        (Q - 1).det = (Q - 1)ᵀ.det := by rw [Matrix.det_transpose]
        _ = (Qᵀ - 1 : Matrix (Fin n) (Fin n) ℝ).det := by
          rw [Matrix.transpose_sub, Matrix.transpose_one]
        _ = (-(Qᵀ * (Q - 1))).det := by rw [htrans]
        _ = s * (Qᵀ * (Q - 1)).det := by rw [Matrix.det_neg]
        _ = s * (Q.det * (Q - 1).det) := by
          rw [Matrix.det_mul, Matrix.det_transpose]
        _ = (s * Q.det) * (Q - 1).det := by ring
    have hsQ : s * Q.det = 1 := by
      apply mul_right_cancel₀ hdet_ne
      simpa [one_mul] using hdet_rel.symm
    have hs_sq : s * s = 1 := by
      dsimp [s]
      rw [← pow_add]
      simp
    calc
      Q.det = 1 * Q.det := by rw [one_mul]
      _ = (s * s) * Q.det := by rw [hs_sq]
      _ = s * (s * Q.det) := by ring
      _ = s := by rw [hsQ, mul_one]
  let E : ℝ := (P - Qᵀ).det
  have hnegmat :
      (Qᵀ - P : Matrix (Fin n) (Fin n) ℝ) = -(P - Qᵀ) := by
    ext i j
    simp
  have hD1 : (P * Q - 1).det = s * E := by
    calc
      (P * Q - 1).det = ((P - Qᵀ) * Q).det := by
        congr 1
        rw [Matrix.sub_mul, hQtQ]
      _ = (P - Qᵀ).det * Q.det := by rw [Matrix.det_mul]
      _ = s * E := by
        rw [hdetQ]
        ring
  have hD2 : (P * Q - 1).det = -(s * E) := by
    calc
      (P * Q - 1).det = (P * (Q - P)).det := by
        congr 1
        rw [Matrix.mul_sub, hP2]
      _ = P.det * (Q - P).det := by rw [Matrix.det_mul]
      _ = (-1 : ℝ) * (Q - P).det := by rw [hdetP]
      _ = (-1 : ℝ) * (Q - P)ᵀ.det := by rw [Matrix.det_transpose]
      _ = (-1 : ℝ) * (Qᵀ - P).det := by
        rw [Matrix.transpose_sub, hPsymm]
      _ = (-1 : ℝ) * (-(P - Qᵀ)).det := by rw [hnegmat]
      _ = (-1 : ℝ) * (s * (P - Qᵀ).det) := by rw [Matrix.det_neg]
      _ = -(s * E) := by ring
  have hzero : s * E = 0 := by
    nlinarith [hD1, hD2]
  simpa [hD1] using hzero
