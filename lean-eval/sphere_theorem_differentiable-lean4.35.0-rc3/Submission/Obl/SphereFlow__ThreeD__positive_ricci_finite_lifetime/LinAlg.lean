import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Defs

/-!
# Linear algebra of traces with respect to a metric
-/

open Finset

namespace Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

/-- A positive semidefinite real matrix is a sum of `n` squares: `P = Wᵀ W`
(from the spectral theorem). -/
private theorem exists_sq_decomp {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosSemidef) :
    ∃ W : Matrix (Fin n) (Fin n) ℝ, ∀ a b, P a b = ∑ k, W k a * W k b := by
  classical
  have hs := hP.1.spectral_theorem
  set U : Matrix (Fin n) (Fin n) ℝ := (hP.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    with hU
  refine ⟨fun k a => Real.sqrt (hP.1.eigenvalues k) * U a k, fun a b => ?_⟩
  have h1 : P a b = ∑ k, U a k * hP.1.eigenvalues k * U b k := by
    conv_lhs => rw [hs]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, U]
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := Real.mul_self_sqrt (hP.eigenvalues_nonneg k)
  calc U a k * hP.1.eigenvalues k * U b k
      = U a k * (Real.sqrt (hP.1.eigenvalues k) * Real.sqrt (hP.1.eigenvalues k)) * U b k := by
        rw [this]
    _ = _ := by ring

private theorem sum_mul_eq_sum_quad {n : ℕ} (P W : Matrix (Fin n) (Fin n) ℝ)
    (H : Fin n → Fin n → ℝ) (hW : ∀ a b, P a b = ∑ k, W k a * W k b) :
    ∑ i, ∑ j, P i j * H i j = ∑ k, ∑ i, ∑ j, W k i * W k j * H i j := by
  calc ∑ i, ∑ j, P i j * H i j = ∑ i, ∑ j, ∑ k, W k i * W k j * H i j := by
        simp_rw [hW, Finset.sum_mul]
    _ = ∑ i, ∑ k, ∑ j, W k i * W k j * H i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, W k i * W k j * H i j := Finset.sum_comm

/-- The trace of a positive definite matrix against a matrix with nonnegative quadratic form. -/
theorem sum_mul_nonneg_of_posDef {n : ℕ} (P H : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef)
    (hH : ∀ c : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * H i j) :
    0 ≤ ∑ i, ∑ j, P i j * H i j := by
  obtain ⟨W, hW⟩ := exists_sq_decomp P hP.posSemidef
  rw [sum_mul_eq_sum_quad P W H hW]
  exact Finset.sum_nonneg fun k _ => hH (W k)

/-- Strict version of `sum_mul_nonneg_of_posDef`. -/
private theorem sum_mul_pos_of_posDef {n : ℕ} (hn : 0 < n) (P : Matrix (Fin n) (Fin n) ℝ)
    (H : Fin n → Fin n → ℝ) (hP : P.PosDef)
    (hH : ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * H i j) :
    0 < ∑ i, ∑ j, P i j * H i j := by
  obtain ⟨W, hW⟩ := exists_sq_decomp P hP.posSemidef
  rw [sum_mul_eq_sum_quad P W H hW]
  have hH0 : ∀ c : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * H i j := by
    intro c
    by_cases hc : c = 0
    · subst hc; simp
    · exact (hH c hc).le
  have h00 : 0 < P ⟨0, hn⟩ ⟨0, hn⟩ := hP.diag_pos
  obtain ⟨k, hk⟩ : ∃ k, W k ≠ 0 := by
    by_contra hcon
    have hz : ∀ k, W k = 0 := fun k => by
      by_contra h
      exact hcon ⟨k, h⟩
    rw [hW] at h00
    simp [hz] at h00
  exact Finset.sum_pos' (fun k _ => hH0 (W k)) ⟨k, Finset.mem_univ _, hH (W k) hk⟩

/-- `(tr_P Q)² ≤ n |Q|²_P` for a symmetric `Q` and positive definite `P`. -/
theorem sq_trace_le {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef) (hQ : Q.IsSymm) :
    (∑ i, ∑ j, P i j * Q i j) ^ 2 ≤
      n * ∑ i, ∑ j, ∑ a, ∑ b, P i a * P j b * Q i j * Q a b := by
  obtain ⟨W, hW⟩ := exists_sq_decomp P hP.posSemidef
  have hPW : P = W.transpose * W := by
    ext a b; simp [Matrix.mul_apply, hW]
  have hPs : ∀ a b, P a b = P b a := fun a b => by rw [hW, hW]; simp [mul_comm]
  have hQt : Q.transpose = Q := hQ
  have hQs : ∀ a b, Q a b = Q b a := fun a b => by
    simpa [Matrix.transpose_apply] using (congrFun (congrFun hQt b) a)
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) ℝ, M = W * Q * W.transpose := ⟨_, rfl⟩
  have hMt : M.transpose = M := by
    rw [hM]; simp [Matrix.transpose_mul, hQt, Matrix.mul_assoc]
  have h1 : ∑ i, ∑ j, P i j * Q i j = ∑ k, M k k := by
    have e1 : ∑ i, ∑ j, P i j * Q i j = Matrix.trace (P * Q) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hQs i j]
    have e2 : ∑ k, M k k = Matrix.trace M := rfl
    rw [e1, e2, hM, hPW, Matrix.mul_assoc, Matrix.trace_mul_comm]
  have h2 : ∑ i, ∑ j, ∑ a, ∑ b, P i a * P j b * Q i j * Q a b = ∑ k, ∑ l, M k l * M k l := by
    have e3 : ∑ i, ∑ j, ∑ a, ∑ b, P i a * P j b * Q i j * Q a b =
        Matrix.trace (P * Q * P * Q) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hPs a j, hQs j i]; ring
    have e4 : Matrix.trace (P * Q * P * Q) = Matrix.trace (M * M) := by
      calc Matrix.trace (P * Q * P * Q)
          = Matrix.trace (W.transpose * (W * Q * W.transpose * W * Q)) := by
            rw [hPW]; simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((W * Q * W.transpose * W * Q) * W.transpose) :=
            Matrix.trace_mul_comm _ _
        _ = Matrix.trace (M * M) := by rw [hM]; simp only [Matrix.mul_assoc]
    have e5 : Matrix.trace (M * M) = ∑ k, ∑ l, M k l * M k l := by
      have : M * M = M * M.transpose := by rw [hMt]
      rw [this]
      simp [Matrix.trace, Matrix.mul_apply]
    rw [e3, e4, e5]
  rw [h1, h2]
  calc (∑ k, M k k) ^ 2 ≤ (Finset.univ : Finset (Fin n)).card * ∑ k, M k k ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = n * ∑ k, M k k ^ 2 := by simp
    _ ≤ n * ∑ k, ∑ l, M k l * M k l := by
        gcongr with k
        have := Finset.single_le_sum (f := fun l => M k l * M k l)
          (fun l _ => mul_self_nonneg (M k l)) (Finset.mem_univ k)
        simpa [sq] using this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem bilin_sum_smul {n : ℕ} (e : Module.Basis (Fin n) ℝ E) (F : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (c : Fin n → ℝ) :
    F (∑ i, c i • e i) (∑ j, c j • e j) = ∑ i, ∑ j, c i * c j * F (e i) (e j) := by
  rw [LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul₂, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
private theorem sum_smul_ne_zero {n : ℕ} (e : Module.Basis (Fin n) ℝ E) {c : Fin n → ℝ}
    (hc : c ≠ 0) : (∑ i, c i • e i) ≠ 0 := by
  intro h
  apply hc
  funext i
  exact Fintype.linearIndependent_iff.mp e.linearIndependent c h i

/-- The Gram matrix of a positive definite symmetric bilinear form in a basis is positive
definite. -/
theorem gram_posDef {n : ℕ} (e : Module.Basis (Fin n) ℝ E) (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hGs : ∀ v w, G v w = G w v) (hGp : ∀ v, v ≠ 0 → 0 < G v v) :
    (Matrix.of fun i j => G (e i) (e j)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, hGs]
  · have h := hGp _ (sum_smul_ne_zero e hx)
    rw [bilin_sum_smul] at h
    have e1 : dotProduct (star x) ((Matrix.of fun i j => G (e i) (e j)).mulVec x) =
        ∑ i, ∑ j, x i * x j * G (e i) (e j) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e1]
    exact h

/-- The trace of an endomorphism, computed with a symmetric nondegenerate bilinear form. -/
theorem trace_eq_sum_gram {n : ℕ} (e : Module.Basis (Fin n) ℝ E) (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hGs : ∀ v w, G v w = G w v) (hG : (Matrix.of fun i j => G (e i) (e j)).det ≠ 0)
    (T : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E T =
      ∑ i, ∑ l, (Matrix.of fun a c => G (e a) (e c))⁻¹ i l * G (T (e i)) (e l) := by
  classical
  obtain ⟨Gm, hGm⟩ : ∃ Gm : Matrix (Fin n) (Fin n) ℝ, Gm = Matrix.of fun a c => G (e a) (e c) :=
    ⟨_, rfl⟩
  rw [← hGm]
  rw [← hGm] at hG
  have hinv : Gm⁻¹ * Gm = 1 := Matrix.nonsing_inv_mul Gm (isUnit_iff_ne_zero.mpr hG)
  rw [LinearMap.trace_eq_matrix_trace ℝ e T]
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin n) (Fin n) ℝ, A = LinearMap.toMatrix e e T := ⟨_, rfl⟩
  rw [← hA]
  have hT : ∀ i, T (e i) = ∑ k, A k i • e k := fun i => by
    rw [hA]
    simp only [LinearMap.toMatrix_apply]
    exact (e.sum_repr (T (e i))).symm
  have key : ∀ i l, G (T (e i)) (e l) = ∑ k, A k i * Gm l k := fun i l => by
    rw [hT i, hGm, LinearMap.map_sum₂]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.map_smul₂, smul_eq_mul, Matrix.of_apply, hGs (e k) (e l)]
  have h1 : ∀ i k, ∑ l, Gm⁻¹ i l * Gm l k = (1 : Matrix (Fin n) (Fin n) ℝ) i k := fun i k => by
    rw [← hinv, Matrix.mul_apply]
  calc Matrix.trace A = ∑ i, ∑ k, A k i * (1 : Matrix (Fin n) (Fin n) ℝ) i k := by
        simp [Matrix.trace, Matrix.one_apply]
    _ = ∑ i, ∑ k, ∑ l, Gm⁻¹ i l * (A k i * Gm l k) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        rw [← h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    _ = ∑ i, ∑ l, ∑ k, Gm⁻¹ i l * (A k i * Gm l k) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ l, Gm⁻¹ i l * G (T (e i)) (e l) := by
        simp_rw [key, Finset.mul_sum]

private theorem sum_mul_eq_trace {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i, ∑ j, X i j * Y i j = Matrix.trace (X * Y.transpose) := by
  simp [Matrix.trace, Matrix.mul_apply]

/-- The metric trace of a bilinear form does not depend on the basis. -/
theorem traceForm_eq_basis {n : ℕ} (b e : Module.Basis (Fin n) ℝ E) (G B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hG : (Matrix.of fun i j => G (b i) (b j)).det ≠ 0) :
    traceForm b (fun v w => G v w) (fun v w => B v w) =
      ∑ i, ∑ j, (Matrix.of fun a c => G (e a) (e c))⁻¹ i j * B (e i) (e j) := by
  classical
  have hGb : (Matrix.of fun a c => G (b a) (b c)) = LinearMap.toMatrix₂ b b G := by
    ext a c; simp
  have hGe : (Matrix.of fun a c => G (e a) (e c)) = LinearMap.toMatrix₂ e e G := by
    ext a c; simp
  have hBb : ∀ i j, B (b i) (b j) = LinearMap.toMatrix₂ b b B i j := fun i j => by simp
  have hBe : ∀ i j, B (e i) (e j) = LinearMap.toMatrix₂ e e B i j := fun i j => by simp
  simp only [traceForm]
  simp_rw [hBb, hBe]
  rw [hGb] at hG ⊢
  rw [hGe, sum_mul_eq_trace, sum_mul_eq_trace]
  rw [← LinearMap.toMatrix₂_mul_basis_toMatrix b b e e G,
    ← LinearMap.toMatrix₂_mul_basis_toMatrix b b e e B]
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin n) (Fin n) ℝ, C = b.toMatrix e := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C' : Matrix (Fin n) (Fin n) ℝ, C' = e.toMatrix b := ⟨_, rfl⟩
  have hCC' : C * C' = 1 := by rw [hC, hC']; exact b.toMatrix_mul_toMatrix_flip e
  have hC'C : C' * C = 1 := by rw [hC, hC']; exact e.toMatrix_mul_toMatrix_flip b
  rw [← hC]
  obtain ⟨Gb, hGb'⟩ : ∃ Gb : Matrix (Fin n) (Fin n) ℝ, Gb = LinearMap.toMatrix₂ b b G := ⟨_, rfl⟩
  obtain ⟨Bb, hBb'⟩ : ∃ Bb : Matrix (Fin n) (Fin n) ℝ, Bb = LinearMap.toMatrix₂ b b B := ⟨_, rfl⟩
  rw [← hGb', ← hBb']
  rw [← hGb'] at hG
  have hGG : Gb * Gb⁻¹ = 1 := Matrix.mul_nonsing_inv Gb (isUnit_iff_ne_zero.mpr hG)
  have hGinv : (C.transpose * Gb * C)⁻¹ = C' * Gb⁻¹ * C'.transpose := by
    apply Matrix.inv_eq_right_inv
    calc C.transpose * Gb * C * (C' * Gb⁻¹ * C'.transpose)
        = C.transpose * (Gb * (C * C') * Gb⁻¹) * C'.transpose := by
          simp only [Matrix.mul_assoc]
      _ = C.transpose * C'.transpose := by rw [hCC', Matrix.mul_one, hGG, Matrix.mul_one]
      _ = (C' * C).transpose := (Matrix.transpose_mul _ _).symm
      _ = 1 := by rw [hC'C, Matrix.transpose_one]
  rw [hGinv]
  have hCt : C'.transpose * C.transpose = 1 := by
    rw [← Matrix.transpose_mul, hCC', Matrix.transpose_one]
  calc Matrix.trace (Gb⁻¹ * Bb.transpose)
      = Matrix.trace ((C * C') * (Gb⁻¹ * Bb.transpose)) := by rw [hCC', Matrix.one_mul]
    _ = Matrix.trace (C * (C' * (Gb⁻¹ * Bb.transpose))) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace ((C' * (Gb⁻¹ * Bb.transpose)) * C) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (C' * Gb⁻¹ * C'.transpose * (C.transpose * Bb * C).transpose) := by
        congr 1
        calc C' * (Gb⁻¹ * Bb.transpose) * C
            = C' * Gb⁻¹ * (C'.transpose * C.transpose) * Bb.transpose * C := by
              rw [hCt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- The metric trace of a positive definite form is positive. -/
theorem traceForm_pos {n : ℕ} (hn : 0 < n) (b : Module.Basis (Fin n) ℝ E)
    (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hGs : ∀ v w, G v w = G w v) (hGp : ∀ v, v ≠ 0 → 0 < G v v)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB : ∀ v, v ≠ 0 → 0 < B v v) :
    0 < traceForm b (fun v w => G v w) (fun v w => B v w) := by
  classical
  have hP := (gram_posDef b G hGs hGp).inv
  simp only [traceForm]
  refine sum_mul_pos_of_posDef hn _ (fun i j => B (b i) (b j)) hP fun c hc => ?_
  have h := hB _ (sum_smul_ne_zero b hc)
  rwa [bilin_sum_smul] at h

end Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
