import Submission.Obl.SphereFlow__ThreeD__ricci_pinching.Defs

/-!
# Pointwise linear algebra for the pinching estimates

Real `n × n` data at a point: a symmetric positive definite `G` (the metric) with symmetric
inverse `P`, a symmetric `A` (the Ricci tensor), a `(0,4)`-tensor `Rm` with the algebraic
symmetries of a curvature tensor.

* `simul_diag`: simultaneous diagonalization of `G` and `A`.
* `rm_eq_kn`: in dimension three, `Rm` is determined by its Ricci contraction.
* `rmOf_kn`: the resulting formula for `Rm * Ric`.
* Reaction terms: `reaction_null` (the null-eigenvector condition for `Ric - ε S g ≥ 0`),
  `reaction_pinch` (Hamilton's pinching function `|Ric°|² / S^{2-δ}`).
* `grad_sq_nonneg`: `|S ∇Ric - ∇S ⊗ Ric|² ≥ 0`.
* Conversion inequalities (`quad_le_tr`, `quad_sub_tr_le`), positivity (`sqOf_nonneg`,
  `sq3Of_nonneg`), and the first-order condition at a minimum of a quadratic form (`eigen_of_min`).
-/

namespace Submission.Obl.SphereFlow__ThreeD__ricci_pinching

open Matrix

/-! ### Diagonalization and positivity -/

/-- Orthogonal diagonalization of a real symmetric matrix (spectral theorem). -/
private theorem sd_orth_diag {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.IsHermitian) :
    ∃ V : Matrix (Fin n) (Fin n) ℝ, V.transpose * V = 1 ∧
      S = V * Matrix.diagonal hS.eigenvalues * V.transpose := by
  refine ⟨(hS.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ), ?_, ?_⟩
  · have h := Unitary.coe_star_mul_self hS.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  · have h := hS.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.id_comp] at h
    exact h

/-- Simultaneous diagonalization of a positive definite and a symmetric matrix. -/
theorem simul_diag {n : ℕ} (G A : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (hA : A.IsSymm) :
    ∃ (L : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ),
      L.transpose * G * L = 1 ∧ L.transpose * A * L = Matrix.diagonal μ := by
  obtain ⟨U, hU, hGU⟩ := sd_orth_diag G hG.1
  have hepos : ∀ i, 0 < hG.1.eigenvalues i := hG.eigenvalues_pos
  set e := hG.1.eigenvalues with he
  set d : Fin n → ℝ := fun i => 1 / Real.sqrt (e i) with hd
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin n) (Fin n) ℝ, C = U * Matrix.diagonal d := ⟨_, rfl⟩
  have hded : Matrix.diagonal d * Matrix.diagonal e * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    have h1 : 0 < Real.sqrt (e i) := Real.sqrt_pos.mpr (hepos i)
    have h2 := Real.mul_self_sqrt (hepos i).le
    simp only [hd]
    field_simp
    linarith
  have hCG : C.transpose * G * C = 1 := by
    rw [hC, hGU, Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc Matrix.diagonal d * U.transpose * (U * Matrix.diagonal e * U.transpose) *
          (U * Matrix.diagonal d)
        = Matrix.diagonal d * (U.transpose * U) * Matrix.diagonal e * (U.transpose * U) *
          Matrix.diagonal d := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU, Matrix.mul_one, Matrix.mul_one, hded]
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin n) (Fin n) ℝ, B = C.transpose * A * C := ⟨_, rfl⟩
  have hBs : B.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    have hAt : A.transpose = A := hA
    show B.transpose = B
    rw [hB, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hAt,
      Matrix.mul_assoc]
  obtain ⟨V, hV, hBV⟩ := sd_orth_diag B hBs
  refine ⟨C * V, hBs.eigenvalues, ?_, ?_⟩
  · rw [Matrix.transpose_mul]
    calc V.transpose * C.transpose * G * (C * V) = V.transpose * (C.transpose * G * C) * V := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hCG, Matrix.mul_one, hV]
  · rw [Matrix.transpose_mul]
    calc V.transpose * C.transpose * A * (C * V) = V.transpose * B * V := by
          simp only [hB, Matrix.mul_assoc]
      _ = V.transpose * (V * Matrix.diagonal hBs.eigenvalues * V.transpose) * V := by
          rw [← hBV]
      _ = (V.transpose * V) * Matrix.diagonal hBs.eigenvalues * (V.transpose * V) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hBs.eigenvalues := by rw [hV, Matrix.one_mul, Matrix.mul_one]

/-- A positive semidefinite real matrix is `Wᵀ W` (from the spectral theorem). -/
private theorem sq_exists_decomp {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosSemidef) :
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

/-- The trace of a positive definite `P` against a matrix with nonnegative quadratic form. -/
private theorem sq_sum_mul_nonneg {n : ℕ} (P H : Fin n → Fin n → ℝ)
    (hP : (Matrix.of P).PosDef) (hH : ∀ c : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * H i j) :
    0 ≤ ∑ i, ∑ j, P i j * H i j := by
  obtain ⟨W, hW⟩ := sq_exists_decomp (Matrix.of P) hP.posSemidef
  have hW' : ∀ a b, P a b = ∑ k, W k a * W k b := fun a b => by
    simpa using hW a b
  calc (0 : ℝ) ≤ ∑ k, ∑ i, ∑ j, W k i * W k j * H i j :=
        Finset.sum_nonneg fun k _ => hH (W k)
    _ = ∑ i, ∑ k, ∑ j, W k i * W k j * H i j := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, W k i * W k j * H i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ j, P i j * H i j := by
        simp_rw [hW', Finset.sum_mul]

private theorem sq_quad_nonneg {n : ℕ} (P : Fin n → Fin n → ℝ) (hP : (Matrix.of P).PosDef)
    (u : Fin n → ℝ) : 0 ≤ ∑ i, ∑ j, P i j * (u i * u j) := by
  refine sq_sum_mul_nonneg P _ hP fun c => ?_
  show 0 ≤ ∑ i, ∑ j, c i * c j * (u i * u j)
  have e : ∑ i, ∑ j, c i * c j * (u i * u j) = (∑ i, c i * u i) * (∑ j, c j * u j) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e]
  exact mul_self_nonneg _

private theorem sq_swap4 {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ a, ∑ j, ∑ b, f i a j b = ∑ j, ∑ b, ∑ i, ∑ a, f i a j b := by
  calc ∑ i, ∑ a, ∑ j, ∑ b, f i a j b = ∑ i, ∑ j, ∑ a, ∑ b, f i a j b :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ a, ∑ b, f i a j b := Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ b, ∑ a, f i a j b :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j, ∑ b, ∑ i, ∑ a, f i a j b := Finset.sum_congr rfl fun j _ => Finset.sum_comm

private theorem sq_pull3 {n : ℕ} (g : Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ i, g a b i = ∑ i, ∑ a, ∑ b, g a b i := by
  calc ∑ a, ∑ b, ∑ i, g a b i = ∑ a, ∑ i, ∑ b, g a b i :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ b, g a b i := Finset.sum_comm

private theorem sq_swap6 {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ i, ∑ j, ∑ k, ∑ l, f a b i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ a, ∑ b, f a b i j k l := by
  calc ∑ a, ∑ b, ∑ i, ∑ j, ∑ k, ∑ l, f a b i j k l
      = ∑ i, ∑ a, ∑ b, ∑ j, ∑ k, ∑ l, f a b i j k l := sq_pull3 _
    _ = ∑ i, ∑ j, ∑ a, ∑ b, ∑ k, ∑ l, f a b i j k l :=
        Finset.sum_congr rfl fun i _ => sq_pull3 _
    _ = ∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ l, f a b i j k l :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq_pull3 _
    _ = ∑ i, ∑ j, ∑ k, ∑ l, ∑ a, ∑ b, f a b i j k l :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => sq_pull3 _

/-- `sqOf P A ≥ 0` for positive definite `P`, without symmetry of `A`. -/
private theorem sq_sqOf_nonneg' {n : ℕ} (P A : Fin n → Fin n → ℝ)
    (hP : (Matrix.of P).PosDef) : 0 ≤ sqOf P A := by
  have e1 : sqOf P A = ∑ i, ∑ a, P i a * (∑ j, ∑ b, P j b * (A i j * A a b)) := by
    unfold sqOf
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e1]
  refine sq_sum_mul_nonneg P _ hP fun c => ?_
  have e2 : ∑ i, ∑ a, c i * c a * (∑ j, ∑ b, P j b * (A i j * A a b)) =
      ∑ j, ∑ b, P j b * ((∑ i, c i * A i j) * (∑ a, c a * A a b)) := by
    calc ∑ i, ∑ a, c i * c a * (∑ j, ∑ b, P j b * (A i j * A a b))
        = ∑ i, ∑ a, ∑ j, ∑ b, P j b * ((c i * A i j) * (c a * A a b)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
      _ = ∑ j, ∑ b, ∑ i, ∑ a, P j b * ((c i * A i j) * (c a * A a b)) := sq_swap4 _
      _ = ∑ j, ∑ b, P j b * ((∑ i, c i * A i j) * (∑ a, c a * A a b)) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
  rw [e2]
  exact sq_quad_nonneg P hP fun j => ∑ i, c i * A i j

theorem sqOf_nonneg {n : ℕ} (P A : Fin n → Fin n → ℝ) (hP : (Matrix.of P).PosDef)
    (hA : ∀ i j, A i j = A j i) : 0 ≤ sqOf P A := by
  exact sq_sqOf_nonneg' P A hP

private theorem sq_sq3Of_eq {n : ℕ} (P : Fin n → Fin n → ℝ) (X : Fin n → Fin n → Fin n → ℝ) :
    sq3Of P X = ∑ a, ∑ b, P a b * (∑ i, ∑ j, ∑ k, ∑ l, P i k * P j l * X a i j * X b k l) := by
  unfold sq3Of
  simp only [Finset.mul_sum, mul_assoc]

theorem sq3Of_nonneg {n : ℕ} (P : Fin n → Fin n → ℝ) (hP : (Matrix.of P).PosDef)
    (X : Fin n → Fin n → Fin n → ℝ) : 0 ≤ sq3Of P X := by
  rw [sq_sq3Of_eq]
  refine sq_sum_mul_nonneg P _ hP fun c => ?_
  have e : ∑ a, ∑ b, c a * c b * (∑ i, ∑ j, ∑ k, ∑ l, P i k * P j l * X a i j * X b k l) =
      sqOf P (fun i j => ∑ a, c a * X a i j) := by
    calc ∑ a, ∑ b, c a * c b * (∑ i, ∑ j, ∑ k, ∑ l, P i k * P j l * X a i j * X b k l)
        = ∑ a, ∑ b, ∑ i, ∑ j, ∑ k, ∑ l, P i k * P j l * (c a * X a i j) * (c b * X b k l) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          ring
      _ = ∑ i, ∑ j, ∑ k, ∑ l, ∑ a, ∑ b, P i k * P j l * (c a * X a i j) * (c b * X b k l) :=
          sq_swap6 _
      _ = ∑ i, ∑ j, ∑ k, ∑ l, P i k * P j l * (∑ a, c a * X a i j) * (∑ b, c b * X b k l) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
  rw [e]
  exact sq_sqOf_nonneg' P _ hP

/-- `quadF T (v + s eₖ) (v + s eₖ) = quadF T v v + 2 s Σⱼ Tⱼₖ vⱼ + s² Tₖₖ` for symmetric `T`. -/
private lemma pc_quadF_shift {n : ℕ} (T : Fin n → Fin n → ℝ) (hT : ∀ i j, T i j = T j i)
    (v : Fin n → ℝ) (k : Fin n) (s : ℝ) :
    quadF T (fun i => v i + if i = k then s else 0) (fun i => v i + if i = k then s else 0)
      = quadF T v v + 2 * s * ∑ j, T j k * v j + s ^ 2 * T k k := by
  simp only [quadF, mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have h1 : ∑ x, T k x * s * v x = s * ∑ j, T j k * v j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_); rw [hT k x]; ring
  have h2 : ∑ x, T x k * v x * s = s * ∑ j, T j k * v j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_); ring
  rw [h1, h2]; ring

/-- First-order condition: if a symmetric quadratic form is nonnegative and vanishes at `v`, then
`v` is in its kernel. -/
theorem eigen_of_min {n : ℕ} (T : Fin n → Fin n → ℝ) (hT : ∀ i j, T i j = T j i)
    (hnn : ∀ w, 0 ≤ quadF T w w) (v : Fin n → ℝ) (hv : quadF T v v = 0) (k : Fin n) :
    ∑ j, T j k * v j = 0 := by
  set c := ∑ j, T j k * v j with hc
  -- `0 ≤ quadF T (v + s eₖ) (v + s eₖ) = 2 s c + s² Tₖₖ` for every `s`
  have key : ∀ s : ℝ, 0 ≤ 2 * s * c + s ^ 2 * T k k := by
    intro s
    have h := hnn (fun i => v i + if i = k then s else 0)
    rw [pc_quadF_shift T hT v k s, hv] at h
    linarith
  have hd : 0 ≤ T k k := by
    have h1 := key 1
    have h2 := key (-1)
    linarith
  -- take `s = -c / (Tₖₖ + 1)`
  have h3 := key (-c / (T k k + 1))
  have hpos : 0 < T k k + 1 := by linarith
  have e : 2 * (-c / (T k k + 1)) * c + (-c / (T k k + 1)) ^ 2 * T k k
      = - c ^ 2 * (T k k + 2) / (T k k + 1) ^ 2 := by
    field_simp
    ring
  rw [e] at h3
  have h4 : 0 ≤ - c ^ 2 * (T k k + 2) := by
    have := mul_nonneg h3 (sq_nonneg (T k k + 1))
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  have h5 : 0 ≤ c ^ 2 * T k k := mul_nonneg (sq_nonneg c) hd
  have h6 : c ^ 2 ≤ 0 := by linarith
  nlinarith [sq_nonneg c]

/-! ### Dimension three: the curvature tensor is determined by Ricci -/

/-- An orthonormal frame for `G`: `P = L Lᵀ` and `L` has a right inverse `M`. -/
private lemma rmkn_frame (G P : Fin 3 → Fin 3 → ℝ) (hGpd : (Matrix.of G).PosDef)
    (hGP : ∀ i k, ∑ j, G i j * P j k = if i = k then 1 else 0) :
    ∃ L M : Fin 3 → Fin 3 → ℝ, (∀ i l, P i l = ∑ a, L i a * L l a) ∧
      ∀ i j, ∑ a, L i a * M a j = if i = j then 1 else 0 := by
  obtain ⟨L, μ, hL, -⟩ := simul_diag (Matrix.of G) 0 hGpd Matrix.isSymm_zero
  have hGP' : Matrix.of G * Matrix.of P = 1 := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    exact hGP i k
  have hR : L * (L.transpose * Matrix.of G) = 1 := mul_eq_one_comm.mp hL
  have hLL : L * L.transpose = Matrix.of P := by
    calc L * L.transpose = L * L.transpose * (Matrix.of G * Matrix.of P) := by
          rw [hGP', Matrix.mul_one]
      _ = L * (L.transpose * Matrix.of G) * Matrix.of P := by simp only [Matrix.mul_assoc]
      _ = Matrix.of P := by rw [hR, Matrix.one_mul]
  refine ⟨L, L.transpose * Matrix.of G, fun i l => ?_, fun i j => ?_⟩
  · have := congrFun (congrFun hLL i) l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply] at this
    exact this.symm
  · have := congrFun (congrFun hR i) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at this
    exact this

/-- Peeling one index: if `Σᵢ Lᵢₐ Zᵢ = 0` for all `a` and `L` has a right inverse, `Z = 0`. -/
private lemma rmkn_peel (L M : Fin 3 → Fin 3 → ℝ)
    (hLM : ∀ i j, ∑ a, L i a * M a j = if i = j then 1 else 0)
    (Z : Fin 3 → ℝ) (h : ∀ a, ∑ i, L i a * Z i = 0) (j : Fin 3) : Z j = 0 := by
  calc Z j = ∑ i, (if i = j then 1 else 0) * Z i := by simp
    _ = ∑ i, (∑ a, L i a * M a j) * Z i := by simp only [hLM]
    _ = ∑ a, M a j * ∑ i, L i a * Z i := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = 0 := by simp [h]

/-- The frame transform preserves antisymmetry in the first two slots. -/
private lemma rmkn_T_skew12 (L : Fin 3 → Fin 3 → ℝ) (W : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (h : ∀ i j k l, W j i k l = -W i j k l) (a b c d : Fin 3) :
    ∑ i, ∑ j, ∑ k, ∑ l, L i b * L j a * L k c * L l d * W i j k l =
      -∑ i, ∑ j, ∑ k, ∑ l, L i a * L j b * L k c * L l d * W i j k l := by
  conv_lhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [h]; ring

/-- The frame transform preserves antisymmetry in the last two slots. -/
private lemma rmkn_T_skew34 (L : Fin 3 → Fin 3 → ℝ) (W : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (h : ∀ i j k l, W i j l k = -W i j k l) (a b c d : Fin 3) :
    ∑ i, ∑ j, ∑ k, ∑ l, L i a * L j b * L k d * L l c * W i j k l =
      -∑ i, ∑ j, ∑ k, ∑ l, L i a * L j b * L k c * L l d * W i j k l := by
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [h]; ring

/-- The frame transform of a `P`-traceless tensor is traceless when `P = L Lᵀ`. -/
private lemma rmkn_T_trace (L P : Fin 3 → Fin 3 → ℝ) (W : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hPL : ∀ i l, P i l = ∑ a, L i a * L l a)
    (hWt : ∀ j k, ∑ i, ∑ l, P i l * W i j k l = 0) (b c : Fin 3) :
    ∑ a, ∑ i, ∑ j, ∑ k, ∑ l, L i a * L j b * L k c * L l a * W i j k l = 0 := by
  have e : ∀ j k, ∑ i, ∑ l, ∑ a, L i a * L j b * L k c * L l a * W i j k l
      = L j b * L k c * ∑ i, ∑ l, P i l * W i j k l := by
    intro j k
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hPL, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  calc ∑ a, ∑ i, ∑ j, ∑ k, ∑ l, L i a * L j b * L k c * L l a * W i j k l
      = ∑ i, ∑ j, ∑ k, ∑ l, ∑ a, L i a * L j b * L k c * L l a * W i j k l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ j, ∑ k, ∑ i, ∑ l, ∑ a, L i a * L j b * L k c * L l a * W i j k l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
    _ = 0 := by
        simp only [e, hWt, mul_zero, Finset.sum_const_zero]

/-- Orthonormal case: in dimension three a tensor antisymmetric in its first two and in its
last two slots, all of whose traces `Σₐ Wₐᵦ꜀ₐ` vanish, is zero. -/
private lemma rmkn_ortho (W : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (h1 : ∀ i j k l, W j i k l = -W i j k l) (h2 : ∀ i j k l, W i j l k = -W i j k l)
    (ht : ∀ b c, ∑ a, W a b c a = 0) : ∀ i j k l, W i j k l = 0 := by
  have hd1 : ∀ i k l, W i i k l = 0 := fun i k l => by have := h1 i i k l; linarith
  have hd2 : ∀ i j k, W i j k k = 0 := fun i j k => by have := h2 i j k k; linarith
  have t00 := ht 0 0
  have t01 := ht 0 1
  have t02 := ht 0 2
  have t10 := ht 1 0
  have t11 := ht 1 1
  have t12 := ht 1 2
  have t20 := ht 2 0
  have t21 := ht 2 1
  have t22 := ht 2 2
  simp only [Fin.sum_univ_three] at t00 t01 t02 t10 t11 t12 t20 t21 t22
  have e0101 : W 0 1 0 1 = 0 := by
    linarith [hd1 0 0 0, hd1 1 1 1, hd1 2 2 2, h1 0 1 0 1, h1 0 2 0 2, h2 0 1 0 1, h1 1 2 1 2,
      h2 0 2 0 2, h2 1 2 1 2]
  have e0202 : W 0 2 0 2 = 0 := by
    linarith [hd1 0 0 0, hd1 1 1 1, hd1 2 2 2, h1 0 1 0 1, h1 0 2 0 2, h2 0 1 0 1, h1 1 2 1 2,
      h2 0 2 0 2, h2 1 2 1 2]
  have e1212 : W 1 2 1 2 = 0 := by
    linarith [hd1 0 0 0, hd1 1 1 1, hd1 2 2 2, h1 0 1 0 1, h1 0 2 0 2, h2 0 1 0 1, h1 1 2 1 2,
      h2 0 2 0 2, h2 1 2 1 2]
  have e0212 : W 0 2 1 2 = 0 := by linarith [hd1 0 1 0, hd2 1 0 1, h1 0 2 1 2]
  have e0112 : W 0 1 1 2 = 0 := by linarith [hd1 0 2 0, hd2 2 0 2, h1 0 1 2 1, h2 0 1 1 2]
  have e1202 : W 1 2 0 2 = 0 := by linarith [hd2 0 1 0, hd1 1 0 1, h1 1 2 0 2]
  have e0102 : W 0 1 0 2 = 0 := by linarith [hd1 1 2 1, hd2 2 1 2, h2 0 1 0 2]
  have e1201 : W 1 2 0 1 = 0 := by linarith [hd2 0 2 0, hd1 2 0 2]
  have e0201 : W 0 2 0 1 = 0 := by linarith [hd2 1 2 1, hd1 2 1 2, h2 0 2 0 1]
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l
  all_goals first
    | exact hd1 _ _ _
    | exact hd2 _ _ _
    | assumption
    | rwa [h1, neg_eq_zero]
    | rwa [h2, neg_eq_zero]
    | rwa [h1, h2, neg_neg]

/-- In dimension three, a tensor with `W j i k l = -W i j k l`, `W i j l k = -W i j k l` that is
`P`-traceless (`P` the inverse of a positive definite `G`) vanishes. -/
private lemma rmkn_vanish (G P : Fin 3 → Fin 3 → ℝ) (W : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hGpd : (Matrix.of G).PosDef)
    (hGP : ∀ i k, ∑ j, G i j * P j k = if i = k then 1 else 0)
    (h1 : ∀ i j k l, W j i k l = -W i j k l) (h2 : ∀ i j k l, W i j l k = -W i j k l)
    (ht : ∀ j k, ∑ i, ∑ l, P i l * W i j k l = 0) : ∀ i j k l, W i j k l = 0 := by
  obtain ⟨L, M, hPL, hLM⟩ := rmkn_frame G P hGpd hGP
  have hT0 := rmkn_ortho
    (fun a b c d => ∑ i, ∑ j, ∑ k, ∑ l, L i a * L j b * L k c * L l d * W i j k l)
    (fun a b c d => rmkn_T_skew12 L W h1 a b c d) (fun a b c d => rmkn_T_skew34 L W h2 a b c d)
    (fun b c => rmkn_T_trace L P W hPL ht b c)
  have s1 : ∀ i b c d, ∑ j, L j b * ∑ k, L k c * ∑ l, L l d * W i j k l = 0 := by
    intro i b c d
    refine rmkn_peel L M hLM (fun i => ∑ j, L j b * ∑ k, L k c * ∑ l, L l d * W i j k l)
      (fun a => ?_) i
    have := hT0 a b c d
    simp only [Finset.mul_sum, mul_assoc] at this ⊢
    exact this
  have s2 : ∀ i j c d, ∑ k, L k c * ∑ l, L l d * W i j k l = 0 := fun i j c d =>
    rmkn_peel L M hLM (fun j => ∑ k, L k c * ∑ l, L l d * W i j k l) (fun b => s1 i b c d) j
  have s3 : ∀ i j k d, ∑ l, L l d * W i j k l = 0 := fun i j k d =>
    rmkn_peel L M hLM (fun k => ∑ l, L l d * W i j k l) (fun c => s2 i j c d) k
  exact fun i j k l => rmkn_peel L M hLM (fun l => W i j k l) (fun d => s3 i j k d) l

/-- `P`-contraction of `X - KN(ric)`, where `KN(ric)` is the Kulkarni–Nomizu expression. -/
private lemma rmkn_contract (G P ric X : Fin 3 → Fin 3 → ℝ) (s : ℝ)
    (hGs : ∀ i j, G i j = G j i) (hP : ∀ i j, P i j = P j i)
    (hGP : ∀ i k, ∑ j, G i j * P j k = if i = k then 1 else 0)
    (hs : s = ∑ i, ∑ l, P i l * ric i l) (j k : Fin 3) :
    ∑ i, ∑ l, P i l * (X i l - (G j k * ric i l + G i l * ric j k - G i k * ric j l
      - G j l * ric i k - s / 2 * (G j k * G i l - G i k * G j l)))
      = (∑ i, ∑ l, P i l * X i l) - ric j k := by
  have hPG : ∀ l k, ∑ i, P i l * G i k = if k = l then 1 else 0 := by
    intro l k
    rw [← hGP k l]
    exact Finset.sum_congr rfl fun i _ => by rw [hGs i k]; ring
  have hPG' : ∀ i j, ∑ l, P i l * G j l = if j = i then 1 else 0 := by
    intro i j
    rw [← hGP j i]
    exact Finset.sum_congr rfl fun l _ => by rw [hP i l]; ring
  have S2 : ∑ i, ∑ l, P i l * G i l = 3 := by
    rw [Finset.sum_comm]
    simp only [hPG]
    simp
  have S3 : ∑ i, ∑ l, P i l * G i k * ric j l = ric j k := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hPG]
    simp
  have S4 : ∑ i, ∑ l, P i l * G j l * ric i k = ric j k := by
    simp only [← Finset.sum_mul, hPG']
    simp
  have S5 : ∑ i, ∑ l, P i l * G i k * G j l = G j k := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hPG]
    simp
  have e : ∑ i, ∑ l, P i l * (X i l - (G j k * ric i l + G i l * ric j k - G i k * ric j l
      - G j l * ric i k - s / 2 * (G j k * G i l - G i k * G j l)))
      = (∑ i, ∑ l, P i l * X i l) - (G j k * (∑ i, ∑ l, P i l * ric i l)
        + ric j k * (∑ i, ∑ l, P i l * G i l)
        - (∑ i, ∑ l, P i l * G i k * ric j l) - (∑ i, ∑ l, P i l * G j l * ric i k)
        - s / 2 * (G j k * (∑ i, ∑ l, P i l * G i l) - ∑ i, ∑ l, P i l * G i k * G j l)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [e, ← hs, S2, S3, S4, S5]
  ring

/-- In dimension three a tensor with the algebraic symmetries of a curvature tensor equals the
Kulkarni–Nomizu expression of its Ricci contraction. -/
theorem rm_eq_kn (G P : Fin 3 → Fin 3 → ℝ) (Rm : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hGs : ∀ i j, G i j = G j i) (hGpd : (Matrix.of G).PosDef) (hP : ∀ i j, P i j = P j i)
    (hGP : ∀ i k, ∑ j, G i j * P j k = if i = k then 1 else 0)
    (h1 : ∀ i j k l, Rm j i k l = -Rm i j k l) (h2 : ∀ i j k l, Rm i j l k = -Rm i j k l)
    (hB : ∀ i j k l, Rm i j k l + Rm j k i l + Rm k i j l = 0) (a j k p : Fin 3) :
    Rm a j k p = G j k * ricOf P Rm a p + G a p * ricOf P Rm j k - G a k * ricOf P Rm j p
      - G j p * ricOf P Rm a k - trOf P (ricOf P Rm) / 2 * (G j k * G a p - G a k * G j p) := by
  have key := rmkn_vanish G P
    (fun a j k p => Rm a j k p - (G j k * ricOf P Rm a p + G a p * ricOf P Rm j k
      - G a k * ricOf P Rm j p - G j p * ricOf P Rm a k
      - trOf P (ricOf P Rm) / 2 * (G j k * G a p - G a k * G j p))) hGpd hGP
    (fun i j k l => by rw [h1]; ring) (fun i j k l => by rw [h2]; ring)
    (fun j k => (rmkn_contract G P (ricOf P Rm) (fun i l => Rm i j k l) (trOf P (ricOf P Rm))
      hGs hP hGP rfl j k).trans (sub_self _)) a j k p
  exact sub_eq_zero.mp key

/-- `P` is also a left inverse of `G` (both symmetric). -/
private lemma ro_PG {n : ℕ} (G P : Fin n → Fin n → ℝ) (hGs : ∀ i j, G i j = G j i)
    (hP : ∀ i j, P i j = P j i)
    (hGP : ∀ i k, ∑ j, G i j * P j k = if i = k then 1 else 0) (i k : Fin n) :
    ∑ j, P i j * G j k = if i = k then 1 else 0 := by
  calc ∑ j, P i j * G j k = ∑ j, G k j * P j i :=
        Finset.sum_congr rfl fun j _ => by rw [hP i j, hGs j k]; ring
    _ = if k = i then 1 else 0 := hGP k i
    _ = if i = k then 1 else 0 := if_congr eq_comm rfl rfl

/-- Lowering the first index of `upOf P A` with `G`. -/
private lemma ro_GU {n : ℕ} (G P A : Fin n → Fin n → ℝ)
    (hGP : ∀ i k, ∑ j, G i j * P j k = if i = k then 1 else 0) (k p : Fin n) :
    ∑ a, G k a * upOf P A a p = ∑ y, A k y * P y p := by
  have e : ∀ a, G k a * upOf P A a p = ∑ i, G k a * P a i * ∑ y, A i y * P y p := by
    intro a
    unfold upOf
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hGP, ite_mul, one_mul, zero_mul]
  exact Fintype.sum_ite_eq k _

/-- Lowering the second index of `upOf P A` with `G`. -/
private lemma ro_UG {n : ℕ} (G P A : Fin n → Fin n → ℝ)
    (hPG : ∀ i k, ∑ j, P i j * G j k = if i = k then 1 else 0) (a j : Fin n) :
    ∑ p, upOf P A a p * G p j = ∑ y, P a y * A y j := by
  have e : ∀ p, upOf P A a p * G p j = ∑ y, (∑ i, P a i * A i y) * (P y p * G p j) := by
    intro p
    unfold upOf
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [Finset.sum_congr rfl fun p _ => e p, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hPG, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_ite_eq' j]

/-- `Rm * Ric` for a Kulkarni–Nomizu curvature tensor:
`(Rm * A)ⱼₖ = |A|² Gⱼₖ + (3/2) S Aⱼₖ - 2 (A²)ⱼₖ - (S²/2) Gⱼₖ`. -/
theorem rmOf_kn {n : ℕ} (G P A : Fin n → Fin n → ℝ) (Rm : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hGs : ∀ i j, G i j = G j i) (hP : ∀ i j, P i j = P j i) (hA : ∀ i j, A i j = A j i)
    (hGP : ∀ i k, ∑ j, G i j * P j k = if i = k then 1 else 0)
    (hRm : ∀ a j k p, Rm a j k p = G j k * A a p + G a p * A j k - G a k * A j p - G j p * A a k
      - trOf P A / 2 * (G j k * G a p - G a k * G j p)) (j k : Fin n) :
    rmOf P Rm A j k = sqOf P A * G j k + 3 / 2 * trOf P A * A j k - 2 * mulOf P A A j k
      - trOf P A ^ 2 / 2 * G j k := by
  have hPG := ro_PG G P hGs hP hGP
  have L1 := ro_GU G P A hGP
  have L2 := ro_UG G P A hPG
  have h1 : ∑ a, ∑ p, A a p * upOf P A a p = sqOf P A := by
    unfold upOf sqOf
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hP p y]; ring
  have h2 : ∑ a, ∑ p, G a p * upOf P A a p = trOf P A := by
    rw [Finset.sum_comm]
    unfold trOf
    refine Finset.sum_congr rfl fun p _ => ?_
    calc ∑ a, G a p * upOf P A a p = ∑ a, G p a * upOf P A a p :=
          Finset.sum_congr rfl fun a _ => by rw [hGs a p]
      _ = ∑ y, A p y * P y p := L1 p p
      _ = ∑ y, P p y * A p y := Finset.sum_congr rfl fun y _ => by rw [hP y p]; ring
  have h3 : ∑ a, ∑ p, A j p * (G k a * upOf P A a p) = mulOf P A A j k := by
    rw [Finset.sum_comm]
    unfold mulOf
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.mul_sum, L1 k p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hP y p, hA k y]; ring
  have h4 : ∑ a, ∑ p, A a k * (upOf P A a p * G p j) = mulOf P A A j k := by
    unfold mulOf
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, L2 a j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hP a y, hA y j]; ring
  have h5 : ∑ a, ∑ p, G k a * (upOf P A a p * G p j) = A j k := by
    calc ∑ a, ∑ p, G k a * (upOf P A a p * G p j) = ∑ a, G k a * ∑ y, P a y * A y j :=
          Finset.sum_congr rfl fun a _ => by rw [← L2 a j, Finset.mul_sum]
      _ = ∑ y, (∑ a, G k a * P a y) * A y j := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => ?_
          ring
      _ = A j k := by
          simp_rw [hGP, ite_mul, one_mul, zero_mul]
          rw [Fintype.sum_ite_eq k]
          exact hA k j
  unfold rmOf
  calc ∑ a, ∑ p, Rm a j k p * upOf P A a p
      = ∑ a, ∑ p, (G j k * (A a p * upOf P A a p)
          + (A j k - trOf P A / 2 * G j k) * (G a p * upOf P A a p)
          - A j p * (G k a * upOf P A a p) - A a k * (upOf P A a p * G p j)
          + trOf P A / 2 * (G k a * (upOf P A a p * G p j))) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
        rw [hRm, hGs a k, hGs j p]; ring
    _ = G j k * (∑ a, ∑ p, A a p * upOf P A a p)
          + (A j k - trOf P A / 2 * G j k) * (∑ a, ∑ p, G a p * upOf P A a p)
          - (∑ a, ∑ p, A j p * (G k a * upOf P A a p))
          - (∑ a, ∑ p, A a k * (upOf P A a p * G p j))
          + trOf P A / 2 * (∑ a, ∑ p, G k a * (upOf P A a p * G p j)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = sqOf P A * G j k + 3 / 2 * trOf P A * A j k - 2 * mulOf P A A j k
          - trOf P A ^ 2 / 2 * G j k := by
        rw [h1, h2, h3, h4, h5]; ring

/-! ### Reaction terms -/

private theorem fr_trOf_eq {n : ℕ} (P A : Fin n → Fin n → ℝ) :
    trOf P A = trace (Matrix.of P * (Matrix.of A)ᵀ) := by
  simp [trOf, Matrix.trace, Matrix.mul_apply]

private theorem fr_sqOf_eq {n : ℕ} (P A : Fin n → Fin n → ℝ) :
    sqOf P A = trace (Matrix.of P * Matrix.of A * (Matrix.of P)ᵀ * (Matrix.of A)ᵀ) := by
  simp only [sqOf, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

private theorem fr_cub_eq {n : ℕ} (P A : Fin n → Fin n → ℝ) :
    (∑ j, ∑ k, upOf P A j k * mulOf P A A j k) =
      trace (Matrix.of P * Matrix.of A * Matrix.of P *
        (Matrix.of A * Matrix.of P * Matrix.of A)ᵀ) := by
  have h1 : ∀ j k, upOf P A j k = (Matrix.of P * Matrix.of A * Matrix.of P) j k := by
    intro j k
    simp only [upOf, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have h2 : ∀ j k, mulOf P A A j k = (Matrix.of A * Matrix.of P * Matrix.of A) j k := by
    intro j k
    simp only [mulOf, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp only [h1, h2]
  simp only [Matrix.trace, Matrix.diag,
    Matrix.mul_apply (M := Matrix.of P * Matrix.of A * Matrix.of P), Matrix.transpose_apply]

private theorem fr_quadF_eq {n : ℕ} (A : Fin n → Fin n → ℝ) (v u : Fin n → ℝ) :
    quadF A v u = v ⬝ᵥ (Matrix.of A *ᵥ u) := by
  simp only [quadF, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  ring

/-- Diagonal frame: from `simul_diag`, a change of coordinates `M` (surjective) in which `G` is the
identity and `A` is `diagonal μ`; the traces of `(PA)ᵏ`, `k = 1, 2, 3`, are the power sums
of `μ`. -/
private theorem fr_frame {n : ℕ} (G P A : Fin n → Fin n → ℝ)
    (hGpd : (Matrix.of G).PosDef) (hP : ∀ i j, P i j = P j i)
    (hGP : ∀ i k, ∑ j, G i j * P j k = if i = k then 1 else 0) (hA : ∀ i j, A i j = A j i) :
    ∃ (M : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ), (∀ w, ∃ u, M *ᵥ u = w) ∧
      trOf P A = ∑ i, μ i ∧ sqOf P A = ∑ i, μ i ^ 2 ∧
      (∑ j, ∑ k, upOf P A j k * mulOf P A A j k) = ∑ i, μ i ^ 3 ∧
      (∀ v u, quadF A v u = ∑ i, μ i * (M *ᵥ v) i * (M *ᵥ u) i) ∧
      (∀ v u, quadF G v u = ∑ i, (M *ᵥ v) i * (M *ᵥ u) i) := by
  have hAs : (Matrix.of A).IsSymm := Matrix.IsSymm.ext (fun i j => by simp [hA i j])
  obtain ⟨L, μ, hL1, hL2⟩ := simul_diag (Matrix.of G) (Matrix.of A) hGpd hAs
  obtain ⟨M, hM⟩ : ∃ M, M = Lᵀ * Matrix.of G := ⟨_, rfl⟩
  have hML : M * L = 1 := by rw [hM]; exact hL1
  have hLM : L * M = 1 := mul_eq_one_comm.mp hML
  have hMtLt : Mᵀ * Lᵀ = 1 := by rw [← Matrix.transpose_mul, hLM, Matrix.transpose_one]
  have hLtMt : Lᵀ * Mᵀ = 1 := by rw [← Matrix.transpose_mul, hML, Matrix.transpose_one]
  have hGP' : Matrix.of G * Matrix.of P = 1 := by
    ext i k; simp [Matrix.mul_apply, Matrix.one_apply, hGP]
  have hPs : (Matrix.of P)ᵀ = Matrix.of P := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]; exact hP j i
  have hAs' : (Matrix.of A)ᵀ = Matrix.of A := hAs
  have hPL : Matrix.of P = L * Lᵀ := by
    calc Matrix.of P = (L * M) * Matrix.of P := by rw [hLM, Matrix.one_mul]
      _ = L * Lᵀ * (Matrix.of G * Matrix.of P) := by simp only [hM, Matrix.mul_assoc]
      _ = L * Lᵀ := by rw [hGP', Matrix.mul_one]
  have hAeq : Matrix.of A = Mᵀ * diagonal μ * M := by
    rw [← hL2]
    calc Matrix.of A = (Mᵀ * Lᵀ) * Matrix.of A * (L * M) := by
          rw [hMtLt, hLM, Matrix.one_mul, Matrix.mul_one]
      _ = Mᵀ * (Lᵀ * Matrix.of A * L) * M := by simp only [Matrix.mul_assoc]
  have hGeq : Matrix.of G = Mᵀ * M := by
    calc Matrix.of G = (Mᵀ * Lᵀ) * Matrix.of G * (L * M) := by
          rw [hMtLt, hLM, Matrix.one_mul, Matrix.mul_one]
      _ = Mᵀ * (Lᵀ * Matrix.of G * L) * M := by simp only [Matrix.mul_assoc]
      _ = Mᵀ * M := by rw [hL1, Matrix.mul_one]
  have hB : Matrix.of P * Matrix.of A = L * diagonal μ * M := by
    calc Matrix.of P * Matrix.of A = L * (Lᵀ * Mᵀ) * diagonal μ * M := by
          rw [hPL, hAeq]; simp only [Matrix.mul_assoc]
      _ = L * diagonal μ * M := by rw [hLtMt, Matrix.mul_one]
  have htr : ∀ X : Matrix (Fin n) (Fin n) ℝ, trace (L * X * M) = trace X := by
    intro X
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hML, Matrix.one_mul]
  have hB2 : (L * diagonal μ * M) * (L * diagonal μ * M) = L * (diagonal μ * diagonal μ) * M := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc M L, hML, Matrix.one_mul]
  refine ⟨M, μ, fun w => ⟨L *ᵥ w, by rw [Matrix.mulVec_mulVec, hML, Matrix.one_mulVec]⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [fr_trOf_eq, hAs', hB, htr, Matrix.trace_diagonal]
  · rw [fr_sqOf_eq, hAs', hPs]
    have : Matrix.of P * Matrix.of A * Matrix.of P * Matrix.of A =
        (Matrix.of P * Matrix.of A) * (Matrix.of P * Matrix.of A) := by
      simp only [Matrix.mul_assoc]
    rw [this, hB, hB2, htr, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    apply Finset.sum_congr rfl; intro i _; ring
  · rw [fr_cub_eq, Matrix.transpose_mul, Matrix.transpose_mul, hAs', hPs]
    have : Matrix.of P * Matrix.of A * Matrix.of P * (Matrix.of A * (Matrix.of P * Matrix.of A)) =
        ((Matrix.of P * Matrix.of A) * (Matrix.of P * Matrix.of A)) *
          (Matrix.of P * Matrix.of A) := by
      simp only [Matrix.mul_assoc]
    rw [this, hB, hB2]
    have h3 : L * (diagonal μ * diagonal μ) * M * (L * diagonal μ * M) =
        L * (diagonal μ * diagonal μ * diagonal μ) * M := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc M L, hML, Matrix.one_mul]
    rw [h3, htr, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    apply Finset.sum_congr rfl; intro i _; ring
  · intro v u
    rw [fr_quadF_eq, hAeq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    apply Finset.sum_congr rfl; intro i _; ring
  · intro v u
    rw [fr_quadF_eq, hGeq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    rfl

/-- The eigen-equation `A v = lam G v` (in the transposed-index form), tested against any `u`. -/
private theorem fr_eig_quad {n : ℕ} (G A : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (lam : ℝ)
    (heig : ∀ k, ∑ j, A j k * v j = lam * ∑ j, G j k * v j) (u : Fin n → ℝ) :
    quadF A v u = lam * quadF G v u := by
  calc quadF A v u = ∑ k, (∑ j, A j k * v j) * u k := by
        unfold quadF; rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ k, (lam * ∑ j, G j k * v j) * u k := by simp only [heig]
    _ = lam * quadF G v u := by
        unfold quadF; rw [Finset.sum_comm (f := fun j k => G j k * v j * u k)]
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

private theorem fr_sum_single {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    ∑ j, f j * (Pi.single i 1 : Fin n → ℝ) j = f i := by
  simp [Pi.single_apply]

private theorem fr_sum_single2 {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    ∑ j, f j * (Pi.single i 1 : Fin n → ℝ) j * (Pi.single i 1 : Fin n → ℝ) j = f i := by
  simp [Pi.single_apply]

private theorem fr_sum_single3 {n : ℕ} (i : Fin n) :
    ∑ j, (Pi.single i 1 : Fin n → ℝ) j * (Pi.single i 1 : Fin n → ℝ) j = 1 := by
  simp [Pi.single_apply]

/-- For a unit eigenvector `v` of `A` (with respect to `G`) with eigenvalue `lam`, in dimension
three: `|A|² ≥ lam² + (tr A - lam)² / 2`. -/
theorem sqOf_ge_of_eigen (G P A : Fin 3 → Fin 3 → ℝ) (hGs : ∀ i j, G i j = G j i)
    (hGpd : (Matrix.of G).PosDef) (hP : ∀ i j, P i j = P j i)
    (hGP : ∀ i k, ∑ j, G i j * P j k = if i = k then 1 else 0) (hA : ∀ i j, A i j = A j i)
    (v : Fin 3 → ℝ) (hv : quadF G v v = 1) (lam : ℝ)
    (heig : ∀ k, ∑ j, A j k * v j = lam * ∑ j, G j k * v j) :
    lam ^ 2 + (trOf P A - lam) ^ 2 / 2 ≤ sqOf P A := by
  obtain ⟨M, μ, hsurj, htr, hsq, -, hqA, hqG⟩ := fr_frame G P A hGpd hP hGP hA
  have hμ : ∀ i, μ i * (M *ᵥ v) i = lam * (M *ᵥ v) i := by
    intro i
    obtain ⟨u, hu⟩ := hsurj (Pi.single i 1)
    have h := fr_eig_quad G A v lam heig u
    rw [hqA, hqG, hu, fr_sum_single, fr_sum_single (fun j => (M *ᵥ v) j)] at h
    exact h
  have hw1 : (M *ᵥ v) 0 ^ 2 + (M *ᵥ v) 1 ^ 2 + (M *ᵥ v) 2 ^ 2 = 1 := by
    rw [hqG, Fin.sum_univ_three] at hv
    rw [← hv]; ring
  rw [htr, hsq, Fin.sum_univ_three, Fin.sum_univ_three]
  by_cases h0 : (M *ᵥ v) 0 = 0
  · by_cases h1 : (M *ᵥ v) 1 = 0
    · have h2 : (M *ᵥ v) 2 ≠ 0 := by
        intro h2; rw [h0, h1, h2] at hw1; norm_num at hw1
      have e : μ 2 = lam := mul_right_cancel₀ h2 (hμ 2)
      rw [← e]; nlinarith [sq_nonneg (μ 0 - μ 1)]
    · have e : μ 1 = lam := mul_right_cancel₀ h1 (hμ 1)
      rw [← e]; nlinarith [sq_nonneg (μ 0 - μ 2)]
  · have e : μ 0 = lam := mul_right_cancel₀ h0 (hμ 0)
    rw [← e]; nlinarith [sq_nonneg (μ 1 - μ 2)]

/-- The null-eigenvector inequality for the cone `Ric - ε S g ≥ 0`, perturbed by `μ < 0`. -/
theorem reaction_null (S Q lam ε μ κ : ℝ) (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) (hμ : μ < 0)
    (hκ : |S| + 2 * |μ| < κ) (hlam : lam = ε * S + μ) (hQ : lam ^ 2 + (S - lam) ^ 2 / 2 ≤ Q) :
    κ * μ < 2 * Q + 3 * S * lam - 4 * lam ^ 2 - S ^ 2 - 2 * ε * Q := by
  have h13 : 0 ≤ 1 - 3 * ε := by linarith
  -- `2 (1 - ε) Q ≥ 2 (1 - ε) (lam² + (S - lam)² / 2)`
  have hQ' : 2 * (1 - ε) * (lam ^ 2 + (S - lam) ^ 2 / 2) ≤ 2 * (1 - ε) * Q :=
    mul_le_mul_of_nonneg_left hQ (by linarith)
  -- `κ μ < (|S| + 2 |μ|) μ = -|S| |μ| - 2 μ²`
  have hκμ : κ * μ < (|S| + 2 * |μ|) * μ := mul_lt_mul_of_neg_right hκ hμ
  have hμabs : |μ| = -μ := abs_of_neg hμ
  have e1 : (|S| + 2 * |μ|) * μ = -(|S| * |μ|) - 2 * μ ^ 2 := by rw [hμabs]; ring
  have hε2 : ε ^ 2 ≤ 1 / 9 := by nlinarith
  have hA : 0 ≤ ε ^ 2 * (1 - 3 * ε) * S ^ 2 := by positivity
  have hB : 0 ≤ (1 - 3 * ε) * μ ^ 2 := by positivity
  -- `|(1 - 6 ε²) S μ| ≤ |S| |μ|`
  have hC : 0 ≤ (1 - 6 * ε ^ 2) * S * μ + |S| * |μ| := by
    rcases le_total 0 S with hS | hS
    · rw [abs_of_nonneg hS, hμabs]
      have : 0 ≤ ε ^ 2 * (S * (-μ)) := mul_nonneg (sq_nonneg ε) (mul_nonneg hS (by linarith))
      linarith
    · rw [abs_of_nonpos hS, hμabs]
      have : 0 ≤ S * μ := mul_nonneg_of_nonpos_of_nonpos hS hμ.le
      have : 0 ≤ (2 - 6 * ε ^ 2) * (S * μ) := mul_nonneg (by linarith) this
      linarith
  subst hlam
  linarith

/-- Sorted case of `pc_pinch_core`: for `a ≥ b ≥ c ≥ ε S > 0` (`S = a + b + c`,
`Q = a² + b² + c²`), `δ (Q - S²/3) Q ≤ 2 Schur(a, b, c)`. -/
private lemma pc_sorted (a b c ε δ S Q : ℝ) (hSd : S = a + b + c)
    (hQd : Q = a ^ 2 + b ^ 2 + c ^ 2) (hab : b ≤ a) (hbc : c ≤ b) (hε : 0 < ε)
    (hδε : δ ≤ ε ^ 2) (hc : ε * S ≤ c) (hS : 0 < S) :
    δ * (Q - S ^ 2 / 3) * Q
      ≤ 2 * (a ^ 2 * (a - b) * (a - c) + b ^ 2 * (b - a) * (b - c)
        + c ^ 2 * (c - a) * (c - b)) := by
  have hεS : 0 < ε * S := mul_pos hε hS
  have hc0 : 0 < c := lt_of_lt_of_le hεS hc
  have hb0 : 0 < b := lt_of_lt_of_le hc0 hbc
  have ha0 : 0 < a := lt_of_lt_of_le hb0 hab
  have hx : 0 ≤ a - b := by linarith
  have hy : 0 ≤ b - c := by linarith
  -- Schur = a²(a-b)² + c²(b-c)² + (a-b)(b-c)(a²-b²+c²) ≥ c² ((a-b)² + (b-c)²)
  have e1 : a ^ 2 * (a - b) * (a - c) + b ^ 2 * (b - a) * (b - c) + c ^ 2 * (c - a) * (c - b)
      = a ^ 2 * (a - b) ^ 2 + c ^ 2 * (b - c) ^ 2
        + (a - b) * (b - c) * (a ^ 2 - b ^ 2 + c ^ 2) := by ring
  have hac2 : c ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hc0.le (le_trans hbc hab) 2
  have hab2 : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hb0.le hab 2
  have s2 : c ^ 2 * (a - b) ^ 2 ≤ a ^ 2 * (a - b) ^ 2 :=
    mul_le_mul_of_nonneg_right hac2 (sq_nonneg _)
  have s3 : 0 ≤ (a - b) * (b - c) * (a ^ 2 - b ^ 2 + c ^ 2) :=
    mul_nonneg (mul_nonneg hx hy) (by nlinarith [sq_nonneg c])
  have hc2 : (ε * S) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hεS.le hc 2
  have s4 : (ε * S) ^ 2 * ((a - b) ^ 2 + (b - c) ^ 2) ≤ c ^ 2 * ((a - b) ^ 2 + (b - c) ^ 2) :=
    mul_le_mul_of_nonneg_right hc2 (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (b - c)))
  have s5 : (ε * S) ^ 2 * ((a - b) ^ 2 + (b - c) ^ 2)
      ≤ a ^ 2 * (a - b) * (a - c) + b ^ 2 * (b - a) * (b - c) + c ^ 2 * (c - a) * (c - b) := by
    rw [e1]; linarith
  -- 0 ≤ Q - S²/3 ≤ (a-b)² + (b-c)² and 0 ≤ Q ≤ S²
  have hP : Q - S ^ 2 / 3 = ((a - b) ^ 2 + (b - c) ^ 2 + (a - c) ^ 2) / 3 := by
    rw [hSd, hQd]; ring
  have hP0 : 0 ≤ Q - S ^ 2 / 3 := by rw [hP]; positivity
  have hP1 : Q - S ^ 2 / 3 ≤ (a - b) ^ 2 + (b - c) ^ 2 := by
    have e : (a - b) ^ 2 + (b - c) ^ 2 - (Q - S ^ 2 / 3) = ((a - b) - (b - c)) ^ 2 / 3 := by
      rw [hSd, hQd]; ring
    have : 0 ≤ ((a - b) - (b - c)) ^ 2 / 3 := by positivity
    linarith
  have hQ0 : 0 ≤ Q := by rw [hQd]; positivity
  have hQS : Q ≤ S ^ 2 := by
    have e : S ^ 2 - Q = 2 * (a * b + b * c + c * a) := by rw [hSd, hQd]; ring
    have : 0 ≤ a * b + b * c + c * a := by positivity
    linarith
  -- δ (Q - S²/3) Q ≤ ε² S² (Q - S²/3) ≤ ε² S² ((a-b)² + (b-c)²) ≤ Schur ≤ 2 Schur
  have s9 : δ * (Q - S ^ 2 / 3) * Q ≤ (ε * S) ^ 2 * (Q - S ^ 2 / 3) := by
    have h1 : δ * ((Q - S ^ 2 / 3) * Q) ≤ ε ^ 2 * ((Q - S ^ 2 / 3) * Q) :=
      mul_le_mul_of_nonneg_right hδε (mul_nonneg hP0 hQ0)
    have h2 : (Q - S ^ 2 / 3) * Q ≤ (Q - S ^ 2 / 3) * S ^ 2 := mul_le_mul_of_nonneg_left hQS hP0
    have h3 : ε ^ 2 * ((Q - S ^ 2 / 3) * Q) ≤ ε ^ 2 * ((Q - S ^ 2 / 3) * S ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg ε)
    calc δ * (Q - S ^ 2 / 3) * Q = δ * ((Q - S ^ 2 / 3) * Q) := by ring
      _ ≤ ε ^ 2 * ((Q - S ^ 2 / 3) * Q) := h1
      _ ≤ ε ^ 2 * ((Q - S ^ 2 / 3) * S ^ 2) := h3
      _ = (ε * S) ^ 2 * (Q - S ^ 2 / 3) := by ring
  have s10 : (ε * S) ^ 2 * (Q - S ^ 2 / 3) ≤ (ε * S) ^ 2 * ((a - b) ^ 2 + (b - c) ^ 2) :=
    mul_le_mul_of_nonneg_left hP1 (sq_nonneg (ε * S))
  have s11 : 0 ≤ (ε * S) ^ 2 * ((a - b) ^ 2 + (b - c) ^ 2) := by positivity
  linarith

/-- Eigenvalue form of the reaction term of Hamilton's pinching function (helper for
`reaction_pinch`). -/
private theorem pc_pinch_core (l1 l2 l3 ε δ : ℝ) (hε : 0 < ε) (_hε3 : ε ≤ 1 / 3) (_hδ : 0 < δ)
    (hδε : δ ≤ ε ^ 2) (hl1 : ε * (l1 + l2 + l3) ≤ l1) (hl2 : ε * (l1 + l2 + l3) ≤ l2)
    (hl3 : ε * (l1 + l2 + l3) ≤ l3) (hS : 0 < l1 + l2 + l3) :
    (l1 + l2 + l3) * (10 * (l1 + l2 + l3) * (l1 ^ 2 + l2 ^ 2 + l3 ^ 2)
        - 8 * (l1 ^ 3 + l2 ^ 3 + l3 ^ 3)
        - 2 * (l1 + l2 + l3) ^ 3 - 4 / 3 * (l1 + l2 + l3) * (l1 ^ 2 + l2 ^ 2 + l3 ^ 2))
      - 2 * (2 - δ) * ((l1 ^ 2 + l2 ^ 2 + l3 ^ 2) - (l1 + l2 + l3) ^ 2 / 3)
        * (l1 ^ 2 + l2 ^ 2 + l3 ^ 2) ≤ 0 := by
  -- LHS = -4 Schur + 2 δ (Q - S²/3) Q, so it suffices that δ (Q - S²/3) Q ≤ 2 Schur.
  have key : δ * ((l1 ^ 2 + l2 ^ 2 + l3 ^ 2) - (l1 + l2 + l3) ^ 2 / 3) * (l1 ^ 2 + l2 ^ 2 + l3 ^ 2)
      ≤ 2 * (l1 ^ 2 * (l1 - l2) * (l1 - l3) + l2 ^ 2 * (l2 - l1) * (l2 - l3)
        + l3 ^ 2 * (l3 - l1) * (l3 - l2)) := by
    rcases le_total l1 l2 with h12 | h12 <;> rcases le_total l2 l3 with h23 | h23 <;>
      rcases le_total l1 l3 with h13 | h13
    · have := pc_sorted l3 l2 l1 ε δ (l1 + l2 + l3) (l1 ^ 2 + l2 ^ 2 + l3 ^ 2) (by ring)
        (by ring) h23 h12 hε hδε hl1 hS
      linarith
    · have := pc_sorted l3 l2 l1 ε δ (l1 + l2 + l3) (l1 ^ 2 + l2 ^ 2 + l3 ^ 2) (by ring)
        (by ring) h23 h12 hε hδε hl1 hS
      linarith
    · have := pc_sorted l2 l3 l1 ε δ (l1 + l2 + l3) (l1 ^ 2 + l2 ^ 2 + l3 ^ 2) (by ring)
        (by ring) h23 h13 hε hδε hl1 hS
      linarith
    · have := pc_sorted l2 l1 l3 ε δ (l1 + l2 + l3) (l1 ^ 2 + l2 ^ 2 + l3 ^ 2) (by ring)
        (by ring) h12 h13 hε hδε hl3 hS
      linarith
    · have := pc_sorted l3 l1 l2 ε δ (l1 + l2 + l3) (l1 ^ 2 + l2 ^ 2 + l3 ^ 2) (by ring)
        (by ring) h13 h12 hε hδε hl2 hS
      linarith
    · have := pc_sorted l1 l3 l2 ε δ (l1 + l2 + l3) (l1 ^ 2 + l2 ^ 2 + l3 ^ 2) (by ring)
        (by ring) h13 h23 hε hδε hl2 hS
      linarith
    · have := pc_sorted l1 l2 l3 ε δ (l1 + l2 + l3) (l1 ^ 2 + l2 ^ 2 + l3 ^ 2) (by ring)
        (by ring) h12 h23 hε hδε hl3 hS
      linarith
    · have := pc_sorted l1 l2 l3 ε δ (l1 + l2 + l3) (l1 ^ 2 + l2 ^ 2 + l3 ^ 2) (by ring)
        (by ring) h12 h23 hε hδε hl3 hS
      linarith
  linarith

/-- The reaction term of Hamilton's pinching function in dimension three, under the pinching
`A ≥ ε (tr A) G`, multiplied by `S = tr A > 0`. With `C₃ = tr((PA)³)` and `γ = 2 - δ`:
`S (10 S Q - 8 C₃ - 2 S³ - (4/3) S Q) - 2 γ (Q - S²/3) Q ≤ 0`. -/
theorem reaction_pinch (G P A : Fin 3 → Fin 3 → ℝ) (hGs : ∀ i j, G i j = G j i)
    (hGpd : (Matrix.of G).PosDef) (hP : ∀ i j, P i j = P j i)
    (hGP : ∀ i k, ∑ j, G i j * P j k = if i = k then 1 else 0) (hA : ∀ i j, A i j = A j i)
    (ε δ : ℝ) (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) (hδ : 0 < δ) (hδε : δ ≤ ε ^ 2)
    (hpinch : ∀ w, ε * trOf P A * quadF G w w ≤ quadF A w w) (hS : 0 < trOf P A) :
    trOf P A * (10 * trOf P A * sqOf P A
        - 8 * (∑ j, ∑ k, upOf P A j k * mulOf P A A j k)
        - 2 * trOf P A ^ 3 - 4 / 3 * trOf P A * sqOf P A)
      - 2 * (2 - δ) * (sqOf P A - trOf P A ^ 2 / 3) * sqOf P A ≤ 0 := by
  obtain ⟨M, μ, hsurj, htr, hsq, hcub, hqA, hqG⟩ := fr_frame G P A hGpd hP hGP hA
  have hl : ∀ i, ε * trOf P A ≤ μ i := by
    intro i
    obtain ⟨u, hu⟩ := hsurj (Pi.single i 1)
    have h := hpinch u
    rw [hqA, hqG, hu, fr_sum_single2, fr_sum_single3, mul_one] at h
    exact h
  rw [htr, Fin.sum_univ_three] at hl hS
  rw [htr, hsq, hcub, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  exact pc_pinch_core (μ 0) (μ 1) (μ 2) ε δ hε hε3 hδ hδε (hl 0) (hl 1) (hl 2) hS

/-- Expansion of `|S X - s ⊗ A|² ≥ 0` for arbitrary `S` and `s`. -/
private theorem sq_grad_core {n : ℕ} (P A : Fin n → Fin n → ℝ) (hP : (Matrix.of P).PosDef)
    (hPs : ∀ i j, P i j = P j i) (X : Fin n → Fin n → Fin n → ℝ) (S : ℝ) (s q : Fin n → ℝ)
    (hq : ∀ b, q b = ∑ i, ∑ j, upOf P A i j * X b i j) :
    S * ∑ a, ∑ b, P a b * s a * (2 * q b)
      ≤ S ^ 2 * sq3Of P X + sqOf P A * ∑ a, ∑ b, P a b * s a * s b := by
  have h0 := sq3Of_nonneg P hP (fun a i j => S * X a i j - s a * A i j)
  have e0 : sq3Of P (fun a i j => S * X a i j - s a * A i j) =
      S ^ 2 * sq3Of P X
        - S * (∑ a, ∑ b, ∑ i, ∑ j, ∑ k, ∑ l, P a b * P i k * P j l * X a i j * (s b * A k l))
        - S * (∑ a, ∑ b, ∑ i, ∑ j, ∑ k, ∑ l, P a b * P i k * P j l * (s a * A i j) * X b k l)
        + ∑ a, ∑ b, ∑ i, ∑ j, ∑ k, ∑ l,
            P a b * P i k * P j l * (s a * A i j) * (s b * A k l) := by
    calc sq3Of P (fun a i j => S * X a i j - s a * A i j)
        = ∑ a, ∑ b, ∑ i, ∑ j, ∑ k, ∑ l,
            (S ^ 2 * (P a b * P i k * P j l * X a i j * X b k l)
              - S * (P a b * P i k * P j l * X a i j * (s b * A k l))
              - S * (P a b * P i k * P j l * (s a * A i j) * X b k l)
              + P a b * P i k * P j l * (s a * A i j) * (s b * A k l)) := by
          simp only [sq3Of]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          ring
      _ = _ := by
          simp only [sq3Of, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hT2 : ∑ a, ∑ b, ∑ i, ∑ j, ∑ k, ∑ l, P a b * P i k * P j l * X a i j * (s b * A k l) =
      ∑ a, ∑ b, P a b * s a * q b := by
    have h1 : ∀ a b, ∑ i, ∑ j, ∑ k, ∑ l, P a b * P i k * P j l * X a i j * (s b * A k l) =
        P a b * q a * s b := by
      intro a b
      rw [hq a]
      simp only [upOf, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [hPs j l]
      ring
    calc _ = ∑ a, ∑ b, P a b * q a * s b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h1 a b
      _ = ∑ b, ∑ a, P a b * q a * s b := Finset.sum_comm
      _ = ∑ a, ∑ b, P a b * s a * q b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hPs b a]
          ring
  have hT3 : ∑ a, ∑ b, ∑ i, ∑ j, ∑ k, ∑ l, P a b * P i k * P j l * (s a * A i j) * X b k l =
      ∑ a, ∑ b, P a b * s a * q b := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [sq_swap4, hq b]
    simp only [upOf, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hPs i k]
    ring
  have hT4 : ∑ a, ∑ b, ∑ i, ∑ j, ∑ k, ∑ l,
      P a b * P i k * P j l * (s a * A i j) * (s b * A k l) =
      sqOf P A * ∑ a, ∑ b, P a b * s a * s b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [sqOf, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hL : ∑ a, ∑ b, P a b * s a * (2 * q b) = 2 * ∑ a, ∑ b, P a b * s a * q b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e0, hT2, hT3, hT4] at h0
  rw [hL]
  nlinarith [h0]

/-- `|S X - (∇S) ⊗ A|² ≥ 0`, expanded: with `sₐ = Pⁱʲ Xₐᵢⱼ`, `qₐ = 2 A^{ij} Xₐᵢⱼ`,
`S ⟪s, q⟫ ≤ S² |X|² + |A|² |s|²`. -/
theorem grad_sq_nonneg {n : ℕ} (P A : Fin n → Fin n → ℝ) (hP : (Matrix.of P).PosDef)
    (hPs : ∀ i j, P i j = P j i) (hA : ∀ i j, A i j = A j i)
    (X : Fin n → Fin n → Fin n → ℝ) (hX : ∀ a i j, X a i j = X a j i) :
    trOf P A * ∑ a, ∑ b, P a b * (∑ i, ∑ j, P i j * X a i j) *
        (2 * ∑ i, ∑ j, upOf P A i j * X b i j)
      ≤ trOf P A ^ 2 * sq3Of P X
        + sqOf P A * ∑ a, ∑ b, P a b * (∑ i, ∑ j, P i j * X a i j) *
          (∑ i, ∑ j, P i j * X b i j) := by
  exact sq_grad_core P A hP hPs X (trOf P A) (fun a => ∑ i, ∑ j, P i j * X a i j)
    (fun b => ∑ i, ∑ j, upOf P A i j * X b i j) (fun _ => rfl)

/-! ### Conversion inequalities -/

/-- The value of a nonnegative form on a vector is at most its trace times the squared length. -/
theorem quad_le_tr {n : ℕ} (G P A : Fin n → Fin n → ℝ) (hGs : ∀ i j, G i j = G j i)
    (hGpd : (Matrix.of G).PosDef) (hP : ∀ i j, P i j = P j i)
    (hGP : ∀ i k, ∑ j, G i j * P j k = if i = k then 1 else 0) (hA : ∀ i j, A i j = A j i)
    (hnn : ∀ w, 0 ≤ quadF A w w) (v : Fin n → ℝ) :
    quadF A v v ≤ trOf P A * quadF G v v := by
  obtain ⟨M, μ, hsurj, htr, -, -, hqA, hqG⟩ := fr_frame G P A hGpd hP hGP hA
  have hμ : ∀ i, 0 ≤ μ i := by
    intro i
    obtain ⟨u, hu⟩ := hsurj (Pi.single i 1)
    have h := hnn u
    rw [hqA, hu, fr_sum_single2] at h
    exact h
  rw [hqA, hqG, htr, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hμ i)
  exact Finset.single_le_sum (f := fun j => (M *ᵥ v) j * (M *ᵥ v) j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

/-- The traceless part is bounded by its norm. -/
theorem quad_sub_tr_le {n : ℕ} (hn : 0 < n) (G P A : Fin n → Fin n → ℝ)
    (hGs : ∀ i j, G i j = G j i) (hGpd : (Matrix.of G).PosDef) (hP : ∀ i j, P i j = P j i)
    (hGP : ∀ i k, ∑ j, G i j * P j k = if i = k then 1 else 0) (hA : ∀ i j, A i j = A j i)
    (v : Fin n → ℝ) :
    |quadF A v v - trOf P A / n * quadF G v v| ≤
      Real.sqrt (sqOf P A - trOf P A ^ 2 / n) * quadF G v v := by
  obtain ⟨M, μ, -, htr, hsq, -, hqA, hqG⟩ := fr_frame G P A hGpd hP hGP hA
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (∑ i, μ i) / n := ⟨_, rfl⟩
  have hvar : sqOf P A - trOf P A ^ 2 / n = ∑ i, (μ i - m) ^ 2 := by
    rw [hsq, htr, hm]
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    field_simp
    ring
  rw [hvar, hqA, hqG, htr, ← hm]
  have hr : ∀ i, |μ i - m| ≤ Real.sqrt (∑ i, (μ i - m) ^ 2) := by
    intro i
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    exact Finset.single_le_sum (f := fun j => (μ j - m) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have heq : ∑ i, μ i * (M *ᵥ v) i * (M *ᵥ v) i - m * ∑ i, (M *ᵥ v) i * (M *ᵥ v) i =
      ∑ i, (μ i - m) * ((M *ᵥ v) i * (M *ᵥ v) i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [heq, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (mul_self_nonneg ((M *ᵥ v) i))]
  exact mul_le_mul_of_nonneg_right (hr i) (mul_self_nonneg _)

end Submission.Obl.SphereFlow__ThreeD__ricci_pinching
