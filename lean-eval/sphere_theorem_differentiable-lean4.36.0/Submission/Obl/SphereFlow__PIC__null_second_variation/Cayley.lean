import Submission.Obl.SphereFlow__PIC__null_second_variation.Expansion

/-!
# The Cayley family of orthonormal frames

For an orthonormal four-frame `e` and four vectors `w` orthogonal to it, with Gram matrix `G`, the
frames `2 (1 + s² G)⁻¹ (e + s w) - e` are orthonormal for every real `s`. They start at `e`, with
velocity `2 w` and second-order term `-2 G e`.
-/

namespace Submission.Obl.SphereFlow__PIC__null_second_variation

open Finset Matrix

variable {n : ℕ}

/-- The Gram matrix of four vectors. -/
def gram (w : Fin 4 → Fin n → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of w * (Matrix.of w)ᵀ

lemma gram_apply (w : Fin 4 → Fin n → ℝ) (a b : Fin 4) : gram w a b = ∑ i, w a i * w b i := by
  simp [gram, Matrix.mul_apply]

lemma gram_transpose (w : Fin 4 → Fin n → ℝ) : (gram w)ᵀ = gram w := by
  simp [gram, Matrix.transpose_mul]

lemma gram_posSemidef (w : Fin 4 → Fin n → ℝ) : (gram w).PosSemidef := by
  have := Matrix.posSemidef_self_mul_conjTranspose (Matrix.of w)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

/-- `1 + s² G`. -/
def cayA (w : Fin 4 → Fin n → ℝ) (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := 1 + (s ^ 2) • gram w

/-- The inverse of `1 + s² G`. -/
noncomputable def cayM (w : Fin 4 → Fin n → ℝ) (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := (cayA w s)⁻¹

lemma cayA_posDef (w : Fin 4 → Fin n → ℝ) (s : ℝ) : (cayA w s).PosDef :=
  Matrix.PosDef.one.add_posSemidef ((gram_posSemidef w).smul (sq_nonneg s))

lemma cayA_det_ne (w : Fin 4 → Fin n → ℝ) (s : ℝ) : (cayA w s).det ≠ 0 :=
  (cayA_posDef w s).det_pos.ne'

lemma cayM_mul (w : Fin 4 → Fin n → ℝ) (s : ℝ) : cayM w s * cayA w s = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (cayA_det_ne w s))

lemma mul_cayM (w : Fin 4 → Fin n → ℝ) (s : ℝ) : cayA w s * cayM w s = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (cayA_det_ne w s))

lemma cayA_transpose (w : Fin 4 → Fin n → ℝ) (s : ℝ) : (cayA w s)ᵀ = cayA w s := by
  simp [cayA, Matrix.transpose_add, Matrix.transpose_smul, gram_transpose]

lemma cayM_transpose (w : Fin 4 → Fin n → ℝ) (s : ℝ) : (cayM w s)ᵀ = cayM w s := by
  rw [cayM, Matrix.transpose_nonsing_inv, cayA_transpose]

lemma continuous_cayM (w : Fin 4 → Fin n → ℝ) : Continuous (cayM w) := by
  have hA : Continuous (cayA w) := by unfold cayA; fun_prop
  refine continuous_iff_continuousAt.2 fun s => ?_
  have h1 : ContinuousAt Ring.inverse (cayA w s).det := by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (cayA_det_ne w s)
  exact (continuousAt_matrix_inv _ h1).comp hA.continuousAt

lemma cayM_expand (w : Fin 4 → Fin n → ℝ) (s : ℝ) :
    cayM w s = 1 - (s ^ 2) • gram w + (s ^ 4) • (cayM w s * gram w * gram w) := by
  have h := cayM_mul w s
  rw [cayA, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul] at h
  have h1 : cayM w s = 1 - (s ^ 2) • (cayM w s * gram w) := by
    rw [← h]; abel
  have h2 : cayM w s * gram w = gram w - (s ^ 2) • (cayM w s * gram w * gram w) := by
    conv_lhs => rw [h1]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  conv_lhs => rw [h1, h2]
  rw [smul_sub, smul_smul]
  have : s ^ 2 * s ^ 2 = s ^ 4 := by ring
  rw [this]; abel

/-- The Cayley frame `2 M (e + s w) - e`, as a matrix. -/
noncomputable def cayMat (e w : Fin 4 → Fin n → ℝ) (s : ℝ) : Matrix (Fin 4) (Fin n) ℝ :=
  (2 : ℝ) • (cayM w s * (Matrix.of e + s • Matrix.of w)) - Matrix.of e

/-- The Cayley frame `2 M (e + s w) - e`. -/
noncomputable def cay (e w : Fin 4 → Fin n → ℝ) (s : ℝ) : Fin 4 → Fin n → ℝ :=
  fun a i => cayMat e w s a i

lemma cay_apply (e w : Fin 4 → Fin n → ℝ) (s : ℝ) (a : Fin 4) (i : Fin n) :
    cay e w s a i = 2 * ∑ b, cayM w s a b * (e b i + s * w b i) - e a i := by
  simp [cay, cayMat, Matrix.mul_apply]

lemma cay_ON (e w : Fin 4 → Fin n → ℝ) (he : ON e) (hw : ∀ a b, ∑ i, w a i * e b i = 0)
    (s : ℝ) : ON (cay e w s) := by
  set E : Matrix (Fin 4) (Fin n) ℝ := Matrix.of e
  set W : Matrix (Fin 4) (Fin n) ℝ := Matrix.of w
  have hEE : E * Eᵀ = 1 := by
    ext c d; simp [E, Matrix.mul_apply, Matrix.one_apply, he c d]
  have hEW : E * Wᵀ = 0 := by
    ext c d; simp only [E, W, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.zero_apply]
    rw [← hw d c]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hWE : W * Eᵀ = 0 := by
    ext c d; simp only [E, W, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.zero_apply]
    exact hw c d
  have hG : W * Wᵀ = gram w := rfl
  have hXX : (E + s • W) * (E + s • W)ᵀ = cayA w s := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      hEE, hEW, hWE, hG, cayA]
    simp only [smul_zero, add_zero, zero_add, smul_smul, sq]
  have hEX : E * (E + s • W)ᵀ = 1 := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.mul_smul, hEE, hEW,
      smul_zero, add_zero]
  have hXE : (E + s • W) * Eᵀ = 1 := by
    rw [Matrix.add_mul, Matrix.smul_mul, hEE, hWE, smul_zero, add_zero]
  have hMT : (cayM w s)ᵀ = cayM w s := cayM_transpose w s
  have hMAM : cayM w s * cayA w s * cayM w s = cayM w s := by rw [cayM_mul, Matrix.one_mul]
  have hV : cayMat e w s * (cayMat e w s)ᵀ = 1 := by
    simp only [cayMat]
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, hMT]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (E + s • W), hXX, ← Matrix.mul_assoc, hMAM,
      Matrix.mul_assoc, hXE, Matrix.mul_one, ← Matrix.mul_assoc, hEX, Matrix.one_mul, hEE]
    module
  intro c d
  have := congrFun (congrFun hV c) d
  simpa [cay, Matrix.mul_apply, Matrix.one_apply] using this

set_option maxHeartbeats 20000000 in
lemma cay_exp2 (e w : Fin 4 → Fin n → ℝ) (a : Fin 4) (i : Fin n) :
    Exp2 (fun s => cay e w s a i) (e a i) (((2:ℝ) • w a) i)
      ((∑ b, (-2 * gram w a b) • e b) i) := by
  refine ⟨fun s => -2 * ∑ b, gram w a b * w b i +
      2 * s * ∑ b, (cayM w s * gram w * gram w) a b * (e b i + s * w b i), ?_, fun s => ?_⟩
  · have hM := continuous_cayM w
    fun_prop
  · show cay e w s a i = _
    rw [cay_apply]
    conv_lhs => rw [cayM_expand]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Pi.smul_apply, Finset.sum_apply, Fin.sum_univ_four]
    fin_cases a <;> simp <;> ring

/-- The rotated frame `(e₁, -e₀, e₃, -e₂)`. -/
def rot (e : Fin 4 → Fin n → ℝ) : Fin 4 → Fin n → ℝ := ![e 1, -e 0, e 3, -e 2]

lemma rot_ON {e : Fin 4 → Fin n → ℝ} (he : ON e) : ON (rot e) := by
  have h : ∀ c d, ∑ i, e c i * e d i = if c = d then 1 else 0 := he
  intro c d
  fin_cases c <;> fin_cases d <;> simp [rot, h, Finset.sum_neg_distrib]

lemma rot_perp {e w : Fin 4 → Fin n → ℝ} (hw : ∀ a b, ∑ i, w a i * e b i = 0) :
    ∀ a b, ∑ i, w a i * rot e b i = 0 := by
  intro a b
  fin_cases b <;> simp [rot, hw, Finset.sum_neg_distrib]

lemma isoF_rot {R : Fin n → Fin n → Fin n → Fin n → ℝ} (hR : Alg R) (e : Fin 4 → Fin n → ℝ) :
    isoF R (rot e) = isoF R e := by
  simp only [isoF, rot, Matrix.cons_val, Rm_neg1, Rm_neg2, Rm_neg3, Rm_neg4]
  rw [Rm_skew12 hR (e 1) (e 0), Rm_skew34 hR (e 0) (e 1) (e 3) (e 2)]
  ring

end Submission.Obl.SphereFlow__PIC__null_second_variation
