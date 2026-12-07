import Mathlib
import Submission.LevelFrame
import Submission.SOPositiveFrameHomotopy

/-!
# The left gauge action on Gram--Schmidt frame loops

Normalized Gram--Schmidt sends a positively oriented row frame `M` to the
special orthogonal matrix `θ M = rowsMatrix (gramSchmidtNormed ℝ (matrixRows M))`
(`Submission.matrixGramSchmidtSO`).  Right multiplication by an orthogonal
matrix commutes with `θ`, but *left* multiplication — recombining the frame
*vectors* by a matrix acting on the index — does not.  What is true is the
`ZMod 2` statement:

`loopClassZ2 (θ ∘ (C * M)) = loopClassZ2 C + loopClassZ2 (θ ∘ M)`

for a loop `C` in `SO(r)` and a positive-determinant matrix loop `M`.  This is
exactly what a codomain gauge does to the frame loop of a framed level set.

The proof factors `M = L · θ M` with `L = M · (θ M)ᵀ` lower triangular with
positive diagonal (`gsLeftFactor`), contracts `L` to the identity through
lower-triangular matrices with positive diagonal, and applies the
positive-determinant homotopy invariance of `loopClassZ2`
(`loopClassZ2_positiveMatrixHomotopy_congr`).

Main results:

* `gsLeftFactor_mul_matrixGramSchmidtSO` — the `LQ` factorization;
* `det_gsLeftInterp_pos` — the contraction stays in positive determinant;
* `loopClassZ2_matrixGramSchmidtSO_leftMul` — the additivity law.
-/

set_option autoImplicit false

noncomputable section

open Matrix InnerProductSpace
open scoped RealInnerProductSpace unitInterval

namespace Submission

variable {r : ℕ}

/-! ## Orthogonality against the Gram--Schmidt vectors -/

/-- Anything in the span of a set of Gram--Schmidt vectors is orthogonal to any
Gram--Schmidt vector outside that set. -/
theorem inner_gramSchmidt_eq_zero_of_mem_span
    {v : Fin r → EuclideanSpace ℝ (Fin r)} {S : Set (Fin r)} {j : Fin r}
    (hj : j ∉ S) {x : EuclideanSpace ℝ (Fin r)}
    (hx : x ∈ Submodule.span ℝ (gramSchmidt ℝ v '' S)) :
    ⟪x, gramSchmidt ℝ v j⟫ = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨k, hk, rfl⟩ := hy
      refine gramSchmidt_orthogonal ℝ v ?_
      rintro rfl
      exact hj hk
  | zero => exact inner_zero_left _
  | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
  | smul c a _ ha => rw [real_inner_smul_left, ha, mul_zero]

/-- Strictly later Gram--Schmidt vectors are orthogonal to earlier inputs. -/
theorem inner_gramSchmidtNormed_eq_zero_of_lt
    {v : Fin r → EuclideanSpace ℝ (Fin r)} {i j : Fin r} (hij : i < j) :
    ⟪v i, gramSchmidtNormed ℝ v j⟫ = 0 := by
  rw [gramSchmidtNormed, real_inner_smul_right]
  have hmem : v i ∈ Submodule.span ℝ (gramSchmidt ℝ v '' Set.Iic i) :=
    mem_span_gramSchmidt ℝ v le_rfl
  have hnot : j ∉ Set.Iic i := by
    simp only [Set.mem_Iic, not_le]
    exact hij
  rw [inner_gramSchmidt_eq_zero_of_mem_span hnot hmem, mul_zero]

/-- The diagonal Gram--Schmidt pairing is the length of the unnormalized
Gram--Schmidt vector, hence positive on an independent family. -/
theorem inner_gramSchmidtNormed_self_pos
    {v : Fin r → EuclideanSpace ℝ (Fin r)} (hv : LinearIndependent ℝ v)
    (i : Fin r) :
    0 < ⟪v i, gramSchmidtNormed ℝ v i⟫ := by
  have hne : gramSchmidt ℝ v i ≠ 0 := gramSchmidt_ne_zero i hv
  have hnorm : 0 < ‖gramSchmidt ℝ v i‖ := norm_pos_iff.mpr hne
  have hnot : i ∉ Set.Iio i := by simp
  have hsub : ⟪gramSchmidt ℝ v i - v i, gramSchmidt ℝ v i⟫ = 0 :=
    inner_gramSchmidt_eq_zero_of_mem_span hnot (gramSchmidt_sub_mem_span v i)
  have hself : ⟪gramSchmidt ℝ v i, gramSchmidt ℝ v i⟫
      = ‖gramSchmidt ℝ v i‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hvi : ⟪v i, gramSchmidt ℝ v i⟫ = ‖gramSchmidt ℝ v i‖ ^ 2 := by
    rw [inner_sub_left, hself] at hsub
    linarith
  rw [gramSchmidtNormed, real_inner_smul_right, hvi]
  apply mul_pos _ (pow_pos hnorm 2)
  rw [inv_pos]
  exact_mod_cast hnorm

/-! ## The triangular Gram--Schmidt factor -/

/-- The lower-triangular factor `L = M · (θ M)ᵀ` of the Gram--Schmidt
factorization of a row frame. -/
def gsLeftFactor (M : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  M * (rowsMatrix (gramSchmidtNormed ℝ (matrixRows M)))ᵀ

theorem gsLeftFactor_apply (M : Matrix (Fin r) (Fin r) ℝ) (i j : Fin r) :
    gsLeftFactor M i j =
      ⟪matrixRows M i, gramSchmidtNormed ℝ (matrixRows M) j⟫ := by
  rw [gsLeftFactor, Matrix.mul_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.transpose_apply, RCLike.inner_apply, conj_trivial]
  rw [mul_comm]
  rfl

/-- The Gram--Schmidt factor vanishes strictly above the diagonal. -/
theorem gsLeftFactor_eq_zero_of_lt (M : Matrix (Fin r) (Fin r) ℝ) {i j : Fin r}
    (hij : i < j) : gsLeftFactor M i j = 0 := by
  rw [gsLeftFactor_apply]
  exact inner_gramSchmidtNormed_eq_zero_of_lt hij

/-- The Gram--Schmidt factor has positive diagonal. -/
theorem gsLeftFactor_diag_pos {M : Matrix (Fin r) (Fin r) ℝ} (hdet : M.det ≠ 0)
    (i : Fin r) : 0 < gsLeftFactor M i i := by
  rw [gsLeftFactor_apply]
  exact inner_gramSchmidtNormed_self_pos
    (linearIndependent_matrixRows_of_det_ne_zero hdet) i

/-- The Gram--Schmidt factorization `M = L · θ M`. -/
theorem gsLeftFactor_mul_matrixGramSchmidtSO (M : Matrix (Fin r) (Fin r) ℝ)
    (hdet : 0 < M.det) :
    gsLeftFactor M *
        ((matrixGramSchmidtSO M hdet : SOGroup r) :
          Matrix (Fin r) (Fin r) ℝ) = M := by
  set R : Matrix (Fin r) (Fin r) ℝ :=
    ((matrixGramSchmidtSO M hdet : SOGroup r) :
      Matrix (Fin r) (Fin r) ℝ) with hR
  have horth : R * Rᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp
        (matrixGramSchmidtSO M hdet).property).1
  have horth' : Rᵀ * R = 1 := Matrix.mul_eq_one_comm.mp horth
  have hgs : gsLeftFactor M = M * Rᵀ := rfl
  rw [hgs, Matrix.mul_assoc, horth', Matrix.mul_one]

/-! ## Contracting the triangular factor -/

/-- The straight-line contraction of the triangular factor to the identity. -/
def gsLeftInterp (M : Matrix (Fin r) (Fin r) ℝ) (s : ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  (1 - s) • gsLeftFactor M + s • (1 : Matrix (Fin r) (Fin r) ℝ)

theorem gsLeftInterp_zero (M : Matrix (Fin r) (Fin r) ℝ) :
    gsLeftInterp M 0 = gsLeftFactor M := by
  simp [gsLeftInterp]

theorem gsLeftInterp_one (M : Matrix (Fin r) (Fin r) ℝ) :
    gsLeftInterp M 1 = 1 := by
  simp [gsLeftInterp]

theorem gsLeftInterp_apply (M : Matrix (Fin r) (Fin r) ℝ) (s : ℝ) (i j : Fin r) :
    gsLeftInterp M s i j =
      (1 - s) * gsLeftFactor M i j + s * (1 : Matrix (Fin r) (Fin r) ℝ) i j := rfl

theorem gsLeftInterp_blockTriangular (M : Matrix (Fin r) (Fin r) ℝ) (s : ℝ) :
    (gsLeftInterp M s).BlockTriangular OrderDual.toDual := by
  intro i j hij
  have hij' : i < j := hij
  rw [gsLeftInterp_apply, gsLeftFactor_eq_zero_of_lt M hij',
    Matrix.one_apply_ne (ne_of_lt hij')]
  ring

theorem gsLeftInterp_diag_pos {M : Matrix (Fin r) (Fin r) ℝ} (hdet : M.det ≠ 0)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (i : Fin r) :
    0 < gsLeftInterp M s i i := by
  have hL : 0 < gsLeftFactor M i i := gsLeftFactor_diag_pos hdet i
  rw [gsLeftInterp_apply, Matrix.one_apply_eq, mul_one]
  rcases eq_or_lt_of_le hs1 with rfl | hlt
  · simp
  · have h1s : 0 < 1 - s := by linarith
    have : 0 < (1 - s) * gsLeftFactor M i i := mul_pos h1s hL
    linarith

/-- The contraction of the triangular factor never degenerates. -/
theorem det_gsLeftInterp_pos {M : Matrix (Fin r) (Fin r) ℝ} (hdet : M.det ≠ 0)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 < (gsLeftInterp M s).det := by
  rw [Matrix.det_of_lowerTriangular _ (gsLeftInterp_blockTriangular M s)]
  exact Finset.prod_pos fun i _ => gsLeftInterp_diag_pos hdet hs0 hs1 i


/-! ## The additivity law -/

/-- Pointwise left multiplication of a matrix loop by an `SO(r)` loop. -/
def soMatrixLeftMul (C : C(I, SOGroup r))
    (M : C(I, Matrix (Fin r) (Fin r) ℝ)) :
    C(I, Matrix (Fin r) (Fin r) ℝ) where
  toFun t := ((C t : SOGroup r) : Matrix (Fin r) (Fin r) ℝ) * M t
  continuous_toFun :=
    (continuous_SOGroup_val.comp C.continuous).matrix_mul M.continuous

@[simp] theorem soMatrixLeftMul_apply (C : C(I, SOGroup r))
    (M : C(I, Matrix (Fin r) (Fin r) ℝ)) (t : I) :
    soMatrixLeftMul C M t =
      ((C t : SOGroup r) : Matrix (Fin r) (Fin r) ℝ) * M t := rfl

theorem det_soMatrixLeftMul (C : C(I, SOGroup r))
    (M : C(I, Matrix (Fin r) (Fin r) ℝ)) (t : I) :
    (soMatrixLeftMul C M t).det = (M t).det := by
  rw [soMatrixLeftMul_apply, Matrix.det_mul,
    (Matrix.mem_specialOrthogonalGroup_iff.mp (C t).property).2, one_mul]

theorem det_soMatrixLeftMul_pos (C : C(I, SOGroup r))
    (M : C(I, Matrix (Fin r) (Fin r) ℝ)) (hdet : ∀ t, 0 < (M t).det) (t : I) :
    0 < (soMatrixLeftMul C M t).det := by
  rw [det_soMatrixLeftMul]
  exact hdet t

theorem soMatrixLeftMul_closed (C : C(I, SOGroup r))
    (M : C(I, Matrix (Fin r) (Fin r) ℝ)) (hC : C 0 = C 1) (hM : M 0 = M 1) :
    soMatrixLeftMul C M 0 = soMatrixLeftMul C M 1 := by
  change ((C 0 : SOGroup r) : Matrix (Fin r) (Fin r) ℝ) * M 0 =
    ((C 1 : SOGroup r) : Matrix (Fin r) (Fin r) ℝ) * M 1
  rw [hC, hM]

/-- Contracting the triangular factor turns the gauged frame loop into the
literal product of the gauge loop with the Gram--Schmidt frame loop. -/
def gsLeftGaugeHomotopy (C : C(I, SOGroup r))
    (M : C(I, Matrix (Fin r) (Fin r) ℝ)) (hdet : ∀ t, 0 < (M t).det) :
    ContinuousMap.Homotopy (soMatrixLeftMul C M)
      (SOGroupMatrixMap (C * positiveMatrixSOMap M hdet)) where
  toFun q := ((C q.2 : SOGroup r) : Matrix (Fin r) (Fin r) ℝ) *
    (gsLeftInterp (M q.2) ((q.1 : ℝ)) *
      ((positiveMatrixSOMap M hdet q.2 : SOGroup r) :
        Matrix (Fin r) (Fin r) ℝ))
  continuous_toFun := by
    have hRcont : Continuous fun t : I =>
        ((positiveMatrixSOMap M hdet t : SOGroup r) :
          Matrix (Fin r) (Fin r) ℝ) :=
      continuous_SOGroup_val.comp (positiveMatrixSOMap M hdet).continuous
    have hLcont : Continuous fun t : I => gsLeftFactor (M t) :=
      M.continuous.matrix_mul hRcont.matrix_transpose
    have hs : Continuous fun q : I × I => ((q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hIcont : Continuous fun q : I × I =>
        gsLeftInterp (M q.2) ((q.1 : ℝ)) :=
      ((continuous_const.sub hs).smul (hLcont.comp continuous_snd)).add
        (hs.smul continuous_const)
    exact (continuous_SOGroup_val.comp (C.continuous.comp continuous_snd)).matrix_mul
      (hIcont.matrix_mul (hRcont.comp continuous_snd))
  map_zero_left t := by
    change ((C t : SOGroup r) : Matrix (Fin r) (Fin r) ℝ) *
        (gsLeftInterp (M t) (((0 : I) : ℝ)) *
          ((matrixGramSchmidtSO (M t) (hdet t) : SOGroup r) :
            Matrix (Fin r) (Fin r) ℝ)) = _
    rw [show (((0 : I) : ℝ)) = 0 from rfl, gsLeftInterp_zero,
      gsLeftFactor_mul_matrixGramSchmidtSO (M t) (hdet t)]
    rfl
  map_one_left t := by
    change ((C t : SOGroup r) : Matrix (Fin r) (Fin r) ℝ) *
        (gsLeftInterp (M t) (((1 : I) : ℝ)) *
          ((matrixGramSchmidtSO (M t) (hdet t) : SOGroup r) :
            Matrix (Fin r) (Fin r) ℝ)) = _
    rw [show (((1 : I) : ℝ)) = 1 from rfl, gsLeftInterp_one, Matrix.one_mul]
    rfl

theorem gsLeftGaugeHomotopy_det_pos (C : C(I, SOGroup r))
    (M : C(I, Matrix (Fin r) (Fin r) ℝ)) (hdet : ∀ t, 0 < (M t).det)
    (q : I × I) : 0 < ((gsLeftGaugeHomotopy C M hdet) q).det := by
  change 0 < (((C q.2 : SOGroup r) : Matrix (Fin r) (Fin r) ℝ) *
    (gsLeftInterp (M q.2) ((q.1 : ℝ)) *
      ((positiveMatrixSOMap M hdet q.2 : SOGroup r) :
        Matrix (Fin r) (Fin r) ℝ))).det
  rw [Matrix.det_mul, Matrix.det_mul,
    (Matrix.mem_specialOrthogonalGroup_iff.mp (C q.2).property).2,
    (Matrix.mem_specialOrthogonalGroup_iff.mp
      (positiveMatrixSOMap M hdet q.2).property).2,
    one_mul, mul_one]
  exact det_gsLeftInterp_pos (ne_of_gt (hdet q.2))
    (unitInterval.nonneg q.1) (unitInterval.le_one q.1)

theorem gsLeftGaugeHomotopy_closed (C : C(I, SOGroup r))
    (M : C(I, Matrix (Fin r) (Fin r) ℝ)) (hdet : ∀ t, 0 < (M t).det)
    (hC : C 0 = C 1) (hM : M 0 = M 1) (s : I) :
    (gsLeftGaugeHomotopy C M hdet) (s, 0) =
      (gsLeftGaugeHomotopy C M hdet) (s, 1) := by
  have hR : positiveMatrixSOMap M hdet 0 = positiveMatrixSOMap M hdet 1 :=
    positiveMatrixSOMap_closed M hdet hM
  change ((C 0 : SOGroup r) : Matrix (Fin r) (Fin r) ℝ) *
      (gsLeftInterp (M 0) ((s : ℝ)) *
        ((positiveMatrixSOMap M hdet 0 : SOGroup r) :
          Matrix (Fin r) (Fin r) ℝ)) =
    ((C 1 : SOGroup r) : Matrix (Fin r) (Fin r) ℝ) *
      (gsLeftInterp (M 1) ((s : ℝ)) *
        ((positiveMatrixSOMap M hdet 1 : SOGroup r) :
          Matrix (Fin r) (Fin r) ℝ))
  rw [hC, hM, hR]

/-- **Left gauge additivity.**  Recombining a positively oriented row-frame
loop by an `SO(r)` loop adds the two stable `ZMod 2` classes. -/
theorem loopClassZ2_matrixGramSchmidtSO_leftMul
    (C : C(I, SOGroup r)) (M : C(I, Matrix (Fin r) (Fin r) ℝ))
    (hdet : ∀ t, 0 < (M t).det) (hC : C 0 = C 1) (hM : M 0 = M 1) :
    loopClassZ2 (positiveMatrixSOMap (soMatrixLeftMul C M)
          (det_soMatrixLeftMul_pos C M hdet))
        (positiveMatrixSOMap_closed _ _ (soMatrixLeftMul_closed C M hC hM)) =
      loopClassZ2 C hC +
        loopClassZ2 (positiveMatrixSOMap M hdet)
          (positiveMatrixSOMap_closed M hdet hM) := by
  have hRclosed : positiveMatrixSOMap M hdet 0 = positiveMatrixSOMap M hdet 1 :=
    positiveMatrixSOMap_closed M hdet hM
  have hprodclosed :
      (C * positiveMatrixSOMap M hdet) 0 = (C * positiveMatrixSOMap M hdet) 1 := by
    change C 0 * positiveMatrixSOMap M hdet 0 =
      C 1 * positiveMatrixSOMap M hdet 1
    rw [hC, hRclosed]
  have hdet₁ : ∀ p : I,
      0 < ((SOGroupMatrixMap (C * positiveMatrixSOMap M hdet)) p).det :=
    fun p => SOGroup_det_pos ((C * positiveMatrixSOMap M hdet) p)
  have hclosed₁ :
      (SOGroupMatrixMap (C * positiveMatrixSOMap M hdet)) 0 =
        (SOGroupMatrixMap (C * positiveMatrixSOMap M hdet)) 1 := by
    change (((C * positiveMatrixSOMap M hdet) 0 : SOGroup r) :
        Matrix (Fin r) (Fin r) ℝ) =
      (((C * positiveMatrixSOMap M hdet) 1 : SOGroup r) :
        Matrix (Fin r) (Fin r) ℝ)
    rw [hprodclosed]
  have step1 := loopClassZ2_positiveMatrixHomotopy_congr
    (gsLeftGaugeHomotopy C M hdet)
    (det_soMatrixLeftMul_pos C M hdet) hdet₁
    (gsLeftGaugeHomotopy_det_pos C M hdet)
    (soMatrixLeftMul_closed C M hC hM) hclosed₁
    (gsLeftGaugeHomotopy_closed C M hdet hC hM)
  rw [step1]
  have h2 : positiveMatrixSOMap
      (SOGroupMatrixMap (C * positiveMatrixSOMap M hdet)) hdet₁ =
      C * positiveMatrixSOMap M hdet :=
    positiveMatrixSOMap_SOGroupMatrixMap (C * positiveMatrixSOMap M hdet)
  rw [loopClassZ2_congr_fun _ hprodclosed h2]
  exact loopClassZ2_mul C (positiveMatrixSOMap M hdet) hC hRclosed hprodclosed

end Submission
