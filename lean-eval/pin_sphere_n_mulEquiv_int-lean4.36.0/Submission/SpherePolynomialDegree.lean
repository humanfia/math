import Submission.SphereDegreeReparam
import Submission.SpherePolynomialGenerator

open scoped ContDiff Topology

noncomputable section

namespace Submission.SpherePolynomialDegree

open Matrix MeasureTheory Set
open Submission.SphereDegreeIntegral
open Submission.SphereDegreeNormalizeFormula
open Submission.SphereDegreeReparam
open Submission.SpherePolynomialGenerator
open Submission.SphereRegularApprox

variable {m : ℕ}

private abbrev coordinateProj (i : Fin (m + 1)) :
    CubeAmbient m →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

/-- The coordinatewise open unit cube. -/
def openCube (m : ℕ) : Set (CubeAmbient m) :=
  {v | ∀ i, 0 < v i ∧ v i < 1}

@[simp]
theorem mem_openCube {v : CubeAmbient m} :
    v ∈ openCube m ↔ ∀ i, 0 < v i ∧ v i < 1 :=
  Iff.rfl

theorem isOpen_openCube : IsOpen (openCube m) := by
  rw [show openCube m =
      ⋂ i, {v : CubeAmbient m | v i ∈ Ioo (0 : ℝ) 1} by
    ext v
    simp [openCube]]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_Ioo.preimage (continuous_apply i)

/-- One factor in the product defining the polynomial generator. -/
def factor (v : CubeAmbient m) (i : Fin (m + 1)) : ℝ :=
  1 - centered v i ^ 2

/-- The product of all factors except the indicated one. -/
def cofactor (v : CubeAmbient m) (i : Fin (m + 1)) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, factor v j

theorem weight_eq_prod_factor (v : CubeAmbient m) :
    weight v = ∏ i, factor v i :=
  rfl

theorem weight_eq_factor_mul_cofactor
    (v : CubeAmbient m) (i : Fin (m + 1)) :
    weight v = factor v i * cofactor v i := by
  rw [weight_eq_prod_factor, cofactor,
    ← Finset.mul_prod_erase (s := Finset.univ)
      (f := factor v) (Finset.mem_univ i)]

theorem hasFDerivAt_centered
    (v : CubeAmbient m) (i : Fin (m + 1)) :
    HasFDerivAt (centered (m := m) · i)
      ((2 : ℝ) • coordinateProj i) v := by
  unfold centered
  simpa only [Pi.smul_apply, smul_eq_mul] using
    ((hasFDerivAt_apply (𝕜 := ℝ) i v).const_mul (2 : ℝ)).sub_const
      (1 : ℝ)

theorem hasFDerivAt_factor
    (v : CubeAmbient m) (i : Fin (m + 1)) :
    HasFDerivAt (factor (m := m) · i)
      ((-4 * centered v i) • coordinateProj i) v := by
  have hc := hasFDerivAt_centered (m := m) v i
  have hsquare := hc.mul hc
  convert! hsquare.const_sub (1 : ℝ) using 1 <;>
    ext w <;> simp [factor, coordinateProj] <;> ring

theorem hasFDerivAt_weight (v : CubeAmbient m) :
    HasFDerivAt (weight (m := m))
      (∑ i,
        cofactor v i •
          ((-4 * centered v i) • coordinateProj i)) v := by
  rw [show weight (m := m) =
      fun w => ∏ i ∈ Finset.univ, factor w i by
    funext w
    simp [weight_eq_prod_factor]]
  simpa only [Finset.mem_univ, true_and, cofactor] using
    (HasFDerivAt.finsetProd
      (u := Finset.univ)
      (g := fun i w => factor w i)
      (g' := fun i =>
        (-4 * centered v i) • coordinateProj i)
      (fun i _ => hasFDerivAt_factor v i))

theorem fderiv_weight_single
    (v : CubeAmbient m) (i : Fin (m + 1)) :
    fderiv ℝ (weight (m := m)) v (Pi.single i 1) =
      -4 * centered v i * cofactor v i := by
  rw [(hasFDerivAt_weight v).fderiv]
  classical
  simp [Pi.single_apply, mul_left_comm, mul_comm]

theorem fderiv_raw_castSucc_single
    (v : CubeAmbient m) (i j : Fin (m + 1)) :
    fderiv ℝ (raw (m := m)) v (Pi.single j 1) i.castSucc =
      (-4 * centered v j * cofactor v j) * centered v i +
        weight v * (if i = j then 2 else 0) := by
  have hraw :
      HasFDerivAt (raw (m := m))
        (fderiv ℝ (raw (m := m)) v) v :=
    (contDiff_raw.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hactual :=
    (PiLp.hasFDerivAt_apply 2 (raw v) i.castSucc).comp v hraw
  have hproduct :=
    (hasFDerivAt_weight v).mul
      (hasFDerivAt_centered v i)
  have hcoordinate :
      HasFDerivAt (fun w => raw (m := m) w i.castSucc)
        (weight v • ((2 : ℝ) • coordinateProj i) +
          centered v i •
            (∑ k,
              cofactor v k •
                ((-4 * centered v k) •
                  coordinateProj k))) v := by
    simpa only [raw_castSucc] using! hproduct
  have heq := hactual.unique hcoordinate
  have happly :=
    DFunLike.congr_fun heq (Pi.single j 1)
  rw [ContinuousLinearMap.comp_apply] at happly
  simpa [fderiv_weight_single, Pi.single_apply, eq_comm, add_comm,
    mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm] using happly

theorem fderiv_raw_last_single
    (v : CubeAmbient m) (j : Fin (m + 1)) :
    fderiv ℝ (raw (m := m)) v (Pi.single j 1)
        (Fin.last (m + 1)) =
      2 * (-4 * centered v j * cofactor v j) := by
  have hraw :
      HasFDerivAt (raw (m := m))
        (fderiv ℝ (raw (m := m)) v) v :=
    (contDiff_raw.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hactual :=
    (PiLp.hasFDerivAt_apply 2 (raw v) (Fin.last (m + 1))).comp v hraw
  have hcoordinate :
      HasFDerivAt
        (fun w => raw (m := m) w (Fin.last (m + 1)))
        ((2 : ℝ) •
          (∑ k,
            cofactor v k •
              ((-4 * centered v k) •
                coordinateProj k))) v := by
    simpa only [raw_last] using!
      ((hasFDerivAt_weight v).const_mul (2 : ℝ)).sub_const (1 : ℝ)
  have heq := hactual.unique hcoordinate
  have happly :=
    DFunLike.congr_fun heq (Pi.single j 1)
  rw [ContinuousLinearMap.comp_apply] at happly
  simpa [fderiv_weight_single, Pi.single_apply, mul_assoc, mul_left_comm,
    mul_comm] using happly

/-- The elementary product bound used to control the radial derivative. -/
theorem one_sub_sum_le_prod_one_sub
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (b : ι → ℝ)
    (hb0 : ∀ i ∈ s, 0 ≤ b i)
    (hb1 : ∀ i ∈ s, b i ≤ 1) :
    1 - ∑ i ∈ s, b i ≤ ∏ i ∈ s, (1 - b i) := by
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      have hba0 : 0 ≤ b a := hb0 a (Finset.mem_insert_self _ _)
      have hba1 : b a ≤ 1 := hb1 a (Finset.mem_insert_self _ _)
      have hsum0 : 0 ≤ ∑ i ∈ s, b i :=
        Finset.sum_nonneg fun i hi =>
          hb0 i (Finset.mem_insert_of_mem hi)
      have hih :
          1 - ∑ i ∈ s, b i ≤ ∏ i ∈ s, (1 - b i) :=
        ih
          (fun i hi => hb0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hb1 i (Finset.mem_insert_of_mem hi))
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hmul :
          0 ≤
            (∏ i ∈ s, (1 - b i) -
                (1 - ∑ i ∈ s, b i)) *
              (1 - b a) :=
        mul_nonneg (sub_nonneg.mpr hih) (sub_nonneg.mpr hba1)
      nlinarith

theorem centered_sq_nonneg
    (v : CubeAmbient m) (i : Fin (m + 1)) :
    0 ≤ centered v i ^ 2 :=
  sq_nonneg _

theorem factor_pos_of_mem_openCube
    {v : CubeAmbient m} (hv : v ∈ openCube m)
    (i : Fin (m + 1)) :
    0 < factor v i := by
  have hvi := (mem_openCube.mp hv) i
  have hlow := hvi.1
  have hupp := hvi.2
  have hc : -1 < centered v i ∧ centered v i < 1 := by
    constructor <;> simp only [centered] <;> linarith
  rw [factor, sub_pos, sq_lt_one_iff_abs_lt_one, abs_lt]
  exact hc

theorem factor_le_one
    (v : CubeAmbient m) (i : Fin (m + 1)) :
    factor v i ≤ 1 := by
  unfold factor
  nlinarith [sq_nonneg (centered v i)]

theorem weight_pos_of_mem_openCube
    {v : CubeAmbient m} (hv : v ∈ openCube m) :
    0 < weight v := by
  rw [weight_eq_prod_factor]
  exact Finset.prod_pos fun i _ => factor_pos_of_mem_openCube hv i

theorem cofactor_nonneg_of_mem_openCube
    {v : CubeAmbient m} (hv : v ∈ openCube m)
    (i : Fin (m + 1)) :
    0 ≤ cofactor v i := by
  exact (Finset.prod_pos fun j _ =>
    factor_pos_of_mem_openCube hv j).le

theorem weight_le_cofactor_of_mem_openCube
    {v : CubeAmbient m} (hv : v ∈ openCube m)
    (i : Fin (m + 1)) :
    weight v ≤ cofactor v i := by
  rw [weight_eq_factor_mul_cofactor v i]
  exact mul_le_of_le_one_left
    (cofactor_nonneg_of_mem_openCube hv i)
    (factor_le_one v i)

theorem one_sub_sum_centered_sq_le_weight_of_mem_openCube
    {v : CubeAmbient m} (hv : v ∈ openCube m) :
    1 - ∑ i, centered v i ^ 2 ≤ weight v := by
  rw [weight_eq_prod_factor]
  exact one_sub_sum_le_prod_one_sub Finset.univ
    (fun i => centered v i ^ 2)
    (fun i _ => sq_nonneg _)
    (fun i _ => by
      have hfactor := factor_pos_of_mem_openCube hv i
      unfold factor at hfactor
      linarith)

/-- The directional derivative of the product weight in a coordinate
direction. -/
def radialDerivative
    (v : CubeAmbient m) (i : Fin (m + 1)) : ℝ :=
  -4 * centered v i * cofactor v i

/-- Subtract a multiple of the radial column from each derivative column. -/
def reducedMatrix (v : CubeAmbient m) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  let A := rawDensityMatrix (raw (m := m)) v
  Matrix.of fun i j =>
    Fin.cases (A i 0)
      (fun k =>
        A i k.succ -
          radialDerivative v k / weight v * A i 0) j

/-- Coefficients of the final column operation. -/
def firstColumnCoefficient
    (v : CubeAmbient m) : Fin (m + 2) → ℝ :=
  Fin.cases 1 fun i => -centered v i / 2

/-- After the final column operation, the first column vanishes in every
horizontal row. -/
def triangularMatrix (v : CubeAmbient m) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  (reducedMatrix v).updateCol 0 fun i =>
    ∑ j, firstColumnCoefficient v j * reducedMatrix v i j

/-- The remaining lower-left entry of the triangularized matrix. -/
def pivot (v : CubeAmbient m) : ℝ :=
  2 * weight v - 1 +
    ∑ i,
      (-centered v i / 2) *
        (radialDerivative v i / weight v)

theorem rawDensity_eq_det_reducedMatrix (v : CubeAmbient m) :
    rawDensity (raw (m := m)) v = (reducedMatrix v).det := by
  rw [rawDensity_eq_det]
  let A := rawDensityMatrix (raw (m := m)) v
  let C := reducedMatrix v
  change A.det = C.det
  rw [← Matrix.det_transpose A, ← Matrix.det_transpose C]
  apply Matrix.det_eq_of_forall_row_eq_smul_add_const
    (Fin.cases 0 fun i => radialDerivative v i / weight v) 0
  · rfl
  · intro i j
    cases i using Fin.cases with
    | zero =>
        simp [A, C, reducedMatrix]
    | succ i =>
        simp only [Matrix.transpose_apply]
        change
          A j i.succ =
            C j i.succ +
              radialDerivative v i / weight v * C j 0
        simp [C, reducedMatrix]
        ring

theorem det_reducedMatrix_eq_det_triangularMatrix
    (v : CubeAmbient m) :
    (reducedMatrix v).det = (triangularMatrix v).det := by
  have h :=
    Matrix.det_updateCol_sum
      (reducedMatrix v) 0 (firstColumnCoefficient v)
  change
    (triangularMatrix v).det =
      firstColumnCoefficient v 0 • (reducedMatrix v).det at h
  simpa [firstColumnCoefficient] using h.symm

@[simp]
theorem reducedMatrix_zero_castSucc
    (v : CubeAmbient m) (i : Fin (m + 1)) :
    reducedMatrix v i.castSucc 0 =
      weight v * centered v i := by
  simp [reducedMatrix, rawDensityMatrix]

@[simp]
theorem reducedMatrix_zero_last (v : CubeAmbient m) :
    reducedMatrix v (Fin.last (m + 1)) 0 =
      2 * weight v - 1 := by
  simp [reducedMatrix, rawDensityMatrix]

theorem reducedMatrix_succ_castSucc
    {v : CubeAmbient m} (hv : weight v ≠ 0)
    (i j : Fin (m + 1)) :
    reducedMatrix v i.castSucc j.succ =
      weight v * (if i = j then 2 else 0) := by
  rw [reducedMatrix]
  simp only [Matrix.of_apply, Fin.cases_succ]
  rw [show
      rawDensityMatrix (raw (m := m)) v i.castSucc j.succ =
        fderiv ℝ (raw (m := m)) v (Pi.single j 1) i.castSucc by
    rfl,
    fderiv_raw_castSucc_single]
  rw [show
      rawDensityMatrix (raw (m := m)) v i.castSucc 0 =
        weight v * centered v i by
    simp [rawDensityMatrix]]
  change
    radialDerivative v j * centered v i +
          weight v * (if i = j then 2 else 0) -
        radialDerivative v j / weight v *
          (weight v * centered v i) =
      weight v * (if i = j then 2 else 0)
  field_simp
  ring

theorem reducedMatrix_succ_last
    {v : CubeAmbient m} (hv : weight v ≠ 0)
    (j : Fin (m + 1)) :
    reducedMatrix v (Fin.last (m + 1)) j.succ =
      radialDerivative v j / weight v := by
  rw [reducedMatrix]
  simp only [Matrix.of_apply, Fin.cases_succ]
  rw [show
      rawDensityMatrix (raw (m := m)) v
          (Fin.last (m + 1)) j.succ =
        fderiv ℝ (raw (m := m)) v (Pi.single j 1)
          (Fin.last (m + 1)) by
    rfl,
    fderiv_raw_last_single]
  rw [show
      rawDensityMatrix (raw (m := m)) v (Fin.last (m + 1)) 0 =
        2 * weight v - 1 by
    simp [rawDensityMatrix]]
  change
    2 * radialDerivative v j -
        radialDerivative v j / weight v *
          (2 * weight v - 1) =
      radialDerivative v j / weight v
  field_simp
  ring

theorem triangularMatrix_zero_castSucc
    {v : CubeAmbient m} (hv : weight v ≠ 0)
    (i : Fin (m + 1)) :
    triangularMatrix v i.castSucc 0 = 0 := by
  rw [triangularMatrix, Matrix.updateCol_self]
  rw [Fin.sum_univ_succ]
  simp only [firstColumnCoefficient, Fin.cases_zero, one_mul,
    Fin.cases_succ]
  rw [Finset.sum_eq_single i]
  · rw [reducedMatrix_zero_castSucc,
      reducedMatrix_succ_castSucc hv]
    simp only [if_true]
    ring
  · intro j _ hji
    rw [reducedMatrix_succ_castSucc hv, if_neg (Ne.symm hji)]
    simp
  · simp

theorem triangularMatrix_zero_last
    {v : CubeAmbient m} (hv : weight v ≠ 0) :
    triangularMatrix v (Fin.last (m + 1)) 0 = pivot v := by
  rw [triangularMatrix, Matrix.updateCol_self, Fin.sum_univ_succ]
  simp only [firstColumnCoefficient, Fin.cases_zero, one_mul,
    Fin.cases_succ, reducedMatrix_zero_last]
  simp_rw [reducedMatrix_succ_last hv]
  rfl

theorem triangularMatrix_succ
    {v : CubeAmbient m}
    (i : Fin (m + 2)) (j : Fin (m + 1)) :
    triangularMatrix v i j.succ = reducedMatrix v i j.succ := by
  rw [triangularMatrix, Matrix.updateCol_ne]
  exact Fin.succ_ne_zero j

theorem triangularMatrix_minor
    {v : CubeAmbient m} (hv : weight v ≠ 0) :
    (triangularMatrix v).submatrix
        (Fin.last (m + 1)).succAbove Fin.succ =
      Matrix.diagonal (fun _ : Fin (m + 1) => 2 * weight v) := by
  ext i j
  rw [Matrix.submatrix_apply, Fin.succAbove_last_apply,
    triangularMatrix_succ,
    reducedMatrix_succ_castSucc hv]
  by_cases hij : i = j
  · subst j
    simp [mul_comm]
  · simp [hij]

theorem det_triangularMatrix
    {v : CubeAmbient m} (hv : weight v ≠ 0) :
    (triangularMatrix v).det =
      (-1 : ℝ) ^ (m + 1) * pivot v *
        (2 * weight v) ^ (m + 1) := by
  rw [Matrix.det_succ_column_zero]
  rw [Finset.sum_eq_single (Fin.last (m + 1))]
  · rw [triangularMatrix_zero_last hv,
      triangularMatrix_minor hv, Matrix.det_diagonal]
    simp [Finset.prod_const]
  · intro i _ hi
    cases i using Fin.lastCases with
    | last =>
        exact (hi rfl).elim
    | cast i =>
        rw [triangularMatrix_zero_castSucc hv]
        simp
  · simp

theorem pivot_pos_of_mem_openCube
    {v : CubeAmbient m} (hv : v ∈ openCube m) :
    0 < pivot v := by
  let w := weight v
  let S := ∑ i, centered v i ^ 2
  let T := ∑ i, centered v i ^ 2 * cofactor v i
  have hw : 0 < w := weight_pos_of_mem_openCube hv
  have hST : w * S ≤ T := by
    dsimp only [S, T]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      (by
        simpa [mul_comm] using
          mul_le_mul_of_nonneg_left
            (weight_le_cofactor_of_mem_openCube hv i)
            (sq_nonneg (centered v i)))
  have hone : 1 ≤ w + S := by
    dsimp only [w, S]
    linarith [one_sub_sum_centered_sq_le_weight_of_mem_openCube hv]
  have hdiv : 2 * S ≤ 2 * T / w := by
    apply (le_div_iff₀ hw).2
    nlinarith
  have hpivot :
      pivot v = 2 * w - 1 + 2 * T / w := by
    unfold pivot radialDerivative
    dsimp only [w, T]
    congr 1
    calc
      ∑ i, (-centered v i / 2) *
          (-4 * centered v i * cofactor v i / weight v) =
          ∑ i, (2 * (centered v i ^ 2 * cofactor v i)) /
            weight v := by
        apply Finset.sum_congr rfl
        intro i _
        field_simp
        ring
      _ = (∑ i, 2 * (centered v i ^ 2 * cofactor v i)) /
          weight v := by
        rw [Finset.sum_div]
      _ = 2 * (∑ i, centered v i ^ 2 * cofactor v i) /
          weight v := by
        rw [Finset.mul_sum]
  rw [hpivot]
  nlinarith

theorem signed_rawDensity_pos_of_mem_openCube
    {v : CubeAmbient m} (hv : v ∈ openCube m) :
    0 <
      (-1 : ℝ) ^ (m + 1) *
        rawDensity (raw (m := m)) v := by
  have hw : 0 < weight v := weight_pos_of_mem_openCube hv
  rw [rawDensity_eq_det_reducedMatrix,
    det_reducedMatrix_eq_det_triangularMatrix,
    det_triangularMatrix hw.ne']
  have hpivot := pivot_pos_of_mem_openCube hv
  have hpower : 0 < (2 * weight v) ^ (m + 1) :=
    pow_pos (mul_pos (by norm_num) hw) _
  have hsign :
      (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  have hpositive :
      0 <
        (((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1)) *
          pivot v) * (2 * weight v) ^ (m + 1) := by
    rw [hsign, one_mul]
    exact mul_pos hpivot hpower
  convert hpositive using 1
  all_goals ring

theorem signed_mapDensity_polynomialMap_pos_of_mem_openCube
    {v : CubeAmbient m} (hv : v ∈ openCube m) :
    0 <
      (-1 : ℝ) ^ (m + 1) *
        mapDensity
          (fun w => (polynomialMap (m := m) w : Target m)) v := by
  change
    0 <
      (-1 : ℝ) ^ (m + 1) *
        mapDensity
          (fun w => NormedSpace.normalize (raw (m := m) w)) v
  rw [mapDensity_normalize_eq raw contDiff_raw raw_ne_zero]
  have hfactor :
      0 < ‖raw (m := m) v‖⁻¹ ^ (m + 2) :=
    pow_pos (inv_pos.mpr (norm_pos_iff.mpr (raw_ne_zero v))) _
  have hraw := signed_rawDensity_pos_of_mem_openCube hv
  nlinarith [mul_pos hfactor hraw]

/-- The scalar derivative of one coordinate of the smooth collar. -/
def collarSlope (v : CubeAmbient m) (i : Fin (m + 1)) : ℝ :=
  2 * deriv Real.smoothTransition (2 * v i - 1 / 2)

/-- The diagonal derivative of the coordinatewise collar map. -/
def collarFDeriv (v : CubeAmbient m) :
    CubeAmbient m →L[ℝ] CubeAmbient m :=
  ContinuousLinearMap.pi fun i =>
    collarSlope v i • coordinateProj i

theorem hasFDerivAt_collarCoordinate
    (v : CubeAmbient m) (i : Fin (m + 1)) :
    HasFDerivAt
      (fun w : CubeAmbient m =>
        Real.smoothTransition (2 * w i - 1 / 2))
      (collarSlope v i • coordinateProj i) v := by
  let x : ℝ := 2 * v i - 1 / 2
  have hs :
      HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition x) x :=
    (((Real.smoothTransition.contDiff (n := 1)).differentiable_one x)
      |>.hasDerivAt)
  have hi :
      HasFDerivAt (fun w : CubeAmbient m => 2 * w i - 1 / 2)
        ((2 : ℝ) • coordinateProj i) v := by
    simpa only [Pi.smul_apply, smul_eq_mul] using
      ((hasFDerivAt_apply (𝕜 := ℝ) i v).const_mul (2 : ℝ)).sub_const
        (1 / 2 : ℝ)
  refine (hs.hasFDerivAt.comp v hi).congr_fderiv ?_
  ext w
  simp [collarSlope, x, coordinateProj]
  ring

theorem hasFDerivAt_collarCoordinates (v : CubeAmbient m) :
    HasFDerivAt (collarCoordinates (m := m)) (collarFDeriv v) v := by
  apply hasFDerivAt_pi'.2
  intro i
  have hi := hasFDerivAt_collarCoordinate (m := m) v i
  have hderiv :
      collarSlope v i • coordinateProj i =
        (coordinateProj i).comp (collarFDeriv v) := by
    ext w
    simp [collarFDeriv, coordinateProj]
  simpa only [collarCoordinates] using!
    hi.congr_fderiv hderiv

theorem collarFDeriv_toLinearMap (v : CubeAmbient m) :
    (collarFDeriv v : CubeAmbient m →ₗ[ℝ] CubeAmbient m) =
      (Matrix.diagonal (collarSlope v)).toLin' := by
  ext w i
  simp [collarFDeriv, Matrix.toLin'_apply,
    Matrix.mulVec_diagonal]

theorem det_fderiv_collarCoordinates (v : CubeAmbient m) :
    (fderiv ℝ (collarCoordinates (m := m)) v).det =
      ∏ i, collarSlope v i := by
  rw [(hasFDerivAt_collarCoordinates v).fderiv]
  change
    LinearMap.det
        (collarFDeriv v : CubeAmbient m →ₗ[ℝ] CubeAmbient m) =
      ∏ i, collarSlope v i
  rw [collarFDeriv_toLinearMap, LinearMap.det_toLin',
    Matrix.det_diagonal]

theorem collarSlope_nonneg
    (v : CubeAmbient m) (i : Fin (m + 1)) :
    0 ≤ collarSlope v i := by
  exact mul_nonneg (by norm_num)
    Real.smoothTransition.monotone.deriv_nonneg

theorem collarSlope_eq_zero_of_lt_one_quarter
    {v : CubeAmbient m} {i : Fin (m + 1)}
    (hi : v i < 1 / 4) :
    collarSlope v i = 0 := by
  let x : ℝ := 2 * v i - 1 / 2
  have hx : x < 0 := by
    dsimp only [x]
    linarith
  have heq :
      Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [gt_mem_nhds hx] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  have hderiv : deriv Real.smoothTransition x = 0 := by
    rw [heq.deriv_eq]
    simp
  rw [collarSlope, show 2 * v i - 1 / 2 = x by rfl, hderiv,
    mul_zero]

theorem collarSlope_eq_zero_of_three_quarters_lt
    {v : CubeAmbient m} {i : Fin (m + 1)}
    (hi : 3 / 4 < v i) :
    collarSlope v i = 0 := by
  let x : ℝ := 2 * v i - 1 / 2
  have hx : 1 < x := by
    dsimp only [x]
    linarith
  have heq :
      Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  have hderiv : deriv Real.smoothTransition x = 0 := by
    rw [heq.deriv_eq]
    simp
  rw [collarSlope, show 2 * v i - 1 / 2 = x by rfl, hderiv,
    mul_zero]

theorem mapDensity_collaredMap (v : CubeAmbient m) :
    mapDensity (collaredMap (m := m)) v =
      (fderiv ℝ (collarCoordinates (m := m)) v).det *
        mapDensity
          (fun w => (polynomialMap (m := m) w : Target m))
          (collarCoordinates v) := by
  change
    mapDensity
        (fun x =>
          (polynomialMap (m := m) (collarCoordinates x) : Target m)) v =
      _
  simpa only [Function.comp_def] using
    (mapDensity_comp
      (fun w => (polynomialMap (m := m) w : Target m))
      (collarCoordinates (m := m)) v
      (contDiff_polynomialMap_coe.differentiable
        (by simp) |>.differentiableAt)
      (contDiff_collarCoordinates.differentiable
        (by simp) |>.differentiableAt))

theorem ae_avoid_collar_breaks :
    ∀ᵐ v : CubeAmbient m,
      ∀ i, v i ≠ 1 / 4 ∧ v i ≠ 3 / 4 := by
  rw [MeasureTheory.volume_pi]
  apply ae_all_iff.2
  intro i
  exact
    (Measure.ae_eval_ne
      (fun _ : Fin (m + 1) => (volume : Measure ℝ)) i (1 / 4)).and
    (Measure.ae_eval_ne
      (fun _ : Fin (m + 1) => (volume : Measure ℝ)) i (3 / 4))

theorem signed_mapDensity_collaredMap_nonneg_ae :
    0 ≤ᵐ[volume.restrict (unitCube m)]
      fun v =>
        (-1 : ℝ) ^ (m + 1) *
          mapDensity (collaredMap (m := m)) v := by
  apply ae_restrict_of_ae
  filter_upwards [ae_avoid_collar_breaks (m := m)] with v hbreak
  by_cases hcentral :
      ∀ i, 1 / 4 < v i ∧ v i < 3 / 4
  · have himage :
        collarCoordinates v ∈ openCube m := by
      apply mem_openCube.mpr
      intro i
      constructor
      · exact Real.smoothTransition.pos_of_pos (by
          linarith [(hcentral i).1])
      · exact Real.smoothTransition.lt_one_of_lt_one (by
          linarith [(hcentral i).2])
    have hpolynomial :=
      signed_mapDensity_polynomialMap_pos_of_mem_openCube himage
    have hdet :
        0 ≤ (fderiv ℝ (collarCoordinates (m := m)) v).det := by
      rw [det_fderiv_collarCoordinates]
      exact Finset.prod_nonneg fun i _ => collarSlope_nonneg v i
    rw [mapDensity_collaredMap]
    calc
      0 ≤ (fderiv ℝ (collarCoordinates (m := m)) v).det *
          ((-1 : ℝ) ^ (m + 1) *
            mapDensity
              (fun w => (polynomialMap (m := m) w : Target m))
              (collarCoordinates v)) :=
        mul_nonneg hdet hpolynomial.le
      _ = (-1 : ℝ) ^ (m + 1) *
          ((fderiv ℝ (collarCoordinates (m := m)) v).det *
            mapDensity
              (fun w => (polynomialMap (m := m) w : Target m))
              (collarCoordinates v)) := by
        ring
  · obtain ⟨i, hi⟩ := not_forall.mp hcentral
    have hi' : v i < 1 / 4 ∨ 3 / 4 < v i := by
      rcases not_and_or.mp hi with hi | hi
      · exact Or.inl (lt_of_le_of_ne (not_lt.mp hi)
          (hbreak i).1)
      · exact Or.inr (lt_of_le_of_ne (not_lt.mp hi)
          (Ne.symm (hbreak i).2))
    have hslope : collarSlope v i = 0 :=
      hi'.elim collarSlope_eq_zero_of_lt_one_quarter
        collarSlope_eq_zero_of_three_quarters_lt
    have hdet :
        (fderiv ℝ (collarCoordinates (m := m)) v).det = 0 := by
      rw [det_fderiv_collarCoordinates]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hslope
    rw [mapDensity_collaredMap, hdet, zero_mul, mul_zero]
    exact le_rfl

theorem exists_signed_mapDensity_collaredMap_pos :
    ∃ v ∈ openCube m,
      0 <
        (-1 : ℝ) ^ (m + 1) *
          mapDensity (collaredMap (m := m)) v := by
  have hmvt :=
    exists_deriv_eq_slope
      (f := Real.smoothTransition) (a := (0 : ℝ)) (b := 1)
      (by norm_num)
      Real.smoothTransition.continuous.continuousOn
      ((Real.smoothTransition.contDiff (n := 1)).differentiable_one
        |>.differentiableOn)
  obtain ⟨c, hc, hcderiv⟩ := hmvt
  have hcderiv' : deriv Real.smoothTransition c = 1 := by
    simpa using hcderiv
  let v : CubeAmbient m := fun _ => (c + 1 / 2) / 2
  have hv : v ∈ openCube m := by
    apply mem_openCube.mpr
    intro i
    constructor <;> dsimp only [v] <;> linarith [hc.1, hc.2]
  have hcollar :
      collarCoordinates v ∈ openCube m := by
    apply mem_openCube.mpr
    intro i
    constructor
    ·
      change
        0 <
          Real.smoothTransition
            (2 * ((c + 1 / 2) / 2) - 1 / 2)
      apply Real.smoothTransition.pos_of_pos
      linarith [hc.1]
    ·
      change
        Real.smoothTransition
            (2 * ((c + 1 / 2) / 2) - 1 / 2) < 1
      apply Real.smoothTransition.lt_one_of_lt_one
      linarith [hc.2]
  have hdet :
      0 < (fderiv ℝ (collarCoordinates (m := m)) v).det := by
    rw [det_fderiv_collarCoordinates]
    have hslope : ∀ i : Fin (m + 1), collarSlope v i = 2 := by
      intro i
      rw [collarSlope]
      have harg : 2 * v i - 1 / 2 = c := by
        dsimp only [v]
        ring
      rw [harg, hcderiv']
      norm_num
    simp_rw [hslope]
    positivity
  have hpolynomial :=
    signed_mapDensity_polynomialMap_pos_of_mem_openCube hcollar
  refine ⟨v, hv, ?_⟩
  rw [mapDensity_collaredMap]
  nlinarith [mul_pos hdet hpolynomial]

theorem signed_mapDegree_collaredMap_pos :
    0 <
      (-1 : ℝ) ^ (m + 1) *
        mapDegree (collaredMap (m := m)) := by
  let f : CubeAmbient m → ℝ := fun v =>
    (-1 : ℝ) ^ (m + 1) *
      mapDensity (collaredMap (m := m)) v
  have hfcont : Continuous f :=
    continuous_const.mul
      (continuous_mapDensity contDiff_collaredMap)
  have hfint : IntegrableOn f (unitCube m) :=
    hfcont.continuousOn.integrableOn_compact isCompact_Icc
  have hposPoint := exists_signed_mapDensity_collaredMap_pos (m := m)
  obtain ⟨v, hv, hvpos⟩ := hposPoint
  have hsupport :
      0 < volume (Function.support f ∩ unitCube m) := by
    apply Measure.measure_pos_of_nonempty_interior
    refine ⟨v, mem_interior_iff_mem_nhds.2 ?_⟩
    filter_upwards [
      (isOpen_lt (continuous_const (y := (0 : ℝ))) hfcont).mem_nhds
        (by rw [Set.mem_setOf_eq]; exact hvpos),
      isOpen_openCube.mem_nhds hv] with w hwpos hwcube
    exact
      ⟨ne_of_gt hwpos,
        ⟨fun i => (mem_openCube.mp hwcube i).1.le,
          fun i => (mem_openCube.mp hwcube i).2.le⟩⟩
  have hintegral :
      0 < ∫ v in unitCube m, f v :=
    (setIntegral_pos_iff_support_of_nonneg_ae
      signed_mapDensity_collaredMap_nonneg_ae hfint).2 hsupport
  change
    0 <
      ∫ v in unitCube m,
        (-1 : ℝ) ^ (m + 1) *
          mapDensity (collaredMap (m := m)) v at hintegral
  rw [MeasureTheory.integral_const_mul] at hintegral
  exact hintegral

theorem mapDegree_collaredMap_ne_zero :
    mapDegree (collaredMap (m := m)) ≠ 0 := by
  intro hzero
  have hpos := signed_mapDegree_collaredMap_pos (m := m)
  rw [hzero, mul_zero] at hpos
  exact lt_irrefl 0 hpos

theorem classDegree_canonicalGeneratorClass_ne_zero :
    SphereDegreeInvariant.classDegree
        (SphereGenerator.canonicalGeneratorClass m) ≠ 0 := by
  rw [SpherePolynomialGenerator.classDegree_canonicalGeneratorClass]
  exact mapDegree_collaredMap_ne_zero

end Submission.SpherePolynomialDegree
