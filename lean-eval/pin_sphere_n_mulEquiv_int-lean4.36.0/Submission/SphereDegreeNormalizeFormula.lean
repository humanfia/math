import Submission.SphereDegreeNormalization

open scoped ContDiff

noncomputable section

namespace Submission.SphereDegreeNormalizeFormula

open Matrix
open Submission.SphereDegreeForm
open Submission.SphereDegreeIntegral
open Submission.SphereRegularApprox

variable {m : ℕ}

/-- The determinant formed from a raw map and its coordinate derivatives. -/
def rawDensity
    (R : CubeAmbient m → Target m)
    (v : CubeAmbient m) : ℝ :=
  determinantForm m <|
    Matrix.vecCons (R v) fun i =>
      fderiv ℝ R v (Pi.single i 1)

theorem mapDensity_eq_rawDensity
    (F : CubeAmbient m → Target m)
    (v : CubeAmbient m) :
    mapDensity F v = rawDensity F v :=
  rfl

/-- Matrix form of `rawDensity`, useful for determinant column operations. -/
def rawDensityMatrix
    (R : CubeAmbient m → Target m)
    (v : CubeAmbient m) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i j =>
    (Matrix.vecCons (R v) fun k =>
      fderiv ℝ R v (Pi.single k 1)) j i

theorem rawDensity_eq_det
    (R : CubeAmbient m → Target m)
    (v : CubeAmbient m) :
    rawDensity R v = (rawDensityMatrix R v).det := by
  rw [rawDensity, SphereDegreeForm.determinantForm_apply]
  rfl

/-- Normalizing a nonvanishing smooth raw map multiplies its determinant
density by the positive factor `‖R v‖⁻¹ ^ (m + 2)`. -/
theorem mapDensity_normalize_eq
    (R : CubeAmbient m → Target m)
    (hR : ContDiff ℝ ∞ R)
    (hne : ∀ v, R v ≠ 0)
    (v : CubeAmbient m) :
    mapDensity (fun w => NormedSpace.normalize (R w)) v =
      ‖R v‖⁻¹ ^ (m + 2) * rawDensity R v := by
  let scalar : CubeAmbient m → ℝ := fun w => ‖R w‖⁻¹
  let a : ℝ := scalar v
  have haPos : 0 < a := by
    exact inv_pos.mpr (norm_pos_iff.mpr (hne v))
  have ha : a ≠ 0 := haPos.ne'
  have hscalar : ContDiff ℝ ∞ scalar := by
    dsimp only [scalar]
    exact
      (hR.norm ℝ hne).inv fun w =>
        norm_ne_zero_iff.mpr (hne w)
  have hRdiff : DifferentiableAt ℝ R v :=
    hR.differentiable (by simp) |>.differentiableAt
  have hscalarDiff : DifferentiableAt ℝ scalar v :=
    hscalar.differentiable (by simp) |>.differentiableAt
  let c : Fin (m + 1) → ℝ := fun j =>
    fderiv ℝ scalar v (Pi.single j 1)
  let B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
    rawDensityMatrix R v
  let C : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
    Matrix.of fun i j => a * B i j
  let A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
    rawDensityMatrix (fun w => NormedSpace.normalize (R w)) v
  let d : Fin (m + 2) → ℝ :=
    Fin.cases 0 fun j => c j / a
  have hfderiv :
      fderiv ℝ (fun w => NormedSpace.normalize (R w)) v =
        a • fderiv ℝ R v +
          (fderiv ℝ scalar v).smulRight (R v) := by
    change
      fderiv ℝ (fun w => scalar w • R w) v =
        a • fderiv ℝ R v +
          (fderiv ℝ scalar v).smulRight (R v)
    simpa only [a, scalar] using
      fderiv_fun_smul hscalarDiff hRdiff
  have hA0 : ∀ i, A i 0 = C i 0 := by
    intro i
    change
      NormedSpace.normalize (R v) i =
        a * R v i
    rfl
  have hAsucc :
      ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
        A i j.succ =
          C i j.succ + d j.succ * C i 0 := by
    intro i j
    change
      fderiv ℝ (fun w => NormedSpace.normalize (R w)) v
          (Pi.single j 1) i =
        a * fderiv ℝ R v (Pi.single j 1) i +
          (c j / a) * (a * R v i)
    rw [hfderiv]
    simp only [_root_.add_apply, _root_.smul_apply]
    change
      a * fderiv ℝ R v (Pi.single j 1) i +
          c j * R v i =
        a * fderiv ℝ R v (Pi.single j 1) i +
          (c j / a) * (a * R v i)
    field_simp
  have hd0 : d 0 = 0 := by
    rfl
  have hdetAC : A.det = C.det := by
    rw [← Matrix.det_transpose A, ← Matrix.det_transpose C]
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const d 0 hd0
    intro i j
    cases i using Fin.cases with
    | zero =>
        simpa [hd0] using hA0 j
    | succ i =>
        simpa [Matrix.transpose_apply] using hAsucc j i
  have hdetC :
      C.det = a ^ (m + 2) * B.det := by
    calc
      C.det =
          (Matrix.of fun i j =>
            (fun _ : Fin (m + 2) => a) j * B i j).det := by
        congr 1
      _ = (∏ _ : Fin (m + 2), a) * B.det :=
        Matrix.det_mul_row (fun _ : Fin (m + 2) => a) B
      _ = a ^ (m + 2) * B.det := by
        simp
  rw [mapDensity_eq_rawDensity, rawDensity_eq_det]
  change A.det = ‖R v‖⁻¹ ^ (m + 2) * B.det
  rw [hdetAC, hdetC]

theorem mapDensity_normalize_sign
    (R : CubeAmbient m → Target m)
    (hR : ContDiff ℝ ∞ R)
    (hne : ∀ v, R v ≠ 0)
    (v : CubeAmbient m) :
    0 < mapDensity (fun w => NormedSpace.normalize (R w)) v ↔
      0 < rawDensity R v := by
  rw [mapDensity_normalize_eq R hR hne v]
  exact mul_pos_iff_of_pos_left <|
    pow_pos (inv_pos.mpr (norm_pos_iff.mpr (hne v))) _

end Submission.SphereDegreeNormalizeFormula
