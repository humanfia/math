import Submission.PanelOrders

noncomputable section

namespace Submission.PanelCartan

open LeanEval.Geometry.SchlafliClassification
open Submission.FlagPanels
open Submission.PanelNormals
open Submission.PanelReflections

/-- The Cartan coefficient obtained by evaluating one normalized panel
coroot on another panel normal. -/
noncomputable def panelCartan {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i j : Fin d) : ℝ :=
  panelCoroot P hP hdiamond F i
    (panelNormal P hP hdiamond F j)

@[simp]
theorem panelCartan_apply {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i j : Fin d) :
    panelCartan P hP hdiamond F i j =
      (2 / ‖panelNormal P hP hdiamond F i‖ ^ 2) *
        inner ℝ
          (panelNormal P hP hdiamond F i)
          (panelNormal P hP hdiamond F j) :=
  panelCoroot_apply P hP hdiamond F i
    (panelNormal P hP hdiamond F j)

@[simp]
theorem panelCartan_diagonal {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i : Fin d) :
    panelCartan P hP hdiamond F i i = 2 :=
  panelCoroot_apply_self P hP hdiamond F i

/-- Nonconsecutive simple mirrors have zero Cartan coefficient. -/
theorem panelCartan_eq_zero_of_separated {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i j : Fin d) (hij : i.val + 1 < j.val) :
    panelCartan P hP hdiamond F i j = 0 := by
  rw [panelCartan_apply,
    inner_panelNormals_eq_zero_of_separated
      P hP hdiamond F i j hij, mul_zero]

/-- The symmetric product of opposite Cartan coefficients is the squared
normalized inner product of the two panel normals. -/
theorem panelCartan_mul_swap {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i j : Fin d) :
    panelCartan P hP hdiamond F i j *
        panelCartan P hP hdiamond F j i =
      4 *
          inner ℝ
            (panelNormal P hP hdiamond F i)
            (panelNormal P hP hdiamond F j) ^ 2 /
        (‖panelNormal P hP hdiamond F i‖ ^ 2 *
          ‖panelNormal P hP hdiamond F j‖ ^ 2) := by
  have hni :
      ‖panelNormal P hP hdiamond F i‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2
      (norm_ne_zero_iff.mpr
        (panelNormal_ne_zero P hP hdiamond F i))
  have hnj :
      ‖panelNormal P hP hdiamond F j‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2
      (norm_ne_zero_iff.mpr
        (panelNormal_ne_zero P hP hdiamond F j))
  rw [panelCartan_apply, panelCartan_apply,
    real_inner_comm
      (panelNormal P hP hdiamond F j)
      (panelNormal P hP hdiamond F i)]
  field_simp
  ring

/-- Opposite Cartan coefficients always have nonnegative product. -/
theorem panelCartan_mul_swap_nonneg {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i j : Fin d) :
    0 ≤
      panelCartan P hP hdiamond F i j *
        panelCartan P hP hdiamond F j i := by
  rw [panelCartan_mul_swap]
  positivity

/-- Distinct panel normals are linearly independent, so their normalized
Cartan product is strictly smaller than four. -/
theorem panelCartan_mul_swap_lt_four {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    {i j : Fin d} (hij : i ≠ j) :
    panelCartan P hP hdiamond F i j *
        panelCartan P hP hdiamond F j i <
      4 := by
  let ni := panelNormal P hP hdiamond F i
  let nj := panelNormal P hP hdiamond F j
  have hni : ni ≠ 0 :=
    panelNormal_ne_zero P hP hdiamond F i
  have hnj : nj ≠ 0 :=
    panelNormal_ne_zero P hP hdiamond F j
  have hnotparallel :
      ¬∃ r : ℝ, r ≠ 0 ∧ nj = r • ni := by
    rintro ⟨r, hr, hparallel⟩
    have hji : j = i :=
      (panelNormals_linearIndependent
        P hP hdiamond F).eq_of_smul_apply_eq_smul_apply
          (1 : ℝ) r j i one_ne_zero
          (by simpa [ni, nj] using hparallel)
    exact hij hji.symm
  have habs_ne :
      |inner ℝ ni nj| ≠ ‖ni‖ * ‖nj‖ := by
    intro heq
    have hnormeq :
        ‖inner ℝ ni nj‖ = ‖ni‖ * ‖nj‖ := by
      simpa only [Real.norm_eq_abs] using heq
    exact hnotparallel
      ((norm_inner_eq_norm_iff hni hnj).1 hnormeq)
  have habs_lt :
      |inner ℝ ni nj| < ‖ni‖ * ‖nj‖ :=
    lt_of_le_of_ne
      (abs_real_inner_le_norm ni nj) habs_ne
  have hnorms_nonneg :
      0 ≤ ‖ni‖ * ‖nj‖ :=
    mul_nonneg (norm_nonneg ni) (norm_nonneg nj)
  have hsquares :
      |inner ℝ ni nj| ^ 2 <
        (‖ni‖ * ‖nj‖) ^ 2 :=
    (sq_lt_sq₀ (abs_nonneg _) hnorms_nonneg).2 habs_lt
  have hden :
      0 < (‖ni‖ * ‖nj‖) ^ 2 := by
    positivity
  rw [panelCartan_mul_swap]
  change
    4 * inner ℝ ni nj ^ 2 /
        (‖ni‖ ^ 2 * ‖nj‖ ^ 2) <
      4
  rw [show ‖ni‖ ^ 2 * ‖nj‖ ^ 2 =
      (‖ni‖ * ‖nj‖) ^ 2 by ring, ← sq_abs]
  exact (div_lt_iff₀ hden).2 (by nlinarith)

end Submission.PanelCartan
