import Submission.PanelCartan

noncomputable section

namespace Submission.SchlafliGram

open LeanEval.Geometry.SchlafliClassification
open Submission.FlagInvariants
open Submission.FlagPanels
open Submission.PanelCartan
open Submission.PanelNormals
open Submission.SymmetryInvariants

/-- Cartan products on two consecutive edges of the distinguished string
diagram have sum strictly below four.  This is the three-node principal-minor
inequality, proved directly from the independent panel normals. -/
theorem adjacent_panelCartan_products_add_lt_four {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    {i j k : Fin d}
    (hij : i.val + 1 = j.val)
    (hjk : j.val + 1 = k.val) :
    panelCartan P hP hdiamond F i j *
          panelCartan P hP hdiamond F j i +
        panelCartan P hP hdiamond F j k *
          panelCartan P hP hdiamond F k j <
      4 := by
  let ni := panelNormal P hP hdiamond F i
  let nj := panelNormal P hP hdiamond F j
  let nk := panelNormal P hP hdiamond F k
  let A := ‖ni‖ ^ 2
  let B := inner ℝ ni nj
  let C := ‖nj‖ ^ 2
  let D := inner ℝ nj nk
  let K := ‖nk‖ ^ 2
  have hji : j ≠ i := by
    intro h
    subst j
    omega
  have hjk_ne : j ≠ k := by
    intro h
    subst k
    omega
  have hik_sep : i.val + 1 < k.val := by
    omega
  have hni : ni ≠ 0 :=
    panelNormal_ne_zero P hP hdiamond F i
  have hnj : nj ≠ 0 :=
    panelNormal_ne_zero P hP hdiamond F j
  have hnk : nk ≠ 0 :=
    panelNormal_ne_zero P hP hdiamond F k
  have hA : 0 < A := by
    simp only [A, sq_pos_iff, norm_ne_zero_iff]
    exact hni
  have hC : 0 < C := by
    simp only [C, sq_pos_iff, norm_ne_zero_iff]
    exact hnj
  have hK : 0 < K := by
    simp only [K, sq_pos_iff, norm_ne_zero_iff]
    exact hnk
  have hik : inner ℝ ni nk = 0 := by
    exact inner_panelNormals_eq_zero_of_separated
      P hP hdiamond F i k hik_sep
  let v : E d :=
    (A * K) • nj - (B * K) • ni - (D * A) • nk
  have hv : v ≠ 0 := by
    intro hvzero
    let rj := flagCentroid P F j - vertexCentroid P
    have hri : inner ℝ rj ni = 0 := by
      exact inner_radial_panelNormal_eq_zero
        P hP hdiamond F hji
    have hrk : inner ℝ rj nk = 0 := by
      exact inner_radial_panelNormal_eq_zero
        P hP hdiamond F hjk_ne
    have hrj : inner ℝ rj nj ≠ 0 := by
      exact inner_radial_panelNormal_ne_zero
        P hP hdiamond F j
    have hpair :=
      congrArg (fun w : E d => inner ℝ rj w) hvzero
    simp only [v, inner_sub_right, real_inner_smul_right,
      inner_zero_right, sub_eq_zero] at hpair
    rw [hri, hrk, mul_zero, mul_zero, sub_zero] at hpair
    exact hrj ((mul_eq_zero.mp hpair).resolve_left
      (mul_ne_zero hA.ne' hK.ne'))
  have hvpos : 0 < inner ℝ v v :=
    real_inner_self_pos.mpr hv
  have hki : inner ℝ nk ni = 0 := by
    rw [real_inner_comm, hik]
  have hvformula :
      inner ℝ v v =
        A * K * (A * C * K - B ^ 2 * K - D ^ 2 * A) := by
    simp only [v, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [hik, hki,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    simp only [A, B, C, D, K]
    rw [real_inner_comm nj ni, real_inner_comm nk nj]
    ring
  have hminor :
      0 < A * C * K - B ^ 2 * K - D ^ 2 * A := by
    rw [hvformula] at hvpos
    rcases mul_pos_iff.mp hvpos with hpositive | hnegative
    · exact hpositive.2
    · exact False.elim
        (not_lt_of_ge (mul_nonneg hA.le hK.le) hnegative.1)
  rw [panelCartan_mul_swap, panelCartan_mul_swap]
  change
      4 * B ^ 2 / (A * C) +
        4 * D ^ 2 / (C * K) <
      4
  have hden : 0 < A * C * K := by positivity
  rw [show
      4 * B ^ 2 / (A * C) +
          4 * D ^ 2 / (C * K) =
        4 * (B ^ 2 * K + D ^ 2 * A) /
          (A * C * K) by
      field_simp [hA.ne', hC.ne', hK.ne']]
  rw [div_lt_iff₀ hden]
  nlinarith

end Submission.SchlafliGram
