import Submission.TerminalExpansion
import Submission.ExteriorCombinatorics

open scoped BigOperators

namespace Submission.TerminalLocalForm

open ExteriorAlgebra
open LeanEval.Analysis.IsingPhaseTransition
open Submission.ExteriorPfaffian Submission.ExteriorCombinatorics
open Submission.PfaffianEdges Submission.TerminalExpansion
open Submission.TerminalMatrix

variable {L : ℕ} [NeZero L]

noncomputable def siteLocalMatrix (p : IsingSite L) :
    Matrix (Terminal L) (Terminal L) ℝ :=
  orientedEdgeMatrix (p, 0) (p, 1) 1 +
    orientedEdgeMatrix (p, 0) (p, 2) 1 +
    orientedEdgeMatrix (p, 0) (p, 3) 1 +
    orientedEdgeMatrix (p, 1) (p, 2) 1 +
    orientedEdgeMatrix (p, 1) (p, 3) 1 +
    orientedEdgeMatrix (p, 2) (p, 3) 1

noncomputable def siteLocalForm (p : IsingSite L) :
    ExteriorAlgebra ℝ (Coordinate (Terminal L)) :=
  edgeWedge (p, 0) (p, 1) + edgeWedge (p, 0) (p, 2) +
    edgeWedge (p, 0) (p, 3) + edgeWedge (p, 1) (p, 2) +
    edgeWedge (p, 1) (p, 3) + edgeWedge (p, 2) (p, 3)

noncomputable def siteTopWedge (p : IsingSite L) :
    ExteriorAlgebra ℝ (Coordinate (Terminal L)) :=
  edgeWedge (p, 0) (p, 1) * edgeWedge (p, 2) (p, 3)

theorem terminalLocalMatrix_eq_sum_siteLocalMatrix :
    terminalLocalMatrix L = ∑ p : IsingSite L, siteLocalMatrix p := by
  classical
  rw [terminalLocalMatrix_eq_sum_edges]
  apply Finset.sum_congr rfl
  intro p _
  ext x y
  simp [Matrix.sum_apply, Fin.sum_univ_six, localPair, siteLocalMatrix]

theorem skewTwoForm_siteLocalMatrix (p : IsingSite L) :
    skewTwoForm (siteLocalMatrix p) = siteLocalForm p := by
  have h01 : (p, (0 : Fin 4)) ≠ (p, (1 : Fin 4)) := by simp
  have h02 : (p, (0 : Fin 4)) ≠ (p, (2 : Fin 4)) := by simp
  have h03 : (p, (0 : Fin 4)) ≠ (p, (3 : Fin 4)) := by simp
  have h12 : (p, (1 : Fin 4)) ≠ (p, (2 : Fin 4)) := by simp
  have h13 : (p, (1 : Fin 4)) ≠ (p, (3 : Fin 4)) := by simp
  have h23 : (p, (2 : Fin 4)) ≠ (p, (3 : Fin 4)) := by simp
  simp only [siteLocalMatrix, skewTwoForm_add]
  rw [skewTwoForm_orientedEdgeMatrix h01,
    skewTwoForm_orientedEdgeMatrix h02,
    skewTwoForm_orientedEdgeMatrix h03,
    skewTwoForm_orientedEdgeMatrix h12,
    skewTwoForm_orientedEdgeMatrix h13,
    skewTwoForm_orientedEdgeMatrix h23]
  simp [siteLocalForm]

theorem skewTwoForm_terminalLocalMatrix :
    skewTwoForm (terminalLocalMatrix L) =
      ∑ p : IsingSite L, siteLocalForm p := by
  rw [terminalLocalMatrix_eq_sum_siteLocalMatrix, skewTwoForm_sum]
  apply Finset.sum_congr rfl
  intro p _
  exact skewTwoForm_siteLocalMatrix p

theorem siteLocalForm_sq (p : IsingSite L) :
    siteLocalForm p ^ 2 = (2 : ℝ) • siteTopWedge p := by
  let a := ExteriorAlgebra.ι ℝ (coordinateBasis (p, (0 : Fin 4)))
  let b := ExteriorAlgebra.ι ℝ (coordinateBasis (p, (1 : Fin 4)))
  let c := ExteriorAlgebra.ι ℝ (coordinateBasis (p, (2 : Fin 4)))
  let d := ExteriorAlgebra.ι ℝ (coordinateBasis (p, (3 : Fin 4)))
  let E := ExteriorAlgebra ℝ (Coordinate (Terminal L))
  have hs (x y : Coordinate (Terminal L)) :
      ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y =
        -(ExteriorAlgebra.ι ℝ y * ExteriorAlgebra.ι ℝ x) := by
    rw [eq_neg_iff_add_eq_zero]
    exact ExteriorAlgebra.ι_add_mul_swap _ _
  have ha0 : a * a = 0 := by
    simp [a]
  have hb0 : b * b = 0 := by
    simp [b]
  have hc0 : c * c = 0 := by
    simp [c]
  have hd0 : d * d = 0 := by
    simp [d]
  have hba0 : b * a = -(a * b) := by
    simpa [a, b] using
      hs (coordinateBasis (p, (1 : Fin 4)))
        (coordinateBasis (p, (0 : Fin 4)))
  have hca0 : c * a = -(a * c) := by
    simpa [a, c] using
      hs (coordinateBasis (p, (2 : Fin 4)))
        (coordinateBasis (p, (0 : Fin 4)))
  have hcb0 : c * b = -(b * c) := by
    simpa [b, c] using
      hs (coordinateBasis (p, (2 : Fin 4)))
        (coordinateBasis (p, (1 : Fin 4)))
  have hda0 : d * a = -(a * d) := by
    simpa [a, d] using
      hs (coordinateBasis (p, (3 : Fin 4)))
        (coordinateBasis (p, (0 : Fin 4)))
  have hdb0 : d * b = -(b * d) := by
    simpa [b, d] using
      hs (coordinateBasis (p, (3 : Fin 4)))
        (coordinateBasis (p, (1 : Fin 4)))
  have hdc0 : d * c = -(c * d) := by
    simpa [c, d] using
      hs (coordinateBasis (p, (3 : Fin 4)))
        (coordinateBasis (p, (2 : Fin 4)))
  have haa (z : E) : a * (a * z) = 0 := by
    calc
      a * (a * z) = (a * a) * z := (mul_assoc _ _ _).symm
      _ = 0 := by rw [ha0, zero_mul]
  have hbb (z : E) : b * (b * z) = 0 := by
    calc
      b * (b * z) = (b * b) * z := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hb0, zero_mul]
  have hcc (z : E) : c * (c * z) = 0 := by
    calc
      c * (c * z) = (c * c) * z := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hc0, zero_mul]
  have hdd (z : E) : d * (d * z) = 0 := by
    calc
      d * (d * z) = (d * d) * z := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hd0, zero_mul]
  have hba (z : E) : b * (a * z) = -(a * (b * z)) := by
    calc
      b * (a * z) = (b * a) * z := (mul_assoc _ _ _).symm
      _ = (-(a * b)) * z := by rw [hba0]
      _ = -(a * (b * z)) := by simp [mul_assoc]
  have hca (z : E) : c * (a * z) = -(a * (c * z)) := by
    calc
      c * (a * z) = (c * a) * z := (mul_assoc _ _ _).symm
      _ = (-(a * c)) * z := by rw [hca0]
      _ = -(a * (c * z)) := by simp [mul_assoc]
  have hcb (z : E) : c * (b * z) = -(b * (c * z)) := by
    calc
      c * (b * z) = (c * b) * z := (mul_assoc _ _ _).symm
      _ = (-(b * c)) * z := by rw [hcb0]
      _ = -(b * (c * z)) := by simp [mul_assoc]
  have hda (z : E) : d * (a * z) = -(a * (d * z)) := by
    calc
      d * (a * z) = (d * a) * z := (mul_assoc _ _ _).symm
      _ = (-(a * d)) * z := by rw [hda0]
      _ = -(a * (d * z)) := by simp [mul_assoc]
  have hdb (z : E) : d * (b * z) = -(b * (d * z)) := by
    calc
      d * (b * z) = (d * b) * z := (mul_assoc _ _ _).symm
      _ = (-(b * d)) * z := by rw [hdb0]
      _ = -(b * (d * z)) := by simp [mul_assoc]
  have hdc (z : E) : d * (c * z) = -(c * (d * z)) := by
    calc
      d * (c * z) = (d * c) * z := (mul_assoc _ _ _).symm
      _ = (-(c * d)) * z := by rw [hdc0]
      _ = -(c * (d * z)) := by simp [mul_assoc]
  have habcb : a * (b * (c * b)) = 0 := by
    rw [hcb0]
    simp [hbb]
  have habdb : a * (b * (d * b)) = 0 := by
    rw [hdb0]
    simp [hbb]
  have hacdb : a * (c * (d * b)) = a * (b * (c * d)) := by
    calc
      a * (c * (d * b)) =
          -(a * (c * (b * d))) := by rw [hdb0]; simp
      _ = -(a * (-(b * (c * d)))) := by rw [hcb d]
      _ = a * (b * (c * d)) := by simp
  have hacdc : a * (c * (d * c)) = 0 := by
    rw [hdc0]
    simp [hcc]
  have hbcdc : b * (c * (d * c)) = 0 := by
    rw [hdc0]
    simp [hcc]
  change (a * b + a * c + a * d + b * c + b * d + c * d) ^ 2 =
    (2 : ℝ) • ((a * b) * (c * d))
  have htwo (x : E) : (2 : ℝ) • x = x + x := by
    module
  rw [htwo]
  noncomm_ring [haa, hbb, hcc, hdd, hba, hca, hcb, hda, hdb, hdc]
  simp only [habcb, habdb, hacdb, hacdc, hbcdc, zero_add, add_zero]
  first
    | exact (two_nsmul _).symm
    | exact (two_zsmul _).symm

theorem siteLocalForm_cube (p : IsingSite L) :
    siteLocalForm p ^ 3 = 0 := by
  rw [pow_succ, siteLocalForm_sq]
  rw [smul_mul_assoc]
  suffices siteTopWedge p * siteLocalForm p = 0 by
    rw [this, smul_zero]
  let a := ExteriorAlgebra.ι ℝ (coordinateBasis (p, (0 : Fin 4)))
  let b := ExteriorAlgebra.ι ℝ (coordinateBasis (p, (1 : Fin 4)))
  let c := ExteriorAlgebra.ι ℝ (coordinateBasis (p, (2 : Fin 4)))
  let d := ExteriorAlgebra.ι ℝ (coordinateBasis (p, (3 : Fin 4)))
  let E := ExteriorAlgebra ℝ (Coordinate (Terminal L))
  have ha0 : a * a = 0 := by
    simp [a]
  have hb0 : b * b = 0 := by
    simp [b]
  have hc0 : c * c = 0 := by
    simp [c]
  have hd0 : d * d = 0 := by
    simp [d]
  have hs (x y : Coordinate (Terminal L)) :
      ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y =
        -(ExteriorAlgebra.ι ℝ y * ExteriorAlgebra.ι ℝ x) := by
    rw [eq_neg_iff_add_eq_zero]
    exact ExteriorAlgebra.ι_add_mul_swap _ _
  have hba0 : b * a = -(a * b) := by
    simpa [a, b] using
      hs (coordinateBasis (p, (1 : Fin 4)))
        (coordinateBasis (p, (0 : Fin 4)))
  have hca0 : c * a = -(a * c) := by
    simpa [a, c] using
      hs (coordinateBasis (p, (2 : Fin 4)))
        (coordinateBasis (p, (0 : Fin 4)))
  have hcb0 : c * b = -(b * c) := by
    simpa [b, c] using
      hs (coordinateBasis (p, (2 : Fin 4)))
        (coordinateBasis (p, (1 : Fin 4)))
  have hda0 : d * a = -(a * d) := by
    simpa [a, d] using
      hs (coordinateBasis (p, (3 : Fin 4)))
        (coordinateBasis (p, (0 : Fin 4)))
  have hdb0 : d * b = -(b * d) := by
    simpa [b, d] using
      hs (coordinateBasis (p, (3 : Fin 4)))
        (coordinateBasis (p, (1 : Fin 4)))
  have hdc0 : d * c = -(c * d) := by
    simpa [c, d] using
      hs (coordinateBasis (p, (3 : Fin 4)))
        (coordinateBasis (p, (2 : Fin 4)))
  have haa (z : E) : a * (a * z) = 0 := by
    calc
      a * (a * z) = (a * a) * z := (mul_assoc _ _ _).symm
      _ = 0 := by rw [ha0, zero_mul]
  have hbb (z : E) : b * (b * z) = 0 := by
    calc
      b * (b * z) = (b * b) * z := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hb0, zero_mul]
  have hcc (z : E) : c * (c * z) = 0 := by
    calc
      c * (c * z) = (c * c) * z := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hc0, zero_mul]
  have hdd (z : E) : d * (d * z) = 0 := by
    calc
      d * (d * z) = (d * d) * z := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hd0, zero_mul]
  have hba (z : E) : b * (a * z) = -(a * (b * z)) := by
    calc
      b * (a * z) = (b * a) * z := (mul_assoc _ _ _).symm
      _ = (-(a * b)) * z := by rw [hba0]
      _ = -(a * (b * z)) := by simp [mul_assoc]
  have hca (z : E) : c * (a * z) = -(a * (c * z)) := by
    calc
      c * (a * z) = (c * a) * z := (mul_assoc _ _ _).symm
      _ = (-(a * c)) * z := by rw [hca0]
      _ = -(a * (c * z)) := by simp [mul_assoc]
  have hcb (z : E) : c * (b * z) = -(b * (c * z)) := by
    calc
      c * (b * z) = (c * b) * z := (mul_assoc _ _ _).symm
      _ = (-(b * c)) * z := by rw [hcb0]
      _ = -(b * (c * z)) := by simp [mul_assoc]
  have hda (z : E) : d * (a * z) = -(a * (d * z)) := by
    calc
      d * (a * z) = (d * a) * z := (mul_assoc _ _ _).symm
      _ = (-(a * d)) * z := by rw [hda0]
      _ = -(a * (d * z)) := by simp [mul_assoc]
  have hdb (z : E) : d * (b * z) = -(b * (d * z)) := by
    calc
      d * (b * z) = (d * b) * z := (mul_assoc _ _ _).symm
      _ = (-(b * d)) * z := by rw [hdb0]
      _ = -(b * (d * z)) := by simp [mul_assoc]
  have hdc (z : E) : d * (c * z) = -(c * (d * z)) := by
    calc
      d * (c * z) = (d * c) * z := (mul_assoc _ _ _).symm
      _ = (-(c * d)) * z := by rw [hdc0]
      _ = -(c * (d * z)) := by simp [mul_assoc]
  change (a * b) * (c * d) *
      (a * b + a * c + a * d + b * c + b * d + c * d) = 0
  noncomm_ring [haa, hbb, hcc, hdd, hba, hca, hcb, hda, hdb, hdc]

end Submission.TerminalLocalForm
