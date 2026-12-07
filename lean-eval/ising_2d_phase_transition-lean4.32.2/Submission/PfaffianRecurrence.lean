import Submission.PfaffianBlock

open scoped BigOperators

namespace Submission.PfaffianRecurrence

open ExteriorAlgebra
open Submission.ExteriorPfaffian Submission.PfaffianBlock

noncomputable def tailMatrix {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j => A (tailIndex m i) (tailIndex m j)

theorem exteriorMap_tail_skewTwoForm {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℝ) :
    ExteriorAlgebra.map (tailCoordinate m) (skewTwoForm B) =
      (1 / 2 : ℝ) • ∑ i : Fin m, ∑ j : Fin m,
        B i j • edgeWedge (tailIndex m i) (tailIndex m j) := by
  classical
  rw [skewTwoForm, map_smul]
  simp_rw [map_sum, map_smul, exteriorMap_tail_edgeWedge]

theorem skewTwoForm_eq_head_add_tail {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (hskew : ∀ r c, A c r = -A r c)
    (hzero : ∀ i : Fin m,
      A 0 (tailIndex m i) = 0 ∧ A 1 (tailIndex m i) = 0) :
    skewTwoForm A =
      A 0 1 • edgeWedge (0 : Fin (m + 2)) 1 +
        ExteriorAlgebra.map (tailCoordinate m) (skewTwoForm (tailMatrix A)) := by
  classical
  have htailZero (i : Fin m) :
      A (tailIndex m i) 0 = 0 ∧ A (tailIndex m i) 1 = 0 := by
    constructor
    · rw [hskew 0 (tailIndex m i), (hzero i).1, neg_zero]
    · rw [hskew 1 (tailIndex m i), (hzero i).2, neg_zero]
  have hzeroZero (i : Fin m) : A 0 (tailIndex m i) = 0 := (hzero i).1
  have hzeroOne (i : Fin m) : A 1 (tailIndex m i) = 0 := (hzero i).2
  have htailZeroZero (i : Fin m) : A (tailIndex m i) 0 = 0 :=
    (htailZero i).1
  have htailZeroOne (i : Fin m) : A (tailIndex m i) 1 = 0 :=
    (htailZero i).2
  rw [skewTwoForm, exteriorMap_tail_skewTwoForm]
  simp_rw [sum_fin_add_two]
  simp_rw [hzeroZero, hzeroOne, htailZeroZero, htailZeroOne]
  simp only [zero_smul, smul_zero, Finset.sum_const_zero, add_zero, zero_add,
    edgeWedge_self, tailMatrix]
  have hhead :
      A 0 1 • edgeWedge (0 : Fin (m + 2)) 1 +
          A 1 0 • edgeWedge (1 : Fin (m + 2)) 0 =
        (2 : ℝ) • (A 0 1 • edgeWedge (0 : Fin (m + 2)) 1) := by
    rw [hskew 0 1, edgeWedge_swap 0 1]
    module
  rw [hhead]
  module

theorem headForm_sq_zero {m : ℕ} (a : ℝ) :
    (a • edgeWedge (0 : Fin (m + 2)) 1) ^ 2 = 0 := by
  rw [pow_two, smul_mul_assoc, mul_smul_comm, smul_smul]
  suffices edgeWedge (0 : Fin (m + 2)) 1 * edgeWedge 0 1 = 0 by
    rw [this, smul_zero]
  simp only [edgeWedge]
  calc
    (ExteriorAlgebra.ι ℝ (coordinateBasis (α := Fin (m + 2)) 0) *
          ExteriorAlgebra.ι ℝ (coordinateBasis (α := Fin (m + 2)) 1)) *
        (ExteriorAlgebra.ι ℝ (coordinateBasis (α := Fin (m + 2)) 0) *
          ExteriorAlgebra.ι ℝ (coordinateBasis (α := Fin (m + 2)) 1)) =
        ExteriorAlgebra.ι ℝ (coordinateBasis (α := Fin (m + 2)) 0) *
          (ExteriorAlgebra.ι ℝ (coordinateBasis (α := Fin (m + 2)) 1) *
            ExteriorAlgebra.ι ℝ (coordinateBasis (α := Fin (m + 2)) 0)) *
          ExteriorAlgebra.ι ℝ (coordinateBasis (α := Fin (m + 2)) 1) := by ac_rfl
    _ = ExteriorAlgebra.ι ℝ (coordinateBasis (α := Fin (m + 2)) 0) *
          (-(ExteriorAlgebra.ι ℝ (coordinateBasis (α := Fin (m + 2)) 0) *
            ExteriorAlgebra.ι ℝ (coordinateBasis (α := Fin (m + 2)) 1))) *
          ExteriorAlgebra.ι ℝ (coordinateBasis (α := Fin (m + 2)) 1) := by
      have hswap :
          ExteriorAlgebra.ι ℝ (coordinateBasis (α := Fin (m + 2)) 1) *
              ExteriorAlgebra.ι ℝ (coordinateBasis (α := Fin (m + 2)) 0) =
            -(ExteriorAlgebra.ι ℝ (coordinateBasis (α := Fin (m + 2)) 0) *
              ExteriorAlgebra.ι ℝ (coordinateBasis (α := Fin (m + 2)) 1)) := by
        rw [eq_neg_iff_add_eq_zero]
        exact ExteriorAlgebra.ι_add_mul_swap _ _
      rw [hswap]
    _ = 0 := by simp [mul_neg, ← mul_assoc]

theorem headForm_comm_tailForm {m : ℕ} (a : ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) :
    Commute (a • edgeWedge (0 : Fin (m + 2)) 1)
      (ExteriorAlgebra.map (tailCoordinate m) (skewTwoForm B)) := by
  classical
  rw [exteriorMap_tail_skewTwoForm]
  have hsum :
      edgeWedge (0 : Fin (m + 2)) 1 *
          (∑ i : Fin m, ∑ j : Fin m,
            B i j • edgeWedge (tailIndex m i) (tailIndex m j)) =
        (∑ i : Fin m, ∑ j : Fin m,
            B i j • edgeWedge (tailIndex m i) (tailIndex m j)) *
          edgeWedge (0 : Fin (m + 2)) 1 := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [smul_mul_assoc, mul_smul_comm]
    rw [edgeWedge_comm]
  change (a • edgeWedge (0 : Fin (m + 2)) 1) *
      ((1 / 2 : ℝ) • ∑ i : Fin m, ∑ j : Fin m,
        B i j • edgeWedge (tailIndex m i) (tailIndex m j)) = _
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [hsum, mul_comm a]

end Submission.PfaffianRecurrence
