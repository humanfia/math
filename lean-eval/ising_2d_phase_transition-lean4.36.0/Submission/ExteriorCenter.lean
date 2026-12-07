import Submission.ExteriorCombinatorics

namespace Submission.ExteriorCenter

open ExteriorAlgebra
open Submission.ExteriorPfaffian

variable {α : Type*} [Fintype α] [LinearOrder α]

abbrev CentralExterior (α : Type*) [Fintype α] [LinearOrder α] :=
  Subalgebra.center ℝ (ExteriorAlgebra ℝ (Coordinate α))

omit [LinearOrder α] in
theorem edgeWedge_comm_all (i j : α)
    (z : ExteriorAlgebra ℝ (Coordinate α)) :
    z * edgeWedge i j = edgeWedge i j * z := by
  let ei := ExteriorAlgebra.ι ℝ (coordinateBasis i)
  let ej := ExteriorAlgebra.ι ℝ (coordinateBasis j)
  change z * (ei * ej) = (ei * ej) * z
  induction z using ExteriorAlgebra.induction with
  | algebraMap r =>
      exact Algebra.commutes r (ei * ej)
  | ι x =>
      have hxi : ExteriorAlgebra.ι ℝ x * ei =
          -(ei * ExteriorAlgebra.ι ℝ x) := by
        rw [eq_neg_iff_add_eq_zero]
        exact ExteriorAlgebra.ι_add_mul_swap _ _
      have hxj : ExteriorAlgebra.ι ℝ x * ej =
          -(ej * ExteriorAlgebra.ι ℝ x) := by
        rw [eq_neg_iff_add_eq_zero]
        exact ExteriorAlgebra.ι_add_mul_swap _ _
      calc
        ExteriorAlgebra.ι ℝ x * (ei * ej) =
            (ExteriorAlgebra.ι ℝ x * ei) * ej := (mul_assoc _ _ _).symm
        _ = (-(ei * ExteriorAlgebra.ι ℝ x)) * ej := by rw [hxi]
        _ = -(ei * (ExteriorAlgebra.ι ℝ x * ej)) := by
          simp only [neg_mul, mul_assoc]
        _ = -(ei * (-(ej * ExteriorAlgebra.ι ℝ x))) := by rw [hxj]
        _ = ei * (ej * ExteriorAlgebra.ι ℝ x) := by
          simp only [mul_neg, neg_neg]
        _ = (ei * ej) * ExteriorAlgebra.ι ℝ x := (mul_assoc _ _ _).symm
  | mul a b ha hb =>
      calc
        (a * b) * (ei * ej) = a * (b * (ei * ej)) := mul_assoc _ _ _
        _ = a * ((ei * ej) * b) := by rw [hb]
        _ = (a * (ei * ej)) * b := (mul_assoc _ _ _).symm
        _ = ((ei * ej) * a) * b := by rw [ha]
        _ = (ei * ej) * (a * b) := mul_assoc _ _ _
  | add a b ha hb =>
      simp only [add_mul, mul_add, ha, hb]

noncomputable def centralEdgeWedge (i j : α) : CentralExterior α :=
  ⟨edgeWedge i j, (Subalgebra.mem_center_iff).2 (edgeWedge_comm_all i j)⟩

@[simp]
theorem coe_centralEdgeWedge (i j : α) :
    (centralEdgeWedge i j : ExteriorAlgebra ℝ (Coordinate α)) =
      edgeWedge i j := rfl

@[simp]
theorem centralEdgeWedge_sq (i j : α) :
    centralEdgeWedge i j ^ 2 = 0 := by
  apply Subtype.ext
  exact Submission.ExteriorCombinatorics.vectorWedge_sq
    (coordinateBasis i) (coordinateBasis j)

end Submission.ExteriorCenter
