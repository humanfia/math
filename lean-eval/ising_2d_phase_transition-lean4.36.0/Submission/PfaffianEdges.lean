import Submission.ExteriorPfaffian

open scoped BigOperators

namespace Submission.PfaffianEdges

open Submission.ExteriorPfaffian

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- The skew matrix supported on one directed edge. -/
def orientedEdgeMatrix (u v : α) (w : ℝ) : Matrix α α ℝ :=
  fun x y =>
    if x = u ∧ y = v then w
    else if x = v ∧ y = u then -w
    else 0

omit [Fintype α] in
theorem reindex_orientedEdgeMatrix {β : Type*} [Fintype β] [LinearOrder β]
    (e : α ≃ β) (u v : α) (w : ℝ) :
    Matrix.reindex e e (orientedEdgeMatrix u v w) =
      orientedEdgeMatrix (e u) (e v) w := by
  funext x y
  have hx (a : α) : e.symm x = a ↔ x = e a := by
    constructor
    · intro h
      calc
        x = e (e.symm x) := (e.apply_symm_apply x).symm
        _ = e a := congrArg e h
    · intro h
      calc
        e.symm x = e.symm (e a) := congrArg e.symm h
        _ = a := e.symm_apply_apply a
  have hy (a : α) : e.symm y = a ↔ y = e a := by
    constructor
    · intro h
      calc
        y = e (e.symm y) := (e.apply_symm_apply y).symm
        _ = e a := congrArg e h
    · intro h
      calc
        e.symm y = e.symm (e a) := congrArg e.symm h
        _ = a := e.symm_apply_apply a
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
    orientedEdgeMatrix, hx, hy]

omit [Fintype α] in
theorem orientedEdgeMatrix_swap {u v : α} (huv : u ≠ v) (w : ℝ)
    (x y : α) :
    orientedEdgeMatrix u v w y x = -orientedEdgeMatrix u v w x y := by
  by_cases hxy : x = u ∧ y = v
  · rcases hxy with ⟨rfl, rfl⟩
    simp [orientedEdgeMatrix, huv, Ne.symm huv]
  · by_cases hyx : x = v ∧ y = u
    · rcases hyx with ⟨rfl, rfl⟩
      simp [orientedEdgeMatrix, huv, Ne.symm huv]
    · have hswap₁ : ¬(y = u ∧ x = v) := by
        rintro ⟨hy, hx⟩
        exact hyx ⟨hx, hy⟩
      have hswap₂ : ¬(y = v ∧ x = u) := by
        rintro ⟨hy, hx⟩
        exact hxy ⟨hx, hy⟩
      simp [orientedEdgeMatrix, hxy, hyx, hswap₁, hswap₂]

theorem skewTwoForm_orientedEdgeMatrix {u v : α} (huv : u ≠ v) (w : ℝ) :
    skewTwoForm (orientedEdgeMatrix u v w) = w • edgeWedge u v := by
  classical
  rw [skewTwoForm]
  simp only [orientedEdgeMatrix]
  have hentry (x y : α) :
      (if x = u ∧ y = v then w • edgeWedge x y
        else if x = v ∧ y = u then -(w • edgeWedge x y) else 0) =
      (if x = u then if y = v then w • edgeWedge x y else 0 else 0) +
        (if x = v then if y = u then -(w • edgeWedge x y) else 0 else 0) := by
    by_cases hxu : x = u <;> by_cases hyv : y = v <;>
      by_cases hxv : x = v <;> by_cases hyu : y = u <;>
      simp [hxu, hyv, hxv, hyu, huv] at *
  have hsum :
      (∑ x : α, ∑ y : α,
        if x = u ∧ y = v then w • edgeWedge x y
        else if x = v ∧ y = u then -(w • edgeWedge x y) else 0) =
      w • edgeWedge u v + -(w • edgeWedge v u) := by
    calc
      _ = ∑ x : α, ∑ y : α,
          ((if x = u then if y = v then w • edgeWedge x y else 0 else 0) +
            (if x = v then if y = u then -(w • edgeWedge x y) else 0 else 0)) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        exact hentry x y
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        simp
  simp only [ite_smul, zero_smul, neg_smul]
  rw [hsum]
  rw [edgeWedge_swap]
  module

omit [LinearOrder α] in
theorem skewTwoForm_sum {ι : Type*} [Fintype ι]
    (A : ι → Matrix α α ℝ) :
    skewTwoForm (∑ i, A i) = ∑ i, skewTwoForm (A i) := by
  classical
  let s : Finset ι := Finset.univ
  change skewTwoForm (∑ i ∈ s, A i) = ∑ i ∈ s, skewTwoForm (A i)
  induction s using Finset.induction_on with
  | empty => simp [skewTwoForm]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [skewTwoForm_add, ih]

end Submission.PfaffianEdges
