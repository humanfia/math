-- Adapted from LOT o068/x0161, 64994e8, Submission/Obl/Surgery__framedTorusMomentProduct/VertexRows.lean.
-- Adapted from LOT o012/x0027, 5eaff61, Submission/Obl/Surgery__nonzeroClutchedTetrahedronIntegral/VertexRows.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.Intersections

/-!
# Covectors at the individual tetrahedron vertices

Regrouping the covectors by their incident vertex gives the signed product
of the four vertex Jacobians, with no matrix compatibility assumption.
-/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.VertexRows

open Matrix MeasureTheory Set
open Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronLocalization

noncomputable section

abbrev Local (n : ℕ) := Fin n → ℝ
abbrev Rows (n : ℕ) := Fin n → Local n →L[ℝ] ℝ

def v0 (i : Fin 4) : VertexSlots := .inl (.inl i)
def v1 (i : Fin 4) : VertexSlots := .inl (.inr i)
def v2 (i : Fin 5) : VertexSlots := .inr (.inl i)
def v3 (i : Fin 5) : VertexSlots := .inr (.inr i)

def restriction {n : ℕ} (j : Fin n → VertexSlots) : Total →L[ℝ] Local n :=
  ContinuousLinearMap.pi fun i ↦ EuclideanSpace.proj (vertexColumns (j i))

theorem restrict_vertexChart (z : Total) :
    (vertexChart z).1.1 = restriction v0 z ∧ (vertexChart z).1.2 = restriction v1 z ∧
    (vertexChart z).2.1 = restriction v2 z ∧ (vertexChart z).2.2 = restriction v3 z :=
by
  have h (k : VertexSlots) : (Equiv.piCongrLeft (fun _ : VertexSlots ↦ ℝ) vertexColumns.symm z.ofLp) k = z (vertexColumns k) := by
    simp [Equiv.piCongrLeft_apply_eq_cast]
  exact ⟨funext (fun i ↦ h (v0 i)),funext (fun i ↦ h (v1 i)),
    funext (fun i ↦ h (v2 i)), funext (fun i ↦ h (v3 i))⟩

def localRows (A B : Rows 4) (C D : Rows 5) : VertexSlots → Total →L[ℝ] ℝ
  | .inl (.inl i) => (A i).comp (restriction v0)
  | .inl (.inr i) => (B i).comp (restriction v1)
  | .inr (.inl i) => (C i).comp (restriction v2)
  | .inr (.inr i) => (D i).comp (restriction v3)

def edgeRows (A B : Rows 4) (C D : Rows 5) (e : Fin 6) : Total →L[ℝ] EdgeCoordinates :=
  ContinuousLinearMap.pi fun j ↦ localRows A B C D (incidenceRows.symm (finProdFinEquiv (e,j)))

def rowMatrix {n : ℕ} (A : Rows n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j ↦ A i (Pi.basisFun ℝ (Fin n) j))

private theorem restrict_basis {n : ℕ} (j : Fin n → VertexSlots) (c : VertexSlots) :
    restriction j (EuclideanSpace.basisFun (Fin 18) ℝ (vertexColumns c)) =
      fun i ↦ if j i = c then 1 else 0 := by
  funext i
  change (EuclideanSpace.basisFun (Fin 18) ℝ (vertexColumns c)) (vertexColumns (j i)) = _
  simp [EuclideanSpace.basisFun_apply,PiLp.single_apply,vertexColumns.injective.eq_iff,eq_comm]

theorem edgeRows_blocks (A B : Rows 4) (C D : Rows 5) :
    (incidenceMatrix (edgeRows A B C D)).submatrix incidenceRows vertexColumns =
      vertexBlocks (rowMatrix A) (rowMatrix B) (rowMatrix C) (rowMatrix D) := by
  ext r c
  change localRows A B C D (incidenceRows.symm ((finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18)
    (((finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18).symm (incidenceRows r)).1,
     ((finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18).symm (incidenceRows r)).2)))
      (EuclideanSpace.basisFun (Fin 18) ℝ (vertexColumns c)) = _
  rw [Prod.mk.eta,Equiv.apply_symm_apply,Equiv.symm_apply_apply]
  have hb {n : ℕ} (c : Fin n) : (fun i ↦ if i = c then (1:ℝ) else 0) = Pi.basisFun ℝ (Fin n) c := by
    funext i
    simp [Pi.basisFun_apply,Pi.single_apply,eq_comm]
  rcases r with (r|r)|(r|r) <;> rcases c with (c|c)|(c|c) <;>
    simp only [localRows,ContinuousLinearMap.comp_apply,restrict_basis] <;>
    simp [vertexBlocks,rowMatrix,v0,v1,v2,v3,hb]
  all_goals exact map_zero _

end

end Submission.Obl.Surgery__localizedTetrahedronTori.VertexRows
