import Submission.Lib.DiskGraphCalculus.LinkingSpheres
import Submission.Lib.TetrahedronIntegral

/-!
# The local product of incidence forms

Each directed edge carries one covector from its tail and two from its head.
Writing a local three-form in these three normal coordinates turns the
six-fold wedge into an eighteen-row determinant. Grouping these rows by
vertices gives four small determinants with a common orientation sign.
-/

namespace Submission.Lib.TetrahedronLocalization

open Equiv Module Matrix
open Submission.Lib.DiskGraphForms Submission.Lib.DiskGraphCalculus Submission.Lib.TetrahedronIntegral

noncomputable section

/-- Three real normal coordinates for an incidence form on an edge. -/
abbrev EdgeCoordinates := Fin 3 → ℝ

private def productBasis (k : ℕ) : Basis (Fin k × Fin 3) ℝ (Fin k → EdgeCoordinates) :=
  (Pi.basis fun _ : Fin k ↦ Pi.basisFun ℝ (Fin 3)).reindex (Equiv.sigmaEquivProd _ _)

private theorem productBasis_apply {k : ℕ} (s : Fin k × Fin 3) :
    productBasis k s = Pi.single s.1 (Pi.basisFun ℝ (Fin 3) s.2) := by
  rw [productBasis, Basis.reindex_apply, Pi.basis_apply]
  rfl

private theorem productBasis_matrix {k : ℕ} (v : Fin k × Fin 3 → Fin k → EdgeCoordinates) :
    (productBasis k).toMatrix v = Matrix.of (fun r c ↦ v c r.1 r.2) := by
  ext r c
  simp [productBasis, Basis.toMatrix_apply, Pi.basis_repr]

/-- The determinant factor is in edge order, then in the three normal coordinates
within each edge. The factors of `3!` from alternatization have already cancelled. -/
theorem edgeWedge_incidence {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    (β : Fin k → EdgeCoordinates [⋀^Fin 3]→L[ℝ] ℝ)
    (G : Fin k → P →L[ℝ] EdgeCoordinates) (v : Fin k × Fin 3 → P) :
    edgeWedge (fun i ↦ (β i).compContinuousLinearMap (G i)) v =
      (∏ i, β i (Pi.basisFun ℝ (Fin 3))) * (Matrix.of (fun r c : Fin k × Fin 3 ↦
        G r.1 (v c) r.2)).det := by
  let F := ContinuousLinearMap.pi G
  let B (i : Fin k) := (β i).compContinuousLinearMap
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ EdgeCoordinates) i)
  let W := edgeWedge B
  have hW : W (productBasis k) = ∏ i, β i (Pi.basisFun ℝ (Fin 3)) := by
    have h := edgeWedge_productFrame β (fun _ ↦ (Pi.basisFun ℝ (Fin 3)))
    exact (congrArg W (funext productBasis_apply)).trans h
  have hcomp : (fun i ↦ (β i).compContinuousLinearMap (G i)) =
      fun i ↦ (B i).compContinuousLinearMap F := by
    funext i
    ext x
    rfl
  rw [hcomp, edgeWedge_pullback]
  change W.toAlternatingMap (fun c ↦ F (v c)) = _
  rw [W.toAlternatingMap.eq_smul_basis_det (productBasis k)]
  change W (productBasis k) * (productBasis k).det (fun c ↦ F (v c)) = _
  rw [hW, Basis.det_apply, productBasis_matrix]
  rfl

private theorem incidence_of_eq {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin k × Fin 3 → P)
    (β : Fin k → EdgeCoordinates [⋀^Fin 3]→L[ℝ] ℝ) (G : Fin k → P →L[ℝ] EdgeCoordinates)
    (h : ∀ i, η i = (β i).compContinuousLinearMap (G i)) :
    edgeWedge η v = (∏ i, β i (Pi.basisFun ℝ (Fin 3))) *
      (Matrix.of (fun r c : Fin k × Fin 3 ↦ G r.1 (v c) r.2)).det := by
  rw [show η = _ from funext h]
  exact edgeWedge_incidence β G v

/-- Coordinates of adjacent local factors in vertex order: two four-dimensional
fibers followed by two five-dimensional (circle parameter times fiber) pieces. -/
abbrev VertexSlots := (Fin 4 ⊕ Fin 4) ⊕ (Fin 5 ⊕ Fin 5)

private def flatten : VertexSlots ≃ Fin 18 :=
  (finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv

/-- Group the rows in the edge order 01, 02, 03, 12, 13, 23. In each group
of three rows the first belongs to the tail, the other two to the head.
The cycle is 0→1→2→3→0 and both diagonals point towards the larger vertex. -/
private def rows : Perm (Fin 18) :=
  Equiv.ofBijective ![0,3,7,8, 1,2,9,12, 4,5,10,11,15, 6,13,14,16,17] (by decide)

/-- Group the columns of the square chart by vertices, placing base coordinate
zero at vertex two and base coordinate one at vertex three, before their spatial coordinates. -/
private def columns : Perm (Fin 18) :=
  Equiv.ofBijective ![2,3,4,5, 6,7,8,9, 0,10,11,12,13, 1,14,15,16,17] (by decide)

def incidenceRows : VertexSlots ≃ Fin 18 := flatten.trans rows
def vertexColumns : VertexSlots ≃ Fin 18 := flatten.trans columns

def vertexBlocks (A B : Matrix (Fin 4) (Fin 4) ℝ) (C D : Matrix (Fin 5) (Fin 5) ℝ) :
    Matrix VertexSlots VertexSlots ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks A 0 0 B) 0 0 (Matrix.fromBlocks C 0 0 D)

private theorem rows_sign : Perm.sign rows = -1 := by decide
private theorem columns_sign : Perm.sign columns = 1 := by decide

/-- The coefficient of the incidence normal forms is minus the product
of the four vertex determinants in the square chart's fixed orientation. -/
theorem det_of_vertex_blocks (M : Matrix (Fin 18) (Fin 18) ℝ)
    (A B : Matrix (Fin 4) (Fin 4) ℝ) (C D : Matrix (Fin 5) (Fin 5) ℝ)
    (h : M.submatrix incidenceRows vertexColumns = vertexBlocks A B C D) :
    M.det = -(A.det * B.det * (C.det * D.det)) := by
  have he : M.submatrix incidenceRows vertexColumns =
      (((M.submatrix rows id).submatrix id columns).submatrix flatten flatten) := rfl
  have hv := congrArg Matrix.det h
  rw [he, Matrix.det_submatrix_equiv_self, Matrix.det_permute', Matrix.det_permute,
    rows_sign, columns_sign] at hv
  simp only [vertexBlocks, Matrix.det_fromBlocks_zero₂₁] at hv
  norm_num at hv
  linarith

/-- The eighteen rows of the pulled back edge coordinates on the frozen coordinate basis. -/
def incidenceMatrix (G : Fin 6 → Total →L[ℝ] EdgeCoordinates) : Matrix (Fin 18) (Fin 18) ℝ :=
  Matrix.of (fun r c ↦
    let i : Fin 6 × Fin 3 := finProdFinEquiv.symm r
    G i.1 (EuclideanSpace.basisFun (Fin 18) ℝ c) i.2)

theorem density_of_vertex_blocks {φ : ThreeForm PolarChart} {z : Total}
    (β : Fin 6 → EdgeCoordinates [⋀^Fin 3]→L[ℝ] ℝ) (G : Fin 6 → Total →L[ℝ] EdgeCoordinates)
    (hedge : ∀ e, pull (edgeProjection e) (interior φ) z = (β e).compContinuousLinearMap (G e))
    (A B : Matrix (Fin 4) (Fin 4) ℝ) (C D : Matrix (Fin 5) (Fin 5) ℝ)
    (hblocks : (incidenceMatrix G).submatrix incidenceRows vertexColumns = vertexBlocks A B C D) :
    density φ z = -(∏ e, β e (Pi.basisFun ℝ (Fin 3))) * (A.det * B.det * (C.det * D.det)) := by
  have hm : Matrix.of (fun r c : Fin 6 × Fin 3 ↦
      G r.1 (EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv c)) r.2) =
      (incidenceMatrix G).submatrix finProdFinEquiv finProdFinEquiv := by
    ext r c
    simp [incidenceMatrix]
  delta density
  refine (incidence_of_eq (fun e ↦ pull (edgeProjection e) (interior φ) z)
    (fun i ↦ EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv i)) β G hedge).trans ?_
  rw [hm, Matrix.det_submatrix_equiv_self, det_of_vertex_blocks _ _ _ _ _ hblocks, mul_neg, neg_mul]

end

end Submission.Lib.TetrahedronLocalization
