-- Adapted from LOT o068/x0161, 64994e8, Submission/Obl/Surgery__framedTorusMomentProduct/MovingVertices.lean.
-- Adapted from LOT o012/x0027, 5eaff61, Submission/Obl/Surgery__nonzeroClutchedTetrahedronIntegral/MovingVertices.lean.
import Mathlib
import Submission.Obl.Surgery__localizedTetrahedronTori.VertexRows
import Submission.Obl.Surgery__localizedTetrahedronTori.RoundLink.IntrinsicLink

/-!
# The six round Hopf forms in moving vertex coordinates

The two circle angles and the sphere coordinate at each type-I vertex
are functions on its four-dimensional body. Each type-II vertex has one
circle angle and two sphere coordinates on its five-dimensional family.
The corresponding edges give the negative product of four normalized
local vertex densities in the orientation of the frozen integral.
-/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.MovingVertices

open RoundLink VertexRows MeasureTheory Set Matrix
open Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronLocalization

noncomputable section

structure TypeI where
  circle₁ : Local 4 → LinkPlane
  circle₂ : Local 4 → LinkPlane
  sphere : Local 4 → LinkSpace

structure TypeII where
  circle : Local 5 → LinkPlane
  sphere₁ : Local 5 → LinkSpace
  sphere₂ : Local 5 → LinkSpace

structure Four where
  a : TypeI
  b : TypeI
  c : TypeII
  d : TypeII

def TypeI.Regular (A : TypeI) (x : Local 4) : Prop :=
  DifferentiableAt ℝ A.circle₁ x ∧ DifferentiableAt ℝ A.circle₂ x ∧ DifferentiableAt ℝ A.sphere x

def TypeII.Regular (A : TypeII) (x : Local 5) : Prop :=
  DifferentiableAt ℝ A.circle x ∧ DifferentiableAt ℝ A.sphere₁ x ∧ DifferentiableAt ℝ A.sphere₂ x

private def cRow {n : ℕ} (c : Local n → LinkPlane) (x : Local n) : Local n →L[ℝ] ℝ :=
  (circleRow (c x)).comp (fderiv ℝ c x)

private def sRow {n : ℕ} (s : Local n → LinkSpace) (x : Local n) (i : Fin 2) : Local n →L[ℝ] ℝ :=
  (sphereRows (s x) i).comp (fderiv ℝ s x)

def TypeI.rows (A : TypeI) (x : Local 4) : Rows 4 :=
  ![cRow A.circle₁ x,cRow A.circle₂ x,sRow A.sphere x 0,sRow A.sphere x 1]

def TypeII.rows (A : TypeII) (x : Local 5) : Rows 5 :=
  ![cRow A.circle x,sRow A.sphere₁ x 0,sRow A.sphere₁ x 1,sRow A.sphere₂ x 0,sRow A.sphere₂ x 1]

def TypeI.localDensity (A : TypeI) (x : Local 4) : ℝ := (rowMatrix (A.rows x)).det

def TypeII.localDensity (A : TypeII) (x : Local 5) : ℝ := (rowMatrix (A.rows x)).det

def TypeI.precompose (A : TypeI) (f : Local 4 → Local 4) : TypeI :=
  ⟨A.circle₁ ∘ f,A.circle₂ ∘ f,A.sphere ∘ f⟩

def TypeII.precompose (A : TypeII) (f : Local 5 → Local 5) : TypeII :=
  ⟨A.circle ∘ f,A.sphere₁ ∘ f,A.sphere₂ ∘ f⟩

theorem TypeI.precompose_rows (A : TypeI) {f : Local 4 → Local 4} {x : Local 4}
    (ha : A.Regular (f x)) (hf : DifferentiableAt ℝ f x) :
    (A.precompose f).rows x = fun i ↦ (A.rows (f x) i).comp (fderiv ℝ f x) := by
  obtain ⟨h₁,h₂,h₃⟩ := ha
  funext i
  fin_cases i <;> simp [TypeI.rows,TypeI.precompose,cRow,sRow,fderiv_comp x h₁ hf,
    fderiv_comp x h₂ hf,fderiv_comp x h₃ hf,ContinuousLinearMap.comp_assoc]

theorem TypeII.precompose_rows (A : TypeII) {f : Local 5 → Local 5} {x : Local 5}
    (ha : A.Regular (f x)) (hf : DifferentiableAt ℝ f x) :
    (A.precompose f).rows x = fun i ↦ (A.rows (f x) i).comp (fderiv ℝ f x) := by
  obtain ⟨h₁,h₂,h₃⟩ := ha
  funext i
  fin_cases i <;> simp [TypeII.rows,TypeII.precompose,cRow,sRow,fderiv_comp x h₁ hf,
    fderiv_comp x h₂ hf,fderiv_comp x h₃ hf,ContinuousLinearMap.comp_assoc]

private def spinI : Equiv.Perm (Fin 4) := Equiv.ofBijective ![2,3,0,1] (by decide)
private def spinII : Equiv.Perm (Fin 5) := Equiv.ofBijective ![1,2,3,4,0] (by decide)

private theorem row_det_spin {n : ℕ} (a : Rows n) (π : Equiv.Perm (Fin n)) (hπ : Equiv.Perm.sign π = 1) :
    (rowMatrix (a ∘ π)).det = (rowMatrix a).det := by
  change ((rowMatrix a).submatrix π id).det = _
  simp [Matrix.det_permute,hπ]

private def joinPair {n m : ℕ} (c : Local n → LinkPlane) (s : Local m → LinkSpace)
    (L : Total →L[ℝ] Local n) (M : Total →L[ℝ] Local m) (z : Total) : LinkPair := (c (L z),s (M z))

private def joinRows {n m : ℕ} (c : Local n → LinkPlane) (s : Local m → LinkSpace)
    (L : Total →L[ℝ] Local n) (M : Total →L[ℝ] Local m) (z : Total) : Total →L[ℝ] EdgeCoordinates :=
  ContinuousLinearMap.pi ![(cRow c (L z)).comp L,(sRow s (M z) 0).comp M,(sRow s (M z) 1).comp M]

private theorem pull_join {n m : ℕ} (c : Local n → LinkPlane) (s : Local m → LinkSpace)
    (L : Total →L[ℝ] Local n) (M : Total →L[ℝ] Local m) (z : Total)
    (hc : DifferentiableAt ℝ c (L z)) (hs : DifferentiableAt ℝ s (M z)) :
    pull (joinPair c s L M) linkProductForm z = (coordinateDet 3).compContinuousLinearMap (joinRows c s L M z) := by
  let _ : ContinuousSMul ℝ LinkPair := Prod.continuousSMul
  have hd : HasFDerivAt (joinPair c s L M) _ z :=
    ((hc.hasFDerivAt.comp z L.hasFDerivAt).prodMk (hs.hasFDerivAt.comp z M.hasFDerivAt))
  rw [pull,linkProductForm_rows,hd.fderiv]
  ext w
  change coordinateDet 3 _ = coordinateDet 3 _
  congr 1
  funext i j
  fin_cases j <;> rfl

private abbrev L0 := restriction v0
private abbrev L1 := restriction v1
private abbrev L2 := restriction v2
private abbrev L3 := restriction v3

/-- The six actual circle and sphere endpoint maps, in frozen edge order. -/
def Four.edgeMap (V : Four) : Fin 6 → Total → LinkPair :=
  ![joinPair V.a.circle₁ V.b.sphere L0 L1, joinPair V.a.circle₂ V.c.sphere₁ L0 L2,
    joinPair V.d.circle V.a.sphere L3 L0, joinPair V.b.circle₁ V.c.sphere₂ L1 L2,
    joinPair V.b.circle₂ V.d.sphere₁ L1 L3, joinPair V.c.circle V.d.sphere₂ L2 L3]

private def joined (V : Four) (z : Total) : Fin 6 → Total →L[ℝ] EdgeCoordinates :=
  ![joinRows V.a.circle₁ V.b.sphere L0 L1 z, joinRows V.a.circle₂ V.c.sphere₁ L0 L2 z,
    joinRows V.d.circle V.a.sphere L3 L0 z, joinRows V.b.circle₁ V.c.sphere₂ L1 L2 z,
    joinRows V.b.circle₂ V.d.sphere₁ L1 L3 z, joinRows V.c.circle V.d.sphere₂ L2 L3 z]

private def slot : Fin 6 → Fin 3 → VertexSlots :=
  ![![v0 0,v1 0,v1 1], ![v0 1,v2 0,v2 1], ![v3 0,v0 2,v0 3],
    ![v1 2,v2 2,v2 3], ![v1 3,v3 1,v3 2], ![v2 4,v3 3,v3 4]]

private theorem slot_eq (e : Fin 6) (j : Fin 3) : incidenceRows.symm (finProdFinEquiv (e,j)) = slot e j :=
  incidenceRows.symm_apply_eq.mpr ((by decide : ∀ e j, finProdFinEquiv (e,j) = incidenceRows (slot e j)) e j)

private theorem joined_eq (V : Four) (z : Total) :
    edgeRows (V.a.rows (L0 z)) (V.b.rows (L1 z) ∘ spinI)
      (V.c.rows (L2 z) ∘ spinII) (V.d.rows (L3 z)) = joined V z := by
  funext e
  ext w j
  change localRows _ _ _ _ (incidenceRows.symm (finProdFinEquiv (e,j))) w = _
  rw [slot_eq]
  fin_cases e <;> fin_cases j <;> rfl

def Four.Regular (V : Four) (z : Total) : Prop :=
  V.a.Regular (L0 z) ∧ V.b.Regular (L1 z) ∧ V.c.Regular (L2 z) ∧ V.d.Regular (L3 z)

private theorem edge_joined (V : Four) (z : Total) (hr : V.Regular z) (e : Fin 6) :
    pull (V.edgeMap e) linkProductForm z = (coordinateDet 3).compContinuousLinearMap (joined V z e) := by
  rcases hr with ⟨⟨a₁,a₂,a₃⟩,⟨b₁,b₂,b₃⟩,⟨c₁,c₂,c₃⟩,⟨d₁,d₂,d₃⟩⟩
  fin_cases e
  · exact pull_join _ _ _ _ _ a₁ b₃
  · exact pull_join _ _ _ _ _ a₂ c₂
  · exact pull_join _ _ _ _ _ d₁ a₃
  · exact pull_join _ _ _ _ _ b₁ c₃
  · exact pull_join _ _ _ _ _ b₂ d₂
  · exact pull_join _ _ _ _ _ c₁ d₃

/-- Coefficient of six ordered edge forms on the basis of the full configuration chart. -/
def coefficient (η : Fin 6 → Total [⋀^Fin 3]→L[ℝ] ℝ) : ℝ :=
  Submission.Lib.DiskGraphForms.edgeWedge η
    (fun j : Fin 6 × Fin 3 ↦ EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv j))

open private incidence_of_eq from Submission.Lib.TetrahedronLocalization.Incidence

theorem coefficient_blocks {η : Fin 6 → Total [⋀^Fin 3]→L[ℝ] ℝ}
    (β : Fin 6 → EdgeCoordinates [⋀^Fin 3]→L[ℝ] ℝ)
    (G : Fin 6 → Total →L[ℝ] EdgeCoordinates)
    (hedge : ∀ e, η e = (β e).compContinuousLinearMap (G e))
    (A B : Matrix (Fin 4) (Fin 4) ℝ) (C D : Matrix (Fin 5) (Fin 5) ℝ)
    (hblocks : (incidenceMatrix G).submatrix incidenceRows vertexColumns = vertexBlocks A B C D) :
    coefficient η = -(∏ e, β e (Pi.basisFun ℝ (Fin 3))) * (A.det * B.det * (C.det * D.det)) := by
  have hm : Matrix.of (fun r k : Fin 6 × Fin 3 ↦
      G r.1 (EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv k)) r.2) =
      (incidenceMatrix G).submatrix finProdFinEquiv finProdFinEquiv := by
    ext r k
    simp [incidenceMatrix]
  delta coefficient
  refine (incidence_of_eq η (fun j ↦ EuclideanSpace.basisFun (Fin 18) ℝ (finProdFinEquiv j)) β G hedge).trans ?_
  rw [hm, Matrix.det_submatrix_equiv_self, det_of_vertex_blocks _ _ _ _ _ hblocks, mul_neg, neg_mul]

/-- This evaluation allows a chart change on all spatial and base variables
before reading the labelled edge forms. Their six constant signs include
the orientations of the physical meridians. -/
theorem coefficient_vertex_product (V : Four) (z : Total) (hr : V.Regular z)
    (η : Fin 6 → Total [⋀^Fin 3]→L[ℝ] ℝ) (c : Fin 6 → ℝ)
    (he : ∀ e, η e = c e • pull (V.edgeMap e) linkProductForm z) :
    coefficient η = -(∏ e, c e) * (V.a.localDensity ((vertexChart z).1.1) *
      V.b.localDensity ((vertexChart z).1.2) *
      (V.c.localDensity ((vertexChart z).2.1) * V.d.localDensity ((vertexChart z).2.2))) := by
  let β := fun e : Fin 6 ↦ c e • coordinateDet 3
  have h₁ : coordinateDet 3 (Pi.basisFun ℝ (Fin 3)) = 1 := by
    change (Matrix.of (Pi.basisFun ℝ (Fin 3))).det = 1
    simp [Matrix.det_fin_three,Pi.basisFun_apply]
  have hedge (e) : η e = (β e).compContinuousLinearMap (joined V z e) := by
    rw [he, edge_joined V z hr e]
    rfl
  have hd := coefficient_blocks β (joined V z) hedge _ _ _ _
    ((joined_eq V z) ▸ edgeRows_blocks (V.a.rows (L0 z)) (V.b.rows (L1 z) ∘ spinI)
      (V.c.rows (L2 z) ∘ spinII) (V.d.rows (L3 z)))
  rw [row_det_spin _ _ (by decide : Equiv.Perm.sign spinI = 1),
    row_det_spin _ _ (by decide : Equiv.Perm.sign spinII = 1)] at hd
  obtain ⟨h₀,hb,hc,hd'⟩ := restrict_vertexChart z
  simpa only [h₀,hb,hc,hd',β,ContinuousAlternatingMap.smul_apply,smul_eq_mul,h₁,mul_one,
    TypeI.localDensity,TypeII.localDensity] using hd

end

end Submission.Obl.Surgery__localizedTetrahedronTori.MovingVertices
