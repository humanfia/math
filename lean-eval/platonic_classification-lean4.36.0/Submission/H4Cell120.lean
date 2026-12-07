import Submission.H4Cell600Regular

namespace Submission.H4Cell120

set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 5000000

attribute [local simp] Fin.ext_iff
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

open LeanEval.Geometry.PlatonicClassification
open Submission.CosphericalModels
open Submission.FaceLattice
open Submission.FlagInvariants
open Submission.H3Models
open Submission.H4Arithmetic
open Submission.H4Cell600
open Submission.H4Models
open Submission.MaximizerFaces
open Submission.PanelExistence
open Submission.PolytopeFaces
open Submission.SymmetryInvariants

abbrev Pair4 := {p : Fin 4 × Fin 4 // p.1 < p.2}
abbrev SignedPair4 := Pair4 × (Bool × Bool)
abbrev SignedSpecial4 := Fin 4 × (Fin 4 → Bool)
abbrev SignedEvenZero4 := Fin 12 × (Fin 3 → Bool)
abbrev SignedEven4 := Fin 12 × (Fin 4 → Bool)

/-- The seven standard coordinate families of the 600 vertices of the
120-cell. -/
abbrev Cell120Label :=
  SignedPair4 ⊕
    (SignedSpecial4 ⊕
      (SignedSpecial4 ⊕
        (SignedSpecial4 ⊕
          (SignedEvenZero4 ⊕
            (SignedEvenZero4 ⊕ SignedEven4)))))

private def evenPerm (p : Fin 12) (i : Fin 4) : Fin 4 :=
  ![![0, 1, 2, 3],
    ![1, 2, 0, 3], ![2, 0, 1, 3],
    ![1, 3, 2, 0], ![3, 0, 2, 1],
    ![2, 1, 3, 0], ![3, 1, 0, 2],
    ![0, 2, 3, 1], ![0, 3, 1, 2],
    ![1, 0, 3, 2], ![2, 3, 0, 1],
    ![3, 2, 1, 0]] p i

private def signedCode (b : Bool) (z : GoldenCode) :
    GoldenCode :=
  gscale (signCode b) z

private def signedZeroBase
    (base : Fin 4 → GoldenCode) (s : Fin 3 → Bool)
    (i : Fin 4) : GoldenCode :=
  if hi : i = 0 then (0, 0)
  else signedCode (s ⟨i.val - 1, by omega⟩) (base i)

private def permutedSignedZeroBase
    (base : Fin 4 → GoldenCode)
    (σ : Fin 12) (s : Fin 3 → Bool)
    (j : Fin 4) : GoldenCode :=
  signedZeroBase base s (evenPerm σ j)

private def permutedSignedBase
    (base : Fin 4 → GoldenCode)
    (σ : Fin 12) (s : Fin 4 → Bool)
    (j : Fin 4) : GoldenCode :=
  let i := evenPerm σ j
  signedCode (s i) (base i)

private def eBase (i : Fin 4) : GoldenCode :=
  ![(0, 0), (2, -1), (1, 1), (1, 0)] i

private def fBase (i : Fin 4) : GoldenCode :=
  ![(0, 0), (-1, 1), (-1, 2), (0, 1)] i

private def gBase (i : Fin 4) : GoldenCode :=
  ![(1, 0), (-1, 1), (0, 1), (2, 0)] i

def cell120Code (p : Cell120Label) : Fin 4 → GoldenCode :=
  match p with
  | Sum.inl (ij, (a, b)) =>
      fun k =>
        if k = ij.1.1 then signedCode a (2, 0)
        else if k = ij.1.2 then signedCode b (2, 0)
        else (0, 0)
  | Sum.inr (Sum.inl (i, s)) =>
      fun k =>
        signedCode (s k)
          (if k = i then (-1, 2) else (1, 0))
  | Sum.inr (Sum.inr (Sum.inl (i, s))) =>
      fun k =>
        signedCode (s k)
          (if k = i then (2, -1) else (0, 1))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, s)))) =>
      fun k =>
        signedCode (s k)
          (if k = i then (1, 1) else (-1, 1))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (σ, s))))) =>
      permutedSignedZeroBase eBase σ s
  | Sum.inr
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (σ, s)))))) =>
      permutedSignedZeroBase fBase σ s
  | Sum.inr
      (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (Sum.inr (σ, s)))))) =>
      permutedSignedBase gBase σ s

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem cell120Code_injective :
    Function.Injective cell120Code := by
  decide

noncomputable def cell120Vertex (p : Cell120Label) : E 4 :=
  evalGoldenVector4 (cell120Code p)

@[simp]
theorem cell120Vertex_apply (p : Cell120Label) (i : Fin 4) :
    cell120Vertex p i = evalGolden (cell120Code p i) := by
  simp [cell120Vertex]

theorem cell120Vertex_injective :
    Function.Injective cell120Vertex :=
  evalGoldenVector4_injective.comp cell120Code_injective

noncomputable def cell120Vertices : Finset (E 4) :=
  Finset.univ.image cell120Vertex

@[simp]
theorem coe_cell120Vertices :
    (cell120Vertices : Set (E 4)) =
      Set.range cell120Vertex := by
  simp [cell120Vertices]

@[simp]
theorem mem_cell120Vertices_iff (x : E 4) :
    x ∈ cell120Vertices ↔ ∃ p, cell120Vertex p = x := by
  simp [cell120Vertices]

@[simp]
theorem cell120Vertex_mem_vertices (p : Cell120Label) :
    cell120Vertex p ∈ cell120Vertices := by
  simp [cell120Vertices]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem cell120Code_norm :
    ∀ p : Cell120Label,
      gdot4 (cell120Code p) (cell120Code p) = (8, 0) := by
  decide

theorem cell120Vertex_norm_sq (p : Cell120Label) :
    ‖cell120Vertex p‖ ^ 2 = 8 := by
  rw [← real_inner_self_eq_norm_sq, cell120Vertex,
    inner_evalGoldenVector4, cell120Code_norm]
  norm_num [evalGolden]

theorem cell120Vertex_norm (p : Cell120Label) :
    ‖cell120Vertex p‖ = Real.sqrt 8 := by
  have hsqrt : (Real.sqrt 8) ^ 2 = 8 := by
    rw [Real.sq_sqrt]
    norm_num
  nlinarith [cell120Vertex_norm_sq p,
    norm_nonneg (cell120Vertex p), Real.sqrt_nonneg 8]

def q0Label : Cell120Label :=
  Sum.inr (Sum.inr (Sum.inr
    (Sum.inl (3, fun _ => true))))

noncomputable def q0 : E 4 :=
  cell120Vertex q0Label

noncomputable def cell120 : ConvexPolytope 4 :=
  ofCospherical cell120Vertices
    ⟨q0, by simp [q0]⟩
    (Real.sqrt 8) (by positivity)
    (by
      intro x hx
      rw [mem_cell120Vertices_iff] at hx
      rcases hx with ⟨p, rfl⟩
      exact cell120Vertex_norm p)

@[simp]
theorem cell120_vertices :
    cell120.vertices = cell120Vertices :=
  rfl

set_option maxRecDepth 100000 in
@[simp]
theorem cell120_vertices_card :
    cell120.vertices.card = 600 := by
  rw [cell120_vertices, cell120Vertices,
    Finset.card_image_of_injective _ cell120Vertex_injective,
    Finset.card_univ]
  decide

private def pairLabel (i j : Fin 4) (hij : i < j)
    (a b : Bool) : Cell120Label :=
  Sum.inl (⟨(i, j), hij⟩, (a, b))

private theorem basis_mem_cell120_vectorSpan (i : Fin 4) :
    EuclideanSpace.single i (1 : ℝ) ∈
      vectorSpan ℝ (cell120Vertices : Set (E 4)) := by
  let p : Cell120Label :=
    match i with
    | ⟨0, _⟩ => pairLabel 0 1 (by decide) true true
    | ⟨1, _⟩ => pairLabel 0 1 (by decide) true true
    | ⟨2, _⟩ => pairLabel 0 2 (by decide) true true
    | ⟨3, _⟩ => pairLabel 0 3 (by decide) true true
  let q : Cell120Label :=
    match i with
    | ⟨0, _⟩ => pairLabel 0 1 (by decide) false true
    | ⟨1, _⟩ => pairLabel 0 1 (by decide) true false
    | ⟨2, _⟩ => pairLabel 0 2 (by decide) true false
    | ⟨3, _⟩ => pairLabel 0 3 (by decide) true false
  have hp : cell120Vertex p ∈
      (cell120Vertices : Set (E 4)) := by simp
  have hq : cell120Vertex q ∈
      (cell120Vertices : Set (E 4)) := by simp
  have hdiff := vsub_mem_vectorSpan ℝ hp hq
  have hscaled :
      (4 : ℝ)⁻¹ •
          (cell120Vertex p -ᵥ cell120Vertex q) ∈
        vectorSpan ℝ (cell120Vertices : Set (E 4)) :=
    Submodule.smul_mem _ _ hdiff
  have heq :
      (4 : ℝ)⁻¹ •
          (cell120Vertex p -ᵥ cell120Vertex q) =
        EuclideanSpace.single i (1 : ℝ) := by
    ext k
    change
      (4 : ℝ)⁻¹ *
          (evalGolden (cell120Code p k) -
            evalGolden (cell120Code q k)) =
        EuclideanSpace.single i (1 : ℝ) k
    fin_cases i <;> fin_cases k <;>
      norm_num [p, q, pairLabel, cell120Vertex,
        evalGoldenVector4, cell120Code, signedCode, gscale,
        evalGolden, signCode, vsub_eq_sub, PiLp.single_apply]
  exact heq ▸ hscaled

theorem cell120Vertices_vectorSpan_eq_top :
    vectorSpan ℝ (cell120Vertices : Set (E 4)) = ⊤ := by
  apply top_unique
  rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.span_eq]
  apply Submodule.span_le.2
  rintro _ ⟨i, rfl⟩
  rw [OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply]
  exact basis_mem_cell120_vectorSpan i

theorem cell120_isFullDim :
    cell120.IsFullDim := by
  have hnonempty :
      (cell120Vertices : Set (E 4)).Nonempty :=
    ⟨q0, by simp [q0]⟩
  have haff :
      affineSpan ℝ (cell120Vertices : Set (E 4)) = ⊤ :=
    (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty
      ℝ (E 4) (E 4) hnonempty).2
        cell120Vertices_vectorSpan_eq_top
  have hconvexAff :
      affineSpan ℝ cell120.toSet = ⊤ := by
    rw [ConvexPolytope.toSet, cell120_vertices,
      affineSpan_convexHull, haff]
  have hvec :
      vectorSpan ℝ cell120.toSet = ⊤ :=
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top
      ℝ (E 4) (E 4) hconvexAff
  rw [ConvexPolytope.IsFullDim, ConvexPolytope.dim, hvec,
    finrank_top, finrank_euclideanSpace_fin]

def negCell120Label : Cell120Label → Cell120Label
  | Sum.inl (ij, (a, b)) =>
      Sum.inl (ij, (!a, !b))
  | Sum.inr (Sum.inl (i, s)) =>
      Sum.inr (Sum.inl (i, fun k => !(s k)))
  | Sum.inr (Sum.inr (Sum.inl (i, s))) =>
      Sum.inr (Sum.inr (Sum.inl (i, fun k => !(s k))))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, s)))) =>
      Sum.inr
        (Sum.inr (Sum.inr (Sum.inl (i, fun k => !(s k)))))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (σ, s))))) =>
      Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inl (σ, fun k => !(s k))))))
  | Sum.inr
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (σ, s)))))) =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inl (σ, fun k => !(s k)))))))
  | Sum.inr
      (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (Sum.inr (σ, s)))))) =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (σ, fun k => !(s k)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem cell120Code_negCell120Label :
    ∀ p : Cell120Label,
      cell120Code (negCell120Label p) =
        fun i => gneg (cell120Code p i) := by
  decide

@[simp]
theorem cell120Vertex_negCell120Label (p : Cell120Label) :
    cell120Vertex (negCell120Label p) =
      -cell120Vertex p := by
  ext i
  change
    evalGolden (cell120Code (negCell120Label p) i) =
      -evalGolden (cell120Code p i)
  rw [cell120Code_negCell120Label]
  simp

private theorem neg_image_cell120Vertices :
    (LinearIsometryEquiv.neg ℝ : E 4 ≃ₗᵢ[ℝ] E 4) ''
        (cell120Vertices : Set (E 4)) =
      (cell120Vertices : Set (E 4)) := by
  rw [coe_cell120Vertices]
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    refine ⟨negCell120Label p, ?_⟩
    exact cell120Vertex_negCell120Label p
  · rintro _ ⟨p, rfl⟩
    refine
      ⟨cell120Vertex (negCell120Label p),
        ⟨negCell120Label p, rfl⟩, ?_⟩
    simp

private theorem neg_isSymmetry_cell120 :
    cell120.isSymmetry
      (LinearIsometryEquiv.neg ℝ :
        E 4 ≃ₗᵢ[ℝ] E 4).toAffineIsometryEquiv := by
  apply isSymmetry_of_image_vertices
  simpa only [cell120_vertices] using
    neg_image_cell120Vertices

@[simp]
theorem cell120_vertexCentroid :
    vertexCentroid cell120 = 0 := by
  have hfix :=
    symmetry_vertexCentroid cell120
      (LinearIsometryEquiv.neg ℝ :
        E 4 ≃ₗᵢ[ℝ] E 4).toAffineIsometryEquiv
      neg_isSymmetry_cell120
  change -vertexCentroid cell120 =
    vertexCentroid cell120 at hfix
  ext i
  have hi := congrArg (fun x : E 4 => x i) hfix
  change -(vertexCentroid cell120 i) =
    vertexCentroid cell120 i at hi
  change vertexCentroid cell120 i = 0
  linarith

def dualObjectiveCode (k : Fin 4) : Fin 4 → GoldenCode :=
  ![objectiveCode 3, objectiveCode 2,
    objectiveCode 1, objectiveCode 0] k

noncomputable def flagObjective
    (k : Fin 4) : StrongDual ℝ (E 4) :=
  innerSL ℝ (evalGoldenVector4 (dualObjectiveCode k))

@[simp]
theorem flagObjective_cell120Vertex
    (k : Fin 4) (p : Cell120Label) :
    flagObjective k (cell120Vertex p) =
      evalGolden
        (gdot4 (dualObjectiveCode k) (cell120Code p)) := by
  exact inner_evalGoldenVector4 _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem objectiveDifference_nonpositive :
    ∀ k : Fin 4, ∀ p : Cell120Label,
      GoldenNonpositive
        (gsub
          (gdot4 (dualObjectiveCode k) (cell120Code p))
          (gdot4 (dualObjectiveCode k)
            (cell120Code q0Label))) := by
  intro k
  fin_cases k <;>
    simp only [GoldenNonpositive] <;>
    decide

private theorem cell120Vertex_le_base
    (k : Fin 4) (p : Cell120Label) :
    flagObjective k (cell120Vertex p) ≤
      flagObjective k q0 := by
  have h :=
    evalGolden_nonpositive
      (objectiveDifference_nonpositive k p)
  rw [evalGolden_gsub] at h
  simpa [q0] using h

private theorem vertex_le_base
    (k : Fin 4) (x : E 4) (hx : x ∈ cell120.vertices) :
    flagObjective k x ≤ flagObjective k q0 := by
  rw [cell120_vertices, mem_cell120Vertices_iff] at hx
  rcases hx with ⟨p, rfl⟩
  exact cell120Vertex_le_base k p

noncomputable def baseFace (k : Fin 4) : Set (E 4) :=
  maximizerFace cell120 (flagObjective k)

private theorem q0_mem_vertices :
    q0 ∈ cell120.vertices := by simp [q0]

theorem baseFace_isFace (k : Fin 4) :
    cell120.IsFace (baseFace k) :=
  maximizerFace_isFace cell120 (flagObjective k)
    q0_mem_vertices (vertex_le_base k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem objectiveCode_eq_next_of_eq :
    ∀ k : Fin 3, ∀ p : Cell120Label,
      gdot4 (dualObjectiveCode k.castSucc) (cell120Code p) =
          gdot4 (dualObjectiveCode k.castSucc)
            (cell120Code q0Label) →
        gdot4 (dualObjectiveCode k.succ) (cell120Code p) =
          gdot4 (dualObjectiveCode k.succ)
            (cell120Code q0Label) := by
  decide

private theorem objective_eq_next_of_eq
    {k : Fin 3} {x : E 4} (hx : x ∈ cell120.vertices)
    (heq :
      flagObjective k.castSucc x =
        flagObjective k.castSucc q0) :
    flagObjective k.succ x =
      flagObjective k.succ q0 := by
  rw [cell120_vertices, mem_cell120Vertices_iff] at hx
  rcases hx with ⟨p, rfl⟩
  have hcode :
      gdot4 (dualObjectiveCode k.castSucc) (cell120Code p) =
        gdot4 (dualObjectiveCode k.castSucc)
          (cell120Code q0Label) := by
    apply evalGolden_injective
    simpa [q0] using heq
  have hnext := objectiveCode_eq_next_of_eq k p hcode
  simpa [q0] using congrArg evalGolden hnext

private theorem baseFace_subset_succ (k : Fin 3) :
    baseFace k.castSucc ⊆ baseFace k.succ := by
  rw [baseFace, baseFace,
    maximizerFace_eq_convexHull_filter cell120
      (flagObjective k.castSucc) q0_mem_vertices
      (vertex_le_base k.castSucc),
    maximizerFace_eq_convexHull_filter cell120
      (flagObjective k.succ) q0_mem_vertices
      (vertex_le_base k.succ)]
  apply convexHull_mono
  intro x hx
  simp only [Finset.mem_coe, Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, objective_eq_next_of_eq hx.1 hx.2⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem exists_newLabel :
    ∀ k : Fin 3, ∃ p : Cell120Label,
      gdot4 (dualObjectiveCode k.succ) (cell120Code p) =
          gdot4 (dualObjectiveCode k.succ)
            (cell120Code q0Label) ∧
        gdot4 (dualObjectiveCode k.castSucc) (cell120Code p) ≠
          gdot4 (dualObjectiveCode k.castSucc)
            (cell120Code q0Label) := by
  decide

noncomputable def newLabel (k : Fin 3) : Cell120Label :=
  Classical.choose (exists_newLabel k)

private theorem newLabel_next_eq (k : Fin 3) :
    gdot4 (dualObjectiveCode k.succ)
        (cell120Code (newLabel k)) =
      gdot4 (dualObjectiveCode k.succ)
        (cell120Code q0Label) :=
  (Classical.choose_spec (exists_newLabel k)).1

private theorem newLabel_current_ne (k : Fin 3) :
    gdot4 (dualObjectiveCode k.castSucc)
        (cell120Code (newLabel k)) ≠
      gdot4 (dualObjectiveCode k.castSucc)
        (cell120Code q0Label) :=
  (Classical.choose_spec (exists_newLabel k)).2

noncomputable def newVertex (k : Fin 3) : E 4 :=
  cell120Vertex (newLabel k)

private theorem newVertex_mem_vertices (k : Fin 3) :
    newVertex k ∈ cell120.vertices := by
  simp [newVertex]

private theorem newVertex_mem_nextFace (k : Fin 3) :
    newVertex k ∈ baseFace k.succ := by
  have heq :
      flagObjective k.succ (newVertex k) =
        flagObjective k.succ q0 := by
    simpa [newVertex, q0] using
      congrArg evalGolden (newLabel_next_eq k)
  apply vertex_mem_maximizerFace cell120
    (flagObjective k.succ) (newVertex_mem_vertices k)
  intro v hv
  calc
    flagObjective k.succ v ≤ flagObjective k.succ q0 :=
      vertex_le_base k.succ v hv
    _ = flagObjective k.succ (newVertex k) := heq.symm

private theorem baseFace_ssubset_succ (k : Fin 3) :
    baseFace k.castSucc ⊂ baseFace k.succ := by
  refine ⟨baseFace_subset_succ k, ?_⟩
  intro hreverse
  have hbad :=
    hreverse (newVertex_mem_nextFace k)
  have hge :=
    hbad.2 q0
      (subset_convexHull ℝ
        (cell120.vertices : Set (E 4)) q0_mem_vertices)
  have hle :=
    vertex_le_base k.castSucc (newVertex k)
      (newVertex_mem_vertices k)
  apply newLabel_current_ne k
  apply evalGolden_injective
  simpa [newVertex, q0] using le_antisymm hle hge

def outsideLabel : Cell120Label :=
  negCell120Label q0Label

noncomputable def outsideVertex : E 4 :=
  cell120Vertex outsideLabel

private theorem outsideVertex_mem_vertices :
    outsideVertex ∈ cell120.vertices := by
  simp [outsideVertex]

private theorem outsideLabel_facet_ne :
    gdot4 (dualObjectiveCode 3) (cell120Code outsideLabel) ≠
      gdot4 (dualObjectiveCode 3)
        (cell120Code q0Label) := by
  decide

private theorem baseFace_three_ssubset_toSet :
    baseFace 3 ⊂ cell120.toSet := by
  refine ⟨(baseFace_isFace 3).1.subset, ?_⟩
  intro hreverse
  have hout :
      outsideVertex ∈ baseFace 3 :=
    hreverse
      (subset_convexHull ℝ
        (cell120.vertices : Set (E 4))
        outsideVertex_mem_vertices)
  have hge :=
    hout.2 q0
      (subset_convexHull ℝ
        (cell120.vertices : Set (E 4)) q0_mem_vertices)
  have hle :=
    vertex_le_base 3 outsideVertex outsideVertex_mem_vertices
  apply outsideLabel_facet_ne
  apply evalGolden_injective
  simpa [outsideVertex, q0] using le_antisymm hle hge

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem objectiveCode_zero_unique :
    ∀ p : Cell120Label,
      gdot4 (dualObjectiveCode 0) (cell120Code p) =
          gdot4 (dualObjectiveCode 0)
            (cell120Code q0Label) →
        p = q0Label := by
  intro p hp
  let labels : Finset Cell120Label :=
    Finset.univ.filter
      (fun r =>
        gdot4 (dualObjectiveCode 0) (cell120Code r) =
          gdot4 (dualObjectiveCode 0)
            (cell120Code q0Label))
  have hcard : labels.card = 1 := by
    decide
  have hpLabels : p ∈ labels := by
    simp [labels, hp]
  have hqLabels : q0Label ∈ labels := by
    simp [labels]
  exact
    (Finset.card_le_one.mp (by omega))
      p hpLabels q0Label hqLabels

private theorem baseFace_zero_eq_singleton :
    baseFace 0 = {q0} := by
  rw [baseFace,
    maximizerFace_eq_convexHull_filter cell120
      (flagObjective 0) q0_mem_vertices
      (vertex_le_base 0)]
  have hfilter :
      cell120.vertices.filter
          (fun x => flagObjective 0 x =
            flagObjective 0 q0) = {q0} := by
    apply Finset.Subset.antisymm
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [cell120_vertices, mem_cell120Vertices_iff] at hx
      rcases hx.1 with ⟨p, rfl⟩
      have hcode :
          gdot4 (dualObjectiveCode 0) (cell120Code p) =
            gdot4 (dualObjectiveCode 0)
              (cell120Code q0Label) := by
        apply evalGolden_injective
        simpa [q0] using hx.2
      have hp : p = q0Label :=
        objectiveCode_zero_unique p hcode
      subst p
      simp [q0]
    · intro x hx
      simp only [Finset.mem_singleton] at hx
      subst x
      exact Finset.mem_filter.mpr ⟨q0_mem_vertices, rfl⟩
  rw [hfilter]
  simp

theorem baseFace_dim_eq (k : Fin 4) :
    ConvexPolytope.faceDim (baseFace k) = k.val := by
  have h01 :=
    faceDim_lt_of_ssubset cell120
      (baseFace_isFace 0) (baseFace_isFace 1)
      (baseFace_ssubset_succ 0)
  have h12 :=
    faceDim_lt_of_ssubset cell120
      (baseFace_isFace 1) (baseFace_isFace 2)
      (baseFace_ssubset_succ 1)
  have h23 :=
    faceDim_lt_of_ssubset cell120
      (baseFace_isFace 2) (baseFace_isFace 3)
      (baseFace_ssubset_succ 2)
  have h3top :=
    faceDim_lt_of_ssubset cell120
      (baseFace_isFace 3) (toSet_isFace cell120)
      baseFace_three_ssubset_toSet
  have hzero :
      ConvexPolytope.faceDim (baseFace 0) = 0 := by
    rw [baseFace_zero_eq_singleton]
    simp [ConvexPolytope.faceDim]
  have htop :
      ConvexPolytope.faceDim cell120.toSet = 4 :=
    cell120_isFullDim
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    omega
  rcases hk with rfl | rfl | rfl | rfl
  · exact hzero
  · omega
  · omega
  · omega

noncomputable def baseFlag : cell120.Flag where
  face := baseFace
  isFace := baseFace_isFace
  dim_eq := baseFace_dim_eq
  strict_mono i j hij := by
    fin_cases i <;> fin_cases j <;> norm_num at hij
    · exact baseFace_ssubset_succ 0
    · exact (baseFace_ssubset_succ 0).trans
        (baseFace_ssubset_succ 1)
    · exact ((baseFace_ssubset_succ 0).trans
        (baseFace_ssubset_succ 1)).trans
          (baseFace_ssubset_succ 2)
    · exact baseFace_ssubset_succ 1
    · exact (baseFace_ssubset_succ 1).trans
        (baseFace_ssubset_succ 2)
    · exact baseFace_ssubset_succ 2

def faceLabels (k : Fin 4) : Finset Cell120Label :=
  Finset.univ.filter
    (fun p =>
      gdot4 (dualObjectiveCode k) (cell120Code p) =
        gdot4 (dualObjectiveCode k)
          (cell120Code q0Label))

@[simp]
theorem mem_faceLabels (k : Fin 4) (p : Cell120Label) :
    p ∈ faceLabels k ↔
      gdot4 (dualObjectiveCode k) (cell120Code p) =
        gdot4 (dualObjectiveCode k)
          (cell120Code q0Label) := by
  simp [faceLabels]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
@[simp]
theorem faceLabels_card (k : Fin 4) :
    (faceLabels k).card = ![1, 2, 5, 20] k := by
  fin_cases k <;> decide

noncomputable def cell120VertexEmbedding : Cell120Label ↪ E 4 where
  toFun := cell120Vertex
  inj' := cell120Vertex_injective

theorem faceVertices_baseFace (k : Fin 4) :
    faceVertices cell120 (baseFace k) =
      (faceLabels k).map cell120VertexEmbedding := by
  apply Finset.ext
  intro x
  rw [baseFace,
    mem_faceVertices_maximizerFace_iff cell120
    (flagObjective k) q0_mem_vertices (vertex_le_base k)]
  constructor
  · rintro ⟨hx, heq⟩
    rw [cell120_vertices, mem_cell120Vertices_iff] at hx
    rcases hx with ⟨p, rfl⟩
    rw [Finset.mem_map]
    refine ⟨p, ?_, rfl⟩
    rw [mem_faceLabels]
    apply evalGolden_injective
    simpa [q0] using heq
  · intro hx
    rw [Finset.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    change
      cell120Vertex p ∈ cell120.vertices ∧
        flagObjective k (cell120Vertex p) =
          flagObjective k q0
    refine ⟨by simp, ?_⟩
    have hcode := (mem_faceLabels k p).1 hp
    simpa [q0] using congrArg evalGolden hcode

noncomputable def explicitCentroid (k : Fin 4) : E 4 :=
  (faceLabels k).centroid ℝ cell120Vertex

@[simp]
theorem baseFlag_centroid (k : Fin 4) :
    flagCentroid cell120 baseFlag k =
      explicitCentroid k := by
  change
    faceCentroid cell120 (baseFace k) =
      explicitCentroid k
  rw [faceCentroid, faceVertices_baseFace,
    Finset.centroid_map]
  simp [explicitCentroid, cell120VertexEmbedding]

end Submission.H4Cell120
