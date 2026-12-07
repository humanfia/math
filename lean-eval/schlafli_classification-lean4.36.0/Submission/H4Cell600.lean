import Submission.H4Arithmetic
import Submission.MaximizerFaces
import Submission.PanelExistence
import Submission.ReflectionRegularity

noncomputable section

namespace Submission.H4Cell600

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 4000000

open LeanEval.Geometry.SchlafliClassification
open Submission.CosphericalModels
open Submission.FaceLattice
open Submission.FlagInvariants
open Submission.H3Models
open Submission.H4Arithmetic
open Submission.H4Models
open Submission.MaximizerFaces
open Submission.PanelExistence
open Submission.PolytopeFaces
open Submission.SymmetryInvariants

attribute [local simp] Fin.ext_iff
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

private def allTrue3 : Fin 3 → Bool :=
  fun _ => true

private def signs001 : Fin 3 → Bool :=
  ![true, true, false]

def v0Label : Cell600Label :=
  Sum.inl (3, true)

def v1Label : Cell600Label :=
  Sum.inr (Sum.inr (8, allTrue3))

def v2Label : Cell600Label :=
  Sum.inr (Sum.inr (9, allTrue3))

def v3Label : Cell600Label :=
  Sum.inr (Sum.inr (6, allTrue3))

def v4Label : Cell600Label :=
  Sum.inr (Sum.inr (8, signs001))

noncomputable def v0 : E 4 := cell600Vertex v0Label
noncomputable def v1 : E 4 := cell600Vertex v1Label
noncomputable def v2 : E 4 := cell600Vertex v2Label
noncomputable def v3 : E 4 := cell600Vertex v3Label
noncomputable def v4 : E 4 := cell600Vertex v4Label

private theorem v0_code :
    cell600Code v0Label =
      ![(0, 0), (0, 0), (0, 0), (2, 0)] := by
  decide

private theorem v1_code :
    cell600Code v1Label =
      ![(0, 0), (-1, 1), (1, 0), (0, 1)] := by
  decide

private theorem v2_code :
    cell600Code v2Label =
      ![(1, 0), (0, 0), (-1, 1), (0, 1)] := by
  decide

private theorem v3_code :
    cell600Code v3Label =
      ![(-1, 1), (1, 0), (0, 0), (0, 1)] := by
  decide

private theorem v4_code :
    cell600Code v4Label =
      ![(0, 0), (1, -1), (1, 0), (0, 1)] := by
  decide

private theorem v0_ne_v1 : v0 ≠ v1 := by
  change cell600Vertex v0Label ≠ cell600Vertex v1Label
  exact cell600Vertex_injective.ne (by decide)

private theorem v0_ne_v2 : v0 ≠ v2 := by
  change cell600Vertex v0Label ≠ cell600Vertex v2Label
  exact cell600Vertex_injective.ne (by decide)

private theorem v0_ne_v3 : v0 ≠ v3 := by
  change cell600Vertex v0Label ≠ cell600Vertex v3Label
  exact cell600Vertex_injective.ne (by decide)

private theorem v1_ne_v2 : v1 ≠ v2 := by
  change cell600Vertex v1Label ≠ cell600Vertex v2Label
  exact cell600Vertex_injective.ne (by decide)

private theorem v1_ne_v3 : v1 ≠ v3 := by
  change cell600Vertex v1Label ≠ cell600Vertex v3Label
  exact cell600Vertex_injective.ne (by decide)

private theorem v2_ne_v3 : v2 ≠ v3 := by
  change cell600Vertex v2Label ≠ cell600Vertex v3Label
  exact cell600Vertex_injective.ne (by decide)

@[simp]
theorem v0_apply (i : Fin 4) :
    v0 i = ![0, 0, 0, 2] i := by
  fin_cases i <;>
    norm_num [v0, v0_code, cell600Vertex_apply, evalGolden]

@[simp]
theorem v1_apply (i : Fin 4) :
    v1 i = ![0, Real.goldenRatio - 1, 1,
      Real.goldenRatio] i := by
  fin_cases i <;>
    norm_num [v1, v1_code, cell600Vertex_apply, evalGolden]
  all_goals ring

@[simp]
theorem v2_apply (i : Fin 4) :
    v2 i = ![1, 0, Real.goldenRatio - 1,
      Real.goldenRatio] i := by
  fin_cases i <;>
    norm_num [v2, v2_code, cell600Vertex_apply, evalGolden]
  all_goals ring

@[simp]
theorem v3_apply (i : Fin 4) :
    v3 i = ![Real.goldenRatio - 1, 1, 0,
      Real.goldenRatio] i := by
  fin_cases i <;>
    norm_num [v3, v3_code, cell600Vertex_apply, evalGolden]
  all_goals ring

@[simp]
theorem v4_apply (i : Fin 4) :
    v4 i = ![0, 1 - Real.goldenRatio, 1,
      Real.goldenRatio] i := by
  fin_cases i <;>
    norm_num [v4, v4_code, cell600Vertex_apply, evalGolden]
  all_goals ring

private theorem basis_mem_cell600_vectorSpan (i : Fin 4) :
    EuclideanSpace.single i (1 : ℝ) ∈
      vectorSpan ℝ (cell600Vertices : Set (E 4)) := by
  let p : Cell600Label := Sum.inl (i, true)
  let q : Cell600Label := Sum.inl (i, false)
  have hp : cell600Vertex p ∈
      (cell600Vertices : Set (E 4)) := by simp
  have hq : cell600Vertex q ∈
      (cell600Vertices : Set (E 4)) := by simp
  have hdiff := vsub_mem_vectorSpan ℝ hp hq
  have hscaled :
      (4 : ℝ)⁻¹ •
          (cell600Vertex p -ᵥ cell600Vertex q) ∈
        vectorSpan ℝ (cell600Vertices : Set (E 4)) :=
    Submodule.smul_mem _ _ hdiff
  have heq :
      (4 : ℝ)⁻¹ •
          (cell600Vertex p -ᵥ cell600Vertex q) =
        EuclideanSpace.single i (1 : ℝ) := by
    ext k
    change
      (4 : ℝ)⁻¹ *
          (evalGolden (cell600Code p k) -
            evalGolden (cell600Code q k)) =
        EuclideanSpace.single i (1 : ℝ) k
    fin_cases i <;> fin_cases k <;>
      norm_num [p, q, cell600Code, evalGolden, signCode,
        PiLp.single_apply]
  exact heq ▸ hscaled

theorem cell600Vertices_vectorSpan_eq_top :
    vectorSpan ℝ (cell600Vertices : Set (E 4)) = ⊤ := by
  apply top_unique
  rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.span_eq]
  apply Submodule.span_le.2
  rintro _ ⟨i, rfl⟩
  rw [OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply]
  exact basis_mem_cell600_vectorSpan i

theorem cell600_isFullDim :
    cell600.IsFullDim := by
  have hnonempty :
      (cell600Vertices : Set (E 4)).Nonempty :=
    ⟨v0, by simp [v0]⟩
  have haff :
      affineSpan ℝ (cell600Vertices : Set (E 4)) = ⊤ :=
    (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty
      ℝ (E 4) (E 4) hnonempty).2
        cell600Vertices_vectorSpan_eq_top
  have hconvexAff :
      affineSpan ℝ cell600.toSet = ⊤ := by
    rw [ConvexPolytope.toSet, cell600_vertices,
      affineSpan_convexHull, haff]
  have hvec :
      vectorSpan ℝ cell600.toSet = ⊤ :=
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top
      ℝ (E 4) (E 4) hconvexAff
  rw [ConvexPolytope.IsFullDim, ConvexPolytope.dim, hvec,
    finrank_top, finrank_euclideanSpace_fin]

def negCell600Label : Cell600Label → Cell600Label
  | Sum.inl (i, b) => Sum.inl (i, !b)
  | Sum.inr (Sum.inl b) =>
      Sum.inr (Sum.inl (fun i => !(b i)))
  | Sum.inr (Sum.inr (σ, s)) =>
      Sum.inr (Sum.inr (σ, fun i => !(s i)))

private theorem cell600Code_negCell600Label :
    ∀ p : Cell600Label,
      cell600Code (negCell600Label p) =
        fun i => gneg (cell600Code p i) := by
  decide

@[simp]
theorem cell600Vertex_negCell600Label (p : Cell600Label) :
    cell600Vertex (negCell600Label p) = -cell600Vertex p := by
  ext i
  change
    evalGolden (cell600Code (negCell600Label p) i) =
      -evalGolden (cell600Code p i)
  rw [cell600Code_negCell600Label]
  simp

private theorem neg_image_cell600Vertices :
    (LinearIsometryEquiv.neg ℝ : E 4 ≃ₗᵢ[ℝ] E 4) ''
        (cell600Vertices : Set (E 4)) =
      (cell600Vertices : Set (E 4)) := by
  rw [coe_cell600Vertices]
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    refine ⟨negCell600Label p, ?_⟩
    change
      cell600Vertex (negCell600Label p) =
        -cell600Vertex p
    exact cell600Vertex_negCell600Label p
  · rintro _ ⟨p, rfl⟩
    refine
      ⟨cell600Vertex (negCell600Label p),
        ⟨negCell600Label p, rfl⟩, ?_⟩
    simp

private theorem neg_isSymmetry_cell600 :
    cell600.isSymmetry
      (LinearIsometryEquiv.neg ℝ :
        E 4 ≃ₗᵢ[ℝ] E 4).toAffineIsometryEquiv := by
  apply isSymmetry_of_image_vertices
  simpa only [cell600_vertices] using
    neg_image_cell600Vertices

@[simp]
theorem cell600_vertexCentroid :
    vertexCentroid cell600 = 0 := by
  have hfix :=
    symmetry_vertexCentroid cell600
      (LinearIsometryEquiv.neg ℝ :
        E 4 ≃ₗᵢ[ℝ] E 4).toAffineIsometryEquiv
      neg_isSymmetry_cell600
  change -vertexCentroid cell600 =
    vertexCentroid cell600 at hfix
  ext i
  have hi := congrArg (fun x : E 4 => x i) hfix
  change -(vertexCentroid cell600 i) =
    vertexCentroid cell600 i at hi
  change vertexCentroid cell600 i = 0
  linarith

def codeAdd4
    (x y : Fin 4 → GoldenCode) : Fin 4 → GoldenCode :=
  fun i => gadd (x i) (y i)

def objectiveCode (k : Fin 4) : Fin 4 → GoldenCode :=
  if k = 0 then cell600Code v0Label
  else if k = 1 then
    codeAdd4 (cell600Code v0Label) (cell600Code v1Label)
  else if k = 2 then
    codeAdd4
      (codeAdd4 (cell600Code v0Label) (cell600Code v1Label))
      (cell600Code v2Label)
  else
    codeAdd4
      (codeAdd4
        (codeAdd4 (cell600Code v0Label)
          (cell600Code v1Label))
        (cell600Code v2Label))
      (cell600Code v3Label)

noncomputable def flagObjective
    (k : Fin 4) : StrongDual ℝ (E 4) :=
  innerSL ℝ (evalGoldenVector4 (objectiveCode k))

@[simp]
theorem flagObjective_cell600Vertex
    (k : Fin 4) (p : Cell600Label) :
    flagObjective k (cell600Vertex p) =
      evalGolden
        (gdot4 (objectiveCode k) (cell600Code p)) := by
  exact inner_evalGoldenVector4 _ _

private theorem objectiveDifference_nonpositive :
    ∀ k : Fin 4, ∀ p : Cell600Label,
      GoldenNonpositive
        (gsub
          (gdot4 (objectiveCode k) (cell600Code p))
          (gdot4 (objectiveCode k)
            (cell600Code v0Label))) := by
  intro k
  fin_cases k <;>
    simp only [GoldenNonpositive] <;>
    decide

private theorem cell600Vertex_le_base
    (k : Fin 4) (p : Cell600Label) :
    flagObjective k (cell600Vertex p) ≤
      flagObjective k v0 := by
  have h :=
    evalGolden_nonpositive
      (objectiveDifference_nonpositive k p)
  rw [evalGolden_gsub] at h
  simpa [v0] using h

private theorem vertex_le_base
    (k : Fin 4) (x : E 4) (hx : x ∈ cell600.vertices) :
    flagObjective k x ≤ flagObjective k v0 := by
  rw [cell600_vertices, mem_cell600Vertices_iff] at hx
  rcases hx with ⟨p, rfl⟩
  exact cell600Vertex_le_base k p

def baseFace (k : Fin 4) : Set (E 4) :=
  maximizerFace cell600 (flagObjective k)

private theorem v0_mem_vertices :
    v0 ∈ cell600.vertices := by simp [v0]

theorem baseFace_isFace (k : Fin 4) :
    cell600.IsFace (baseFace k) :=
  maximizerFace_isFace cell600 (flagObjective k)
    v0_mem_vertices (vertex_le_base k)

private theorem objectiveCode_eq_next_of_eq :
    ∀ k : Fin 3, ∀ p : Cell600Label,
      gdot4 (objectiveCode k.castSucc) (cell600Code p) =
          gdot4 (objectiveCode k.castSucc)
            (cell600Code v0Label) →
        gdot4 (objectiveCode k.succ) (cell600Code p) =
          gdot4 (objectiveCode k.succ)
            (cell600Code v0Label) := by
  decide

private theorem objective_eq_next_of_eq
    {k : Fin 3} {x : E 4} (hx : x ∈ cell600.vertices)
    (heq :
      flagObjective k.castSucc x =
        flagObjective k.castSucc v0) :
    flagObjective k.succ x =
      flagObjective k.succ v0 := by
  rw [cell600_vertices, mem_cell600Vertices_iff] at hx
  rcases hx with ⟨p, rfl⟩
  have hcode :
      gdot4 (objectiveCode k.castSucc) (cell600Code p) =
        gdot4 (objectiveCode k.castSucc)
          (cell600Code v0Label) := by
    apply evalGolden_injective
    simpa [v0] using heq
  have hnext := objectiveCode_eq_next_of_eq k p hcode
  simpa [v0] using congrArg evalGolden hnext

private theorem baseFace_subset_succ (k : Fin 3) :
    baseFace k.castSucc ⊆ baseFace k.succ := by
  rw [baseFace, baseFace,
    maximizerFace_eq_convexHull_filter cell600
      (flagObjective k.castSucc) v0_mem_vertices
      (vertex_le_base k.castSucc),
    maximizerFace_eq_convexHull_filter cell600
      (flagObjective k.succ) v0_mem_vertices
      (vertex_le_base k.succ)]
  apply convexHull_mono
  intro x hx
  simp only [Finset.mem_coe, Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, objective_eq_next_of_eq hx.1 hx.2⟩

def newLabel (k : Fin 3) : Cell600Label :=
  ![v1Label, v2Label, v3Label] k

noncomputable def newVertex (k : Fin 3) : E 4 :=
  cell600Vertex (newLabel k)

private theorem newVertex_mem_vertices (k : Fin 3) :
    newVertex k ∈ cell600.vertices := by
  simp [newVertex]

private theorem newLabel_next_eq :
    ∀ k : Fin 3,
      gdot4 (objectiveCode k.succ)
          (cell600Code (newLabel k)) =
        gdot4 (objectiveCode k.succ)
          (cell600Code v0Label) := by
  decide

private theorem newLabel_current_ne :
    ∀ k : Fin 3,
      gdot4 (objectiveCode k.castSucc)
          (cell600Code (newLabel k)) ≠
        gdot4 (objectiveCode k.castSucc)
          (cell600Code v0Label) := by
  decide

private theorem newVertex_mem_nextFace (k : Fin 3) :
    newVertex k ∈ baseFace k.succ := by
  have heq :
      flagObjective k.succ (newVertex k) =
        flagObjective k.succ v0 := by
    simpa [newVertex, v0] using
      congrArg evalGolden (newLabel_next_eq k)
  apply vertex_mem_maximizerFace cell600
    (flagObjective k.succ) (newVertex_mem_vertices k)
  intro v hv
  calc
    flagObjective k.succ v ≤ flagObjective k.succ v0 :=
      vertex_le_base k.succ v hv
    _ = flagObjective k.succ (newVertex k) := heq.symm

private theorem baseFace_ssubset_succ (k : Fin 3) :
    baseFace k.castSucc ⊂ baseFace k.succ := by
  refine ⟨baseFace_subset_succ k, ?_⟩
  intro hreverse
  have hbad :=
    hreverse (newVertex_mem_nextFace k)
  have hge :=
    hbad.2 v0
      (subset_convexHull ℝ
        (cell600.vertices : Set (E 4)) v0_mem_vertices)
  have hle :=
    vertex_le_base k.castSucc (newVertex k)
      (newVertex_mem_vertices k)
  have heq :
      flagObjective k.castSucc (newVertex k) =
        flagObjective k.castSucc v0 :=
    le_antisymm hle hge
  apply newLabel_current_ne k
  apply evalGolden_injective
  simpa [newVertex, v0] using heq

def outsideLabel : Cell600Label :=
  negCell600Label v0Label

noncomputable def outsideVertex : E 4 :=
  cell600Vertex outsideLabel

private theorem outsideVertex_mem_vertices :
    outsideVertex ∈ cell600.vertices := by
  simp [outsideVertex]

private theorem outsideLabel_facet_ne :
    gdot4 (objectiveCode 3) (cell600Code outsideLabel) ≠
      gdot4 (objectiveCode 3) (cell600Code v0Label) := by
  decide

private theorem baseFace_three_ssubset_toSet :
    baseFace 3 ⊂ cell600.toSet := by
  refine ⟨(baseFace_isFace 3).1.subset, ?_⟩
  intro hreverse
  have hout :
      outsideVertex ∈ baseFace 3 :=
    hreverse
      (subset_convexHull ℝ
        (cell600.vertices : Set (E 4))
        outsideVertex_mem_vertices)
  have hge :=
    hout.2 v0
      (subset_convexHull ℝ
        (cell600.vertices : Set (E 4)) v0_mem_vertices)
  have hle :=
    vertex_le_base 3 outsideVertex outsideVertex_mem_vertices
  apply outsideLabel_facet_ne
  apply evalGolden_injective
  simpa [outsideVertex, v0] using le_antisymm hle hge

private theorem boolFunFour_eq_vector (b : Fin 4 → Bool) :
    b = ![b 0, b 1, b 2, b 3] := by
  funext i
  fin_cases i <;> rfl

private theorem boolFunThree_eq_vector (b : Fin 3 → Bool) :
    b = ![b 0, b 1, b 2] := by
  funext i
  fin_cases i <;> rfl

private theorem objectiveCode_zero_unique :
    ∀ p : Cell600Label,
      gdot4 (objectiveCode 0) (cell600Code p) =
          gdot4 (objectiveCode 0)
            (cell600Code v0Label) →
        p = v0Label := by
  intro p
  rcases p with ⟨i, b⟩ | b | ⟨σ, b⟩
  · fin_cases i <;> cases b <;> decide
  · rw [boolFunFour_eq_vector b]
    cases h0 : b 0 <;> cases h1 : b 1 <;>
      cases h2 : b 2 <;> cases h3 : b 3 <;> decide
  · rw [boolFunThree_eq_vector b]
    fin_cases σ <;>
      cases h0 : b 0 <;> cases h1 : b 1 <;>
        cases h2 : b 2 <;> decide

private theorem baseFace_zero_eq_singleton :
    baseFace 0 = {v0} := by
  rw [baseFace,
    maximizerFace_eq_convexHull_filter cell600
      (flagObjective 0) v0_mem_vertices
      (vertex_le_base 0)]
  have hfilter :
      cell600.vertices.filter
          (fun x => flagObjective 0 x =
            flagObjective 0 v0) = {v0} := by
    apply Finset.Subset.antisymm
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [cell600_vertices, mem_cell600Vertices_iff] at hx
      rcases hx.1 with ⟨p, rfl⟩
      have hcode :
          gdot4 (objectiveCode 0) (cell600Code p) =
            gdot4 (objectiveCode 0)
              (cell600Code v0Label) := by
        apply evalGolden_injective
        simpa [v0] using hx.2
      have hp : p = v0Label :=
        objectiveCode_zero_unique p hcode
      subst p
      simp [v0]
    · intro x hx
      simp only [Finset.mem_singleton] at hx
      subst x
      exact Finset.mem_filter.mpr ⟨v0_mem_vertices, rfl⟩
  rw [hfilter]
  simp

theorem baseFace_dim_eq (k : Fin 4) :
    ConvexPolytope.faceDim (baseFace k) = k.val := by
  have h01 :=
    faceDim_lt_of_ssubset cell600
      (baseFace_isFace 0) (baseFace_isFace 1)
      (baseFace_ssubset_succ 0)
  have h12 :=
    faceDim_lt_of_ssubset cell600
      (baseFace_isFace 1) (baseFace_isFace 2)
      (baseFace_ssubset_succ 1)
  have h23 :=
    faceDim_lt_of_ssubset cell600
      (baseFace_isFace 2) (baseFace_isFace 3)
      (baseFace_ssubset_succ 2)
  have h3top :=
    faceDim_lt_of_ssubset cell600
      (baseFace_isFace 3) (toSet_isFace cell600)
      baseFace_three_ssubset_toSet
  have hzero :
      ConvexPolytope.faceDim (baseFace 0) = 0 := by
    rw [baseFace_zero_eq_singleton]
    simp [ConvexPolytope.faceDim]
  have htop :
      ConvexPolytope.faceDim cell600.toSet = 4 :=
    cell600_isFullDim
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl | rfl
  · exact hzero
  · omega
  · omega
  · omega

def baseFlag : cell600.Flag where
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

def faceLabels (k : Fin 4) : Finset Cell600Label :=
  Finset.univ.filter
    (fun p =>
      gdot4 (objectiveCode k) (cell600Code p) =
        gdot4 (objectiveCode k)
          (cell600Code v0Label))

@[simp]
private theorem faceLabels_spec :
    ∀ k : Fin 4, ∀ p : Cell600Label,
      p ∈ faceLabels k ↔
        gdot4 (objectiveCode k) (cell600Code p) =
          gdot4 (objectiveCode k)
            (cell600Code v0Label) := by
  simp [faceLabels]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
@[simp]
private theorem faceLabels_card (k : Fin 4) :
    (faceLabels k).card = ![1, 2, 3, 4] k := by
  fin_cases k <;> decide

private theorem faceLabels_mono (k : Fin 3) :
    faceLabels k.castSucc ⊆ faceLabels k.succ := by
  intro p hp
  rw [faceLabels_spec] at hp ⊢
  exact objectiveCode_eq_next_of_eq k p hp

private theorem newLabel_mem_faceLabels_succ (k : Fin 3) :
    newLabel k ∈ faceLabels k.succ := by
  rw [faceLabels_spec]
  exact newLabel_next_eq k

private theorem faceLabels_zero :
    faceLabels 0 = {v0Label} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    simp only [Finset.mem_singleton] at hp
    subst p
    simp
  · simp

private theorem faceLabels_one :
    faceLabels 1 = {v0Label, v1Label} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · simp
    · simpa [newLabel] using
        (newLabel_mem_faceLabels_succ (0 : Fin 3))
  · simp [show v0Label ≠ v1Label by decide]

private theorem faceLabels_two :
    faceLabels 2 = {v0Label, v1Label, v2Label} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · simp
    · have hv1 : v1Label ∈ faceLabels (1 : Fin 4) := by
        simpa [newLabel] using
          (newLabel_mem_faceLabels_succ (0 : Fin 3))
      simpa using (faceLabels_mono (1 : Fin 3) hv1)
    · simpa [newLabel] using
        (newLabel_mem_faceLabels_succ (1 : Fin 3))
  · simp [show v0Label ≠ v1Label by decide,
      show v0Label ≠ v2Label by decide,
      show v1Label ≠ v2Label by decide]

private theorem faceLabels_three :
    faceLabels 3 = {v0Label, v1Label, v2Label, v3Label} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simp
    · have hv1 : v1Label ∈ faceLabels (1 : Fin 4) := by
        simpa [newLabel] using
          (newLabel_mem_faceLabels_succ (0 : Fin 3))
      have hv1' : v1Label ∈ faceLabels (2 : Fin 4) := by
        simpa using (faceLabels_mono (1 : Fin 3) hv1)
      simpa using (faceLabels_mono (2 : Fin 3) hv1')
    · have hv2 : v2Label ∈ faceLabels (2 : Fin 4) := by
        simpa [newLabel] using
          (newLabel_mem_faceLabels_succ (1 : Fin 3))
      simpa using (faceLabels_mono (2 : Fin 3) hv2)
    · simpa [newLabel] using
        (newLabel_mem_faceLabels_succ (2 : Fin 3))
  · simp [show v0Label ≠ v1Label by decide,
      show v0Label ≠ v2Label by decide,
      show v0Label ≠ v3Label by decide,
      show v1Label ≠ v2Label by decide,
      show v1Label ≠ v3Label by decide,
      show v2Label ≠ v3Label by decide]

theorem faceVertices_baseFace (k : Fin 4) :
    faceVertices cell600 (baseFace k) =
      (faceLabels k).image cell600Vertex := by
  apply Finset.ext
  intro x
  rw [baseFace,
    mem_faceVertices_maximizerFace_iff cell600
    (flagObjective k) v0_mem_vertices (vertex_le_base k)]
  constructor
  · rintro ⟨hx, heq⟩
    rw [cell600_vertices, mem_cell600Vertices_iff] at hx
    rcases hx with ⟨p, rfl⟩
    rw [Finset.mem_image]
    refine ⟨p, ?_, rfl⟩
    rw [faceLabels_spec]
    apply evalGolden_injective
    simpa [v0] using heq
  · intro hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨p, hp, rfl⟩
    refine ⟨by simp, ?_⟩
    have hcode := (faceLabels_spec k p).1 hp
    simpa [v0] using congrArg evalGolden hcode

private theorem faceVertices_baseFace_zero :
    faceVertices cell600 (baseFace 0) = {v0} := by
  rw [faceVertices_baseFace, faceLabels_zero]
  simp [v0]

private theorem faceVertices_baseFace_one :
    faceVertices cell600 (baseFace 1) = {v0, v1} := by
  rw [faceVertices_baseFace, faceLabels_one]
  simp [v0, v1]

private theorem faceVertices_baseFace_two :
    faceVertices cell600 (baseFace 2) = {v0, v1, v2} := by
  rw [faceVertices_baseFace, faceLabels_two]
  simp [v0, v1, v2]

private theorem faceVertices_baseFace_three :
    faceVertices cell600 (baseFace 3) =
      {v0, v1, v2, v3} := by
  rw [faceVertices_baseFace, faceLabels_three]
  simp [v0, v1, v2, v3]

noncomputable def explicitCentroid (k : Fin 4) : E 4 :=
  if k = 0 then v0
  else if k = 1 then (2 : ℝ)⁻¹ • (v0 + v1)
  else if k = 2 then
    (3 : ℝ)⁻¹ • (v0 + v1 + v2)
  else
    (4 : ℝ)⁻¹ • (v0 + v1 + v2 + v3)

@[simp]
theorem baseFlag_centroid (k : Fin 4) :
    flagCentroid cell600 baseFlag k =
      explicitCentroid k := by
  fin_cases k
  · change
      faceCentroid cell600 (baseFace 0) =
        explicitCentroid 0
    rw [faceCentroid, faceVertices_baseFace_zero,
      Finset.centroid_singleton]
    simp [explicitCentroid]
  · change
      faceCentroid cell600 (baseFace 1) =
        explicitCentroid 1
    rw [faceCentroid, faceVertices_baseFace_one,
      Finset.centroid_pair]
    simp [explicitCentroid]
    module
  · change
      faceCentroid cell600 (baseFace 2) =
        explicitCentroid 2
    rw [faceCentroid, faceVertices_baseFace_two,
      Finset.centroid_def,
      Finset.affineCombination_eq_linear_combination
        ({v0, v1, v2} : Finset (E 4)) id
        (Finset.centroidWeights ℝ
          ({v0, v1, v2} : Finset (E 4)))
        (Finset.sum_centroidWeights_eq_one_of_nonempty
          ℝ ({v0, v1, v2} : Finset (E 4)) (by simp))]
    simp [explicitCentroid, v0_ne_v1, v0_ne_v2,
      v1_ne_v2]
    module
  · change
      faceCentroid cell600 (baseFace 3) =
        explicitCentroid 3
    rw [faceCentroid, faceVertices_baseFace_three,
      Finset.centroid_def,
      Finset.affineCombination_eq_linear_combination
        ({v0, v1, v2, v3} : Finset (E 4)) id
        (Finset.centroidWeights ℝ
          ({v0, v1, v2, v3} : Finset (E 4)))
        (Finset.sum_centroidWeights_eq_one_of_nonempty
          ℝ ({v0, v1, v2, v3} : Finset (E 4)) (by simp))]
    simp [explicitCentroid, v0_ne_v1, v0_ne_v2,
      v0_ne_v3, v1_ne_v2, v1_ne_v3, v2_ne_v3]
    module

@[simp]
theorem explicitCentroid_apply (k i : Fin 4) :
    explicitCentroid k i =
      ![![0, 0, 0, 2],
        ![0, (Real.goldenRatio - 1) / 2, (2 : ℝ)⁻¹,
          (Real.goldenRatio + 2) / 2],
        ![(3 : ℝ)⁻¹,
          (Real.goldenRatio - 1) / 3,
          Real.goldenRatio / 3,
          (2 * Real.goldenRatio + 2) / 3],
        ![Real.goldenRatio / 4, Real.goldenRatio / 4,
          Real.goldenRatio / 4,
          (3 * Real.goldenRatio + 2) / 4]] k i := by
  fin_cases k <;> fin_cases i <;>
    norm_num [explicitCentroid, PiLp.smul_apply] <;>
    ring

end Submission.H4Cell600
