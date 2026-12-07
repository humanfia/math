import Submission.CosphericalModels
import Submission.MaximizerFaces
import Submission.PanelExistence
import Submission.ReflectionRegularity

namespace Submission.TwentyFourCell

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

attribute [local simp] Fin.ext_iff
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

open LeanEval.Geometry.PlatonicClassification
open Submission.CosphericalModels
open Submission.FaceLattice
open Submission.FlagInvariants
open Submission.MaximizerFaces
open Submission.PanelExistence
open Submission.PolytopeFaces
open Submission.ReflectionRegularity
open Submission.SymmetryInvariants

/-- An unordered pair of distinct coordinate positions, stored increasingly. -/
abbrev D4IndexPair := {p : Fin 4 × Fin 4 // p.1 < p.2}

/-- A root of type `D₄` is labelled by two coordinate positions and two
signs. -/
abbrev D4RootLabel := D4IndexPair × (Bool × Bool)

def rootSign (b : Bool) : ℝ :=
  if b then 1 else -1

@[simp]
theorem rootSign_false : rootSign false = -1 := rfl

@[simp]
theorem rootSign_true : rootSign true = 1 := rfl

@[simp]
theorem rootSign_ne_zero (b : Bool) : rootSign b ≠ 0 := by
  cases b <;> norm_num

/-- The signed two-coordinate vector attached to a `D₄` root label. -/
noncomputable def rootVertex (p : D4RootLabel) : E 4 :=
  EuclideanSpace.single p.1.1.1 (rootSign p.2.1) +
    EuclideanSpace.single p.1.1.2 (rootSign p.2.2)

private def rootSignCode (b : Bool) : ℤ :=
  if b then 1 else -1

private def rootCode (p : D4RootLabel) (k : Fin 4) : ℤ :=
  (if k = p.1.1.1 then rootSignCode p.2.1 else 0) +
    if k = p.1.1.2 then rootSignCode p.2.2 else 0

private def rootAlternating (p : D4RootLabel) : ℤ :=
  rootCode p 0 - rootCode p 1 - rootCode p 2 + rootCode p 3

private theorem rootAlternating_even :
    ∀ p : D4RootLabel, rootAlternating p % 2 = 0 := by
  decide

private theorem rootAlternating_half_cast (p : D4RootLabel) :
    (((rootAlternating p / 2 : ℤ) : ℝ)) =
      (rootAlternating p : ℝ) / 2 := by
  have hdvd : (2 : ℤ) ∣ rootAlternating p :=
    Int.dvd_iff_emod_eq_zero.mpr (rootAlternating_even p)
  have hmul := Int.ediv_mul_cancel hdvd
  have hcast := congrArg (fun z : ℤ => (z : ℝ)) hmul
  norm_num [Int.cast_mul] at hcast ⊢
  linarith

private theorem rootCode_injective :
    Function.Injective rootCode := by
  decide

@[simp]
theorem rootVertex_apply (p : D4RootLabel) (k : Fin 4) :
    rootVertex p k =
      (if k = p.1.1.1 then rootSign p.2.1 else 0) +
        if k = p.1.1.2 then rootSign p.2.2 else 0 := by
  simp [rootVertex]

@[simp]
private theorem rootVertex_eq_rootCode
    (p : D4RootLabel) (k : Fin 4) :
    rootVertex p k = (rootCode p k : ℝ) := by
  simp [rootVertex_apply, rootCode, rootSignCode, rootSign]

theorem rootVertex_injective :
    Function.Injective rootVertex := by
  intro p q hpq
  apply rootCode_injective
  funext k
  have hk := congrArg (fun x : E 4 => x k) hpq
  rw [rootVertex_eq_rootCode, rootVertex_eq_rootCode] at hk
  exact Int.cast_injective hk

@[simp]
theorem rootVertex_eq_iff (p q : D4RootLabel) :
    rootVertex p = rootVertex q ↔ p = q :=
  rootVertex_injective.eq_iff

/-- The 24 roots of type `D₄`. -/
noncomputable def rootVertices : Finset (E 4) :=
  Finset.univ.image rootVertex

@[simp]
theorem coe_rootVertices :
    (rootVertices : Set (E 4)) = Set.range rootVertex := by
  simp [rootVertices]

@[simp]
theorem rootVertex_mem_rootVertices (p : D4RootLabel) :
    rootVertex p ∈ rootVertices := by
  simp [rootVertices]

@[simp]
theorem mem_rootVertices_iff (x : E 4) :
    x ∈ rootVertices ↔ ∃ p, rootVertex p = x := by
  simp [rootVertices]

theorem rootVertex_norm_sq (p : D4RootLabel) :
    ‖rootVertex p‖ ^ 2 = 2 := by
  rcases p with ⟨⟨⟨i, j⟩, hij⟩, ⟨a, b⟩⟩
  have hne : i ≠ j := ne_of_lt hij
  cases a <;> cases b <;>
    simp [rootVertex, norm_add_sq_real, PiLp.norm_single,
      EuclideanSpace.inner_single_left, hne, rootSign] <;>
    norm_num

theorem rootVertex_norm (p : D4RootLabel) :
    ‖rootVertex p‖ = Real.sqrt 2 := by
  have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsqrtSq : (Real.sqrt 2) ^ 2 = 2 :=
    Real.sq_sqrt (by norm_num)
  nlinarith [rootVertex_norm_sq p, norm_nonneg (rootVertex p)]

theorem rootVertices_norm (x : E 4) (hx : x ∈ rootVertices) :
    ‖x‖ = Real.sqrt 2 := by
  rw [mem_rootVertices_iff] at hx
  rcases hx with ⟨p, rfl⟩
  exact rootVertex_norm p

/-- The `D₄` root polytope, a standard realization of the regular
24-cell. -/
noncomputable def twentyFourCell : ConvexPolytope 4 :=
  ofCospherical rootVertices
    ⟨rootVertex
      (⟨⟨(0, 1), by norm_num⟩, (true, true)⟩),
      rootVertex_mem_rootVertices _⟩
    (Real.sqrt 2) (by positivity) rootVertices_norm

@[simp]
theorem twentyFourCell_vertices :
    twentyFourCell.vertices = rootVertices :=
  rfl

@[simp]
theorem twentyFourCell_vertices_card :
    twentyFourCell.vertices.card = 24 := by
  rw [twentyFourCell_vertices, rootVertices,
    Finset.card_image_of_injective _ rootVertex_injective,
    Finset.card_univ]
  decide

private def rootLabel (i j : Fin 4) (hij : i < j)
    (a b : Bool) : D4RootLabel :=
  ⟨⟨(i, j), hij⟩, (a, b)⟩

private theorem basis_mem_root_vectorSpan (i : Fin 4) :
    EuclideanSpace.single i (1 : ℝ) ∈
      vectorSpan ℝ (rootVertices : Set (E 4)) := by
  let p : D4RootLabel :=
    match i with
    | ⟨0, _⟩ => rootLabel 0 1 (by decide) true true
    | ⟨1, _⟩ => rootLabel 0 1 (by decide) true true
    | ⟨2, _⟩ => rootLabel 0 2 (by decide) true true
    | ⟨3, _⟩ => rootLabel 0 3 (by decide) true true
  let q : D4RootLabel :=
    match i with
    | ⟨0, _⟩ => rootLabel 0 1 (by decide) false true
    | ⟨1, _⟩ => rootLabel 0 1 (by decide) true false
    | ⟨2, _⟩ => rootLabel 0 2 (by decide) true false
    | ⟨3, _⟩ => rootLabel 0 3 (by decide) true false
  have hp : rootVertex p ∈ (rootVertices : Set (E 4)) := by simp
  have hq : rootVertex q ∈ (rootVertices : Set (E 4)) := by simp
  have hdiff :=
    vsub_mem_vectorSpan ℝ hp hq
  have hscaled :
      (2 : ℝ)⁻¹ • (rootVertex p -ᵥ rootVertex q) ∈
        vectorSpan ℝ (rootVertices : Set (E 4)) :=
    Submodule.smul_mem _ _ hdiff
  have heq :
      (2 : ℝ)⁻¹ • (rootVertex p -ᵥ rootVertex q) =
        EuclideanSpace.single i (1 : ℝ) := by
    ext k
    fin_cases i <;> fin_cases k <;>
      norm_num [p, q, rootLabel, rootVertex, rootSign, vsub_eq_sub]
  exact heq ▸ hscaled

theorem rootVertices_vectorSpan_eq_top :
    vectorSpan ℝ (rootVertices : Set (E 4)) = ⊤ := by
  apply top_unique
  rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.span_eq]
  apply Submodule.span_le.2
  rintro _ ⟨i, rfl⟩
  rw [OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply]
  exact basis_mem_root_vectorSpan i

theorem twentyFourCell_isFullDim :
    twentyFourCell.IsFullDim := by
  have hnonempty :
      (rootVertices : Set (E 4)).Nonempty := by
    exact
      ⟨rootVertex
        (rootLabel 0 1 (by decide) true true), by simp⟩
  have haff :
      affineSpan ℝ (rootVertices : Set (E 4)) = ⊤ :=
    (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty
      ℝ (E 4) (E 4) hnonempty).2 rootVertices_vectorSpan_eq_top
  have hconvexAff :
      affineSpan ℝ twentyFourCell.toSet = ⊤ := by
    rw [ConvexPolytope.toSet, twentyFourCell_vertices,
      affineSpan_convexHull, haff]
  have hvec :
      vectorSpan ℝ twentyFourCell.toSet = ⊤ :=
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top
      ℝ (E 4) (E 4) hconvexAff
  rw [ConvexPolytope.IsFullDim, ConvexPolytope.dim, hvec,
    finrank_top, finrank_euclideanSpace_fin]

private def negRootLabel (p : D4RootLabel) : D4RootLabel :=
  ⟨p.1, (!p.2.1, !p.2.2)⟩

@[simp]
private theorem rootSign_not (b : Bool) :
    rootSign (!b) = -rootSign b := by
  cases b <;> norm_num

private theorem rootVertex_negRootLabel (p : D4RootLabel) :
    rootVertex (negRootLabel p) = -rootVertex p := by
  have hpne : p.1.1.1 ≠ p.1.1.2 :=
    ne_of_lt p.1.2
  ext k
  simp only [rootVertex_apply, negRootLabel, rootSign_not]
  by_cases hi : k = p.1.1.1 <;>
    by_cases hj : k = p.1.1.2 <;>
    simp [hi, hj, hpne, hpne.symm, add_comm]

private theorem neg_image_rootVertices :
    (LinearIsometryEquiv.neg ℝ : E 4 ≃ₗᵢ[ℝ] E 4) ''
        (rootVertices : Set (E 4)) =
      (rootVertices : Set (E 4)) := by
  rw [coe_rootVertices]
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    refine ⟨negRootLabel p, ?_⟩
    exact rootVertex_negRootLabel p
  · rintro _ ⟨p, rfl⟩
    refine ⟨rootVertex (negRootLabel p), ⟨negRootLabel p, rfl⟩, ?_⟩
    rw [rootVertex_negRootLabel]
    change -(-rootVertex p) = rootVertex p
    exact neg_neg _

private theorem neg_isSymmetry :
    twentyFourCell.isSymmetry
      (LinearIsometryEquiv.neg ℝ :
        E 4 ≃ₗᵢ[ℝ] E 4).toAffineIsometryEquiv := by
  apply isSymmetry_of_image_vertices
  simpa only [twentyFourCell_vertices] using neg_image_rootVertices

@[simp]
theorem twentyFourCell_vertexCentroid :
    vertexCentroid twentyFourCell = 0 := by
  have hfix :=
    symmetry_vertexCentroid twentyFourCell
      (LinearIsometryEquiv.neg ℝ :
        E 4 ≃ₗᵢ[ℝ] E 4).toAffineIsometryEquiv
      neg_isSymmetry
  change -vertexCentroid twentyFourCell =
    vertexCentroid twentyFourCell at hfix
  ext i
  have hi := congrArg (fun x : E 4 => x i) hfix
  change -(vertexCentroid twentyFourCell i) =
    vertexCentroid twentyFourCell i at hi
  change vertexCentroid twentyFourCell i = 0
  linarith

/-- A coordinate functional on the ambient four-space. -/
noncomputable def coordinateObjective
    (a b c e : ℝ) : StrongDual ℝ (E 4) :=
  a • EuclideanSpace.proj 0 +
    b • EuclideanSpace.proj 1 +
      c • EuclideanSpace.proj 2 +
        e • EuclideanSpace.proj 3

@[simp]
theorem coordinateObjective_apply_rootVertex
    (a b c e : ℝ) (p : D4RootLabel) :
    coordinateObjective a b c e (rootVertex p) =
      a * rootVertex p 0 + b * rootVertex p 1 +
        c * rootVertex p 2 + e * rootVertex p 3 := by
  simp [coordinateObjective, smul_eq_mul]

/-- Lexicographically flattened objectives exposing a vertex, an edge, a
triangle, and an octahedral facet in one nested flag. -/
noncomputable def flagObjective (k : Fin 4) : StrongDual ℝ (E 4) :=
  if k = 0 then coordinateObjective 4 3 2 1
  else if k = 1 then coordinateObjective 3 2 2 1
  else if k = 2 then coordinateObjective 2 2 2 1
  else coordinateObjective 1 1 1 1

private noncomputable def baseVertex : E 4 :=
  rootVertex (rootLabel 0 1 (by decide) true true)

private noncomputable def edgeNewVertex : E 4 :=
  rootVertex (rootLabel 0 2 (by decide) true true)

private noncomputable def triangleNewVertex : E 4 :=
  rootVertex (rootLabel 1 2 (by decide) true true)

private noncomputable def facetNewVertex : E 4 :=
  rootVertex (rootLabel 0 3 (by decide) true true)

private noncomputable def facetVertex13 : E 4 :=
  rootVertex (rootLabel 1 3 (by decide) true true)

private noncomputable def facetVertex23 : E 4 :=
  rootVertex (rootLabel 2 3 (by decide) true true)

private noncomputable def outsideFacetVertex : E 4 :=
  rootVertex (rootLabel 0 1 (by decide) false false)

@[simp]
private theorem flagObjective_baseVertex (k : Fin 4) :
    flagObjective k baseVertex = ![7, 5, 4, 2] k := by
  fin_cases k <;>
    norm_num [flagObjective, coordinateObjective, baseVertex,
      rootLabel, rootVertex, rootSign]

private theorem rootVertex_le_flagObjective_baseVertex
    (k : Fin 4) (p : D4RootLabel) :
    flagObjective k (rootVertex p) ≤
      flagObjective k baseVertex := by
  rcases p with ⟨⟨⟨i, j⟩, hij⟩, ⟨a, b⟩⟩
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    cases a <;> cases b <;>
    norm_num at hij <;>
    norm_num [flagObjective, coordinateObjective, baseVertex,
      rootLabel, rootVertex, rootSign]

private theorem vertex_le_flagObjective_baseVertex
    (k : Fin 4) (v : E 4)
    (hv : v ∈ twentyFourCell.vertices) :
    flagObjective k v ≤ flagObjective k baseVertex := by
  rw [twentyFourCell_vertices, mem_rootVertices_iff] at hv
  rcases hv with ⟨p, rfl⟩
  exact rootVertex_le_flagObjective_baseVertex k p

/-- The four nested faces of the standard flag. -/
noncomputable def baseFace (k : Fin 4) : Set (E 4) :=
  maximizerFace twentyFourCell (flagObjective k)

private theorem baseVertex_mem_vertices :
    baseVertex ∈ twentyFourCell.vertices := by
  simp [baseVertex]

theorem baseFace_isFace (k : Fin 4) :
    twentyFourCell.IsFace (baseFace k) :=
  maximizerFace_isFace twentyFourCell (flagObjective k)
    baseVertex_mem_vertices
    (vertex_le_flagObjective_baseVertex k)

private theorem objective_eq_next_of_eq
    {k : Fin 3} {v : E 4}
    (hv : v ∈ twentyFourCell.vertices)
    (heq :
      flagObjective k.castSucc v =
        flagObjective k.castSucc baseVertex) :
    flagObjective k.succ v =
      flagObjective k.succ baseVertex := by
  rw [twentyFourCell_vertices, mem_rootVertices_iff] at hv
  rcases hv with ⟨p, rfl⟩
  rcases p with ⟨⟨⟨i, j⟩, hij⟩, ⟨a, b⟩⟩
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    cases a <;> cases b <;>
    norm_num at hij <;>
    norm_num [flagObjective, coordinateObjective, baseVertex,
      rootLabel, rootVertex, rootSign] at heq <;>
    norm_num [flagObjective, coordinateObjective, baseVertex,
      rootLabel, rootVertex, rootSign]

private theorem baseFace_subset_succ
    (k : Fin 3) :
    baseFace k.castSucc ⊆ baseFace k.succ := by
  rw [baseFace, baseFace,
    maximizerFace_eq_convexHull_filter twentyFourCell
      (flagObjective k.castSucc) baseVertex_mem_vertices
      (vertex_le_flagObjective_baseVertex k.castSucc),
    maximizerFace_eq_convexHull_filter twentyFourCell
      (flagObjective k.succ) baseVertex_mem_vertices
      (vertex_le_flagObjective_baseVertex k.succ)]
  apply convexHull_mono
  intro v hv
  simp only [Finset.mem_coe, Finset.mem_filter] at hv ⊢
  exact
    ⟨hv.1, objective_eq_next_of_eq hv.1 hv.2⟩

@[simp]
private theorem edgeNewVertex_objective :
    flagObjective 0 edgeNewVertex = 6 ∧
      flagObjective 1 edgeNewVertex = 5 := by
  norm_num [flagObjective, coordinateObjective, edgeNewVertex,
    rootLabel, rootVertex, rootSign]

@[simp]
private theorem triangleNewVertex_objective :
    flagObjective 1 triangleNewVertex = 4 ∧
      flagObjective 2 triangleNewVertex = 4 := by
  norm_num [flagObjective, coordinateObjective, triangleNewVertex,
    rootLabel, rootVertex, rootSign]

@[simp]
private theorem facetNewVertex_objective :
    flagObjective 2 facetNewVertex = 3 ∧
      flagObjective 3 facetNewVertex = 2 := by
  norm_num [flagObjective, coordinateObjective, facetNewVertex,
    rootLabel, rootVertex, rootSign]

private theorem edgeNewVertex_mem_vertices :
    edgeNewVertex ∈ twentyFourCell.vertices := by simp [edgeNewVertex]

private theorem triangleNewVertex_mem_vertices :
    triangleNewVertex ∈ twentyFourCell.vertices := by
  simp [triangleNewVertex]

private theorem facetNewVertex_mem_vertices :
    facetNewVertex ∈ twentyFourCell.vertices := by simp [facetNewVertex]

private theorem baseFace_ssubset_succ
    (k : Fin 3) :
    baseFace k.castSucc ⊂ baseFace k.succ := by
  refine ⟨baseFace_subset_succ k, ?_⟩
  intro hreverse
  fin_cases k
  · have hmem :
        edgeNewVertex ∈ baseFace 1 :=
      vertex_mem_maximizerFace twentyFourCell
        (flagObjective 1) edgeNewVertex_mem_vertices
        (by
          intro v hv
          have h :=
            vertex_le_flagObjective_baseVertex 1 v hv
          rw [flagObjective_baseVertex] at h
          norm_num at h
          simpa only [edgeNewVertex_objective.2] using h)
    have hbad := hreverse hmem
    have hle := hbad.2 baseVertex
        (subset_convexHull ℝ
          (twentyFourCell.vertices : Set (E 4))
          baseVertex_mem_vertices)
    norm_num [flagObjective, coordinateObjective, baseVertex,
      edgeNewVertex, rootLabel, rootVertex, rootSign] at hle
  · have hmem :
        triangleNewVertex ∈ baseFace 2 :=
      vertex_mem_maximizerFace twentyFourCell
        (flagObjective 2) triangleNewVertex_mem_vertices
        (by
          intro v hv
          have h :=
            vertex_le_flagObjective_baseVertex 2 v hv
          have hb : flagObjective 2 baseVertex = 4 := by
            norm_num [flagObjective, coordinateObjective, baseVertex,
              rootLabel, rootVertex, rootSign]
          rw [hb] at h
          simpa only [triangleNewVertex_objective.2] using h)
    have hbad := hreverse hmem
    have hle := hbad.2 baseVertex
      (subset_convexHull ℝ
        (twentyFourCell.vertices : Set (E 4))
        baseVertex_mem_vertices)
    norm_num [flagObjective, coordinateObjective, baseVertex,
      triangleNewVertex, rootLabel, rootVertex, rootSign] at hle
  · have hmem :
        facetNewVertex ∈ baseFace 3 :=
      vertex_mem_maximizerFace twentyFourCell
        (flagObjective 3) facetNewVertex_mem_vertices
        (by
          intro v hv
          have h :=
            vertex_le_flagObjective_baseVertex 3 v hv
          have hb : flagObjective 3 baseVertex = 2 := by
            norm_num [flagObjective, coordinateObjective, baseVertex,
              rootLabel, rootVertex, rootSign]
          rw [hb] at h
          simpa only [facetNewVertex_objective.2] using h)
    have hbad := hreverse hmem
    have hle := hbad.2 baseVertex
      (subset_convexHull ℝ
        (twentyFourCell.vertices : Set (E 4))
        baseVertex_mem_vertices)
    norm_num [flagObjective, coordinateObjective, baseVertex,
      facetNewVertex, rootLabel, rootVertex, rootSign] at hle

private theorem outsideFacetVertex_mem_vertices :
    outsideFacetVertex ∈ twentyFourCell.vertices := by
  simp [outsideFacetVertex]

private theorem baseFace_three_ssubset_toSet :
    baseFace 3 ⊂ twentyFourCell.toSet := by
  refine ⟨(baseFace_isFace 3).1.subset, ?_⟩
  intro hreverse
  have hout : outsideFacetVertex ∈ baseFace 3 :=
    hreverse
      (subset_convexHull ℝ
        (twentyFourCell.vertices : Set (E 4))
        outsideFacetVertex_mem_vertices)
  have hle := hout.2 baseVertex
    (subset_convexHull ℝ
      (twentyFourCell.vertices : Set (E 4))
      baseVertex_mem_vertices)
  norm_num [flagObjective, coordinateObjective, baseVertex,
    outsideFacetVertex, rootLabel, rootVertex, rootSign] at hle

private theorem baseFace_zero_eq_singleton :
    baseFace 0 = {baseVertex} := by
  rw [baseFace,
    maximizerFace_eq_convexHull_filter twentyFourCell
      (flagObjective 0) baseVertex_mem_vertices
      (vertex_le_flagObjective_baseVertex 0)]
  have hfilter :
      twentyFourCell.vertices.filter
          (fun v => flagObjective 0 v =
            flagObjective 0 baseVertex) =
        {baseVertex} := by
    apply Finset.Subset.antisymm
    · intro v hv
      rw [Finset.mem_filter] at hv
      have hvmem := hv.1
      have heq := hv.2
      rw [twentyFourCell_vertices, mem_rootVertices_iff] at hvmem
      rcases hvmem with ⟨p, rfl⟩
      rcases p with ⟨⟨⟨i, j⟩, hij⟩, ⟨a, b⟩⟩
      fin_cases i <;> fin_cases j <;>
        norm_num at hij <;>
        cases a <;> cases b
      all_goals
        norm_num [flagObjective, coordinateObjective, baseVertex,
          rootLabel, rootVertex, rootSign] at heq
      all_goals
        norm_num [flagObjective, coordinateObjective, baseVertex,
          rootLabel, rootVertex, rootSign]
    · intro v hv
      simp only [Finset.mem_singleton] at hv
      subst v
      rw [Finset.mem_filter]
      exact ⟨baseVertex_mem_vertices, rfl⟩
  rw [hfilter]
  simp

private theorem faceVertices_baseFace_zero :
    faceVertices twentyFourCell (baseFace 0) = {baseVertex} := by
  apply Finset.ext
  intro v
  rw [baseFace,
    mem_faceVertices_maximizerFace_iff twentyFourCell
    (flagObjective 0) baseVertex_mem_vertices
    (vertex_le_flagObjective_baseVertex 0)]
  constructor
  · rintro ⟨hv, heq⟩
    rw [twentyFourCell_vertices, mem_rootVertices_iff] at hv
    rcases hv with ⟨p, rfl⟩
    rcases p with ⟨⟨⟨i, j⟩, hij⟩, ⟨a, b⟩⟩
    fin_cases i <;> fin_cases j <;>
      norm_num at hij <;>
      cases a <;> cases b
    all_goals
      norm_num [flagObjective, coordinateObjective, baseVertex,
        rootLabel, rootVertex, rootSign] at heq
    all_goals
      norm_num [flagObjective, coordinateObjective, baseVertex,
        rootLabel, rootVertex, rootSign]
  · intro hv
    simp only [Finset.mem_singleton] at hv
    subst v
    exact ⟨baseVertex_mem_vertices, rfl⟩

private theorem faceVertices_baseFace_one :
    faceVertices twentyFourCell (baseFace 1) =
      {baseVertex, edgeNewVertex} := by
  apply Finset.ext
  intro v
  rw [baseFace,
    mem_faceVertices_maximizerFace_iff twentyFourCell
    (flagObjective 1) baseVertex_mem_vertices
    (vertex_le_flagObjective_baseVertex 1)]
  constructor
  · rintro ⟨hv, heq⟩
    rw [twentyFourCell_vertices, mem_rootVertices_iff] at hv
    rcases hv with ⟨p, rfl⟩
    rcases p with ⟨⟨⟨i, j⟩, hij⟩, ⟨a, b⟩⟩
    fin_cases i <;> fin_cases j <;>
      norm_num at hij <;>
      cases a <;> cases b <;>
      norm_num [flagObjective, coordinateObjective, baseVertex,
        edgeNewVertex, rootLabel, rootVertex, rootSign] at heq <;>
      simp [baseVertex, edgeNewVertex, rootVertex_eq_iff, rootLabel]
  · intro hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨baseVertex_mem_vertices, rfl⟩
    · exact
        ⟨edgeNewVertex_mem_vertices,
          (edgeNewVertex_objective.2.trans
            (flagObjective_baseVertex 1).symm)⟩

private theorem faceVertices_baseFace_two :
    faceVertices twentyFourCell (baseFace 2) =
      {baseVertex, edgeNewVertex, triangleNewVertex} := by
  apply Finset.ext
  intro v
  rw [baseFace,
    mem_faceVertices_maximizerFace_iff twentyFourCell
    (flagObjective 2) baseVertex_mem_vertices
    (vertex_le_flagObjective_baseVertex 2)]
  constructor
  · rintro ⟨hv, heq⟩
    rw [twentyFourCell_vertices, mem_rootVertices_iff] at hv
    rcases hv with ⟨p, rfl⟩
    rcases p with ⟨⟨⟨i, j⟩, hij⟩, ⟨a, b⟩⟩
    fin_cases i <;> fin_cases j <;>
      norm_num at hij <;>
      cases a <;> cases b <;>
      norm_num [flagObjective, coordinateObjective, baseVertex,
        edgeNewVertex, triangleNewVertex, rootLabel, rootVertex,
        rootSign] at heq <;>
      simp [baseVertex, edgeNewVertex, triangleNewVertex,
        rootVertex_eq_iff, rootLabel]
  · intro hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨baseVertex_mem_vertices, rfl⟩
    · exact
        ⟨edgeNewVertex_mem_vertices, by
          norm_num [flagObjective, coordinateObjective, baseVertex,
            edgeNewVertex, rootLabel, rootVertex, rootSign]⟩
    · exact
        ⟨triangleNewVertex_mem_vertices,
          (triangleNewVertex_objective.2.trans
            (flagObjective_baseVertex 2).symm)⟩

private theorem facetVertex13_mem_vertices :
    facetVertex13 ∈ twentyFourCell.vertices := by simp [facetVertex13]

private theorem facetVertex23_mem_vertices :
    facetVertex23 ∈ twentyFourCell.vertices := by simp [facetVertex23]

private theorem faceVertices_baseFace_three :
    faceVertices twentyFourCell (baseFace 3) =
      {baseVertex, edgeNewVertex, triangleNewVertex,
        facetNewVertex, facetVertex13, facetVertex23} := by
  apply Finset.ext
  intro v
  rw [baseFace,
    mem_faceVertices_maximizerFace_iff twentyFourCell
    (flagObjective 3) baseVertex_mem_vertices
    (vertex_le_flagObjective_baseVertex 3)]
  constructor
  · rintro ⟨hv, heq⟩
    rw [twentyFourCell_vertices, mem_rootVertices_iff] at hv
    rcases hv with ⟨p, rfl⟩
    rcases p with ⟨⟨⟨i, j⟩, hij⟩, ⟨a, b⟩⟩
    fin_cases i <;> fin_cases j <;>
      norm_num at hij <;>
      cases a <;> cases b <;>
      norm_num [flagObjective, coordinateObjective, baseVertex,
        edgeNewVertex, triangleNewVertex, facetNewVertex,
        facetVertex13, facetVertex23, rootLabel, rootVertex,
        rootSign] at heq <;>
      simp [baseVertex, edgeNewVertex, triangleNewVertex,
        facetNewVertex, facetVertex13, facetVertex23,
        rootVertex_eq_iff, rootLabel]
  · intro hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      constructor
      · simp [baseVertex, edgeNewVertex, triangleNewVertex,
          facetNewVertex, facetVertex13, facetVertex23]
      · norm_num [flagObjective, coordinateObjective, baseVertex,
          edgeNewVertex, triangleNewVertex, facetNewVertex,
          facetVertex13, facetVertex23, rootLabel, rootVertex, rootSign]

theorem baseFace_dim_eq (k : Fin 4) :
    ConvexPolytope.faceDim (baseFace k) = k.val := by
  have h01 :=
    faceDim_lt_of_ssubset twentyFourCell
      (baseFace_isFace 0) (baseFace_isFace 1)
      (baseFace_ssubset_succ 0)
  have h12 :=
    faceDim_lt_of_ssubset twentyFourCell
      (baseFace_isFace 1) (baseFace_isFace 2)
      (baseFace_ssubset_succ 1)
  have h23 :=
    faceDim_lt_of_ssubset twentyFourCell
      (baseFace_isFace 2) (baseFace_isFace 3)
      (baseFace_ssubset_succ 2)
  have h3top :=
    faceDim_lt_of_ssubset twentyFourCell
      (baseFace_isFace 3) (toSet_isFace twentyFourCell)
      baseFace_three_ssubset_toSet
  have hzero :
      ConvexPolytope.faceDim (baseFace 0) = 0 := by
    rw [baseFace_zero_eq_singleton]
    simp [ConvexPolytope.faceDim]
  have htop :
      ConvexPolytope.faceDim twentyFourCell.toSet = 4 :=
    twentyFourCell_isFullDim
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl | rfl
  · exact hzero
  · omega
  · omega
  · omega

/-- The explicit standard flag of the 24-cell. -/
noncomputable def baseFlag : twentyFourCell.Flag where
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

/-- The four face centroids in the explicit standard flag. -/
noncomputable def explicitFlagCentroid (k : Fin 4) : E 4 :=
  if k = 0 then baseVertex
  else if k = 1 then
    (2 : ℝ)⁻¹ • (baseVertex + edgeNewVertex)
  else if k = 2 then
    (3 : ℝ)⁻¹ •
      (baseVertex + edgeNewVertex + triangleNewVertex)
  else
    (6 : ℝ)⁻¹ •
      (baseVertex + edgeNewVertex + triangleNewVertex +
        facetNewVertex + facetVertex13 + facetVertex23)

@[simp]
theorem baseFlag_centroid (k : Fin 4) :
    flagCentroid twentyFourCell baseFlag k =
      explicitFlagCentroid k := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl | rfl
  · change faceCentroid twentyFourCell (baseFace 0) =
      explicitFlagCentroid 0
    rw [faceCentroid, faceVertices_baseFace_zero,
      Finset.centroid_singleton]
    simp [explicitFlagCentroid]
  · change faceCentroid twentyFourCell (baseFace 1) =
      explicitFlagCentroid 1
    rw [faceCentroid, faceVertices_baseFace_one,
      Finset.centroid_pair]
    simp [explicitFlagCentroid]
    module
  · change faceCentroid twentyFourCell (baseFace 2) =
      explicitFlagCentroid 2
    rw [faceCentroid, faceVertices_baseFace_two, Finset.centroid_def,
      Finset.affineCombination_eq_linear_combination
        ({baseVertex, edgeNewVertex,
          triangleNewVertex} : Finset (E 4)) id
        (Finset.centroidWeights ℝ
          ({baseVertex, edgeNewVertex,
            triangleNewVertex} : Finset (E 4)))
        (Finset.sum_centroidWeights_eq_one_of_nonempty
          ℝ ({baseVertex, edgeNewVertex,
            triangleNewVertex} : Finset (E 4)) (by simp))]
    simp [explicitFlagCentroid, baseVertex, edgeNewVertex,
      triangleNewVertex, rootVertex_eq_iff, rootLabel]
    module
  · change faceCentroid twentyFourCell (baseFace 3) =
      explicitFlagCentroid 3
    rw [faceCentroid, faceVertices_baseFace_three, Finset.centroid_def,
      Finset.affineCombination_eq_linear_combination
        ({baseVertex, edgeNewVertex, triangleNewVertex,
          facetNewVertex, facetVertex13,
          facetVertex23} : Finset (E 4)) id
        (Finset.centroidWeights ℝ
          ({baseVertex, edgeNewVertex, triangleNewVertex,
            facetNewVertex, facetVertex13,
            facetVertex23} : Finset (E 4)))
        (Finset.sum_centroidWeights_eq_one_of_nonempty
          ℝ ({baseVertex, edgeNewVertex, triangleNewVertex,
            facetNewVertex, facetVertex13,
            facetVertex23} : Finset (E 4)) (by simp))]
    simp [explicitFlagCentroid, baseVertex, edgeNewVertex,
      triangleNewVertex, facetNewVertex, facetVertex13,
      facetVertex23, rootVertex_eq_iff, rootLabel]
    module

@[simp]
theorem explicitFlagCentroid_apply (k j : Fin 4) :
    explicitFlagCentroid k j =
      ![![1, 1, 0, 0],
        ![1, (2 : ℝ)⁻¹, (2 : ℝ)⁻¹, 0],
        ![(3 : ℝ)⁻¹ * 2, (3 : ℝ)⁻¹ * 2,
          (3 : ℝ)⁻¹ * 2, 0],
        ![(2 : ℝ)⁻¹, (2 : ℝ)⁻¹,
          (2 : ℝ)⁻¹, (2 : ℝ)⁻¹]] k j := by
  fin_cases k <;> fin_cases j <;>
    norm_num [explicitFlagCentroid, baseVertex, edgeNewVertex,
      triangleNewVertex, facetNewVertex, facetVertex13,
      facetVertex23, rootLabel, rootVertex, rootSign]

/-- The four wall-normal displacements for the standard flag. -/
noncomputable def wallNormal (i : Fin 4) : E 4 :=
  if i = 0 then
    -EuclideanSpace.single 1 (1 : ℝ) +
      EuclideanSpace.single 2 (1 : ℝ)
  else if i = 1 then
    -(2 : ℝ)⁻¹ • EuclideanSpace.single 0 (1 : ℝ) +
      (2 : ℝ)⁻¹ • EuclideanSpace.single 1 (1 : ℝ)
  else if i = 2 then
    (3 : ℝ)⁻¹ • EuclideanSpace.single 0 (1 : ℝ) -
      (3 : ℝ)⁻¹ • EuclideanSpace.single 1 (1 : ℝ) -
        (3 : ℝ)⁻¹ • EuclideanSpace.single 2 (1 : ℝ) +
          (3 : ℝ)⁻¹ • EuclideanSpace.single 3 (1 : ℝ)
  else
    -EuclideanSpace.single 3 (1 : ℝ)

@[simp]
theorem wallNormal_apply (i k : Fin 4) :
    wallNormal i k =
      ![![0, -1, 1, 0],
        ![-(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, 0, 0],
        ![(3 : ℝ)⁻¹, -(3 : ℝ)⁻¹,
          -(3 : ℝ)⁻¹, (3 : ℝ)⁻¹],
        ![0, 0, 0, -1]] i k := by
  fin_cases i <;> fin_cases k <;>
    norm_num [wallNormal]

@[simp]
theorem wallNormal_norm_sq (i : Fin 4) :
    ‖wallNormal i‖ ^ 2 =
      ![2, (2 : ℝ)⁻¹, 4 / 9, 1] i := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  fin_cases i <;>
    norm_num [wallNormal_apply, Fin.sum_univ_succ]

private noncomputable def reflectedPoint
    (i : Fin 4) (x : E 4) (k : Fin 4) : ℝ :=
  if i = 0 then
    ![x 0, x 2, x 1, x 3] k
  else if i = 1 then
    ![x 1, x 0, x 2, x 3] k
  else if i = 2 then
    let s := x 0 - x 1 - x 2 + x 3
    ![x 0 - s / 2, x 1 + s / 2,
      x 2 + s / 2, x 3 - s / 2] k
  else
    ![x 0, x 1, x 2, -x 3] k

private def reflectedCode
    (i : Fin 4) (p : D4RootLabel) (k : Fin 4) : ℤ :=
  if i = 0 then
    ![rootCode p 0, rootCode p 2,
      rootCode p 1, rootCode p 3] k
  else if i = 1 then
    ![rootCode p 1, rootCode p 0,
      rootCode p 2, rootCode p 3] k
  else if i = 2 then
    let s := rootAlternating p
    ![rootCode p 0 - s / 2,
      rootCode p 1 + s / 2,
      rootCode p 2 + s / 2,
      rootCode p 3 - s / 2] k
  else
    ![rootCode p 0, rootCode p 1,
      rootCode p 2, -rootCode p 3] k

private theorem reflectedCode_is_root :
    ∀ i : Fin 4, ∀ p : D4RootLabel,
      ∃ q : D4RootLabel,
        ∀ k : Fin 4, rootCode q k = reflectedCode i p k := by
  decide

private noncomputable def reflectedLabel
    (i : Fin 4) (p : D4RootLabel) : D4RootLabel :=
  Classical.choose (reflectedCode_is_root i p)

@[simp]
private theorem reflectedLabel_code
    (i : Fin 4) (p : D4RootLabel) (k : Fin 4) :
    rootCode (reflectedLabel i p) k =
      reflectedCode i p k :=
  Classical.choose_spec (reflectedCode_is_root i p) k

/-- Reflection in the hyperplane perpendicular to one standard wall
normal. -/
noncomputable def wallReflection (i : Fin 4) :
    E 4 ≃ₗᵢ[ℝ] E 4 :=
  ((ℝ ∙ wallNormal i)ᗮ).reflection

private theorem wallReflection_apply
    (i : Fin 4) (x : E 4) (k : Fin 4) :
    wallReflection i x k = reflectedPoint i x k := by
  have htwo : (⟨2, by omega⟩ : Fin 4) = 2 := by
    apply Fin.ext
    rfl
  have hthree : (⟨3, by omega⟩ : Fin 4) = 3 := by
    apply Fin.ext
    rfl
  rw [wallReflection, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [wallNormal_norm_sq]
  fin_cases i <;> fin_cases k <;>
    norm_num [reflectedPoint, PiLp.inner_apply,
      wallNormal_apply, Fin.sum_univ_four]
  all_goals simp only [htwo, hthree]
  all_goals ring

attribute [-simp] rootVertex_apply in
private theorem wallReflection_rootVertex_apply
    (i : Fin 4) (p : D4RootLabel) (k : Fin 4) :
    wallReflection i (rootVertex p) k =
      (reflectedCode i p k : ℝ) := by
  rw [wallReflection_apply]
  fin_cases i
  · fin_cases k <;>
      simp [reflectedPoint, reflectedCode, rootVertex_eq_rootCode]
  · fin_cases k <;>
      simp [reflectedPoint, reflectedCode, rootVertex_eq_rootCode]
  · fin_cases k <;>
      simp [reflectedPoint, reflectedCode, rootVertex_eq_rootCode,
        rootAlternating_half_cast]
    all_goals norm_num [rootAlternating]
  · fin_cases k <;>
      simp [reflectedPoint, reflectedCode, rootVertex_eq_rootCode]

@[simp]
private theorem wallReflection_rootVertex
    (i : Fin 4) (p : D4RootLabel) :
    wallReflection i (rootVertex p) =
      rootVertex (reflectedLabel i p) := by
  ext k
  rw [wallReflection_rootVertex_apply,
    rootVertex_eq_rootCode, reflectedLabel_code]

private theorem wallReflection_image_rootVertices
    (i : Fin 4) :
    wallReflection i '' (rootVertices : Set (E 4)) =
      (rootVertices : Set (E 4)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, hx, rfl⟩
    rw [coe_rootVertices] at hx
    rcases hx with ⟨p, rfl⟩
    rw [wallReflection_rootVertex]
    simp
  · intro x hx
    have hfirst :
        wallReflection i x ∈ (rootVertices : Set (E 4)) := by
      rw [coe_rootVertices] at hx
      rcases hx with ⟨p, rfl⟩
      rw [wallReflection_rootVertex]
      simp
    refine ⟨wallReflection i x, hfirst, ?_⟩
    exact Submodule.reflection_reflection _ x

private theorem wallReflection_isSymmetry (i : Fin 4) :
    twentyFourCell.isSymmetry
      (wallReflection i).toAffineIsometryEquiv := by
  apply isSymmetry_of_image_vertices
  simpa only [twentyFourCell_vertices] using
    wallReflection_image_rootVertices i

theorem wallNormal_ne_zero (i : Fin 4) :
    wallNormal i ≠ 0 := by
  intro hzero
  have hsquare := wallNormal_norm_sq i
  rw [hzero, norm_zero, zero_pow (by norm_num)] at hsquare
  fin_cases i <;> norm_num at hsquare

/-- The negative radial coordinate is the metric coroot belonging to the
matching wall normal. -/
theorem radialCoroot_eq_wallNormal_inner
    (i : Fin 4) (x : E 4) :
    radialCoroot twentyFourCell twentyFourCell_isFullDim
        baseFlag i x =
      (2 / ‖wallNormal i‖ ^ 2) *
        inner ℝ (wallNormal i) x := by
  let B :=
    fullRadialCentroidBasis twentyFourCell
      twentyFourCell_isFullDim baseFlag
  let f : Module.Dual ℝ (E 4) :=
    radialCoroot twentyFourCell twentyFourCell_isFullDim
      baseFlag i
  let g : Module.Dual ℝ (E 4) :=
    (2 / ‖wallNormal i‖ ^ 2) •
      (innerₗ (E 4)) (wallNormal i)
  have hfg : f = g := by
    apply B.ext
    intro j
    have hf :
        f (B j) = if j = i then -1 else 0 := by
      by_cases hji : j = i
      · subst j
        simpa [f, B] using
          radialCoroot_basis_self twentyFourCell
            twentyFourCell_isFullDim baseFlag i
      · simp only [f, B, radialCoroot, LinearMap.neg_apply,
          Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply]
        simp [hji]
    have hB : B j = explicitFlagCentroid j := by
      dsimp [B]
      rw [fullRadialCentroidBasis_apply,
        twentyFourCell_vertexCentroid, sub_zero,
        baseFlag_centroid]
    rw [hf, hB]
    fin_cases i <;> fin_cases j <;>
      norm_num [g, LinearMap.smul_apply, smul_eq_mul,
        innerₗ_apply_apply, wallNormal_norm_sq,
        PiLp.inner_apply, wallNormal_apply,
        explicitFlagCentroid_apply, Fin.sum_univ_four]
  exact DFunLike.congr_fun hfg x

private noncomputable def wallGenerator (i : Fin 4) :
    Symmetry twentyFourCell :=
  ⟨(wallReflection i).toAffineIsometryEquiv,
    wallReflection_isSymmetry i⟩

private theorem wallGenerator_centered_apply
    (i : Fin 4) (x : E 4) :
    (wallGenerator i).1 x - vertexCentroid twentyFourCell =
      (x - vertexCentroid twentyFourCell) -
        radialCoroot twentyFourCell twentyFourCell_isFullDim
          baseFlag i (x - vertexCentroid twentyFourCell) •
            wallNormal i := by
  rw [twentyFourCell_vertexCentroid, sub_zero, sub_zero,
    wallGenerator, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
    wallReflection, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply,
    radialCoroot_eq_wallNormal_inner]
  have hnSq : ‖wallNormal i‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2
      (norm_ne_zero_iff.mpr (wallNormal_ne_zero i))
  field_simp [hnSq]
  module

/-- The reflection certificate for the coordinate 24-cell. -/
noncomputable def reflectionCertificate :
    FlagReflectionCertificate twentyFourCell
      twentyFourCell_isFullDim baseFlag where
  generator := wallGenerator
  normal := wallNormal
  normal_ne := wallNormal_ne_zero
  centered_apply := wallGenerator_centered_apply
  coroot_apply := radialCoroot_eq_wallNormal_inner

/-- The `D₄` root polytope is regular. -/
theorem twentyFourCell_isRegular :
    twentyFourCell.IsRegular :=
  isRegular_of_flagReflectionCertificate
    twentyFourCell twentyFourCell_isFullDim (by norm_num)
    baseFlag reflectionCertificate

/-- The regular 24-cell as an inhabitant of the benchmark type. -/
noncomputable def regularTwentyFourCell :
    regularPolytopes 4 :=
  ⟨twentyFourCell, twentyFourCell_isRegular⟩

end Submission.TwentyFourCell
