import Submission.SimplexParameterizedEdgeSplit

open LeanEval.ConvexGeometry
open scoped Classical RealInnerProductSpace

namespace Submission

structure SimplexOrProperCutDecomposition {n : ℕ}
    (root : ConvexBody (E n)) where
  tree : ConvexCutTree root
  leaf_simplex_or_proper :
    ∀ leaf ∈ tree.leaves,
      (∃ simplex : Affine.Simplex ℝ (E n) n,
        leaf = simplexBody simplex) ∨
      affineSpan ℝ (leaf : Set (E n)) ≠ ⊤

structure NonemptySimplexHalfspaceData {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (normal : E n) (level : ℝ) where
  point : E n
  point_mem : point ∈ simplex.closedInterior
  point_le : ⟪normal, point⟫ ≤ level

namespace NonemptySimplexHalfspaceData

noncomputable def coordinate {n : ℕ}
    {simplex : Affine.Simplex ℝ (E n) n}
    {normal : E n} {level : ℝ}
    (_data : NonemptySimplexHalfspaceData simplex normal level) :
    E n →ₗ[ℝ] ℝ :=
  (innerSL ℝ normal).toLinearMap

@[simp]
theorem coordinate_apply {n : ℕ}
    {simplex : Affine.Simplex ℝ (E n) n}
    {normal : E n} {level : ℝ}
    (data : NonemptySimplexHalfspaceData simplex normal level)
    (point : E n) :
    data.coordinate point = ⟪normal, point⟫ :=
  rfl

noncomputable def body {n : ℕ}
    {simplex : Affine.Simplex ℝ (E n) n}
    {normal : E n} {level : ℝ}
    (data : NonemptySimplexHalfspaceData simplex normal level) :
    ConvexBody (E n) where
  carrier :=
    simplex.closedInterior ∩ data.coordinate ⁻¹' Set.Iic level
  convex' := by
    have hsimplex : Convex ℝ simplex.closedInterior := by
      rw [← simplex.convexHull_eq_closedInterior]
      exact convex_convexHull ℝ _
    exact hsimplex.inter ((convex_Iic level).linear_preimage data.coordinate)
  isCompact' :=
    simplex.isCompact_closedInterior.inter_right
      (isClosed_Iic.preimage data.coordinate.continuous_of_finiteDimensional)
  nonempty' := ⟨data.point, data.point_mem, data.point_le⟩

@[simp]
theorem coe_body {n : ℕ}
    {simplex : Affine.Simplex ℝ (E n) n}
    {normal : E n} {level : ℝ}
    (data : NonemptySimplexHalfspaceData simplex normal level) :
    (data.body : Set (E n)) =
      simplex.closedInterior ∩
        {point : E n | ⟪normal, point⟫ ≤ level} :=
  rfl

end NonemptySimplexHalfspaceData

noncomputable def simplexOffLevelVertices {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (normal : E n) (level : ℝ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun index =>
    ⟪normal, simplex.points index⟫ ≠ level

@[simp]
theorem mem_simplexOffLevelVertices_iff {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (normal : E n) (level : ℝ) (index : Fin (n + 1)) :
    index ∈ simplexOffLevelVertices simplex normal level ↔
      ⟪normal, simplex.points index⟫ ≠ level := by
  simp [simplexOffLevelVertices]

noncomputable def simplexCrossingParameter {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (normal : E n) (level : ℝ)
    (above below : Fin (n + 1)) : ℝ :=
  (⟪normal, simplex.points above⟫ - level) /
    (⟪normal, simplex.points above⟫ -
      ⟪normal, simplex.points below⟫)

theorem simplexCrossingParameter_pos {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (normal : E n) (level : ℝ)
    (above below : Fin (n + 1))
    (habove : level < ⟪normal, simplex.points above⟫)
    (hbelow : ⟪normal, simplex.points below⟫ < level) :
    0 < simplexCrossingParameter simplex normal level above below := by
  apply div_pos
  · linarith
  · linarith

theorem simplexCrossingParameter_lt_one {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (normal : E n) (level : ℝ)
    (above below : Fin (n + 1))
    (habove : level < ⟪normal, simplex.points above⟫)
    (hbelow : ⟪normal, simplex.points below⟫ < level) :
    simplexCrossingParameter simplex normal level above below < 1 := by
  rw [simplexCrossingParameter]
  apply (div_lt_one (by linarith)).2
  linarith

theorem inner_lineMap_simplexCrossingParameter {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (normal : E n) (level : ℝ)
    (above below : Fin (n + 1))
    (habove : level < ⟪normal, simplex.points above⟫)
    (hbelow : ⟪normal, simplex.points below⟫ < level) :
    ⟪normal,
      AffineMap.lineMap
        (simplex.points above) (simplex.points below)
        (simplexCrossingParameter simplex normal level above below)⟫ =
      level := by
  rw [AffineMap.lineMap_apply_module', inner_add_right,
    inner_smul_right, inner_sub_right, simplexCrossingParameter]
  have hdenominator :
      ⟪normal, simplex.points above⟫ -
        ⟪normal, simplex.points below⟫ ≠ 0 := by
    linarith
  field_simp [hdenominator]
  ring

theorem parameterizedEdgeSplitLeft_offLevelVertices {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (normal : E n) (level : ℝ)
    (above below : Fin (n + 1))
    (habove : level < ⟪normal, simplex.points above⟫)
    (hbelow : ⟪normal, simplex.points below⟫ < level) :
    simplexOffLevelVertices
        (parameterizedEdgeSplitLeftSimplex simplex above below
          (simplexCrossingParameter simplex normal level above below)
          (simplexCrossingParameter_pos
            simplex normal level above below habove hbelow))
        normal level =
      (simplexOffLevelVertices simplex normal level).erase below := by
  let parameter :=
    simplexCrossingParameter simplex normal level above below
  let hparameter :=
    simplexCrossingParameter_pos
      simplex normal level above below habove hbelow
  ext index
  by_cases hindex : index = below
  · subst index
    simp only [mem_simplexOffLevelVertices_iff,
      parameterizedEdgeSplitLeftSimplex_points_split,
      Finset.mem_erase, ne_eq, not_true_eq_false, false_and]
    rw [inner_lineMap_simplexCrossingParameter
      simplex normal level above below habove hbelow]
    simp
  · rw [mem_simplexOffLevelVertices_iff, Finset.mem_erase,
      mem_simplexOffLevelVertices_iff,
      parameterizedEdgeSplitLeftSimplex_points_of_ne
        simplex above below index parameter hparameter hindex]
    simp [hindex]

theorem parameterizedEdgeSplitRight_offLevelVertices {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (normal : E n) (level : ℝ)
    (above below : Fin (n + 1))
    (habove : level < ⟪normal, simplex.points above⟫)
    (hbelow : ⟪normal, simplex.points below⟫ < level) :
    simplexOffLevelVertices
        (parameterizedEdgeSplitRightSimplex simplex above below
          (simplexCrossingParameter simplex normal level above below)
          (simplexCrossingParameter_lt_one
            simplex normal level above below habove hbelow))
        normal level =
      (simplexOffLevelVertices simplex normal level).erase above := by
  let parameter :=
    simplexCrossingParameter simplex normal level above below
  let hparameter :=
    simplexCrossingParameter_lt_one
      simplex normal level above below habove hbelow
  ext index
  by_cases hindex : index = above
  · subst index
    simp only [mem_simplexOffLevelVertices_iff,
      parameterizedEdgeSplitRightSimplex_points_split,
      Finset.mem_erase, ne_eq, not_true_eq_false, false_and]
    rw [inner_lineMap_simplexCrossingParameter
      simplex normal level above below habove hbelow]
    simp
  · rw [mem_simplexOffLevelVertices_iff, Finset.mem_erase,
      mem_simplexOffLevelVertices_iff,
      parameterizedEdgeSplitRightSimplex_points_of_ne
        simplex above below index parameter hparameter hindex]
    simp [hindex]

theorem parameterizedEdgeSplitLeft_offLevelVertices_card_lt {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (normal : E n) (level : ℝ)
    (above below : Fin (n + 1))
    (habove : level < ⟪normal, simplex.points above⟫)
    (hbelow : ⟪normal, simplex.points below⟫ < level) :
    (simplexOffLevelVertices
      (parameterizedEdgeSplitLeftSimplex simplex above below
        (simplexCrossingParameter simplex normal level above below)
        (simplexCrossingParameter_pos
          simplex normal level above below habove hbelow))
      normal level).card <
      (simplexOffLevelVertices simplex normal level).card := by
  rw [parameterizedEdgeSplitLeft_offLevelVertices
    simplex normal level above below habove hbelow]
  exact Finset.card_erase_lt_of_mem
    ((mem_simplexOffLevelVertices_iff
      simplex normal level below).2 hbelow.ne)

theorem parameterizedEdgeSplitRight_offLevelVertices_card_lt {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (normal : E n) (level : ℝ)
    (above below : Fin (n + 1))
    (habove : level < ⟪normal, simplex.points above⟫)
    (hbelow : ⟪normal, simplex.points below⟫ < level) :
    (simplexOffLevelVertices
      (parameterizedEdgeSplitRightSimplex simplex above below
        (simplexCrossingParameter simplex normal level above below)
        (simplexCrossingParameter_lt_one
          simplex normal level above below habove hbelow))
      normal level).card <
      (simplexOffLevelVertices simplex normal level).card := by
  rw [parameterizedEdgeSplitRight_offLevelVertices
    simplex normal level above below habove hbelow]
  exact Finset.card_erase_lt_of_mem
    ((mem_simplexOffLevelVertices_iff
      simplex normal level above).2 habove.ne')

theorem inner_le_of_mem_simplex_closedInterior_of_vertices_le {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (normal : E n) (level : ℝ)
    (hvertices :
      ∀ index : Fin (n + 1),
        ⟪normal, simplex.points index⟫ ≤ level)
    {point : E n} (hpoint : point ∈ simplex.closedInterior) :
    ⟪normal, point⟫ ≤ level := by
  rw [← simplex.convexHull_eq_closedInterior] at hpoint
  refine (convexHull_min (t := {x : E n | ⟪normal, x⟫ ≤ level}) ?_ ?_) hpoint
  · rintro vertex ⟨index, rfl⟩
    exact hvertices index
  · exact (convex_Iic level).linear_preimage
      (innerSL ℝ normal).toLinearMap

theorem inner_ge_of_mem_simplex_closedInterior_of_vertices_ge {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (normal : E n) (level : ℝ)
    (hvertices :
      ∀ index : Fin (n + 1),
        level ≤ ⟪normal, simplex.points index⟫)
    {point : E n} (hpoint : point ∈ simplex.closedInterior) :
    level ≤ ⟪normal, point⟫ := by
  rw [← simplex.convexHull_eq_closedInterior] at hpoint
  refine (convexHull_min (t := {x : E n | level ≤ ⟪normal, x⟫}) ?_ ?_) hpoint
  · rintro vertex ⟨index, rfl⟩
    exact hvertices index
  · exact (convex_Ici level).linear_preimage
      (innerSL ℝ normal).toLinearMap

theorem NonemptySimplexHalfspaceData.body_eq_simplexBody_of_vertices_le
    {n : ℕ} {simplex : Affine.Simplex ℝ (E n) n}
    {normal : E n} {level : ℝ}
    (data : NonemptySimplexHalfspaceData simplex normal level)
    (hvertices :
      ∀ index : Fin (n + 1),
        ⟪normal, simplex.points index⟫ ≤ level) :
    data.body = simplexBody simplex := by
  apply ConvexBody.ext
  ext point
  simp only [NonemptySimplexHalfspaceData.coe_body,
    coe_simplexBody, Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · exact And.left
  · intro hpoint
    exact ⟨hpoint,
      inner_le_of_mem_simplex_closedInterior_of_vertices_le
        simplex normal level hvertices hpoint⟩

theorem NonemptySimplexHalfspaceData.body_affineSpan_ne_top_of_vertices_ge
    {n : ℕ} {simplex : Affine.Simplex ℝ (E n) n}
    {normal : E n} {level : ℝ}
    (data : NonemptySimplexHalfspaceData simplex normal level)
    (hvertices :
      ∀ index : Fin (n + 1),
        level ≤ ⟪normal, simplex.points index⟫)
    (above : Fin (n + 1))
    (habove : level < ⟪normal, simplex.points above⟫) :
    affineSpan ℝ (data.body : Set (E n)) ≠ ⊤ := by
  have hpoint_ge :
      level ≤ ⟪normal, data.point⟫ :=
    inner_ge_of_mem_simplex_closedInterior_of_vertices_ge
      simplex normal level hvertices data.point_mem
  have hpoint_eq : ⟪normal, data.point⟫ = level :=
    le_antisymm data.point_le hpoint_ge
  have hnormal : normal ≠ 0 := by
    intro hzero
    subst normal
    have hpoint_le := data.point_le
    simp only [inner_zero_left] at habove hpoint_le
    linarith
  have hsubset :
      (data.body : Set (E n)) ⊆
        innerAffineHyperplane normal data.point := by
    intro point hpoint
    apply (mem_innerAffineHyperplane_iff normal data.point point).2
    rw [hpoint_eq]
    exact le_antisymm hpoint.2
      (inner_ge_of_mem_simplex_closedInterior_of_vertices_ge
        simplex normal level hvertices hpoint.1)
  have hle :
      affineSpan ℝ (data.body : Set (E n)) ≤
        innerAffineHyperplane normal data.point :=
    affineSpan_le.mpr hsubset
  intro htop
  apply innerAffineHyperplane_ne_top hnormal data.point
  apply top_unique
  rw [← htop]
  exact hle

noncomputable def simplexInsideCutDecomposition
    {n : ℕ} {simplex : Affine.Simplex ℝ (E n) n}
    {normal : E n} {level : ℝ}
    (data : NonemptySimplexHalfspaceData simplex normal level)
    (hvertices :
      ∀ index : Fin (n + 1),
        ⟪normal, simplex.points index⟫ ≤ level) :
    SimplexOrProperCutDecomposition data.body where
  tree := .leaf data.body
  leaf_simplex_or_proper := by
    intro leaf hleaf
    simp only [ConvexCutTree.leaves_leaf, List.mem_singleton] at hleaf
    subst leaf
    left
    exact ⟨simplex, data.body_eq_simplexBody_of_vertices_le hvertices⟩

noncomputable def simplexProperCutDecomposition
    {n : ℕ} {simplex : Affine.Simplex ℝ (E n) n}
    {normal : E n} {level : ℝ}
    (data : NonemptySimplexHalfspaceData simplex normal level)
    (hvertices :
      ∀ index : Fin (n + 1),
        level ≤ ⟪normal, simplex.points index⟫)
    (above : Fin (n + 1))
    (habove : level < ⟪normal, simplex.points above⟫) :
    SimplexOrProperCutDecomposition data.body where
  tree := .leaf data.body
  leaf_simplex_or_proper := by
    intro leaf hleaf
    simp only [ConvexCutTree.leaves_leaf, List.mem_singleton] at hleaf
    subst leaf
    right
    exact data.body_affineSpan_ne_top_of_vertices_ge
      hvertices above habove

noncomputable def parameterizedEdgeSplitLeftHalfspaceData
    {n : ℕ} {simplex : Affine.Simplex ℝ (E n) n}
    {normal : E n} {level : ℝ}
    (_data : NonemptySimplexHalfspaceData simplex normal level)
    (above below : Fin (n + 1))
    (habove : level < ⟪normal, simplex.points above⟫)
    (hbelow : ⟪normal, simplex.points below⟫ < level) :
    NonemptySimplexHalfspaceData
      (parameterizedEdgeSplitLeftSimplex simplex above below
        (simplexCrossingParameter simplex normal level above below)
        (simplexCrossingParameter_pos
          simplex normal level above below habove hbelow))
      normal level where
  point :=
    AffineMap.lineMap (simplex.points above) (simplex.points below)
      (simplexCrossingParameter simplex normal level above below)
  point_mem := by
    rw [← parameterizedEdgeSplitLeftSimplex_points_split]
    exact (parameterizedEdgeSplitLeftSimplex simplex above below
      (simplexCrossingParameter simplex normal level above below)
      (simplexCrossingParameter_pos
        simplex normal level above below habove hbelow)).point_mem_closedInterior below
  point_le :=
    (inner_lineMap_simplexCrossingParameter
      simplex normal level above below habove hbelow).le

noncomputable def parameterizedEdgeSplitRightHalfspaceData
    {n : ℕ} {simplex : Affine.Simplex ℝ (E n) n}
    {normal : E n} {level : ℝ}
    (_data : NonemptySimplexHalfspaceData simplex normal level)
    (above below : Fin (n + 1))
    (habove : level < ⟪normal, simplex.points above⟫)
    (hbelow : ⟪normal, simplex.points below⟫ < level) :
    NonemptySimplexHalfspaceData
      (parameterizedEdgeSplitRightSimplex simplex above below
        (simplexCrossingParameter simplex normal level above below)
        (simplexCrossingParameter_lt_one
          simplex normal level above below habove hbelow))
      normal level where
  point :=
    AffineMap.lineMap (simplex.points above) (simplex.points below)
      (simplexCrossingParameter simplex normal level above below)
  point_mem := by
    rw [← parameterizedEdgeSplitRightSimplex_points_split]
    exact (parameterizedEdgeSplitRightSimplex simplex above below
      (simplexCrossingParameter simplex normal level above below)
      (simplexCrossingParameter_lt_one
        simplex normal level above below habove hbelow)).point_mem_closedInterior above
  point_le :=
    (inner_lineMap_simplexCrossingParameter
      simplex normal level above below habove hbelow).le

noncomputable def simplexHalfspaceSplitInterfaceBody
    {n : ℕ} {simplex : Affine.Simplex ℝ (E n) n}
    {normal : E n} {level : ℝ}
    (data : NonemptySimplexHalfspaceData simplex normal level)
    (above below : Fin (n + 1))
    (habove : level < ⟪normal, simplex.points above⟫)
    (hbelow : ⟪normal, simplex.points below⟫ < level) :
    ConvexBody (E n) where
  carrier :=
    ((parameterizedEdgeSplitLeftHalfspaceData
      data above below habove hbelow).body : Set (E n)) ∩
      ((parameterizedEdgeSplitRightHalfspaceData
        data above below habove hbelow).body : Set (E n))
  convex' :=
    (parameterizedEdgeSplitLeftHalfspaceData
      data above below habove hbelow).body.convex.inter
      (parameterizedEdgeSplitRightHalfspaceData
        data above below habove hbelow).body.convex
  isCompact' :=
    (parameterizedEdgeSplitLeftHalfspaceData
      data above below habove hbelow).body.isCompact.inter
      (parameterizedEdgeSplitRightHalfspaceData
        data above below habove hbelow).body.isCompact
  nonempty' := by
    let point :=
      AffineMap.lineMap (simplex.points above) (simplex.points below)
        (simplexCrossingParameter simplex normal level above below)
    refine ⟨point, ?_, ?_⟩
    · exact ⟨
        (parameterizedEdgeSplitLeftHalfspaceData
          data above below habove hbelow).point_mem,
        (parameterizedEdgeSplitLeftHalfspaceData
          data above below habove hbelow).point_le⟩
    · exact ⟨
        (parameterizedEdgeSplitRightHalfspaceData
          data above below habove hbelow).point_mem,
        (parameterizedEdgeSplitRightHalfspaceData
          data above below habove hbelow).point_le⟩

theorem simplexHalfspaceSplit_body_union
    {n : ℕ} {simplex : Affine.Simplex ℝ (E n) n}
    {normal : E n} {level : ℝ}
    (data : NonemptySimplexHalfspaceData simplex normal level)
    (above below : Fin (n + 1))
    (habove : level < ⟪normal, simplex.points above⟫)
    (hbelow : ⟪normal, simplex.points below⟫ < level) :
    (data.body : Set (E n)) =
      ((parameterizedEdgeSplitLeftHalfspaceData
        data above below habove hbelow).body : Set (E n)) ∪
      ((parameterizedEdgeSplitRightHalfspaceData
        data above below habove hbelow).body : Set (E n)) := by
  let parameter :=
    simplexCrossingParameter simplex normal level above below
  let hparameter0 :=
    simplexCrossingParameter_pos
      simplex normal level above below habove hbelow
  let hparameter1 :=
    simplexCrossingParameter_lt_one
      simplex normal level above below habove hbelow
  have habove_below : above ≠ below := by
    intro heq
    subst below
    linarith
  ext point
  change
    (point ∈ simplex.closedInterior ∧ ⟪normal, point⟫ ≤ level) ↔
      (point ∈
          (parameterizedEdgeSplitLeftSimplex
            simplex above below parameter hparameter0).closedInterior ∧
        ⟪normal, point⟫ ≤ level) ∨
      (point ∈
          (parameterizedEdgeSplitRightSimplex
            simplex above below parameter hparameter1).closedInterior ∧
        ⟪normal, point⟫ ≤ level)
  constructor
  · rintro ⟨hpoint, hle⟩
    rw [parameterizedEdgeSplit_closedInterior_union
      simplex above below habove_below parameter hparameter0 hparameter1] at hpoint
    rcases hpoint with hpoint | hpoint
    · exact Or.inl ⟨hpoint, hle⟩
    · exact Or.inr ⟨hpoint, hle⟩
  · rintro (⟨hpoint, hle⟩ | ⟨hpoint, hle⟩)
    · exact ⟨
        (parameterizedEdgeSplit_closedInterior_union
          simplex above below habove_below parameter
          hparameter0 hparameter1).symm ▸ Or.inl hpoint,
        hle⟩
    · exact ⟨
        (parameterizedEdgeSplit_closedInterior_union
          simplex above below habove_below parameter
          hparameter0 hparameter1).symm ▸ Or.inr hpoint,
        hle⟩

theorem simplexHalfspaceSplit_body_inter
    {n : ℕ} {simplex : Affine.Simplex ℝ (E n) n}
    {normal : E n} {level : ℝ}
    (data : NonemptySimplexHalfspaceData simplex normal level)
    (above below : Fin (n + 1))
    (habove : level < ⟪normal, simplex.points above⟫)
    (hbelow : ⟪normal, simplex.points below⟫ < level) :
    (simplexHalfspaceSplitInterfaceBody
        data above below habove hbelow : Set (E n)) =
      ((parameterizedEdgeSplitLeftHalfspaceData
        data above below habove hbelow).body : Set (E n)) ∩
      ((parameterizedEdgeSplitRightHalfspaceData
        data above below habove hbelow).body : Set (E n)) :=
  rfl

theorem simplexHalfspaceSplitInterface_affineSpan_ne_top
    {n : ℕ} {simplex : Affine.Simplex ℝ (E n) n}
    {normal : E n} {level : ℝ}
    (data : NonemptySimplexHalfspaceData simplex normal level)
    (above below : Fin (n + 1))
    (habove : level < ⟪normal, simplex.points above⟫)
    (hbelow : ⟪normal, simplex.points below⟫ < level) :
    affineSpan ℝ
        (simplexHalfspaceSplitInterfaceBody
          data above below habove hbelow : Set (E n)) ≠
      ⊤ := by
  let parameter :=
    simplexCrossingParameter simplex normal level above below
  let hparameter0 :=
    simplexCrossingParameter_pos
      simplex normal level above below habove hbelow
  let hparameter1 :=
    simplexCrossingParameter_lt_one
      simplex normal level above below habove hbelow
  have habove_below : above ≠ below := by
    intro heq
    subst below
    linarith
  have hsubset :
      (simplexHalfspaceSplitInterfaceBody
        data above below habove hbelow : Set (E n)) ⊆
        (parameterizedEdgeSplitInterfaceBody
          simplex above below parameter hparameter0 hparameter1 : Set (E n)) := by
    intro point hpoint
    exact ⟨hpoint.1.1, hpoint.2.1⟩
  have hle :
      affineSpan ℝ
          (simplexHalfspaceSplitInterfaceBody
            data above below habove hbelow : Set (E n)) ≤
        affineSpan ℝ
          (parameterizedEdgeSplitInterfaceBody
            simplex above below parameter hparameter0 hparameter1 : Set (E n)) :=
    affineSpan_mono ℝ hsubset
  intro htop
  apply parameterizedEdgeSplitInterface_affineSpan_ne_top
    simplex above below habove_below parameter hparameter0 hparameter1
  apply top_unique
  rw [← htop]
  exact hle

noncomputable def combineSimplexHalfspaceCutDecompositions
    {n : ℕ} {simplex : Affine.Simplex ℝ (E n) n}
    {normal : E n} {level : ℝ}
    (data : NonemptySimplexHalfspaceData simplex normal level)
    (above below : Fin (n + 1))
    (habove : level < ⟪normal, simplex.points above⟫)
    (hbelow : ⟪normal, simplex.points below⟫ < level)
    (left :
      SimplexOrProperCutDecomposition
        (parameterizedEdgeSplitLeftHalfspaceData
          data above below habove hbelow).body)
    (right :
      SimplexOrProperCutDecomposition
        (parameterizedEdgeSplitRightHalfspaceData
          data above below habove hbelow).body) :
    SimplexOrProperCutDecomposition data.body where
  tree :=
    .split data.body
      (simplexHalfspaceSplitInterfaceBody
        data above below habove hbelow)
      (parameterizedEdgeSplitLeftHalfspaceData
        data above below habove hbelow).body
      (parameterizedEdgeSplitRightHalfspaceData
        data above below habove hbelow).body
      (simplexHalfspaceSplit_body_union
        data above below habove hbelow)
      (simplexHalfspaceSplit_body_inter
        data above below habove hbelow)
      (simplexHalfspaceSplitInterface_affineSpan_ne_top
        data above below habove hbelow)
      left.tree right.tree
  leaf_simplex_or_proper := by
    intro leaf hleaf
    simp only [ConvexCutTree.leaves_split, List.mem_append] at hleaf
    rcases hleaf with hleaf | hleaf
    · exact left.leaf_simplex_or_proper leaf hleaf
    · exact right.leaf_simplex_or_proper leaf hleaf

theorem nonempty_simplexHalfspaceCutDecomposition
    {n : ℕ} {simplex : Affine.Simplex ℝ (E n) n}
    {normal : E n} {level : ℝ}
    (data : NonemptySimplexHalfspaceData simplex normal level) :
    Nonempty (SimplexOrProperCutDecomposition data.body) := by
  induction hmeasure :
      (simplexOffLevelVertices simplex normal level).card
      using Nat.strong_induction_on generalizing simplex with
  | ind measure inductionHypothesis =>
      by_cases haboveExists :
          ∃ above : Fin (n + 1),
            level < ⟪normal, simplex.points above⟫
      · obtain ⟨above, habove⟩ := haboveExists
        by_cases hbelowExists :
            ∃ below : Fin (n + 1),
              ⟪normal, simplex.points below⟫ < level
        · obtain ⟨below, hbelow⟩ := hbelowExists
          let leftData :=
            parameterizedEdgeSplitLeftHalfspaceData
              data above below habove hbelow
          let rightData :=
            parameterizedEdgeSplitRightHalfspaceData
              data above below habove hbelow
          have hleftMeasure :
              (simplexOffLevelVertices
                (parameterizedEdgeSplitLeftSimplex simplex above below
                  (simplexCrossingParameter simplex normal level above below)
                  (simplexCrossingParameter_pos
                    simplex normal level above below habove hbelow))
                normal level).card < measure := by
            rw [← hmeasure]
            exact parameterizedEdgeSplitLeft_offLevelVertices_card_lt
              simplex normal level above below habove hbelow
          have hrightMeasure :
              (simplexOffLevelVertices
                (parameterizedEdgeSplitRightSimplex simplex above below
                  (simplexCrossingParameter simplex normal level above below)
                  (simplexCrossingParameter_lt_one
                    simplex normal level above below habove hbelow))
                normal level).card < measure := by
            rw [← hmeasure]
            exact parameterizedEdgeSplitRight_offLevelVertices_card_lt
              simplex normal level above below habove hbelow
          obtain ⟨left⟩ :=
            inductionHypothesis _ hleftMeasure leftData rfl
          obtain ⟨right⟩ :=
            inductionHypothesis _ hrightMeasure rightData rfl
          exact ⟨combineSimplexHalfspaceCutDecompositions
            data above below habove hbelow left right⟩
        · have hvertices :
              ∀ index : Fin (n + 1),
                level ≤ ⟪normal, simplex.points index⟫ := by
            intro index
            exact le_of_not_gt (fun hbelow =>
              hbelowExists ⟨index, hbelow⟩)
          exact ⟨simplexProperCutDecomposition
            data hvertices above habove⟩
      · have hvertices :
            ∀ index : Fin (n + 1),
              ⟪normal, simplex.points index⟫ ≤ level := by
          intro index
          exact le_of_not_gt (fun habove =>
            haboveExists ⟨index, habove⟩)
        exact ⟨simplexInsideCutDecomposition data hvertices⟩

noncomputable def simplexHalfspaceCutDecomposition
    {n : ℕ} {simplex : Affine.Simplex ℝ (E n) n}
    {normal : E n} {level : ℝ}
    (data : NonemptySimplexHalfspaceData simplex normal level) :
    SimplexOrProperCutDecomposition data.body :=
  Classical.choice (nonempty_simplexHalfspaceCutDecomposition data)

noncomputable def simplexHalfspaceSet {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (normal : E n) (level : ℝ) : Set (E n) :=
  simplex.closedInterior ∩
    {point : E n | ⟪normal, point⟫ ≤ level}

structure SimplexHalfspaceCutResult {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (normal : E n) (level : ℝ) where
  body : ConvexBody (E n)
  carrier_eq :
    (body : Set (E n)) = simplexHalfspaceSet simplex normal level
  decomposition : SimplexOrProperCutDecomposition body

theorem inner_gt_of_mem_simplex_closedInterior_of_vertices_gt {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (normal : E n) (level : ℝ)
    (hvertices :
      ∀ index : Fin (n + 1),
        level < ⟪normal, simplex.points index⟫)
    {point : E n} (hpoint : point ∈ simplex.closedInterior) :
    level < ⟪normal, point⟫ := by
  rw [← simplex.convexHull_eq_closedInterior] at hpoint
  refine (convexHull_min (t := {x : E n | level < ⟪normal, x⟫}) ?_ ?_) hpoint
  · rintro vertex ⟨index, rfl⟩
    exact hvertices index
  · exact (convex_Ioi level).linear_preimage
      (innerSL ℝ normal).toLinearMap

theorem simplexHalfspaceSet_empty_or_nonempty_result {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (normal : E n) (level : ℝ) :
    simplexHalfspaceSet simplex normal level = ∅ ∨
      Nonempty (SimplexHalfspaceCutResult simplex normal level) := by
  by_cases hvertexExists :
      ∃ index : Fin (n + 1),
        ⟪normal, simplex.points index⟫ ≤ level
  · obtain ⟨index, hindex⟩ := hvertexExists
    let data : NonemptySimplexHalfspaceData simplex normal level := {
      point := simplex.points index
      point_mem := simplex.point_mem_closedInterior index
      point_le := hindex
    }
    right
    exact ⟨{
      body := data.body
      carrier_eq := rfl
      decomposition := simplexHalfspaceCutDecomposition data
    }⟩
  · left
    ext point
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hpoint
    have hvertices :
        ∀ index : Fin (n + 1),
          level < ⟪normal, simplex.points index⟫ := by
      intro index
      exact lt_of_not_ge (fun hindex =>
        hvertexExists ⟨index, hindex⟩)
    exact (not_lt_of_ge hpoint.2)
      (inner_gt_of_mem_simplex_closedInterior_of_vertices_gt
        simplex normal level hvertices hpoint.1)

theorem SimplexOrProperCutDecomposition.normalized_eq_zero
    {n : ℕ} {root : ConvexBody (E (n + 2))}
    (decomposition : SimplexOrProperCutDecomposition root)
    (hlower : NormalizedSimpleClassification (n + 1))
    (f : valuations (n + 2))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 2)) → ℝ)) :
    (normalizeSimpleValuation f : ConvexBody (E (n + 2)) → ℝ) root = 0 := by
  let normalized := normalizeSimpleValuation f
  have hnormalizedSimple :
      IsSimpleValuation (normalized : ConvexBody (E (n + 2)) → ℝ) :=
    normalizeSimpleValuation_isSimple f hsimple
  rw [decomposition.tree.simpleValuation_eq_sum normalized hnormalizedSimple]
  apply List.sum_eq_zero
  intro value hvalue
  rw [List.mem_map] at hvalue
  obtain ⟨leaf, hleaf, rfl⟩ := hvalue
  rcases decomposition.leaf_simplex_or_proper leaf hleaf with
    ⟨simplex, rfl⟩ | hproper
  · exact normalizeSimpleValuation_simplexBody_eq_zero_add_two
      hlower f hsimple simplex
  · exact hnormalizedSimple leaf hproper

end Submission
