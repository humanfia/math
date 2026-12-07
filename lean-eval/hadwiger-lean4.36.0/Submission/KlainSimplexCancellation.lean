import Submission.KlainCenteredCosineRecovery
import Submission.SimplexRefinement

open LeanEval.ConvexGeometry
open scoped Classical Pointwise RealInnerProductSpace

namespace Submission

noncomputable def simplexEdgeBasis {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n) : Module.Basis (Fin n) ℝ (E n) :=
  ((simplexAffineBasis simplex).basisOf (Fin.last n)).reindex
    (finSuccAboveEquiv (Fin.last n)).symm

@[simp]
theorem simplexEdgeBasis_apply {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n) (index : Fin n) :
    simplexEdgeBasis simplex index =
      simplex.points index.castSucc - simplex.points (Fin.last n) := by
  rw [simplexEdgeBasis, Module.Basis.reindex_apply]
  simp [finSuccAboveEquiv_apply, vsub_eq_sub]

noncomputable def basisVertexSum {n : ℕ}
    (basis : Module.Basis (Fin n) ℝ (E n)) : E n :=
  ∑ index, basis index

@[simp]
theorem Module.Basis.repr_basisVertexSum {n : ℕ}
    (basis : Module.Basis (Fin n) ℝ (E n)) (index : Fin n) :
    basis.repr (basisVertexSum basis) index = 1 := by
  simp [basisVertexSum, map_sum]

@[simp]
theorem Module.Basis.sumCoords_basisVertexSum {n : ℕ}
    (basis : Module.Basis (Fin n) ℝ (E n)) :
    basis.sumCoords (basisVertexSum basis) = n := by
  simp [basisVertexSum, map_sum]

@[simp]
theorem Module.Basis.sumCoords_basisVertexSum_sub_zero {n : ℕ}
    (basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))) :
    basis.sumCoords (basisVertexSum basis - basis 0) = n + 1 := by
  rw [map_sub, Module.Basis.sumCoords_basisVertexSum,
    Module.Basis.sumCoords_self_apply]
  push_cast
  ring

theorem Module.Basis.self_mem_parallelepiped {n : ℕ}
    (basis : Module.Basis (Fin n) ℝ (E n)) (index : Fin n) :
    basis index ∈ parallelepiped basis := by
  rw [parallelepiped_basis_eq]
  intro other
  rw [Module.Basis.repr_self_apply]
  split <;> norm_num

theorem Module.Basis.vertexSum_mem_parallelepiped {n : ℕ}
    (basis : Module.Basis (Fin n) ℝ (E n)) :
    basisVertexSum basis ∈ parallelepiped basis := by
  rw [parallelepiped_basis_eq]
  intro index
  simp

theorem Module.Basis.vertexSum_sub_self_mem_parallelepiped {n : ℕ}
    (basis : Module.Basis (Fin n) ℝ (E n)) (index : Fin n) :
    basisVertexSum basis - basis index ∈ parallelepiped basis := by
  rw [parallelepiped_basis_eq]
  intro other
  rw [map_sub]
  change basis.repr (basisVertexSum basis) other -
      basis.repr (basis index) other ∈ Set.Icc (0 : ℝ) 1
  rw [Module.Basis.repr_basisVertexSum,
    Module.Basis.repr_self_apply]
  split <;> norm_num

noncomputable def basisParallelotopeBody {n : ℕ}
    (basis : Module.Basis (Fin n) ℝ (E n)) : ConvexBody (E n) where
  carrier := parallelepiped basis
  convex' := convex_parallelepiped basis
  isCompact' := basis.parallelepiped.isCompact
  nonempty' := by
    refine ⟨0, ?_⟩
    rw [parallelepiped_basis_eq]
    simp

@[simp]
theorem coe_basisParallelotopeBody {n : ℕ}
    (basis : Module.Basis (Fin n) ℝ (E n)) :
    (basisParallelotopeBody basis : Set (E n)) = parallelepiped basis :=
  rfl

noncomputable def basisParallelotopeLower {n : ℕ}
    (basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))) :
    ConvexBody (E (n + 2)) where
  carrier :=
    parallelepiped basis ∩ basis.sumCoords ⁻¹' Set.Iic 1
  convex' :=
    (convex_parallelepiped basis).inter
      ((convex_Iic (1 : ℝ)).linear_preimage basis.sumCoords)
  isCompact' :=
    basis.parallelepiped.isCompact.inter_right
      (isClosed_Iic.preimage basis.sumCoords.continuous_of_finiteDimensional)
  nonempty' := by
    refine ⟨0, ?_, ?_⟩
    · rw [parallelepiped_basis_eq]
      simp
    · simp

noncomputable def basisParallelotopeUpper {n : ℕ}
    (basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))) :
    ConvexBody (E (n + 2)) where
  carrier :=
    parallelepiped basis ∩ basis.sumCoords ⁻¹' Set.Ici 1
  convex' :=
    (convex_parallelepiped basis).inter
      ((convex_Ici (1 : ℝ)).linear_preimage basis.sumCoords)
  isCompact' :=
    basis.parallelepiped.isCompact.inter_right
      (isClosed_Ici.preimage basis.sumCoords.continuous_of_finiteDimensional)
  nonempty' := by
    refine ⟨basis 0, ?_, ?_⟩
    · exact Module.Basis.self_mem_parallelepiped basis 0
    · simp

noncomputable def basisParallelotopeMiddle {n : ℕ}
    (basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))) :
    ConvexBody (E (n + 2)) where
  carrier :=
    parallelepiped basis ∩
      basis.sumCoords ⁻¹' Set.Icc 1 (n + 1 : ℝ)
  convex' :=
    (convex_parallelepiped basis).inter
      ((convex_Icc (1 : ℝ) (n + 1 : ℝ)).linear_preimage basis.sumCoords)
  isCompact' :=
    basis.parallelepiped.isCompact.inter_right
      (isClosed_Icc.preimage basis.sumCoords.continuous_of_finiteDimensional)
  nonempty' := by
    refine ⟨basis 0, ?_, ?_⟩
    · exact Module.Basis.self_mem_parallelepiped basis 0
    · simp

noncomputable def basisParallelotopeReflected {n : ℕ}
    (basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))) :
    ConvexBody (E (n + 2)) where
  carrier :=
    parallelepiped basis ∩
      basis.sumCoords ⁻¹' Set.Ici (n + 1 : ℝ)
  convex' :=
    (convex_parallelepiped basis).inter
      ((convex_Ici (n + 1 : ℝ)).linear_preimage basis.sumCoords)
  isCompact' :=
    basis.parallelepiped.isCompact.inter_right
      (isClosed_Ici.preimage basis.sumCoords.continuous_of_finiteDimensional)
  nonempty' := by
    refine ⟨basisVertexSum basis, ?_, ?_⟩
    · exact Module.Basis.vertexSum_mem_parallelepiped basis
    · change (n + 1 : ℝ) ≤
        basis.sumCoords (basisVertexSum basis)
      rw [Module.Basis.sumCoords_basisVertexSum]
      push_cast
      linarith

noncomputable def basisParallelotopeLevelOne {n : ℕ}
    (basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))) :
    ConvexBody (E (n + 2)) where
  carrier :=
    parallelepiped basis ∩ basis.sumCoords ⁻¹' ({1} : Set ℝ)
  convex' :=
    (convex_parallelepiped basis).inter
      ((convex_singleton (1 : ℝ)).linear_preimage basis.sumCoords)
  isCompact' :=
    basis.parallelepiped.isCompact.inter_right
      (isClosed_singleton.preimage
        basis.sumCoords.continuous_of_finiteDimensional)
  nonempty' := by
    refine ⟨basis 0, ?_, ?_⟩
    · exact Module.Basis.self_mem_parallelepiped basis 0
    · simp

noncomputable def basisParallelotopeLevelTop {n : ℕ}
    (basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))) :
    ConvexBody (E (n + 2)) where
  carrier :=
    parallelepiped basis ∩
      basis.sumCoords ⁻¹' ({(n + 1 : ℝ)} : Set ℝ)
  convex' :=
    (convex_parallelepiped basis).inter
      ((convex_singleton (n + 1 : ℝ)).linear_preimage basis.sumCoords)
  isCompact' :=
    basis.parallelepiped.isCompact.inter_right
      (isClosed_singleton.preimage
        basis.sumCoords.continuous_of_finiteDimensional)
  nonempty' := by
    refine ⟨basisVertexSum basis - basis 0, ?_, ?_⟩
    · exact Module.Basis.vertexSum_sub_self_mem_parallelepiped basis 0
    · exact Module.Basis.sumCoords_basisVertexSum_sub_zero basis

@[simp]
theorem mem_basisParallelotopeBody {n : ℕ}
    {basis : Module.Basis (Fin n) ℝ (E n)} {point : E n} :
    point ∈ basisParallelotopeBody basis ↔
      ∀ index, basis.repr point index ∈ Set.Icc (0 : ℝ) 1 := by
  rw [show point ∈ basisParallelotopeBody basis ↔
      point ∈ parallelepiped basis by rfl,
    parallelepiped_basis_eq]
  rfl

@[simp]
theorem mem_basisParallelotopeLower {n : ℕ}
    {basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))}
    {point : E (n + 2)} :
    point ∈ basisParallelotopeLower basis ↔
      (∀ index, basis.repr point index ∈ Set.Icc (0 : ℝ) 1) ∧
        basis.sumCoords point ≤ 1 := by
  rw [show point ∈ basisParallelotopeLower basis ↔
      point ∈ parallelepiped basis ∧ basis.sumCoords point ∈ Set.Iic 1 by rfl,
    parallelepiped_basis_eq]
  rfl

@[simp]
theorem mem_basisParallelotopeUpper {n : ℕ}
    {basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))}
    {point : E (n + 2)} :
    point ∈ basisParallelotopeUpper basis ↔
      (∀ index, basis.repr point index ∈ Set.Icc (0 : ℝ) 1) ∧
        1 ≤ basis.sumCoords point := by
  rw [show point ∈ basisParallelotopeUpper basis ↔
      point ∈ parallelepiped basis ∧ basis.sumCoords point ∈ Set.Ici 1 by rfl,
    parallelepiped_basis_eq]
  rfl

@[simp]
theorem mem_basisParallelotopeMiddle {n : ℕ}
    {basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))}
    {point : E (n + 2)} :
    point ∈ basisParallelotopeMiddle basis ↔
      (∀ index, basis.repr point index ∈ Set.Icc (0 : ℝ) 1) ∧
        1 ≤ basis.sumCoords point ∧
          basis.sumCoords point ≤ (n + 1 : ℝ) := by
  rw [show point ∈ basisParallelotopeMiddle basis ↔
      point ∈ parallelepiped basis ∧
        basis.sumCoords point ∈ Set.Icc 1 (n + 1 : ℝ) by rfl,
    parallelepiped_basis_eq]
  rfl

@[simp]
theorem mem_basisParallelotopeReflected {n : ℕ}
    {basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))}
    {point : E (n + 2)} :
    point ∈ basisParallelotopeReflected basis ↔
      (∀ index, basis.repr point index ∈ Set.Icc (0 : ℝ) 1) ∧
        (n + 1 : ℝ) ≤ basis.sumCoords point := by
  rw [show point ∈ basisParallelotopeReflected basis ↔
      point ∈ parallelepiped basis ∧
        basis.sumCoords point ∈ Set.Ici (n + 1 : ℝ) by rfl,
    parallelepiped_basis_eq]
  rfl

@[simp]
theorem mem_basisParallelotopeLevelOne {n : ℕ}
    {basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))}
    {point : E (n + 2)} :
    point ∈ basisParallelotopeLevelOne basis ↔
      (∀ index, basis.repr point index ∈ Set.Icc (0 : ℝ) 1) ∧
        basis.sumCoords point = 1 := by
  rw [show point ∈ basisParallelotopeLevelOne basis ↔
      point ∈ parallelepiped basis ∧ basis.sumCoords point ∈ ({1} : Set ℝ) by
        rfl,
    parallelepiped_basis_eq]
  rfl

@[simp]
theorem mem_basisParallelotopeLevelTop {n : ℕ}
    {basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))}
    {point : E (n + 2)} :
    point ∈ basisParallelotopeLevelTop basis ↔
      (∀ index, basis.repr point index ∈ Set.Icc (0 : ℝ) 1) ∧
        basis.sumCoords point = (n + 1 : ℝ) := by
  rw [show point ∈ basisParallelotopeLevelTop basis ↔
      point ∈ parallelepiped basis ∧
        basis.sumCoords point ∈ ({(n + 1 : ℝ)} : Set ℝ) by rfl,
    parallelepiped_basis_eq]
  rfl

theorem basisParallelotope_sumCoords_le {n : ℕ}
    {basis : Module.Basis (Fin n) ℝ (E n)} {point : E n}
    (hpoint : point ∈ basisParallelotopeBody basis) :
    basis.sumCoords point ≤ n := by
  rw [Module.Basis.coe_sumCoords_of_fintype]
  simp only [LinearMap.coe_sum, Finset.sum_apply, Module.Basis.coord_apply]
  calc
    ∑ index, basis.repr point index ≤ ∑ _index : Fin n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro index _
      exact (mem_basisParallelotopeBody.mp hpoint index).2
    _ = n := by simp

theorem basisParallelotopeBody_union {n : ℕ}
    (basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))) :
    (basisParallelotopeBody basis : Set (E (n + 2))) =
      (basisParallelotopeLower basis : Set (E (n + 2))) ∪
        (basisParallelotopeUpper basis : Set (E (n + 2))) := by
  apply Set.ext
  intro point
  change point ∈ basisParallelotopeBody basis ↔
    point ∈ basisParallelotopeLower basis ∨
      point ∈ basisParallelotopeUpper basis
  rw [mem_basisParallelotopeBody,
    mem_basisParallelotopeLower, mem_basisParallelotopeUpper]
  constructor
  · intro hpoint
    rcases le_total (basis.sumCoords point) 1 with hle | hge
    · exact Or.inl ⟨hpoint, hle⟩
    · exact Or.inr ⟨hpoint, hge⟩
  · rintro (hpoint | hpoint) <;> exact hpoint.1

theorem basisParallelotopeLevelOne_inter {n : ℕ}
    (basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))) :
    (basisParallelotopeLevelOne basis : Set (E (n + 2))) =
      (basisParallelotopeLower basis : Set (E (n + 2))) ∩
        (basisParallelotopeUpper basis : Set (E (n + 2))) := by
  apply Set.ext
  intro point
  change point ∈ basisParallelotopeLevelOne basis ↔
    point ∈ basisParallelotopeLower basis ∧
      point ∈ basisParallelotopeUpper basis
  rw [mem_basisParallelotopeLevelOne,
    mem_basisParallelotopeLower, mem_basisParallelotopeUpper]
  constructor
  · rintro ⟨hpoint, hlevel⟩
    exact ⟨⟨hpoint, hlevel.le⟩, ⟨hpoint, hlevel.ge⟩⟩
  · rintro ⟨⟨hpoint, hle⟩, ⟨_, hge⟩⟩
    exact ⟨hpoint, le_antisymm hle hge⟩

theorem basisParallelotopeUpper_union {n : ℕ}
    (basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))) :
    (basisParallelotopeUpper basis : Set (E (n + 2))) =
      (basisParallelotopeMiddle basis : Set (E (n + 2))) ∪
        (basisParallelotopeReflected basis : Set (E (n + 2))) := by
  apply Set.ext
  intro point
  change point ∈ basisParallelotopeUpper basis ↔
    point ∈ basisParallelotopeMiddle basis ∨
      point ∈ basisParallelotopeReflected basis
  rw [mem_basisParallelotopeUpper,
    mem_basisParallelotopeMiddle, mem_basisParallelotopeReflected]
  constructor
  · rintro ⟨hpoint, hlower⟩
    rcases le_total (basis.sumCoords point) (n + 1 : ℝ) with hle | hge
    · exact Or.inl ⟨hpoint, hlower, hle⟩
    · exact Or.inr ⟨hpoint, hge⟩
  · rintro (hpoint | hpoint)
    · exact ⟨hpoint.1, hpoint.2.1⟩
    · have hone : (1 : ℝ) ≤ (n : ℝ) + 1 := by
        have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
        linarith
      exact ⟨hpoint.1, le_trans hone hpoint.2⟩

theorem basisParallelotopeLevelTop_inter {n : ℕ}
    (basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))) :
    (basisParallelotopeLevelTop basis : Set (E (n + 2))) =
      (basisParallelotopeMiddle basis : Set (E (n + 2))) ∩
        (basisParallelotopeReflected basis : Set (E (n + 2))) := by
  apply Set.ext
  intro point
  change point ∈ basisParallelotopeLevelTop basis ↔
    point ∈ basisParallelotopeMiddle basis ∧
      point ∈ basisParallelotopeReflected basis
  rw [mem_basisParallelotopeLevelTop,
    mem_basisParallelotopeMiddle, mem_basisParallelotopeReflected]
  constructor
  · rintro ⟨hpoint, hlevel⟩
    have hone : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
      linarith
    exact
      ⟨⟨hpoint, by rw [hlevel]; exact hone, hlevel.le⟩,
        ⟨hpoint, hlevel.ge⟩⟩
  · rintro ⟨⟨hpoint, _, hle⟩, ⟨_, hge⟩⟩
    exact ⟨hpoint, le_antisymm hle hge⟩

noncomputable def basisCoordinateHyperplane {n : ℕ}
    (basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2)))
    (point : E (n + 2)) : AffineSubspace ℝ (E (n + 2)) :=
  AffineSubspace.mk' point (LinearMap.ker basis.sumCoords)

theorem mem_basisCoordinateHyperplane_iff {n : ℕ}
    (basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2)))
    (base point : E (n + 2)) :
    point ∈ basisCoordinateHyperplane basis base ↔
      basis.sumCoords point = basis.sumCoords base := by
  rw [basisCoordinateHyperplane, AffineSubspace.mem_mk', LinearMap.mem_ker]
  change basis.sumCoords (point - base) = 0 ↔ _
  rw [map_sub]
  exact sub_eq_zero

theorem basisCoordinateHyperplane_ne_top {n : ℕ}
    (basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2)))
    (point : E (n + 2)) :
    basisCoordinateHyperplane basis point ≠ ⊤ := by
  intro htop
  have hmem : point + basis 0 ∈ basisCoordinateHyperplane basis point := by
    rw [htop]
    exact AffineSubspace.mem_top ℝ _ _
  rw [mem_basisCoordinateHyperplane_iff, map_add,
    Module.Basis.sumCoords_self_apply] at hmem
  linarith

theorem basisParallelotopeLevelOne_affineSpan_ne_top {n : ℕ}
    (basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))) :
    affineSpan ℝ (basisParallelotopeLevelOne basis : Set (E (n + 2))) ≠ ⊤ := by
  have hsubset :
      (basisParallelotopeLevelOne basis : Set (E (n + 2))) ⊆
        basisCoordinateHyperplane basis (basis 0) := by
    intro point hpoint
    apply (mem_basisCoordinateHyperplane_iff basis (basis 0) point).2
    rw [Module.Basis.sumCoords_self_apply]
    exact (mem_basisParallelotopeLevelOne.mp hpoint).2
  have hle :
      affineSpan ℝ (basisParallelotopeLevelOne basis : Set (E (n + 2))) ≤
        basisCoordinateHyperplane basis (basis 0) :=
    affineSpan_le.mpr hsubset
  intro htop
  apply basisCoordinateHyperplane_ne_top basis (basis 0)
  apply top_unique
  rw [← htop]
  exact hle

theorem basisParallelotopeLevelTop_affineSpan_ne_top {n : ℕ}
    (basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))) :
    affineSpan ℝ (basisParallelotopeLevelTop basis : Set (E (n + 2))) ≠ ⊤ := by
  let base := basisVertexSum basis - basis 0
  have hsubset :
      (basisParallelotopeLevelTop basis : Set (E (n + 2))) ⊆
        basisCoordinateHyperplane basis base := by
    intro point hpoint
    apply (mem_basisCoordinateHyperplane_iff basis base point).2
    rw [show basis.sumCoords base = (n + 1 : ℝ) by
      exact Module.Basis.sumCoords_basisVertexSum_sub_zero basis]
    exact (mem_basisParallelotopeLevelTop.mp hpoint).2
  have hle :
      affineSpan ℝ (basisParallelotopeLevelTop basis : Set (E (n + 2))) ≤
        basisCoordinateHyperplane basis base :=
    affineSpan_le.mpr hsubset
  intro htop
  apply basisCoordinateHyperplane_ne_top basis base
  apply top_unique
  rw [← htop]
  exact hle

noncomputable def basisParallelotopeCutTree {n : ℕ}
    (basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))) :
    ConvexCutTree (basisParallelotopeBody basis) :=
  .split (basisParallelotopeBody basis) (basisParallelotopeLevelOne basis)
    (basisParallelotopeLower basis) (basisParallelotopeUpper basis)
    (basisParallelotopeBody_union basis)
    (basisParallelotopeLevelOne_inter basis)
    (basisParallelotopeLevelOne_affineSpan_ne_top basis)
    (.leaf (basisParallelotopeLower basis))
    (.split (basisParallelotopeUpper basis) (basisParallelotopeLevelTop basis)
      (basisParallelotopeMiddle basis) (basisParallelotopeReflected basis)
      (basisParallelotopeUpper_union basis)
      (basisParallelotopeLevelTop_inter basis)
      (basisParallelotopeLevelTop_affineSpan_ne_top basis)
      (.leaf (basisParallelotopeMiddle basis))
      (.leaf (basisParallelotopeReflected basis)))

@[simp]
theorem basisParallelotopeCutTree_leaves {n : ℕ}
    (basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))) :
    (basisParallelotopeCutTree basis).leaves =
      [basisParallelotopeLower basis, basisParallelotopeMiddle basis,
        basisParallelotopeReflected basis] :=
  rfl

theorem mem_negBody_iff {n : ℕ} (body : ConvexBody (E n))
    (point : E n) :
    point ∈ negBody body ↔ -point ∈ body :=
  Iff.rfl

@[simp]
theorem Module.Basis.repr_basisVertexSum_sub {n : ℕ}
    (basis : Module.Basis (Fin n) ℝ (E n))
    (point : E n) (index : Fin n) :
    basis.repr (basisVertexSum basis - point) index =
      1 - basis.repr point index := by
  rw [map_sub]
  change basis.repr (basisVertexSum basis) index -
    basis.repr point index = _
  rw [Module.Basis.repr_basisVertexSum]

@[simp]
theorem Module.Basis.repr_neg_sub_basisVertexSum {n : ℕ}
    (basis : Module.Basis (Fin n) ℝ (E n))
    (point : E n) (index : Fin n) :
    basis.repr (-(point - basisVertexSum basis)) index =
      1 - basis.repr point index := by
  rw [map_neg, map_sub]
  change -(basis.repr point index -
    basis.repr (basisVertexSum basis) index) = _
  rw [Module.Basis.repr_basisVertexSum]
  ring

theorem basisParallelotopeBody_reflection {n : ℕ}
    (basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2)))
    (point : E (n + 2)) :
    basisVertexSum basis - point ∈ basisParallelotopeBody basis ↔
      point ∈ basisParallelotopeBody basis := by
  rw [mem_basisParallelotopeBody, mem_basisParallelotopeBody]
  constructor
  · intro hpoint index
    have hcoord := hpoint index
    rw [Module.Basis.repr_basisVertexSum_sub] at hcoord
    constructor <;> linarith [hcoord.1, hcoord.2]
  · intro hpoint index
    have hcoord := hpoint index
    rw [Module.Basis.repr_basisVertexSum_sub]
    constructor <;> linarith [hcoord.1, hcoord.2]

theorem basisParallelotopeMiddle_reflection {n : ℕ}
    (basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2)))
    (point : E (n + 2)) :
    basisVertexSum basis - point ∈ basisParallelotopeMiddle basis ↔
      point ∈ basisParallelotopeMiddle basis := by
  rw [mem_basisParallelotopeMiddle, mem_basisParallelotopeMiddle]
  have hsum :
      basis.sumCoords (basisVertexSum basis - point) =
        (n : ℝ) + 2 - basis.sumCoords point := by
    rw [map_sub, Module.Basis.sumCoords_basisVertexSum]
    push_cast
    ring
  constructor
  · rintro ⟨hpoint, hlower, hupper⟩
    refine ⟨?_, ?_, ?_⟩
    · intro index
      have hcoord := hpoint index
      rw [Module.Basis.repr_basisVertexSum_sub] at hcoord
      constructor <;> linarith [hcoord.1, hcoord.2]
    · rw [hsum] at hupper
      linarith
    · rw [hsum] at hlower
      linarith
  · rintro ⟨hpoint, hlower, hupper⟩
    refine ⟨?_, ?_, ?_⟩
    · intro index
      rw [Module.Basis.repr_basisVertexSum_sub]
      have hcoord := hpoint index
      constructor <;> linarith [hcoord.1, hcoord.2]
    · rw [hsum]
      linarith
    · rw [hsum]
      linarith

noncomputable def basisParallelotopeCenter {n : ℕ}
    (basis : Module.Basis (Fin n) ℝ (E n)) : E n :=
  (2 : ℝ)⁻¹ • basisVertexSum basis

noncomputable def centeredBasisParallelotopeBody {n : ℕ}
    (basis : Module.Basis (Fin n) ℝ (E n)) : ConvexBody (E n) :=
  translateBody (basisParallelotopeBody basis)
    (-basisParallelotopeCenter basis)

noncomputable def centeredBasisParallelotopeMiddle {n : ℕ}
    (basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))) :
    ConvexBody (E (n + 2)) :=
  translateBody (basisParallelotopeMiddle basis)
    (-basisParallelotopeCenter basis)

theorem negBody_centeredBasisParallelotopeBody {n : ℕ}
    (basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))) :
    negBody (centeredBasisParallelotopeBody basis) =
      centeredBasisParallelotopeBody basis := by
  apply ConvexBody.ext
  apply Set.ext
  intro point
  change point ∈ negBody (centeredBasisParallelotopeBody basis) ↔
    point ∈ centeredBasisParallelotopeBody basis
  rw [mem_negBody_iff, centeredBasisParallelotopeBody,
    mem_translateBody_iff, mem_translateBody_iff]
  have hshift :
      -point - -basisParallelotopeCenter basis =
        basisVertexSum basis -
          (point - -basisParallelotopeCenter basis) := by
    simp only [basisParallelotopeCenter]
    norm_num
    module
  rw [hshift, basisParallelotopeBody_reflection]

theorem negBody_centeredBasisParallelotopeMiddle {n : ℕ}
    (basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))) :
    negBody (centeredBasisParallelotopeMiddle basis) =
      centeredBasisParallelotopeMiddle basis := by
  apply ConvexBody.ext
  apply Set.ext
  intro point
  change point ∈ negBody (centeredBasisParallelotopeMiddle basis) ↔
    point ∈ centeredBasisParallelotopeMiddle basis
  rw [mem_negBody_iff, centeredBasisParallelotopeMiddle,
    mem_translateBody_iff, mem_translateBody_iff]
  have hshift :
      -point - -basisParallelotopeCenter basis =
        basisVertexSum basis -
          (point - -basisParallelotopeCenter basis) := by
    simp only [basisParallelotopeCenter]
    norm_num
    module
  rw [hshift, basisParallelotopeMiddle_reflection]

theorem basisParallelotopeReflected_eq {n : ℕ}
    (basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))) :
    basisParallelotopeReflected basis =
      translateBody (negBody (basisParallelotopeLower basis))
        (basisVertexSum basis) := by
  apply ConvexBody.ext
  apply Set.ext
  intro point
  change point ∈ basisParallelotopeReflected basis ↔
    point ∈ translateBody (negBody (basisParallelotopeLower basis))
      (basisVertexSum basis)
  rw [mem_basisParallelotopeReflected, mem_translateBody_iff,
    mem_negBody_iff, mem_basisParallelotopeLower]
  have hcoord (index : Fin (n + 2)) :
      basis.repr (-(point - basisVertexSum basis)) index =
        1 - basis.repr point index := by
    exact Module.Basis.repr_neg_sub_basisVertexSum basis point index
  have hsum :
      basis.sumCoords (-(point - basisVertexSum basis)) =
        (n : ℝ) + 2 - basis.sumCoords point := by
    rw [map_neg, map_sub, Module.Basis.sumCoords_basisVertexSum]
    push_cast
    ring
  constructor
  · rintro ⟨hpoint, htop⟩
    refine ⟨?_, ?_⟩
    · intro index
      rw [hcoord]
      have hindex := hpoint index
      constructor <;> linarith [hindex.1, hindex.2]
    · rw [hsum]
      linarith
  · rintro ⟨hpoint, htop⟩
    refine ⟨?_, ?_⟩
    · intro index
      have hindex := hpoint index
      rw [hcoord] at hindex
      constructor <;> linarith [hindex.1, hindex.2]
    · rw [hsum] at htop
      linarith

theorem normalizeSimpleValuation_basisParallelotopeLower_eq_zero
    {n : ℕ} (hlower : NormalizedSimpleClassification (n + 1))
    (f : valuations (n + 2))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 2)) → ℝ))
    (basis : Module.Basis (Fin (n + 2)) ℝ (E (n + 2))) :
    (normalizeSimpleValuation f : ConvexBody (E (n + 2)) → ℝ)
        (basisParallelotopeLower basis) = 0 := by
  let normalized := normalizeSimpleValuation f
  have hnormalizedSimple :
      IsSimpleValuation (normalized : ConvexBody (E (n + 2)) → ℝ) :=
    normalizeSimpleValuation_isSimple f hsimple
  have hrootCentered :
      (normalized : ConvexBody (E (n + 2)) → ℝ)
          (centeredBasisParallelotopeBody basis) = 0 :=
    normalizeSimpleValuation_originSymmetric_eq_zero hlower f hsimple
      (centeredBasisParallelotopeBody basis)
      (negBody_centeredBasisParallelotopeBody basis)
  have hroot :
      (normalized : ConvexBody (E (n + 2)) → ℝ)
          (basisParallelotopeBody basis) = 0 := by
    rw [← hrootCentered]
    exact (valuation_translateBody normalized
      (basisParallelotopeBody basis) (-basisParallelotopeCenter basis)).symm
  have hmiddleCentered :
      (normalized : ConvexBody (E (n + 2)) → ℝ)
          (centeredBasisParallelotopeMiddle basis) = 0 :=
    normalizeSimpleValuation_originSymmetric_eq_zero hlower f hsimple
      (centeredBasisParallelotopeMiddle basis)
      (negBody_centeredBasisParallelotopeMiddle basis)
  have hmiddle :
      (normalized : ConvexBody (E (n + 2)) → ℝ)
          (basisParallelotopeMiddle basis) = 0 := by
    rw [← hmiddleCentered]
    exact (valuation_translateBody normalized
      (basisParallelotopeMiddle basis) (-basisParallelotopeCenter basis)).symm
  have hreflected :
      (normalized : ConvexBody (E (n + 2)) → ℝ)
          (basisParallelotopeReflected basis) =
        (normalized : ConvexBody (E (n + 2)) → ℝ)
          (basisParallelotopeLower basis) := by
    rw [basisParallelotopeReflected_eq, valuation_translateBody,
      valuation_negBody]
  have hcut :=
    (basisParallelotopeCutTree basis).simpleValuation_eq_sum
      normalized hnormalizedSimple
  simp only [basisParallelotopeCutTree_leaves, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hcut
  rw [hroot, hmiddle, hreflected] at hcut
  change (normalized : ConvexBody (E (n + 2)) → ℝ)
    (basisParallelotopeLower basis) = 0
  linarith

theorem Module.Basis.sum_repr_eq_sumCoords {n : ℕ}
    (basis : Module.Basis (Fin n) ℝ (E n)) (point : E n) :
    (∑ index, basis.repr point index) = basis.sumCoords point := by
  rw [Module.Basis.coe_sumCoords_of_fintype]
  simp only [LinearMap.coe_sum, Finset.sum_apply, Module.Basis.coord_apply]

noncomputable def simplexEdgeWeight {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n) (point : E n)
    (index : Fin (n + 1)) : ℝ :=
  if hlast : index = Fin.last n then
    1 - (simplexEdgeBasis simplex).sumCoords point
  else
    (simplexEdgeBasis simplex).repr point
      (Fin.castLT index (Fin.val_lt_last hlast))

@[simp]
theorem simplexEdgeWeight_castSucc {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n) (point : E n)
    (index : Fin n) :
    simplexEdgeWeight simplex point index.castSucc =
      (simplexEdgeBasis simplex).repr point index := by
  simp [simplexEdgeWeight]

@[simp]
theorem simplexEdgeWeight_last {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n) (point : E n) :
    simplexEdgeWeight simplex point (Fin.last n) =
      1 - (simplexEdgeBasis simplex).sumCoords point := by
  simp [simplexEdgeWeight]

theorem simplexEdgeWeight_sum {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n) (point : E n) :
    ∑ index, simplexEdgeWeight simplex point index = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [simplexEdgeWeight_castSucc, simplexEdgeWeight_last]
  rw [Module.Basis.sum_repr_eq_sumCoords]
  ring

theorem simplexEdge_affineCombination_eq {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n) (point : E n) :
    Finset.univ.affineCombination ℝ simplex.points
        (simplexEdgeWeight simplex point) =
      point + simplex.points (Fin.last n) := by
  let basis := simplexEdgeBasis simplex
  let base := simplex.points (Fin.last n)
  have hbasis := Module.Basis.sum_repr basis point
  have hsum := simplexEdgeWeight_sum simplex point
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum,
    Fin.sum_univ_castSucc]
  simp only [simplexEdgeWeight_castSucc, simplexEdgeWeight_last]
  change
    (∑ index, basis.repr point index • simplex.points index.castSucc) +
        (1 - basis.sumCoords point) • base =
      point + base
  rw [← Module.Basis.sum_repr_eq_sumCoords basis point]
  have hedge :
      ∑ index, basis.repr point index •
          (simplex.points index.castSucc - base) = point := by
    simpa only [basis, base, simplexEdgeBasis_apply] using hbasis
  calc
    (∑ index, basis.repr point index • simplex.points index.castSucc) +
          (1 - ∑ index, basis.repr point index) • base =
        (∑ index, basis.repr point index •
          (simplex.points index.castSucc - base)) + base := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
      module
    _ = point + base := by rw [hedge]

theorem mem_basisParallelotopeLower_simplexEdgeBasis_iff {n : ℕ}
    (simplex : Affine.Simplex ℝ (E (n + 2)) (n + 2))
    (point : E (n + 2)) :
    point ∈ basisParallelotopeLower (simplexEdgeBasis simplex) ↔
      point + simplex.points (Fin.last (n + 2)) ∈ simplex.closedInterior := by
  let basis := simplexEdgeBasis simplex
  let base := simplex.points (Fin.last (n + 2))
  have hsum := simplexEdgeWeight_sum simplex point
  rw [← simplexEdge_affineCombination_eq simplex point,
    simplex.affineCombination_mem_closedInterior_iff hsum]
  constructor
  · intro hpoint index
    rcases Fin.eq_castSucc_or_eq_last index with ⟨edge, rfl⟩ | rfl
    · simpa only [simplexEdgeWeight_castSucc] using
        (mem_basisParallelotopeLower.mp hpoint).1 edge
    · rw [simplexEdgeWeight_last]
      have hnonnegative :
          0 ≤ basis.sumCoords point := by
        rw [← Module.Basis.sum_repr_eq_sumCoords]
        exact Finset.sum_nonneg fun edge _ =>
          ((mem_basisParallelotopeLower.mp hpoint).1 edge).1
      constructor
      · linarith [(mem_basisParallelotopeLower.mp hpoint).2]
      · linarith
  · intro hweights
    apply mem_basisParallelotopeLower.mpr
    constructor
    · intro edge
      simpa only [simplexEdgeWeight_castSucc] using hweights edge.castSucc
    · have hlast := hweights (Fin.last (n + 2))
      rw [simplexEdgeWeight_last] at hlast
      linarith [hlast.1]

theorem basisParallelotopeLower_simplexEdgeBasis_eq {n : ℕ}
    (simplex : Affine.Simplex ℝ (E (n + 2)) (n + 2)) :
    basisParallelotopeLower (simplexEdgeBasis simplex) =
      translateBody (simplexBody simplex)
        (-simplex.points (Fin.last (n + 2))) := by
  apply ConvexBody.ext
  apply Set.ext
  intro point
  change point ∈ basisParallelotopeLower (simplexEdgeBasis simplex) ↔
    point ∈ translateBody (simplexBody simplex)
      (-simplex.points (Fin.last (n + 2)))
  rw [mem_basisParallelotopeLower_simplexEdgeBasis_iff,
    mem_translateBody_iff]
  change point + simplex.points (Fin.last (n + 2)) ∈ simplex.closedInterior ↔
    point - -simplex.points (Fin.last (n + 2)) ∈ simplex.closedInterior
  abel_nf

theorem normalizeSimpleValuation_simplexBody_eq_zero_add_two
    {n : ℕ} (hlower : NormalizedSimpleClassification (n + 1))
    (f : valuations (n + 2))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 2)) → ℝ))
    (simplex : Affine.Simplex ℝ (E (n + 2)) (n + 2)) :
    (normalizeSimpleValuation f : ConvexBody (E (n + 2)) → ℝ)
        (simplexBody simplex) = 0 := by
  let normalized := normalizeSimpleValuation f
  have hlowerZero :=
    normalizeSimpleValuation_basisParallelotopeLower_eq_zero
      hlower f hsimple (simplexEdgeBasis simplex)
  rw [basisParallelotopeLower_simplexEdgeBasis_eq,
    valuation_translateBody] at hlowerZero
  exact hlowerZero

end Submission
