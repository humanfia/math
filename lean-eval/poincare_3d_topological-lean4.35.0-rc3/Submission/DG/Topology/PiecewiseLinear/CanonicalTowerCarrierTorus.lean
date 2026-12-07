-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/PlanarChainUnion.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerCarrierTorus.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.ConsecutiveCellUnion
import Submission.DG.Topology.PiecewiseLinear.IsSpineRevolutionOfOfMemCellInterior
import Submission.DG.Topology.PiecewiseLinear.Section34OuterTorusTransport
import Submission.DG.Topology.PiecewiseLinear.PseudoCell

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PlanarChainUnion.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem isTopologicalCell_planar_union {A B : Set E3}
    (hA : IsTopologicalCell 2 A) (hB : IsTopologicalCell 2 B)
    (hAB : IsTopologicalCell 2 (A ∩ B))
    (hAp : ∀ p ∈ A, p 2 = 0) (hBp : ∀ p ∈ B, p 2 = 0) :
    IsTopologicalCell 2 (A ∪ B) := by
  have hInt : IsTopologicalCell 2 (planarProjection '' A ∩ planarProjection '' B) := by
    rw [← planarProjection_image_inter hAp hBp]
    exact isTopologicalCell_of_planarProjection (fun p hp => hAp p hp.1) hAB
  have hproj := PlanarJordan.isTopologicalCell_union_of_isTopologicalCell_inter
    (isTopologicalCell_of_planarProjection hAp hA)
    (isTopologicalCell_of_planarProjection hBp hB) hInt
  have himage : planarPoint '' (planarProjection '' A ∪ planarProjection '' B) = A ∪ B := by
    rw [image_union, planarPoint_image_planarProjection_image hAp,
      planarPoint_image_planarProjection_image hBp]
  exact himage ▸ isTopologicalCell_planarPoint_image hproj

variable {P : Fin 4 → E3} {D Dint : Fin 3 → Set E3}

theorem IsPlanarCellChain.isTopologicalCell_iUnion (hc : IsPlanarCellChain P D Dint) :
    IsTopologicalCell 2 (⋃ j, D j) := by
  have hplanar (j : Fin 3) : ∀ p ∈ D j, p 2 = 0 := fun p hp => (hc.halfPlane j p hp).1
  have h01 : IsTopologicalCell 2 (D 0 ∪ D 1) :=
    isTopologicalCell_planar_union (hc.cell 0).isTopologicalCell (hc.cell 1).isTopologicalCell
      (by simpa using hc.overlap 0) (hplanar 0) (hplanar 1)
  have hInt : IsTopologicalCell 2 ((D 0 ∪ D 1) ∩ D 2) := by
    rw [union_inter_distrib_right, hc.apart, empty_union]
    simpa using hc.overlap 1
  have h012 : IsTopologicalCell 2 ((D 0 ∪ D 1) ∪ D 2) :=
    isTopologicalCell_planar_union h01 (hc.cell 2).isTopologicalCell hInt
      (fun p hp => hp.elim (hplanar 0 p) (hplanar 1 p)) (hplanar 2)
  have hUnion : (⋃ j, D j) = (D 0 ∪ D 1) ∪ D 2 := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      fin_cases j
      · exact Or.inl (Or.inl hj)
      · exact Or.inl (Or.inr hj)
      · exact Or.inr hj
    · rintro ((hx | hx) | hx)
      · exact mem_iUnion.mpr ⟨0, hx⟩
      · exact mem_iUnion.mpr ⟨1, hx⟩
      · exact mem_iUnion.mpr ⟨2, hx⟩
  exact hUnion.symm ▸ h012

theorem IsPlanarCellChain.exists_cell_iUnion (hc : IsPlanarCellChain P D Dint) :
    ∃ U : Set E3, IsTopologicalCellWithInterior 2 (⋃ j, D j) U ∧ ∀ j, Dint j ⊆ U := by
  obtain ⟨e⟩ := hc.isTopologicalCell_iUnion
  let U : Set E3 := Subtype.val ''
    (e.symm '' {q | ‖(q : EuclideanSpace ℝ (Fin 2))‖ < 1})
  have hU : IsTopologicalCellWithInterior 2 (⋃ j, D j) U := ⟨e.symm, rfl⟩
  exact ⟨U, hU, fun j => (hc.cell j).interior_mono hU (subset_iUnion D j)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PlanarChainUnion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerCarrierTorus.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem revolutionOf_iUnion {ι : Type*} (D : ι → Set E3) :
    revolutionOf (⋃ i, D i) = ⋃ i, revolutionOf (D i) := by
  ext x
  constructor
  · rintro ⟨q, hq, hrest⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hq
    exact mem_iUnion.mpr ⟨i, q, hi, hrest⟩
  · intro hx
    obtain ⟨i, q, hq, hrest⟩ := mem_iUnion.mp hx
    exact ⟨q, mem_iUnion.mpr ⟨i, hq⟩, hrest⟩

section Triple

variable {P : Fin 4 → E3} {D Dint : Fin 3 → Set E3} {J : Fin 4 → Set E3}
  {A S T : Fin 3 → Set E3}

theorem IsRevolvedTorusChain.isSpine_iUnion (hc : IsRevolvedTorusChain P D Dint J A S T) :
    IsSpine (⋃ j, S j) (J 0) := by
  obtain ⟨U, hU, hDU⟩ := hc.chain.exists_cell_iUnion
  have hp : P 0 ∈ Dint 0 := by
    simpa using hc.chain.segmentSubset 0 (left_mem_segment ℝ (P 0) (P 1))
  have hhalf : ∀ q ∈ ⋃ j, D j, q 2 = 0 ∧ 0 < q 0 := by
    intro q hq
    obtain ⟨j, hj⟩ := mem_iUnion.mp hq
    exact hc.chain.halfPlane j q hj
  have hsp := isSpine_revolutionOf_of_mem_cellInterior hU hhalf (hDU 0 hp)
  have hsolid : revolutionOf (⋃ j, D j) = ⋃ j, S j := by
    rw [revolutionOf_iUnion]
    exact iUnion_congr fun j => (hc.solidEq j).symm
  rw [hsolid, ← hc.circleEq 0] at hsp
  exact hsp

theorem IsCanonicalConfiguration.isSpine_image_union {N : Set E3} {φ : E3 → E3}
    {S'' T'' : Fin 3 → Set E3}
    (hc : IsCanonicalConfiguration P D Dint J A S T N φ S'' T'') :
    IsSpine (φ '' N) (φ '' J 0) := by
  have hsp : IsSpine N (J 0) := hc.unionEq.symm ▸ hc.base.isSpine_iUnion
  exact hsp.image_of_isEmbedding hc.isEmbedding

end Triple

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' : E3}

theorem IsCanonicalTower.outer_triple_isTopologicalSolidTorus
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    IsTopologicalSolidTorus ((φ '' S i ∪ φ '' S (i + 1)) ∪ φ '' S (i + 2)) := by
  have hsolid := (htw.config i).isSpine_image_union.isTopologicalSolidTorus
  have heq : φ '' (⋃ j : Fin 3, S (i + ((j : ℕ) : ℤ))) =
      (φ '' S i ∪ φ '' S (i + 1)) ∪ φ '' S (i + 2) := by
    rw [image_iUnion]
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      fin_cases j
      · exact Or.inl (Or.inl (by simpa using hj))
      · exact Or.inl (Or.inr (by simpa using hj))
      · exact Or.inr (by simpa using hj)
    · rintro ((hx | hx) | hx)
      · exact mem_iUnion.mpr ⟨0, by simpa using hx⟩
      · exact mem_iUnion.mpr ⟨1, by simpa using hx⟩
      · exact mem_iUnion.mpr ⟨2, by simpa using hx⟩
  exact heq ▸ hsolid

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerCarrierTorus.lean ======
