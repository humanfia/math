-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Connected/FiniteComponents.lean, DifferentialGeometry/Topology/PiecewiseLinear/ArcDecomposition.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Compactness.Compact
import Submission.DG.Topology.PiecewiseLinear.ArcSubset
import Submission.DG.Topology.PiecewiseLinear.BallDensity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Connected/FiniteComponents.lean ======
section


open Set

namespace DifferentialGeometry.Topology

theorem exists_finite_isConnected_partition {X ι : Type*} [TopologicalSpace X]
    (d : Finset ι) (A : ι → Set X) (hcompact : ∀ i ∈ d, IsCompact (A i))
    (hconn : ∀ i ∈ d, IsConnected (A i)) :
    ∃ C : Set (Set X), C.Finite ∧ C.PairwiseDisjoint id ∧
      (∀ B ∈ C, IsCompact B ∧ IsConnected B ∧ ∃ i ∈ d, A i ⊆ B) ∧
      ⋃₀ C = ⋃ i ∈ d, A i := by
  classical
  let U := ⋃ i ∈ d, A i
  let I := {i : ι // i ∈ d}
  let _ : Finite I := d.finite_toSet.to_subtype
  let p : I → X := fun i => Classical.choose (hconn i.1 i.2).nonempty
  have hp : ∀ i : I, p i ∈ A i.1 := fun i => Classical.choose_spec (hconn i.1 i.2).nonempty
  have hAU : ∀ i ∈ d, A i ⊆ U := by
    intro i hi x hx
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hx⟩⟩
  have hU : IsCompact U := d.finite_toSet.isCompact_biUnion hcompact
  let _ : CompactSpace U := isCompact_iff_compactSpace.mp hU
  let B : I → Set X := fun i => connectedComponentIn U (p i)
  have hAB : ∀ i : I, A i.1 ⊆ B i := fun i =>
    (hconn i.1 i.2).isPreconnected.subset_connectedComponentIn (hp i) (hAU i.1 i.2)
  have hBU : ∀ i : I, B i ⊆ U := fun i => connectedComponentIn_subset U (p i)
  refine ⟨range B, finite_range B, ?_, ?_, ?_⟩
  · rintro S ⟨i, rfl⟩ T ⟨j, rfl⟩ hne
    apply disjoint_left.mpr
    intro x hxi hxj
    exact hne ((connectedComponentIn_eq hxi).trans (connectedComponentIn_eq hxj).symm)
  · rintro S ⟨i, rfl⟩
    have hpi : p i ∈ U := hAU i.1 i.2 (hp i)
    refine ⟨?_, isConnected_connectedComponentIn_iff.mpr hpi, i.1, i.2, hAB i⟩
    change IsCompact (connectedComponentIn U (p i))
    rw [connectedComponentIn_eq_image hpi]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  · apply Subset.antisymm
    · rintro x ⟨S, ⟨i, rfl⟩, hx⟩
      exact hBU i hx
    · intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      exact mem_sUnion.mpr ⟨B ⟨i, hi⟩, ⟨⟨i, hi⟩, rfl⟩, hAB ⟨i, hi⟩ hxi⟩

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Connected/FiniteComponents.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ArcDecomposition.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLSphere.eq_or_exists_disjoint_arc_cover {ι : Type*} {S : Set E}
    (hS : IsPLSphere 1 S) (d : Finset ι) (A : ι → Set E)
    (hA : ∀ i ∈ d, IsPLBall 1 (A i)) (hAS : ∀ i ∈ d, A i ⊆ S) :
    (⋃ i ∈ d, A i) = S ∨ ∃ c : Finset (Set E),
      (∀ B ∈ c, IsPLBall 1 B) ∧ (∀ B ∈ c, B ⊆ S) ∧
      (∀ B ∈ c, ∀ C ∈ c, B ≠ C → Disjoint B C) ∧
      (⋃ B ∈ c, B) = ⋃ i ∈ d, A i := by
  classical
  by_cases heq : (⋃ i ∈ d, A i) = S
  · exact Or.inl heq
  have hUS : (⋃ i ∈ d, A i) ⊆ S := iUnion₂_subset hAS
  have hUcompact : IsCompact (⋃ i ∈ d, A i) :=
    d.finite_toSet.isCompact_biUnion (fun i hi => (hA i hi).isPolyhedron.isCompact)
  obtain ⟨D, hD, hUD, -⟩ := hS.exists_isPLBall_one_superset_of_ssubset hUcompact.isClosed
    ⟨hUS, fun hSU => heq (Subset.antisymm hUS hSU)⟩
  obtain ⟨C, hCfin, hCdis, hC, hCU⟩ := Topology.exists_finite_isConnected_partition d A
    (fun i hi => (hA i hi).isPolyhedron.isCompact) (fun i hi => (hA i hi).isConnected)
  have hBU : ∀ B ∈ C, B ⊆ ⋃ i ∈ d, A i := by
    intro B hBC x hx
    exact hCU.subset (mem_sUnion.mpr ⟨B, hBC, hx⟩)
  refine Or.inr ⟨hCfin.toFinset, ?_, ?_, ?_, ?_⟩
  · intro B hB
    have hBC := hCfin.mem_toFinset.mp hB
    obtain ⟨hcompact, hconn, i, hi, hAiB⟩ := hC B hBC
    exact hD.isPLBall_one_of_isCompact_of_isConnected hcompact hconn
      ((hA i hi).nontrivial.mono hAiB) ((hBU B hBC).trans hUD)
  · intro B hB
    exact (hBU B (hCfin.mem_toFinset.mp hB)).trans hUS
  · intro B hB D hD hBD
    exact hCdis (hCfin.mem_toFinset.mp hB) (hCfin.mem_toFinset.mp hD) hBD
  · calc
      (⋃ B ∈ hCfin.toFinset, B) = ⋃₀ C := by
        ext x
        simp only [mem_iUnion, hCfin.mem_toFinset, mem_sUnion, exists_prop]
      _ = ⋃ i ∈ d, A i := hCU

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ArcDecomposition.lean ======
