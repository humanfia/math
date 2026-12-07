-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PartialHomeomorph/CompactNeighborhood.lean, DifferentialGeometry/Topology/Manifold/CompactChartNeighborhood.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.PartialHomeomorph.Defs
import Mathlib.Topology.Separation.Regular
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PartialHomeomorph/CompactNeighborhood.lean ======
section



namespace PartialHomeomorph

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [LocallyCompactSpace Y] [RegularSpace Y]

theorem exists_open_image_isCompact_closure
    (e : PartialHomeomorph X Y) (htarget : IsOpen e.target)
    {C : Set X} (hC : IsCompact C) (hCs : C ⊆ e.source) :
    ∃ W : Set Y, IsOpen W ∧ e '' C ⊆ W ∧ closure W ⊆ e.target ∧
      IsCompact (closure W) ∧ IsCompact (e.symm '' closure W) ∧
      e.symm '' closure W ⊆ e.source ∧
      MapsTo e.symm W (e.symm '' closure W) := by
  have hImage : IsCompact (e '' C) :=
    hC.image_of_continuousOn (e.continuousOn.mono hCs)
  have hImageTarget : e '' C ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hCs hx)
  obtain ⟨W, hW, hCW, hWt, hWc⟩ :=
    exists_open_between_and_isCompact_closure hImage htarget hImageTarget
  refine ⟨W, hW, hCW, hWt, hWc,
    hWc.image_of_continuousOn (e.continuousOn_symm.mono hWt), ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact e.map_target (hWt hy)
  · intro y hy
    exact mem_image_of_mem e.symm (subset_closure hy)

end PartialHomeomorph
end
-- ====== end DifferentialGeometry/Topology/PartialHomeomorph/CompactNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/CompactChartNeighborhood.lean ======
section



open Set
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem exists_open_extChartAt_image_isCompact_closure
    (α : M) {C : Set M} (hC : IsCompact C)
    (hCs : C ⊆ (extChartAt I α).source) :
    ∃ W : Set E, IsOpen W ∧ extChartAt I α '' C ⊆ W ∧
      closure W ⊆ (extChartAt I α).target ∧ IsCompact (closure W) ∧
      IsCompact ((extChartAt I α).symm '' closure W) ∧
      (extChartAt I α).symm '' closure W ⊆ (extChartAt I α).source ∧
      MapsTo (extChartAt I α).symm W ((extChartAt I α).symm '' closure W) := by
  let e : PartialHomeomorph M E := {
    toPartialEquiv := extChartAt I α
    continuousOn_toFun := continuousOn_extChartAt α
    continuousOn_invFun := continuousOn_extChartAt_symm α }
  exact e.exists_open_image_isCompact_closure
    (isOpen_extChartAt_target α) hC hCs
end
-- ====== end DifferentialGeometry/Topology/Manifold/CompactChartNeighborhood.lean ======
