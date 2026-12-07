-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/NativeOpen.lean.
import Mathlib

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Set Topology Manifold
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.restrictNativeChart, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeOpen.lean:12-35, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Topology Manifold | open scoped ContDiff
/-- Restrict a smooth partial chart to an open submanifold. -/
def restrictNativeChart
    {F G M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace M] [ChartedSpace F M]
    (e : PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, G)) M G ∞)
    (U : TopologicalSpace.Opens M) (hU : Nonempty U) :
    PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, G)) U G ∞ := by
  let c := e.toOpenPartialHomeomorph.subtypeRestr hU
  refine { c.toPartialEquiv with
    open_source := c.open_source
    open_target := c.open_target
    contMDiffOn_toFun := ?_
    contMDiffOn_invFun := ?_ }
  · change ContMDiffOn (𝓘(ℝ, F)) (𝓘(ℝ, G)) ∞ (e ∘ (Subtype.val : U → M)) c.source
    apply e.contMDiffOn.comp contMDiff_subtype_val.contMDiffOn
    intro x hx
    simpa only [c, e.toOpenPartialHomeomorph.subtypeRestr_source hU, Set.mem_preimage] using! hx
  · have hs : ContMDiffOn (𝓘(ℝ, G)) (𝓘(ℝ, F)) ∞
        (Subtype.val ∘ c.symm) c.target :=
      (e.symm.contMDiffOn.mono (e.toOpenPartialHomeomorph.subtypeRestr_target_subset hU)).congr
        (fun y hy => e.toOpenPartialHomeomorph.subtypeRestr_symm_apply hU hy)
    intro x hx
    exact (ContMDiffWithinAt.subtypeVal_comp_iff U c.symm c.target x).mp (hs x hx)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.restrictNativeChart_source, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeOpen.lean:45-52, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Topology Manifold | open scoped ContDiff
theorem restrictNativeChart_source
    {F G M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace M] [ChartedSpace F M]
    (e : PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, G)) M G ∞)
    (U : TopologicalSpace.Opens M) (hU : Nonempty U) :
    (restrictNativeChart e U hU).source = (Subtype.val : U → M) ⁻¹' e.source :=
  e.toOpenPartialHomeomorph.subtypeRestr_source hU

attribute [local simp] restrictNativeChart_source

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.exists_scaled_pair_chart, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeOpen.lean:54-72, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Topology Manifold | open scoped ContDiff
/-- Nonzero rescaling of the first height preserves the two-height chart. -/
theorem exists_scaled_pair_chart
    {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M]
    {a b : M → ℝ}
    (e : PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, (ℝ × ℝ) × ℝ)) M ((ℝ × ℝ) × ℝ) ∞)
    (he : ∀ y ∈ e.source, (e y).1 = (a y, b y))
    (c : ℝ) (hc : c ≠ 0) {x : M} (hx : x ∈ e.source) :
    ∃ d : PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, (ℝ × ℝ) × ℝ)) M ((ℝ × ℝ) × ℝ) ∞,
      x ∈ d.source ∧ ∀ y ∈ d.source, (d y).1 = (c * a y, b y) := by
  let L : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] ((ℝ × ℝ) × ℝ) :=
    ((LinearEquiv.smulOfNeZero ℝ ℝ c hc).prodCongr (LinearEquiv.refl ℝ ℝ)).prodCongr
      (LinearEquiv.refl ℝ ℝ)
  let C := L.toContinuousLinearEquiv
  refine ⟨e.trans C.toDiffeomorph.toPartialDiffeomorph, ⟨hx, mem_univ _⟩, ?_⟩
  intro y hy
  change (C (e y)).1 = (c * a y, b y)
  change (c * (e y).1.1, (e y).1.2) = _
  rw [he y hy.1]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.exists_pair_chart_neighborhood, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeOpen.lean:74-90, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Topology Manifold | open scoped ContDiff
/-- Having two-height coordinates is an open condition, stated without any
countability assumptions. -/
theorem exists_pair_chart_neighborhood
    {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M]
    {a b : M → ℝ} {K : Set M}
    (hK : ∀ x ∈ K, ∃ e : PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, (ℝ × ℝ) × ℝ))
      M ((ℝ × ℝ) × ℝ) ∞, x ∈ e.source ∧ ∀ y ∈ e.source, (e y).1 = (a y, b y)) :
    ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧
      ∀ x ∈ U, ∃ e : PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, (ℝ × ℝ) × ℝ))
        M ((ℝ × ℝ) × ℝ) ∞, x ∈ e.source ∧ ∀ y ∈ e.source, (e y).1 = (a y, b y) := by
  let U := {x | ∃ e : PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, (ℝ × ℝ) × ℝ))
    M ((ℝ × ℝ) × ℝ) ∞, x ∈ e.source ∧ ∀ y ∈ e.source, (e y).1 = (a y, b y)}
  refine ⟨U, isOpen_iff_mem_nhds.mpr ?_, hK, fun _ hx => hx⟩
  intro x hx
  obtain ⟨e, hxe, he⟩ := hx
  exact Filter.mem_of_superset (e.open_source.mem_nhds hxe) (fun y hy => ⟨e, hy, he⟩)

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
