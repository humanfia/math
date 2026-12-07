-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Embedding/Stereographic.lean, DifferentialGeometry/Topology/Handle/SphereDisk.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Submission.DG.Topology.Embedding.LocalDiffeomorph
import Submission.DG.Topology.Manifold.StereographicChart
import Submission.DG.Topology.Embedding.FiniteDimension
import Submission.DG.Topology.Attachment.Basic
import Submission.DG.Topology.PlanarJordan.SmoothSchoenflies
import Submission.DG.Topology.Handle.SphereComplement

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Embedding/Stereographic.lean ======
section


open Set
open scoped ContDiff Manifold

namespace Manifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
  {V H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ V H}

theorem IsSmoothEmbedding.stereographic_comp {f : M → Metric.sphere (0 : E) 1}
    (hf : IsSmoothEmbedding I (𝓡 n) ∞ f)
    (p : Metric.sphere (0 : E) 1) (hp : p ∉ range f) :
    IsSmoothEmbedding I (𝓡 n) ∞ ((stereographic' n p) ∘ f) := by
  have hs : ∀ x, f x ∈ (stereographic' n p).source := by
    intro x
    simp only [stereographic'_source, mem_compl_iff, mem_singleton_iff]
    exact fun h => hp ⟨x, h⟩
  refine ⟨hf.isImmersion.isLocalDiffeomorphOn_comp ?_, ?_⟩
  · intro x
    exact DifferentialGeometry.Topology.Manifold.stereographic_isLocalDiffeomorphOn p
      ⟨x.val, by obtain ⟨y, hy⟩ := x.property; rw [← hy]; exact hs y⟩
  · let g : M → (stereographic' n p).source := fun x => ⟨f x, hs x⟩
    have hg : Topology.IsEmbedding g := hf.isEmbedding.codRestrict _ hs
    have hcomp := (stereographic' n p).isEmbedding_restrict.comp hg
    exact hcomp

end Manifold
end
-- ====== end DifferentialGeometry/Topology/Embedding/Stereographic.lean ======

-- ====== begin DifferentialGeometry/Topology/Handle/SphereDisk.lean ======
section


open Set Metric Manifold
open scoped ContDiff Manifold
namespace DifferentialGeometry.Topology.Handle

attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

theorem exists_isSmoothEmbedding_closedCell_sphere_of_circle
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2 + 1)]
    {f : AddCircle (1 : ℝ) → Metric.sphere (0 : E) 1}
    (hf : IsSmoothEmbedding 𝓘(ℝ, ℝ) (𝓡 2) ∞ f) :
    ∃ b : ClosedCell 2 → Metric.sphere (0 : E) 1,
      IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ b ∧
      range (b ∘ cellBoundaryInclusion 2) = range f := by
  obtain ⟨p, hp⟩ := not_forall.mp (hf.not_surjective_of_finrank_ne (by simp)
    (by simp : Module.finrank ℝ ℝ ≠ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))
  have hpf : p ∉ range f := hp
  let c := stereographic' 2 p
  have hfc := hf.stereographic_comp p hpf
  obtain ⟨Φ, hΦ, _, _⟩ := PlanarJordan.smooth_schoenflies hfc
  let b : ClosedCell 2 → Metric.sphere (0 : E) 1 := fun x => c.symm (Φ x.val)
  have hb : IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ b := by
    have hi := (closedCellInclusion_isSmoothEmbedding 1).diffeomorph_comp Φ
    exact ⟨hi.isImmersion.isLocalDiffeomorphOn_comp
      (fun x => DifferentialGeometry.Topology.Manifold.stereographicInverse_isLocalDiffeomorph p x.val),
      (c.symm.isOpenEmbedding (by simp [c])).isEmbedding.comp hi.isEmbedding⟩
  refine ⟨b, hb, ?_⟩
  have hboundary : range ((Subtype.val : ClosedCell 2 → EuclideanSpace ℝ (Fin 2)) ∘
      cellBoundaryInclusion 2) = sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := range_cellBoundary 2
  have hleft : ∀ x, c.symm (c (f x)) = f x := by
    intro x
    apply c.left_inv
    simp only [c, stereographic'_source, mem_compl_iff, mem_singleton_iff]
    exact fun h => hp ⟨x, h⟩
  change range ((c.symm ∘ Φ) ∘ ((Subtype.val : ClosedCell 2 → EuclideanSpace ℝ (Fin 2)) ∘
    cellBoundaryInclusion 2)) = range f
  rw [range_comp, hboundary, image_comp, hΦ, ← range_comp]
  congr 1
  exact funext hleft

private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

theorem exists_two_smooth_disks_sphere_of_circle
    {f : AddCircle (1 : ℝ) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hf : IsSmoothEmbedding 𝓘(ℝ, ℝ) (𝓡 2) ∞ f) :
    ∃ b₀ b₁ : ClosedCell 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ b₀ ∧ IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ b₁ ∧
      range (b₀ ∘ cellBoundaryInclusion 2) = range f ∧
      range (b₁ ∘ cellBoundaryInclusion 2) = range f ∧
      range b₀ ∪ range b₁ = univ ∧ range b₀ ∩ range b₁ = range f := by
  obtain ⟨b₀, hb₀, hf₀⟩ := exists_isSmoothEmbedding_closedCell_sphere_of_circle hf
  obtain ⟨b₁, hb₁, himage⟩ := exists_isSmoothEmbedding_closedCell_complement_sphere 1 hb₀
  have hclosed : IsClosed (range b₀) := (isCompact_range hb₀.isEmbedding.continuous).isClosed
  have hfrontier : frontier (range b₀) = range f :=
    (frontier_range_closedCell_sphere 1 hb₀).trans hf₀
  have hfrontier₁ : frontier (range b₁) = frontier (range b₀) := by
    rw [himage, closure_compl, frontier_compl]
    simp only [frontier, closure_interior_range_closedCell_sphere 1 hb₀,
      interior_interior, hclosed.closure_eq]
  refine ⟨b₀, b₁, hb₀, hb₁, hf₀,
    (frontier_range_closedCell_sphere 1 hb₁).symm.trans (hfrontier₁.trans hfrontier), ?_, ?_⟩
  · rw [himage]
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ range b₀
    · exact Or.inl hx
    · exact Or.inr (subset_closure hx)
  · rw [himage, closure_compl, ← hfrontier, frontier, hclosed.closure_eq]
    rfl


end DifferentialGeometry.Topology.Handle
end
-- ====== end DifferentialGeometry/Topology/Handle/SphereDisk.lean ======
