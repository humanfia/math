-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/SphereSeparation/FlatCapTransport.lean, DifferentialGeometry/Topology/SphereSeparation/SmoothReconstructionRegions.lean, DifferentialGeometry/Topology/Embedding/FlatPatch.lean, DifferentialGeometry/Topology/SphereSeparation/FlatCapNormalCharts.lean, DifferentialGeometry/Topology/SphereSeparation/FlatCapRegions.lean, DifferentialGeometry/Topology/SphereSeparation/FlatCapReconstruction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Embedding.FlatCapTransport
import Submission.DG.Topology.SphereSeparation.SourceTheorems
import Submission.DG.Topology.SphereSeparation.Transport
import Submission.DG.Topology.SphereSeparation.ReconstructionRegions
import Submission.DG.Topology.SphereSeparation.NormalChartHalves
import Mathlib.Geometry.Manifold.Immersion
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Atlas
import Submission.DG.Topology.Manifold.PartialDiffeomorph
import Submission.DG.Topology.SphereSeparation.LocalNormalForm
import Submission.DG.Topology.Handle.SphereEmbedding

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/FlatCapTransport.lean ======
section


open Set Metric Manifold
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.SphereSeparation

theorem exists_sphere_sides_flat_cap
    {e f g : SphereTwo → EuclideanThree} (hf : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (Ψ : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₜ EuclideanThree)
    {a b R : ℝ} (ha : a ≠ 0) (hab : |a| < b) (hR : 1 < R)
    {D : Set SphereTwo} (χ : EuclideanSpace ℝ (Fin 2) → SphereTwo)
    (hχD : χ '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 = D)
    (hcap : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      f (χ x) = Ψ (EuclideanGeometry.cylinderCap a x))
    (hflat : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, g (χ x) = Ψ (x, 0))
    (hfix : EqOn f e Dᶜ) (hgfix : EqOn g e Dᶜ)
    (hside : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ Ioo (-b) b,
      Ψ p ∈ e '' Dᶜ → ‖p.1‖ = 1 ∧ 0 ≤ a * p.2) :
    let d_f := (smoothSphereSidesOpenThreeSpace f hf
      (Diffeomorph.refl (𝓡 3) EuclideanThree ∞)).toSphereSides
    ∃ Φ : EuclideanThree ≃ₜ EuclideanThree,
      Φ ∘ f = g ∧ EqOn Φ id (e '' Dᶜ) ∧ _root_.Topology.IsEmbedding g ∧
      ∃ C : Set EuclideanThree, IsCompact C ∧
        C ⊆ Ψ '' (ball (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ Ioo (-b) b) ∧
        EqOn Φ id Cᶜ ∧ EqOn Φ.symm id Cᶜ ∧
        ∃ d : SphereSides (range g),
          d.compactSide = Φ '' d_f.compactSide ∧ d.endSide = Φ '' d_f.endSide := by
  dsimp only
  obtain ⟨Φ, hΦ, hretained, C, hC, hCU, hfixΦ, hfixΦi⟩ :=
    Homeomorph.exists_cylinderCap_replacement_flattening Ψ ha hab hR χ hχD
      hcap hflat hfix hgfix hside
  have hg : _root_.Topology.IsEmbedding g := hΦ ▸ Φ.isEmbedding.comp hf.isEmbedding
  refine ⟨Φ, hΦ, hretained, hg, C, hC, hCU, hfixΦ, hfixΦi, ?_⟩
  have himage : Φ '' range f = range g := by rw [← range_comp, hΦ]
  rw [← himage]
  exact ⟨((smoothSphereSidesOpenThreeSpace f hf
    (Diffeomorph.refl (𝓡 3) EuclideanThree ∞)).toSphereSides).image Φ, rfl, rfl⟩

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/FlatCapTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/SmoothReconstructionRegions.lean ======
section


open Set Manifold
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.SphereSeparation

variable {N : Type*} [TopologicalSpace N] [ChartedSpace EuclideanThree N]
  {e : SphereTwo → N}

theorem exists_neighborhood_connected_endSide_subset_of_normalChart
    {x : SphereTwo} (c₀ : EmbeddedSphereNormalChart e x) (d : SphereSides (range e))
    {O : Set N} (hO : IsOpen O) (hx : e x ∈ O) :
    ∃ U : Set N, IsOpen U ∧ e x ∈ U ∧ U ⊆ O ∧ IsConnected (d.endSide ∩ U) := by
  obtain ⟨c, hpos, hneg, hcO⟩ := c₀.exists_connectedHalves_subset hO hx
  have hnot := not_both_normalHalves_subset_of_twoSidedCover d.disjoint d.union_eq_compl
    d.closure_compactSide d.closure_endSide c
  refine ⟨c.neighborhood, c.isOpen_neighborhood, c.image_mem_neighborhood, hcO, ?_⟩
  rcases d.subset_compactSide_or_subset_endSide hpos.isPreconnected
    c.positiveHalf_subset_compl_range with hp | hp <;>
    rcases d.subset_compactSide_or_subset_endSide hneg.isPreconnected
      c.negativeHalf_subset_compl_range with hn | hn
  · exact False.elim (hnot.1 ⟨hp, hn⟩)
  · have heq : d.endSide ∩ c.neighborhood = c.negativeHalf := by
      apply Subset.antisymm
      · intro y hy
        have hh : y ∈ c.positiveHalf ∪ c.negativeHalf := by
          rw [← c.neighborhood_diff_range_eq_halves]
          exact ⟨hy.2, d.endSide_subset_compl hy.1⟩
        exact hh.resolve_left (fun h => d.disjoint.le_bot ⟨hp h, hy.1⟩)
      · intro y hy
        exact ⟨hn hy, hy.1⟩
    exact heq.symm ▸ hneg
  · have heq : d.endSide ∩ c.neighborhood = c.positiveHalf := by
      apply Subset.antisymm
      · intro y hy
        have hh : y ∈ c.positiveHalf ∪ c.negativeHalf := by
          rw [← c.neighborhood_diff_range_eq_halves]
          exact ⟨hy.2, d.endSide_subset_compl hy.1⟩
        exact hh.resolve_right (fun h => d.disjoint.le_bot ⟨hn h, hy.1⟩)
      · intro y hy
        exact ⟨hp hy, hy.1⟩
    exact heq.symm ▸ hpos
  · exact False.elim (hnot.2 ⟨hp, hn⟩)

theorem exists_neighborhood_connected_endSide_subset
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) (d : SphereSides (range e))
    (x : SphereTwo) {O : Set N} (hO : IsOpen O) (hx : e x ∈ O) :
    ∃ U : Set N, IsOpen U ∧ e x ∈ U ∧ U ⊆ O ∧ IsConnected (d.endSide ∩ U) :=
  exists_neighborhood_connected_endSide_subset_of_normalChart
    (Classical.choice (embeddedSphereNormalChart_nonempty he x)) d hO hx

namespace SphereSides

variable {S S₂ : Set N}

private theorem exists_shared_boundary_neighborhood
    (d₁ : SphereSides (range e))
    (hlocal : ∀ z, e z ∉ S → Nonempty (EmbeddedSphereNormalChart e z))
    {x : N} (hx : x ∈ range e ∪ S₂) (hxS : x ∉ S) {O : Set N} (hO : IsOpen O) (hxO : x ∈ O)
    (heq : range e ∩ O = S₂ ∩ O) :
    ∃ U : Set N, IsOpen U ∧ x ∈ range e ∩ U ∧
      range e ∩ U = S₂ ∩ U ∧ IsPreconnected (d₁.endSide ∩ U) := by
  have hx₁ : x ∈ range e := by
    rcases hx with hx | hx
    · exact hx
    · exact (heq.symm.subset ⟨hx, hxO⟩).1
  obtain ⟨z, rfl⟩ := hx₁
  obtain ⟨U, hU, hxU, hUO, hconn⟩ :=
    exists_neighborhood_connected_endSide_subset_of_normalChart
      (Classical.choice (hlocal z hxS)) d₁ hO hxO
  refine ⟨U, hU, ⟨mem_range_self z, hxU⟩, ?_, hconn.isPreconnected⟩
  ext y
  constructor
  · intro hy
    exact ⟨(heq.subset ⟨hy.1, hUO hy.2⟩).1, hy.2⟩
  · intro hy
    exact ⟨(heq.symm.subset ⟨hy.1, hUO hy.2⟩).1, hy.2⟩

theorem nested_reconstruction_regions_of_local_normal_charts
    (hlocal : ∀ z, e z ∉ S → Nonempty (EmbeddedSphereNormalChart e z))
    (d : SphereSides S) (d₁ : SphereSides (range e)) (d₂ : SphereSides S₂)
    (hproper : d₁.compactSide ⊂ d₂.compactSide) (hS : S ⊆ range e ∪ S₂)
    (hpatch : ∀ x ∈ (range e ∪ S₂) \ S, ∃ O : Set N, IsOpen O ∧ x ∈ O ∧
      range e ∩ O = S₂ ∩ O) :
    d.compactSide = d₂.compactSide \ closure d₁.compactSide ∧
      closure d₂.compactSide = closure d.compactSide ∪ closure d₁.compactSide ∧
      closure d.compactSide ∩ closure d₁.compactSide = S ∩ range e := by
  apply d.nested_reconstruction_regions d₁ d₂ hproper hS
  intro x hx
  obtain ⟨O, hO, hxO, heq⟩ := hpatch x hx
  obtain ⟨U, hU, hxU, hUeq, hconn⟩ :=
    exists_shared_boundary_neighborhood d₁ hlocal hx.1 hx.2 hO hxO heq
  exact ⟨U, hU, hxU.2,
    d₁.compactSide_inter_eq_of_subset_of_boundary_inter_eq d₂ hproper.subset hU hxU hUeq hconn⟩

theorem nested_reconstruction_regions_of_local_boundary_eq
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (d : SphereSides S) (d₁ : SphereSides (range e)) (d₂ : SphereSides S₂)
    (hproper : d₁.compactSide ⊂ d₂.compactSide) (hS : S ⊆ range e ∪ S₂)
    (hpatch : ∀ x ∈ (range e ∪ S₂) \ S, ∃ O : Set N, IsOpen O ∧ x ∈ O ∧
      range e ∩ O = S₂ ∩ O) :
    d.compactSide = d₂.compactSide \ closure d₁.compactSide ∧
      closure d₂.compactSide = closure d.compactSide ∪ closure d₁.compactSide ∧
      closure d.compactSide ∩ closure d₁.compactSide = S ∩ range e :=
  nested_reconstruction_regions_of_local_normal_charts
    (fun z _ => embeddedSphereNormalChart_nonempty he z) d d₁ d₂ hproper hS hpatch

theorem disjoint_reconstruction_regions_of_local_normal_charts
    (hlocal : ∀ z, e z ∉ S → Nonempty (EmbeddedSphereNormalChart e z))
    (d : SphereSides S) (d₁ : SphereSides (range e)) (d₂ : SphereSides S₂)
    (hd : Disjoint d₁.compactSide d₂.compactSide)
    (hS : S = closure (((range e) \ S₂) ∪ (S₂ \ range e)))
    (hpatch : ∀ x ∈ (range e ∪ S₂) \ S, ∃ O : Set N, IsOpen O ∧ x ∈ O ∧
      range e ∩ O = S₂ ∩ O) :
    closure d.compactSide = closure d₁.compactSide ∪ closure d₂.compactSide ∧
      closure d₁.compactSide ∩ closure d₂.compactSide = range e ∩ S₂ := by
  apply d.disjoint_reconstruction_regions d₁ d₂ hd hS
  intro x hx
  obtain ⟨O, hO, hxO, heq⟩ := hpatch x hx
  obtain ⟨U, hU, hxU, hUeq, hconn⟩ :=
    exists_shared_boundary_neighborhood d₁ hlocal hx.1 hx.2 hO hxO heq
  exact d₁.subset_union_closures_of_disjoint_of_boundary_inter_eq d₂ hd hU hxU hUeq hconn hxU.2

theorem disjoint_reconstruction_regions_of_local_boundary_eq
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (d : SphereSides S) (d₁ : SphereSides (range e)) (d₂ : SphereSides S₂)
    (hd : Disjoint d₁.compactSide d₂.compactSide)
    (hS : S = closure (((range e) \ S₂) ∪ (S₂ \ range e)))
    (hpatch : ∀ x ∈ (range e ∪ S₂) \ S, ∃ O : Set N, IsOpen O ∧ x ∈ O ∧
      range e ∩ O = S₂ ∩ O) :
    closure d.compactSide = closure d₁.compactSide ∪ closure d₂.compactSide ∧
      closure d₁.compactSide ∩ closure d₂.compactSide = range e ∩ S₂ :=
  disjoint_reconstruction_regions_of_local_normal_charts
    (fun z _ => embeddedSphereNormalChart_nonempty he z) d d₁ d₂ hd hS hpatch

end SphereSides
end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/SmoothReconstructionRegions.lean ======

-- ====== begin DifferentialGeometry/Topology/Embedding/FlatPatch.lean ======
section


open Set
open scoped ContDiff Manifold

namespace Manifold

variable {E F G M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace M] [ChartedSpace E M] {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M]

theorem isImmersionAtOfComplement_of_flat_patch
    (hn : n ≠ 0) (χ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M n)
    (Ψ : (E × F) ≃ₘ^n⟮𝓘(ℝ, E × F), 𝓘(ℝ, G)⟯ G) {g : M → G}
    (hflat : ∀ y ∈ χ.source, g (χ y) = Ψ (y, 0)) {x : E} (hx : x ∈ χ.source) :
    IsImmersionAtOfComplement F 𝓘(ℝ, E) 𝓘(ℝ, G) n g (χ x) := by
  let L : (E × F) ≃L[ℝ] G := Ψ.mfderivToContinuousLinearEquiv hn (x, 0)
  let A : (E × F) ≃ₘ^n⟮𝓘(ℝ, E × F), 𝓘(ℝ, G)⟯ G :=
    { toEquiv := L.toEquiv
      contMDiff_toFun := L.contDiff.contMDiff
      contMDiff_invFun := L.symm.contDiff.contMDiff }
  let C := Ψ.symm.trans A
  apply IsImmersionAtOfComplement.mk_of_charts L χ.symm.toOpenPartialHomeomorph
    C.toPartialDiffeomorph.toOpenPartialHomeomorph (χ.map_source hx) (mem_univ _)
    (DifferentialGeometry.PartialDiffeomorph.toOpenPartialHomeomorph_mem_maximalAtlas χ.symm)
    (DifferentialGeometry.PartialDiffeomorph.toOpenPartialHomeomorph_mem_maximalAtlas
      C.toPartialDiffeomorph)
  · exact fun _ _ => mem_univ _
  · intro y hy
    have hy' : y ∈ χ.source := by simpa using hy
    change L (Ψ.symm (g (χ y))) = L (y, 0)
    rw [hflat y hy', Ψ.symm_apply_apply]

end Manifold
end
-- ====== end DifferentialGeometry/Topology/Embedding/FlatPatch.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/FlatCapNormalCharts.lean ======
section


open Set Metric Manifold
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.SphereSeparation

theorem embeddedSphereNormalChart_nonempty_of_flat_cap
    {e g : SphereTwo → EuclideanThree} (hg : _root_.Topology.IsEmbedding g)
    (Ψ : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₘ[ℝ] EuclideanThree)
    (χ : PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) SphereTwo ∞)
    (hχ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ χ.source)
    (hflat : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, g (χ x) = Ψ (x, 0))
    (hfix : EqOn g e (χ '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ)
    (hboundary : Ψ '' (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ {0}) ⊆ range e)
    {z : SphereTwo} (hz : g z ∉ range e) : Nonempty (EmbeddedSphereNormalChart g z) := by
  have hzD : z ∈ χ '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    by_contra hn
    exact hz (hfix hn ▸ mem_range_self z)
  obtain ⟨x, hx, rfl⟩ := hzD
  have hxlt : ‖x‖ < 1 := by
    by_contra hn
    have hnorm : ‖x‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hx) (le_of_not_gt hn)
    apply hz
    rw [hflat x hx]
    exact hboundary ⟨(x, 0), ⟨mem_sphere_zero_iff_norm.mpr hnorm, rfl⟩, rfl⟩
  let ψ := DifferentialGeometry.Topology.PartialDiffeomorph.restrict χ
    (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) isOpen_ball
  have hxψ : x ∈ ψ.source := ⟨hχ hx, mem_ball_zero_iff.mpr hxlt⟩
  have hformula : ∀ y ∈ ψ.source, g (ψ y) = Ψ (y, 0) := by
    intro y hy
    exact hflat y (ball_subset_closedBall hy.2)
  exact embeddedSphereNormalChart_nonempty_of_isImmersionAtOfComplement hg
    (isImmersionAtOfComplement_of_flat_patch (by simp) ψ Ψ hformula hxψ)

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/FlatCapNormalCharts.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/FlatCapRegions.lean ======
section


open Set Metric Manifold
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.SphereSeparation.SphereSides

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

theorem flat_cap_reconstruction_regions
    {e : SphereTwo → EuclideanThree} (he : _root_.Topology.IsEmbedding e)
    {b : Fin 2 → ClosedCell 2 → SphereTwo}
    (hb : ∀ i, IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ (b i))
    {η : AddCircle (1 : ℝ) → SphereTwo}
    (hbboundary : ∀ i, range (b i ∘ cellBoundaryInclusion 2) = range η)
    (hcover : range (b 0) ∪ range (b 1) = univ)
    (hinter : range (b 0) ∩ range (b 1) = range η)
    (Ψ : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₘ[ℝ] EuclideanThree)
    {R ε : ℝ} (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hS : Ψ ⁻¹' range e ∩ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ Icc (-ε) ε) =
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc (-ε) ε)
    (hboundary : e '' range η = Ψ '' (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ {0}))
    (χ : Fin 2 → PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) SphereTwo ∞)
    (hχ : ∀ i, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ (χ i).source)
    (hχD : ∀ i, χ i '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 = range (b i))
    {g : Fin 2 → SphereTwo → EuclideanThree} (hg : ∀ i, _root_.Topology.IsEmbedding (g i))
    (hflat : ∀ i, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, g i (χ i x) = Ψ (x, 0))
    (hfix : ∀ i, EqOn (g i) e (range (b i))ᶜ)
    (hrange : ∀ i, range (g i) = Ψ '' (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ {0}) ∪
      e '' (range (b i))ᶜ)
    (hgin : range (g 0) ∩ range (g 1) =
      Ψ '' (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ {0}))
    (hgun : range (g 0) ∪ range (g 1) = range e ∪
      Ψ '' (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ {0}))
    (d : SphereSides (range e)) (d' : ∀ i, SphereSides (range (g i))) :
    (Disjoint (d' 0).compactSide (d' 1).compactSide ∧
      closure d.compactSide = closure (d' 0).compactSide ∪ closure (d' 1).compactSide ∧
      closure (d' 0).compactSide ∩ closure (d' 1).compactSide =
        Ψ '' (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ {0})) ∨
    ((d' 0).compactSide ⊂ (d' 1).compactSide ∧
      d.compactSide = (d' 1).compactSide \ closure (d' 0).compactSide ∧
      closure d.compactSide =
        closure (interior (closure (d' 1).compactSide) \ closure (d' 0).compactSide) ∧
      closure (d' 1).compactSide = closure d.compactSide ∪ closure (d' 0).compactSide ∧
      closure d.compactSide ∩ closure (d' 0).compactSide = range e ∩ range (g 0)) ∨
    ((d' 1).compactSide ⊂ (d' 0).compactSide ∧
      d.compactSide = (d' 0).compactSide \ closure (d' 1).compactSide ∧
      closure d.compactSide =
        closure (interior (closure (d' 0).compactSide) \ closure (d' 1).compactSide) ∧
      closure (d' 0).compactSide = closure d.compactSide ∪ closure (d' 1).compactSide ∧
      closure d.compactSide ∩ closure (d' 1).compactSide = range e ∩ range (g 1)) := by
  classical
  let K := Ψ '' (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ {0})
  have hwall (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ closedBall 0 1) :
      Ψ (x, 0) ∈ range e ↔ ‖x‖ = 1 := by
    have ht : (0 : ℝ) ∈ Icc (-ε) ε := ⟨neg_nonpos.mpr hε, hε⟩
    constructor
    · intro hh
      have hp : (x, (0 : ℝ)) ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc (-ε) ε :=
        hS.subset ⟨hh, closedBall_subset_closedBall hR hx, ht⟩
      exact mem_sphere_zero_iff_norm.mp hp.1
    · intro hn
      have hp : (x, (0 : ℝ)) ∈ Ψ ⁻¹' range e ∩
          (closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ Icc (-ε) ε) :=
        hS.symm.subset ⟨mem_sphere_zero_iff_norm.mpr hn, ht⟩
      exact hp.1
  have hKold : K ∩ range e = e '' range η := by
    rw [hboundary]
    apply Subset.antisymm
    · rintro z ⟨⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩, hz⟩
      have ht0 : t = 0 := ht
      subst t
      exact ⟨(x, 0), ⟨mem_sphere_zero_iff_norm.mpr ((hwall x hx).mp hz), rfl⟩, rfl⟩
    · rintro z ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht0 : t = 0 := ht
      subst t
      exact ⟨⟨(x, 0), ⟨sphere_subset_closedBall hx, rfl⟩, rfl⟩,
        (hwall x (sphere_subset_closedBall hx)).mpr (mem_sphere_zero_iff_norm.mp hx)⟩
  have hηD (i : Fin 2) : range η ⊆ range (b i) := by
    rw [← hbboundary i]
    exact range_comp_subset_range _ _
  have hdisj (i : Fin 2) : Disjoint K (e '' (range (b i))ᶜ) := by
    rw [disjoint_left]
    rintro z hz ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxy⟩ := hKold.subset ⟨hz, mem_range_self y⟩
    exact hy ((he.injective hxy) ▸ hηD i hx)
  have hret : Disjoint (e '' (range (b 0))ᶜ) (e '' (range (b 1))ᶜ) := by
    rw [disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hyx' := he.injective hyx
    subst y
    exact (hcover.symm.subset (mem_univ x)).elim hx hy
  have hdiff (i j : Fin 2)
      (hd : Disjoint (e '' (range (b i))ᶜ) (e '' (range (b j))ᶜ)) :
      range (g i) \ range (g j) = e '' (range (b i))ᶜ := by
    rw [hrange i, hrange j]
    ext x
    constructor
    · rintro ⟨hx | hx, hn⟩
      · exact False.elim (hn (Or.inl hx))
      · exact hx
    · intro hx
      refine ⟨Or.inr hx, ?_⟩
      rintro (hy | hy)
      · exact (hdisj i).le_bot ⟨hy, hx⟩
      · exact hd.le_bot ⟨hx, hy⟩
  have hdiff₀ := hdiff 0 1 hret
  have hdiff₁ := hdiff 1 0 hret.symm
  have hfront (i : Fin 2) : frontier (range (b i)) = range η :=
    (Handle.frontier_range_closedCell_sphere 1 (hb i)).trans (hbboundary i)
  have hcompl (i j : Fin 2) (hcoverij : range (b i) ∪ range (b j) = univ)
      (hinterij : range (b i) ∩ range (b j) = range η) :
      (range (b i))ᶜ = interior (range (b j)) := by
    rw [← self_sdiff_frontier (range (b j)), hfront j, ← hinterij]
    ext x
    constructor
    · intro hx
      exact ⟨(hcoverij.symm.subset (mem_univ x)).resolve_left hx, fun hh => hx hh.1⟩
    · rintro ⟨hx, hn⟩ hi
      exact hn ⟨hi, hx⟩
  have hcompl₀ := hcompl 0 1 hcover hinter
  have hcompl₁ := hcompl 1 0 (union_comm _ _ ▸ hcover) (inter_comm _ _ ▸ hinter)
  have hconn₀ : IsConnected (range (g 0) \ range (g 1)) := by
    rw [hdiff₀, hcompl₀]
    exact (Handle.isConnected_interior_range_closedCell_sphere 1 (hb 1)).image e
      he.continuous.continuousOn
  have hconn₁ : IsConnected (range (g 1) \ range (g 0)) := by
    rw [hdiff₁, hcompl₁]
    exact (Handle.isConnected_interior_range_closedCell_sphere 1 (hb 0)).image e
      he.continuous.continuousOn
  have hdensity : range e = closure ((range (g 0) \ range (g 1)) ∪
      (range (g 1) \ range (g 0))) := by
    rw [hdiff₀, hdiff₁, ← image_union, hcompl₀, hcompl₁,
      (he.continuous.isClosedEmbedding he.injective).closure_image_eq, closure_union,
      Handle.closure_interior_range_closedCell_sphere 1 (hb 1),
      Handle.closure_interior_range_closedCell_sphere 1 (hb 0), union_comm, hcover, image_univ]
  have hlocal (i : Fin 2) (z : SphereTwo) (hz : g i z ∉ range e) :
      Nonempty (EmbeddedSphereNormalChart (g i) z) := by
    apply embeddedSphereNormalChart_nonempty_of_flat_cap (hg i) Ψ (χ i) (hχ i) (hflat i)
      _ (hboundary.symm.subset.trans (image_subset_range _ _)) hz
    simpa only [hχD i] using hfix i
  have hclosed : IsClosed (range e) := (isCompact_range he.continuous).isClosed
  have hpatch : ∀ x ∈ (range (g 0) ∪ range (g 1)) \ range e,
      ∃ O : Set EuclideanThree, IsOpen O ∧ x ∈ O ∧ range (g 0) ∩ O = range (g 1) ∩ O := by
    intro x hx
    refine ⟨(range e)ᶜ, hclosed.isOpen_compl, hx.2, ?_⟩
    have heq (i : Fin 2) : range (g i) ∩ (range e)ᶜ = K ∩ (range e)ᶜ := by
      rw [hrange i]
      apply Subset.antisymm
      · rintro y ⟨hy | hy, hn⟩
        · exact ⟨hy, hn⟩
        · exact False.elim (hn (image_subset_range _ _ hy))
      · exact fun y hy => ⟨Or.inl hy.1, hy.2⟩
    exact (heq 0).trans (heq 1).symm
  have hpatch' : ∀ x ∈ (range (g 1) ∪ range (g 0)) \ range e,
      ∃ O : Set EuclideanThree, IsOpen O ∧ x ∈ O ∧ range (g 1) ∩ O = range (g 0) ∩ O := by
    intro x hx
    obtain ⟨O, hO, hxO, heq⟩ := hpatch x ⟨hx.1.elim Or.inr Or.inl, hx.2⟩
    exact ⟨O, hO, hxO, heq.symm⟩
  have hScover : range e ⊆ range (g 0) ∪ range (g 1) := by
    rw [hgun]
    exact subset_union_left
  have hne : (d' 0).compactSide ≠ (d' 1).compactSide := by
    intro heq
    have heqS : range (g 0) = range (g 1) :=
      (d' 0).frontier_compactSide.symm.trans
        ((congrArg frontier heq).trans (d' 1).frontier_compactSide)
    obtain ⟨x, hx, hn⟩ := hconn₀.nonempty
    exact hn (heqS ▸ hx)
  rcases (d' 0).compactSide_disjoint_or_subset_of_isPreconnected_sdiff (d' 1)
      hconn₁.isPreconnected with hd | hsub | hsub
  · have hh := disjoint_reconstruction_regions_of_local_normal_charts (hlocal 0) d (d' 0) (d' 1)
      hd hdensity hpatch
    exact Or.inl ⟨hd, hh.1, hh.2.trans hgin⟩
  · have hproper := ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    have hh := nested_reconstruction_regions_of_local_normal_charts (hlocal 0) d (d' 0) (d' 1)
      hproper hScover hpatch
    refine Or.inr (Or.inl ⟨hproper, hh.1, ?_, hh.2⟩)
    rw [(d' 1).interior_closure_compactSide, hh.1]
  · have hproper := ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩
    have hh := nested_reconstruction_regions_of_local_normal_charts (hlocal 1) d (d' 1) (d' 0)
      hproper (by simpa only [union_comm] using hScover) hpatch'
    refine Or.inr (Or.inr ⟨hproper, hh.1, ?_, hh.2⟩)
    rw [(d' 0).interior_closure_compactSide, hh.1]

end DifferentialGeometry.Topology.SphereSeparation.SphereSides
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/FlatCapRegions.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/FlatCapReconstruction.lean ======
section


open Set Metric Manifold
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.SphereSeparation

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

theorem exists_flat_cap_reconstruction_regions
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    {b : Fin 2 → ClosedCell 2 → SphereTwo}
    (hb : ∀ i, IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ (b i))
    {η : AddCircle (1 : ℝ) → SphereTwo}
    (hbboundary : ∀ i, range (b i ∘ cellBoundaryInclusion 2) = range η)
    (hcover : range (b 0) ∪ range (b 1) = univ)
    (hinter : range (b 0) ∩ range (b 1) = range η)
    (Ψ : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₘ[ℝ] EuclideanThree)
    {R ε : ℝ} (hR : 1 < R)
    (hS : Ψ ⁻¹' range e ∩ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ Icc (-ε) ε) =
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc (-ε) ε)
    (hboundary : e '' range η = Ψ '' (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ {0}))
    (χ : Fin 2 → PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) SphereTwo ∞)
    (hχ : ∀ i, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ (χ i).source)
    (hχD : ∀ i, χ i '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 = range (b i))
    {a : Fin 2 → ℝ} (ha : ∀ i, a i ≠ 0) (haε : ∀ i, |a i| < ε)
    {f g : Fin 2 → SphereTwo → EuclideanThree}
    (hf : ∀ i, IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (f i))
    (hcap : ∀ i, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      f i (χ i x) = Ψ (EuclideanGeometry.cylinderCap (a i) x))
    (hffix : ∀ i, EqOn (f i) e (range (b i))ᶜ)
    (hside : ∀ i, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ Ioo (-ε) ε,
      Ψ p ∈ e '' (range (b i))ᶜ → ‖p.1‖ = 1 ∧ 0 ≤ a i * p.2)
    (hflat : ∀ i, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, g i (χ i x) = Ψ (x, 0))
    (hgfix : ∀ i, EqOn (g i) e (range (b i))ᶜ)
    (hrange : ∀ i, range (g i) = Ψ '' (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ {0}) ∪
      e '' (range (b i))ᶜ)
    (hgin : range (g 0) ∩ range (g 1) =
      Ψ '' (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ {0}))
    (hgun : range (g 0) ∪ range (g 1) = range e ∪
      Ψ '' (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ {0})) :
    let d := (smoothSphereSidesOpenThreeSpace e he
      (Diffeomorph.refl (𝓡 3) EuclideanThree ∞)).toSphereSides
    let d_f := fun i => (smoothSphereSidesOpenThreeSpace (f i) (hf i)
      (Diffeomorph.refl (𝓡 3) EuclideanThree ∞)).toSphereSides
    ∃ (Φ : Fin 2 → EuclideanThree ≃ₜ EuclideanThree)
      (C : Fin 2 → Set EuclideanThree) (d' : ∀ i, SphereSides (range (g i))),
      (∀ i, Φ i ∘ f i = g i ∧ EqOn (Φ i) id (e '' (range (b i))ᶜ) ∧
        _root_.Topology.IsEmbedding (g i) ∧ IsCompact (C i) ∧
        C i ⊆ Ψ '' (ball (0 : EuclideanSpace ℝ (Fin 2)) R ×ˢ Ioo (-ε) ε) ∧
        EqOn (Φ i) id (C i)ᶜ ∧ EqOn (Φ i).symm id (C i)ᶜ ∧
        (d' i).compactSide = Φ i '' (d_f i).compactSide ∧
        (d' i).endSide = Φ i '' (d_f i).endSide) ∧
      ((Disjoint (d' 0).compactSide (d' 1).compactSide ∧
        closure d.compactSide = closure (d' 0).compactSide ∪ closure (d' 1).compactSide ∧
        closure (d' 0).compactSide ∩ closure (d' 1).compactSide =
          Ψ '' (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ {0})) ∨
      ((d' 0).compactSide ⊂ (d' 1).compactSide ∧
        d.compactSide = (d' 1).compactSide \ closure (d' 0).compactSide ∧
        closure d.compactSide =
          closure (interior (closure (d' 1).compactSide) \ closure (d' 0).compactSide) ∧
        closure (d' 1).compactSide = closure d.compactSide ∪ closure (d' 0).compactSide ∧
        closure d.compactSide ∩ closure (d' 0).compactSide = range e ∩ range (g 0)) ∨
      ((d' 1).compactSide ⊂ (d' 0).compactSide ∧
        d.compactSide = (d' 0).compactSide \ closure (d' 1).compactSide ∧
        closure d.compactSide =
          closure (interior (closure (d' 0).compactSide) \ closure (d' 1).compactSide) ∧
        closure (d' 0).compactSide = closure d.compactSide ∪ closure (d' 1).compactSide ∧
        closure d.compactSide ∩ closure (d' 1).compactSide = range e ∩ range (g 1))) := by
  classical
  dsimp only
  have htransport (i : Fin 2) := exists_sphere_sides_flat_cap (hf i) Ψ.toHomeomorph
    (ha i) (haε i) hR (χ i) (hχD i) (hcap i) (hflat i) (hffix i) (hgfix i) (hside i)
  choose Φ hΦ hretained hg C hC hCU hΦfix hΦifix d' hcompact hend using htransport
  refine ⟨Φ, C, d', fun i => ⟨hΦ i, hretained i, hg i, hC i, hCU i, hΦfix i,
    hΦifix i, hcompact i, hend i⟩, ?_⟩
  exact SphereSides.flat_cap_reconstruction_regions he.isEmbedding hb hbboundary hcover
    hinter Ψ (le_of_lt hR) (le_trans (abs_nonneg (a 0)) (le_of_lt (haε 0))) hS hboundary
    χ hχ hχD hg hflat hgfix hrange hgin hgun
    (smoothSphereSidesOpenThreeSpace e he (Diffeomorph.refl (𝓡 3) EuclideanThree ∞)).toSphereSides d'

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/FlatCapReconstruction.lean ======
