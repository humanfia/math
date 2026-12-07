-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Compactness/Connected.lean, DifferentialGeometry/Geometry/Metric/Completeness/ConnectedComponent.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Mathlib.Topology.EMetricSpace.Paracompact
import Submission.DG.Geometry.Metric.Completeness.PseudoEMetric
import Submission.DG.Geometry.Metric.ConnectedComponentDistance
import Submission.DG.Bundle.FiberBundleHausdorff
import Submission.DG.Topology.Connected.FiniteEDistance

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Compactness/Connected.lean ======
section


section

open Set

namespace DifferentialGeometry.Topology

theorem sigmaCompactSpace_of_preconnected (X : Type*) [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [ParacompactSpace X]
    [PreconnectedSpace X] : SigmaCompactSpace X := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h =>
      let _ := h
      exact inferInstance
  | inr h =>
      let _ := h
      choose K hKc hKn using fun x : X => exists_compact_mem_nhds x
      obtain ⟨V, hVo, hVcov, hVfin, hVK⟩ := precise_refinement
        (fun x => interior (K x)) (fun _ => isOpen_interior)
        (iUnion_eq_univ_iff.mpr fun x => ⟨x, mem_interior_iff_mem_nhds.mpr (hKn x)⟩)
      have hVK' : ∀ i, V i ⊆ K i := fun i => (hVK i).trans interior_subset
      let N : X → Set X := fun i => {j | (V j ∩ K i).Nonempty}
      have hN : ∀ i, (N i).Finite := fun i =>
        hVfin.finite_nonempty_inter_compact (hKc i)
      obtain ⟨i₀, hi₀⟩ := iUnion_eq_univ_iff.mp hVcov (Classical.arbitrary X)
      let F : ℕ → Set X := fun n => Nat.rec {i₀} (fun _ s => ⋃ i ∈ s, N i) n
      have hF : ∀ n, (F n).Finite := by
        intro n
        induction n with
        | zero => exact finite_singleton i₀
        | succ n ih => exact ih.biUnion fun i _ => hN i
      let S : Set X := ⋃ n, F n
      have hSc : S.Countable := countable_iUnion fun n => (hF n).countable
      have hSN : ∀ i ∈ S, N i ⊆ S := by
        intro i hi j hj
        obtain ⟨n, hn⟩ := mem_iUnion.mp hi
        exact mem_iUnion.mpr ⟨n + 1, mem_iUnion₂.mpr ⟨i, hn, hj⟩⟩
      have hi₀S : i₀ ∈ S := mem_iUnion.mpr ⟨0, mem_singleton i₀⟩
      have hSall : ∀ j, (V j).Nonempty → j ∈ S := by
        intro j hj
        have hpre : IsPreconnected (⋃ i, V i) := by
          rw [hVcov]
          exact isPreconnected_univ
        have hpath := hpre.transGen_of_iUnion hVo
          i₀ j ⟨Classical.arbitrary X, hi₀⟩ hj
        induction hpath with
        | single hij =>
            obtain ⟨x, hxi, hxj⟩ := hij
            exact hSN i₀ hi₀S ⟨x, hxj, hVK' i₀ hxi⟩
        | @tail i j _ hij ih =>
            obtain ⟨x, hxi, hxj⟩ := hij
            exact hSN i (ih ⟨x, hxi⟩) ⟨x, hxj, hVK' i hxi⟩
      have hKcov : (⋃ i : S, K i) = univ := by
        apply iUnion_eq_univ_iff.mpr
        intro x
        obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp hVcov x
        exact ⟨⟨j, hSall j ⟨x, hj⟩⟩, hVK' j hj⟩
      have : Countable S := hSc.to_subtype
      apply isSigmaCompact_univ_iff.mp
      rw [← hKcov]
      exact isSigmaCompact_iUnion_of_isCompact _ (fun i : S => hKc i)

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/Compactness/Connected.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Completeness/ConnectedComponent.lean ======
section


section

set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Bundle Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem RiemannianMetricComplete.restrict_connectedComponent
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : RiemannianMetricComplete g) (p : M) :
    RiemannianMetricComplete (g.restrictOpen (connectedComponentOpen (I := 𝓘(ℝ, E)) p)) := by
  let C := connectedComponentOpen (I := 𝓘(ℝ, E)) p
  let gC : SmoothRiemannianMetric 𝓘(ℝ, E) C := g.restrictOpen C
  let : IsManifold 𝓘(ℝ, E) 1 M :=
    IsManifold.of_le (I := 𝓘(ℝ, E)) (M := M) (n := ∞) (by decide)
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) M
  let : CompleteSpace M := hg
  let : IsManifold 𝓘(ℝ, E) 1 C :=
    IsManifold.of_le (I := 𝓘(ℝ, E)) (M := C) (n := ∞) (by decide)
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : C → Type _) :=
    ⟨gC.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : C → Type _) :=
    ⟨gC.inner, gC.contMDiff.continuous, fun _ _ _ => rfl⟩
  let eC : PseudoEMetricSpace C := PseudoEMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) C
  let : PseudoEMetricSpace C := eC
  let : UniformSpace C := eC.toUniformSpace
  have hiso : Isometry (Subtype.val : C → M) := by
    intro x y
    change riemannianEDistOf g (x : M) (y : M) = riemannianEDistOf gC x y
    exact (Metric.edistOf_restrictOpen_connCompOpen g p x y).symm
  have hc : IsClosed (Set.range (Subtype.val : C → M)) := by
    rw [Subtype.range_coe]
    exact isClosed_connectedComponent
  exact hiso.isUniformInducing.completeSpace hc.isComplete

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem RiemannianMetricComplete.to_canonical [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : RiemannianMetricComplete g) :
    DifferentialGeometry.RiemannianMetricComplete g := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ⟨?_⟩
  exact hg

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Bundle Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem sigmaCompactSpace_connectedComponent_of_riemannianMetric
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M) :
    SigmaCompactSpace (connectedComponentOpen (I := 𝓘(ℝ, E)) p) := by
  let C := connectedComponentOpen (I := 𝓘(ℝ, E)) p
  let gC : SmoothRiemannianMetric 𝓘(ℝ, E) C := g.restrictOpen C
  let : ConnectedSpace C := connectedComponentOpen_connectedSpace (I := 𝓘(ℝ, E)) p
  let : LocallyCompactSpace C := ChartedSpace.locallyCompactSpace E C
  let : IsManifold 𝓘(ℝ, E) 1 C :=
    IsManifold.of_le (I := 𝓘(ℝ, E)) (M := C) (n := ∞) (by decide)
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : C → Type _) :=
    ⟨gC.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : C → Type _) :=
    ⟨gC.inner, gC.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace C := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) C
  exact DifferentialGeometry.Topology.sigmaCompactSpace_of_preconnected C

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Completeness/ConnectedComponent.lean ======
