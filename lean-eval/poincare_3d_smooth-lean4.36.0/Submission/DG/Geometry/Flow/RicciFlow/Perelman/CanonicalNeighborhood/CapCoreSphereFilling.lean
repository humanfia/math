-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/BallSource.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CapCoreSphereFilling.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Submission.DG.Topology.Diffeomorph.Radial
import Submission.DG.Topology.ThreeManifold.SphereInsideBall
import Submission.DG.Topology.ThreeManifold.ProjectiveCapSphereFilling
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapRegionStructure
import Submission.DG.Topology.Manifold.OpenEmbedding

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/BallSource.lean ======
section


noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace PartialDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞}

theorem exists_closedBall_subset_source_of_unit_closedBall
    (B : PartialDiffeomorph 𝓘(ℝ, E) J E M n)
    (hB : closedBall (0 : E) 1 ⊆ B.source) (r : ℝ) :
    ∃ B' : PartialDiffeomorph 𝓘(ℝ, E) J E M n,
      closedBall (0 : E) r ⊆ B'.source ∧
      EqOn B' B (sphere (0 : E) 1) ∧
      B' '' ball (0 : E) 1 = B '' ball (0 : E) 1 ∧
      B' '' closedBall (0 : E) 1 = B '' closedBall (0 : E) 1 ∧
      B' '' sphere (0 : E) 1 = B '' sphere (0 : E) 1 := by
  obtain ⟨δ, hδ, hδsub⟩ :=
    (isCompact_closedBall (0 : E) 1).exists_cthickening_subset_open B.open_source hB
  have hsub : closedBall (0 : E) (δ + 1) ⊆ B.source := by
    rwa [cthickening_closedBall hδ.le (by norm_num : (0 : ℝ) ≤ 1)] at hδsub
  obtain ⟨G, hGfix, hGb, hGc, hGs, hGsource⟩ :=
    Diffeomorph.exists_diffeomorph_image_closedBall_subset_ball (E := E) r
      (lt_add_of_pos_left 1 hδ)
  let G' : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E n :=
    { G with
      contMDiff_toFun := G.contMDiff.of_le (by simp)
      contMDiff_invFun := G.symm.contMDiff.of_le (by simp) }
  let B' := G'.toPartialDiffeomorph.trans B
  refine ⟨B', ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨mem_univ _, hsub (ball_subset_closedBall (hGsource ⟨x, hx, rfl⟩))⟩
  · intro x hx
    change B (G x) = B x
    rw [hGfix hx]
    rfl
  · change (B ∘ G) '' ball (0 : E) 1 = _
    rw [Set.image_comp, hGb]
  · change (B ∘ G) '' closedBall (0 : E) 1 = _
    rw [Set.image_comp, hGc]
  · change (B ∘ G) '' sphere (0 : E) 1 = _
    rw [Set.image_comp, hGs]

end PartialDiffeomorph
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/BallSource.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CapCoreSphereFilling.lean ======
section


noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [T2Space M]

theorem CapCore.exists_capCore_side_of_sphere_embedding
    {U : Set M} (cap : CapCore U)
    (e : Sphere 2 → M) (he : IsSmoothEmbedding I2 I3 ∞ e)
    (hinside : range e ⊆ interior U) :
    ∃ K : Set M, Nonempty (CapCore K) ∧ IsCompact K ∧ closure (interior K) = K ∧
      frontier K = range e ∧ K ⊆ interior U := by
  cases cap with
  | ball C hC hcore =>
    have hCint : C '' Metric.ball (0 : ThreeSpace) 1 = interior U := by
      have h := C.toOpenPartialHomeomorph.image_interior_of_subset_source hC
      change C '' interior (closedBall (0 : ThreeSpace) 1) =
        interior (C '' closedBall (0 : ThreeSpace) 1) at h
      rw [interior_closedBall _ one_ne_zero, hcore] at h
      exact h
    obtain ⟨B, hB, hBs, hBin⟩ :=
      DifferentialGeometry.Topology.ThreeManifold.exists_ball_chart_inside_ball_of_sphere_embedding
        C hC e he (hCint.symm ▸ hinside)
    have hcompact : IsCompact (B '' closedBall (0 : ThreeSpace) 1) :=
      (isCompact_closedBall _ _).image_of_continuousOn (B.contMDiffOn_toFun.continuousOn.mono hB)
    refine ⟨B '' closedBall (0 : ThreeSpace) 1, ⟨CapCore.ball B hB rfl⟩, hcompact, ?_, ?_, hCint ▸ hBin⟩
    · apply B.toOpenPartialHomeomorph.closure_interior_image_of_subset_source hB _ hcompact.isClosed
      rw [interior_closedBall _ one_ne_zero, closure_ball _ one_ne_zero]
    · rw [← B.image_frontier_of_isCompact (isCompact_closedBall _ _) hB,
        frontier_closedBall _ one_ne_zero, hBs]
  | projective Z pr C hC F hF hcore =>
    have hp : IsLocalDiffeomorph (𝓡 3) I3 ∞ pr.quotient :=
      DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
        pr.quotient pr.smooth (fun x => (pr.local_diffeo x).injective) rfl
    have hC1 : closedBall (0 : ThreeSpace) 1 ⊆ C.source :=
      (closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)).trans hC
    obtain ⟨K, B, hB, _, hmodel, hcompact, hreg, hfront, hsubset⟩ :=
      DifferentialGeometry.Topology.ThreeManifold.exists_compact_side_inside_projective_cap_of_sphere_embedding
        pr.quotient hp pr.onto pr.fibers C F hC1 hF e he (hcore.symm ▸ hinside)
    refine ⟨K, ?_, hcompact, hreg, hfront, hcore ▸ hsubset⟩
    rcases hmodel with ⟨hK, havoid⟩ | ⟨hK, havoid⟩
    · have hBF : B '' closedBall (0 : ThreeSpace) 1 ⊆ F.source := by
        intro x hx
        apply hF
        intro h
        exact havoid hx (image_mono ball_subset_closedBall h)
      let B' := B.trans F
      have hB' : closedBall (0 : ThreeSpace) 1 ⊆ B'.source :=
        fun x hx => ⟨hB hx, hBF (mem_image_of_mem B hx)⟩
      refine ⟨CapCore.ball B' hB' ?_⟩
      change (F ∘ B) '' closedBall (0 : ThreeSpace) 1 = K
      rw [Set.image_comp, ← hK]
    · obtain ⟨B', hB', _, hBo, _, _⟩ :=
        PartialDiffeomorph.exists_closedBall_subset_source_of_unit_closedBall B hB 2
      have hBF : (B' '' Metric.ball (0 : ThreeSpace) 1)ᶜ ⊆ F.source := by
        rw [hBo]
        intro x hx
        apply hF
        intro h
        exact havoid hx (image_mono ball_subset_closedBall h)
      refine ⟨CapCore.projective Z pr B' hB' F hBF ?_⟩
      rw [hBo, ← hK]

theorem CapCore.exists_compact_side_of_sphere_embedding
    {U : Set M} (cap : CapCore U)
    (e : Sphere 2 → M) (he : IsSmoothEmbedding I2 I3 ∞ e)
    (hinside : range e ⊆ interior U) :
    ∃ K : Set M, IsCompact K ∧ closure (interior K) = K ∧
      frontier K = range e ∧ K ⊆ interior U := by
  obtain ⟨K, _, hcompact, hreg, hfront, hsubset⟩ :=
    cap.exists_capCore_side_of_sphere_embedding e he hinside
  exact ⟨K, hcompact, hreg, hfront, hsubset⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CapCoreSphereFilling.lean ======
