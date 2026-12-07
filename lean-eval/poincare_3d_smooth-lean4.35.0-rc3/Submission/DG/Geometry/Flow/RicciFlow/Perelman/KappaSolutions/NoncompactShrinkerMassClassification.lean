-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/NonnegativeCurvature.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/NonnegativeModelCovers.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/ClassificationNonnegative.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/NoncompactShrinkerMassClassification.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Soliton.Solution
import Submission.DG.Geometry.Curvature.Algebraic.CurvatureOperatorConeMetric
import Submission.DG.Geometry.Flow.RicciFlow.DimensionThree.CurvatureRank
import Submission.DG.Geometry.Flow.RicciFlow.DimensionThree.CurvatureKernel
import Submission.DG.Geometry.Curvature.DimensionThree.ExteriorRank
import Submission.DG.Geometry.Curvature.DimensionThree.CompleteTrichotomy
import Submission.DG.Geometry.Metric.RicciSoliton.ProductCover
import Submission.DG.Geometry.Metric.RicciSoliton.PositiveModelCoverRankThree
import Submission.DG.Geometry.Metric.RicciSoliton.MunteanuWangCompactness
import Submission.DG.Geometry.Curvature.ModelChange
import Submission.DG.Geometry.Curvature.DimensionThree.CurvatureOperatorRankNaturality
import Submission.DG.Geometry.Operator.ModelChange
import Submission.DG.Geometry.Metric.PullbackCompleteness
import Submission.DG.Geometry.Flow.RicciFlow.Soliton.CurvatureRankModels
import Submission.DG.Geometry.Metric.RicciSoliton.ModelCoverCurvatureRank
import Submission.DG.Geometry.Metric.RicciSoliton.GaussianModelCover
import Submission.DG.Geometry.Metric.RicciSoliton.ModelCoverRoundThreeSphere
import Submission.DG.Geometry.Metric.RicciSoliton.ModelCoverCylinderClassification
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ShrinkerMassClassification
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ShrinkerModelMasses

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/NonnegativeCurvature.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem canonicalMetric_curvatureOperator_nonnegative
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (sigma : ℝ) (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton g f sigma)
    (hcone : ∀ y : M, metricAlgebraicCurvatureTensorAt g y ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    {t : ℝ} (ht : t ∈ canonicalTimeDomain sigma) (x : M) :
    metricAlgebraicCurvatureTensorAt (canonicalMetric g f sigma hcomplete hsol ht) x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) := by
  let Phi := canonicalFlowDiffeomorph g f sigma hcomplete hsol (canonicalFlowParameter sigma t)
  rw [metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff]
  intro n c v w
  have hbase := (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
    g (Phi x)).mp (hcone (Phi x)) n c
      (fun i => mfderiv I I Phi x (v i)) (fun i => mfderiv I I Phi x (w i))
  have hRm (i j : Fin n) :
      metricRm04StandardAt (canonicalMetric g f sigma hcomplete hsol ht) x
        (v i) (w i) (w j) (v j) =
      (1 - sigma * t) * metricRm04StandardAt g (Phi x)
        (mfderiv I I Phi x (v i)) (mfderiv I I Phi x (w i))
        (mfderiv I I Phi x (w j)) (mfderiv I I Phi x (v j)) := by
    exact canonicalMetric_metricRm04 g f sigma hcomplete hsol ht x
      (![v i, w i, w j, v j])
  simp_rw [hRm]
  have heq : (∑ i, ∑ j, c i * c j * ((1 - sigma * t) *
      metricRm04StandardAt g (Phi x) (mfderiv I I Phi x (v i)) (mfderiv I I Phi x (w i))
        (mfderiv I I Phi x (w j)) (mfderiv I I Phi x (v j)))) =
      (1 - sigma * t) * (∑ i, ∑ j, c i * c j *
      metricRm04StandardAt g (Phi x) (mfderiv I I Phi x (v i)) (mfderiv I I Phi x (w i))
        (mfderiv I I Phi x (w j)) (mfderiv I I Phi x (v j))) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [heq]
  exact mul_nonneg (mem_canonicalTimeDomain_iff.mp ht).le hbase

end DifferentialGeometry.PDE.RicciFlow.Soliton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

namespace DifferentialGeometry.Geometry

open Curvature Curvature.DimensionThree
open DifferentialGeometry.PDE.RicciFlow
  (IsSolutionOn
    curvatureOperatorImageAt_finrank_eq_at_later_time
    curvatureOperatorImageAt_finrank_trichotomy_at_later_time)
open DifferentialGeometry.PDE.RicciFlow.Soliton
  (zero_mem_canonicalTimeDomain canonicalMetricFamily canonicalMetricFamily_eq canonicalMetric_curvatureOperator_nonnegative canonicalTimeDomain canonicalSolutionOn canonicalSolutionOn_metric_zero
    canonicalSolutionOn_isSolutionOn canonicalSolutionOn_complete)

private theorem exists_nonnegative_canonical_slab
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (σ : ℝ)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f σ)
    (hcone : ∀ y : M, metricAlgebraicCurvatureTensorAt g y ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    ∃ (D : RealTimeInterval) (S : DifferentialGeometry.PDE.RicciFlow.SolutionOn (I := I) (M := M) D),
      IsSolutionOn S ∧ ∃ s : ℝ, s < 0 ∧ Icc s 0 ⊆ D.regular ∧
      (∀ r ∈ Icc s 0, ∀ x : M,
        (⟨metricRm04At (S.family.metric r) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) ∧
      S.family.metric 0 = g := by
  have hopen : IsOpen (canonicalTimeDomain σ) :=
    isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul continuous_id))
  obtain ⟨a, b, hzero, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hopen.mem_nhds (zero_mem_canonicalTimeDomain σ))
  let D := RealTimeInterval.openInterval a b 0 hzero
  have hD : D.carrier ⊆ canonicalTimeDomain σ := hsub
  let S := canonicalSolutionOn (I := I) g f σ hcomplete hsol D
  have hS : IsSolutionOn S := canonicalSolutionOn_isSolutionOn g f σ hcomplete hsol D hD
  have hreg : Icc (a / 2) 0 ⊆ D.regular := by
    intro t ht
    change a < t ∧ t < b
    constructor <;> linarith [hzero.1, hzero.2, ht.1, ht.2]
  have hR : ∀ r ∈ Icc (a / 2) 0, ∀ x,
      (⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩ :
        algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) := by
    intro r hr x
    have hrD : r ∈ canonicalTimeDomain σ := hD (D.regular_subset (hreg hr))
    change metricAlgebraicCurvatureTensorAt (canonicalMetricFamily g f σ hcomplete hsol r) x ∈ _
    rw [canonicalMetricFamily_eq g f σ hcomplete hsol hrD]
    exact canonicalMetric_curvatureOperator_nonnegative g f σ hcomplete hsol hcone hrD x
  exact ⟨D, S, hS, a / 2, by linarith [hzero.1], hreg, hR,
    canonicalSolutionOn_metric_zero g f σ hcomplete hsol D⟩

theorem gradientRicciSoliton_curvatureOperatorImageAt_finrank_eq_of_nonnegative
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (σ : ℝ)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f σ) (hdim : Module.finrank ℝ E = 3)
    (hcone : ∀ y : M, metricAlgebraicCurvatureTensorAt g y ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (x y : M) :
    Module.finrank ℝ (curvatureOperatorImageAt g x
      ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩) =
      Module.finrank ℝ (curvatureOperatorImageAt g y
        ⟨metricRm04At g y, metricRm04At_mem_algebraicCurvatureTensorSubmodule g y⟩) := by
  obtain ⟨D, S, hS, s, hs, hreg, hR, hzero⟩ :=
    exists_nonnegative_canonical_slab g f σ hcomplete hsol hcone
  have heq := curvatureOperatorImageAt_finrank_eq_at_later_time S hS hdim
    hs hreg hR x y
  rw [hzero] at heq
  exact heq

theorem gradientRicciSoliton_metricCurvatureOperatorRankAt_eq_of_nonnegative
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (σ : ℝ)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f σ) (hdim : Module.finrank ℝ E = 3)
    (hcone : ∀ y : M, metricAlgebraicCurvatureTensorAt g y ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (x y : M) :
    DimensionThree.metricCurvatureOperatorRankAt g x hdim =
      DimensionThree.metricCurvatureOperatorRankAt g y hdim := by
  rw [metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank g x hdim, metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank g y hdim]
  exact gradientRicciSoliton_curvatureOperatorImageAt_finrank_eq_of_nonnegative g f σ hcomplete hsol hdim hcone x y

theorem gradientRicciSoliton_curvatureOperatorImageAt_finrank_trichotomy_of_nonnegative
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (σ : ℝ)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f σ) (hdim : Module.finrank ℝ E = 3)
    (hcone : ∀ y : M, metricAlgebraicCurvatureTensorAt g y ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (x : M) :
    let q := Module.finrank ℝ (curvatureOperatorImageAt g x
      ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩)
    q = 0 ∨ q = 1 ∨ q = 3 := by
  obtain ⟨D, S, hS, s, hs, hreg, hR, hzero⟩ :=
    exists_nonnegative_canonical_slab g f σ hcomplete hsol hcone
  have heq := curvatureOperatorImageAt_finrank_trichotomy_at_later_time S hS hdim
    hs hreg hR x
  rw [hzero] at heq
  exact heq


theorem gradientRicciSoliton_metricCurvatureOperatorRankAt_trichotomy_of_nonnegative
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (σ : ℝ)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f σ) (hdim : Module.finrank ℝ E = 3)
    (hcone : ∀ y : M, metricAlgebraicCurvatureTensorAt g y ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (x : M) :
    metricCurvatureOperatorRankAt g x hdim = 0 ∨
      metricCurvatureOperatorRankAt g x hdim = 1 ∨
      metricCurvatureOperatorRankAt g x hdim = 3 := by
  rw [metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank g x hdim]
  exact gradientRicciSoliton_curvatureOperatorImageAt_finrank_trichotomy_of_nonnegative g f σ hcomplete hsol hdim hcone x


theorem gradientRicciSoliton_curvatureOperatorKernelAt_parallel_of_nonnegative
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (σ : ℝ)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f σ) (hdim : Module.finrank ℝ E = 3)
    (hcone : ∀ y : M, metricAlgebraicCurvatureTensorAt g y ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    Connection.IsParallelContinuousAlternatingSubmoduleFamily g
      (fun x => curvatureOperatorKernelAt g x
        ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩) := by
  obtain ⟨D, S, hS, s, hs, hreg, hR, hzero⟩ :=
    exists_nonnegative_canonical_slab g f σ hcomplete hsol hcone
  have heq := DifferentialGeometry.PDE.RicciFlow.curvatureOperatorKernelAt_parallel_at_later_time S hS hdim
    hs hreg hR
  rw [hzero] at heq
  exact heq

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/NonnegativeCurvature.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/NonnegativeModelCovers.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry
open Curvature Operator Connection
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners Real (DifferentialGeometry.Topology.Morse.MorseModel 3) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [Nonempty M]

theorem gradientRicciSoliton_hasCurvatureSurfaceProductSplitting_of_nonnegative_of_rank_one
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯)
    (σ : Real)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f σ)
    (hcone : ∀ y : M, metricAlgebraicCurvatureTensorAt g y ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    {x₀ : M} (hrank : metricCurvatureOperatorRankAt g x₀ (by change Module.finrank Real (DifferentialGeometry.Topology.Morse.MorseModel 3) = 3; simp [DifferentialGeometry.Topology.Morse.MorseModel]) = 1)
    :
    HasCurvatureSurfaceProductSplitting (I := I) (M := M) g := by
  have hkern := gradientRicciSoliton_curvatureOperatorKernelAt_parallel_of_nonnegative g f σ hcomplete hsol
    (by simp [DifferentialGeometry.Topology.Morse.MorseModel]) hcone
  let _ : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  let _ : DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace M :=
    DifferentialGeometry.Geometry.Riemannian.Topology.manifold_semilocallySimplyConnectedSpace (I := I)
  let _ : Inhabited M := ⟨Classical.choice (inferInstance : Nonempty M)⟩
  have hdim : Module.finrank Real (DifferentialGeometry.Topology.Morse.MorseModel 3) = 3 := by
    simp [DifferentialGeometry.Topology.Morse.MorseModel]
  have hrank' : Module.finrank Real (curvatureOperatorImageAt g x₀
      ⟨metricRm04At g x₀, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x₀⟩) = 1 := by
    rw [← metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank]
    exact hrank
  have hrankall : ∀ x, Module.finrank Real (curvatureOperatorImageAt g x
      ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩) = 1 := by
    intro x
    exact (gradientRicciSoliton_curvatureOperatorImageAt_finrank_eq_of_nonnegative g f σ hcomplete hsol hdim hcone x x₀).trans hrank'
  have hscalar : ∀ x, 0 < metricScalarAt g x := by
    intro x
    exact metricScalarAt_pos_of_mem_nonnegativeCone_of_curvatureOperator_rank_one
      hdim g x (hcone x) (hrankall x)
  obtain ⟨S, hSrank, hSfiber, hSparallel⟩ := exists_smooth_parallel_curvatureOperatorImageLine
    hdim g (metricRm04 g) (fun x => metricRm04At_mem_algebraicCurvatureTensorSubmodule g x) hrankall hkern
  obtain ⟨N, topologyN, hcs, hmanifold, ht2, hσN, h,
      hconnected, hsimplyConnected, hhcomplete, F, hF, hmetric⟩ :=
    exists_global_product_diffeomorph_of_parallel_line (I := I) (M := M) (m := 2) g hcomplete S hSrank hSparallel
  let _ : TopologicalSpace N := topologyN
  let _ : ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 2) N := hcs
  let _ : IsManifold (𝓘(Real, DifferentialGeometry.Topology.Morse.MorseModel 2)) (∞ : WithTop ℕ∞) N := hmanifold
  let _ : T2Space N := ht2
  let _ : SigmaCompactSpace N := hσN
  let P : GlobalSurfaceProductSplitting (I := I) (M := M) g := {
    N := N
    metricN := h
    connectedN := hconnected
    simplyConnectedN := hsimplyConnected
    completeN := hhcomplete
    F := F
    line := liftTangentSubbundle (I := I) (M := M) S
    line_rank := by simpa using hSrank
    line_parallel := liftTangentSubbundle_isParallel_of_rank_eq_one g S hSrank hSparallel
    line_compatibility := hF
    isometry := hmetric
  }
  refine ⟨S, P, hSrank, hSfiber, ?_, ?_⟩
  · intro y
    rw [liftTangentSubbundle_fiber]
  · intro y
    have hprod := metricScalarAt_prod_flat P.metricN y (0 : Real)
    have hpull := DifferentialGeometry.CheegerGromovCompactness.metricScalar_cross
      (I := (𝓘(Real, DifferentialGeometry.Topology.Morse.MorseModel 2)).prod 𝓘(Real, Real))
      (J := I) (g := liftedMetric (I := I) g) (Phi := P.F) (x := (y, 0))
    have heqscalar := congrArg
      (fun q : SmoothRiemannianMetric
        ((𝓘(Real, DifferentialGeometry.Topology.Morse.MorseModel 2)).prod 𝓘(Real, Real))
        (P.N × Real) => metricScalarAt q (y, 0)) (P.pullbackMetric_eq_prod g)
    rw [hprod] at heqscalar
    rw [← heqscalar, hpull, metricScalarAt_lifted]
    exact hscalar _
end DifferentialGeometry.Geometry


set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

open Curvature
open Curvature.DimensionThree
open Riemannian.Topology.UniversalCover

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners Real (DifferentialGeometry.Topology.Morse.MorseModel 3) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [Nonempty M]

private theorem cylinder_cover_of_nonnegative_of_rank_one_morseModel
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hcone : ∀ y : M, metricAlgebraicCurvatureTensorAt g y ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    {x₀ : M} (hrank : metricCurvatureOperatorRankAt g x₀
      (by change Module.finrank Real (DifferentialGeometry.Topology.Morse.MorseModel 3) = 3
          simp [DifferentialGeometry.Topology.Morse.MorseModel]) = 1) :
    ∃ cover : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) → M,
      solitonModelCovering roundThreeCylinderShrinkerMetric
        roundThreeCylinderShrinkerPotential g f cover := by
  have hsplit := gradientRicciSoliton_hasCurvatureSurfaceProductSplitting_of_nonnegative_of_rank_one
    g f 1 h.1 h.2.1 hcone hrank
  let _ : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  let _ : DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace M :=
    DifferentialGeometry.Geometry.Riemannian.Topology.manifold_semilocallySimplyConnectedSpace (I := I)
  let _ : Inhabited M := ⟨Classical.choice (inferInstance : Nonempty M)⟩
  obtain ⟨_, P, -, -, -, hpositive⟩ := hsplit
  let _ : TopologicalSpace P.N := P.topologyN
  let _ : ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 2) P.N := P.chartedN
  let _ : IsManifold (𝓘(Real, DifferentialGeometry.Topology.Morse.MorseModel 2)) ∞ P.N :=
    P.manifoldN
  let _ : T2Space P.N := P.t2N
  let _ : SigmaCompactSpace P.N := P.sigmaN
  let _ : SimplyConnectedSpace P.N := P.simplyConnectedN
  let k : SmoothRiemannianMetric
      (𝓘(Real, DifferentialGeometry.Topology.Morse.MorseModel 2)) P.N := P.metricN
  let Phi := P.F
  have hdim : Module.finrank Real (DifferentialGeometry.Topology.Morse.MorseModel 2) = 2 := by
    simp [DifferentialGeometry.Topology.Morse.MorseModel]
  have hpull : Diffeomorph.pullbackMetricCross (liftedMetric (I := I) g) Phi =
      k.prod (euclideanMetric (E := Real)) := by
    simpa only [k, Phi, flatModelMetric] using P.pullbackMetric_eq_prod g
  have hpos : ∃ x : P.N, 0 < metricScalarAt
      (I := 𝓘(Real, DifferentialGeometry.Topology.Morse.MorseModel 2)) k x := by
    exact ⟨Classical.choice (inferInstance : Nonempty P.N), by simpa [k] using hpositive _⟩
  apply exists_roundThreeCylinder_solitonModelCovering_of_product_diffeomorph
    (E₂ := DifferentialGeometry.Topology.Morse.MorseModel 2)
    (J := 𝓘(Real, DifferentialGeometry.Topology.Morse.MorseModel 2))
    (N := P.N) (g := g) (f := f) (k := k) (Phi := Phi)
    (h := h) (hk := P.completeN) (hpull := hpull) hdim hpos

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry

open Curvature Curvature.DimensionThree Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [ConnectedSpace M]

omit [ConnectedSpace M] in
private theorem normalized_morse_model_change
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (L : E ≃L[ℝ] DifferentialGeometry.Topology.Morse.MorseModel 3) :
    normalizedGradientRicciSoliton (g.transContinuousLinearEquiv L)
      (f.comp (ContinuousLinearEquiv.toTransContinuousLinearEquiv I M L).symm.toContMDiffMap) := by
  let Phi := (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M L).symm
  refine ⟨RiemannianMetricComplete.pullbackCross g Phi h.1,
    gradientRicciSoliton_pullbackCross h.2.1 Phi, ?_⟩
  intro x
  change metricScalarAt (g.transContinuousLinearEquiv L) x +
    normGradSqFun (g.transContinuousLinearEquiv L) f x = f x
  rw [metricScalarAt_transContinuousLinearEquiv,
    normGradSqFun_transContinuousLinearEquiv g L f x (f.contMDiff.mdifferentiableAt (by simp))]
  exact h.2.2 x

theorem exists_roundThreeCylinder_solitonModelCovering_of_nonnegative_of_rank_one
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank ℝ E = 3) {x₀ : M}
    (hcone : ∀ y : M, metricAlgebraicCurvatureTensorAt g y ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (hrank : metricCurvatureOperatorRankAt g x₀ hdim = 1) :
    ∃ cover : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) → M,
      solitonModelCovering roundThreeCylinderShrinkerMetric roundThreeCylinderShrinkerPotential g f cover := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L : E ≃L[ℝ] DifferentialGeometry.Topology.Morse.MorseModel 3 :=
    (toEuclidean (E := E)).trans
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim)).toContinuousLinearEquiv.trans
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)))
  let J := I.transContinuousLinearEquiv L
  let Phi : M ≃ₘ⟮I, J⟯ M := ContinuousLinearEquiv.toTransContinuousLinearEquiv I M L
  let k : SmoothRiemannianMetric J M := g.transContinuousLinearEquiv L
  let u : C^∞⟮J, M; ℝ⟯ := f.comp Phi.symm.toContMDiffMap
  have hu : normalizedGradientRicciSoliton k u := normalized_morse_model_change h L
  have hrankk : metricCurvatureOperatorRankAt k x₀ (by
      change Module.finrank ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) = 3
      simp [DifferentialGeometry.Topology.Morse.MorseModel]) = 1 := by
    change metricCurvatureOperatorRankAt (Diffeomorph.pullbackMetricCross g Phi.symm) x₀ _ = 1
    rw [Diffeomorph.pullbackMetricCross_eq_localPullMetric,
      metricCurvatureOperatorRankAt_localPull g Phi.symm Phi.symm.isLocalDiffeomorph x₀
        (by change Module.finrank ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) = 3
            simp [DifferentialGeometry.Topology.Morse.MorseModel]) hdim]
    exact hrank
  have hconek : ∀ x : M, metricAlgebraicCurvatureTensorAt k x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := J) (M := M) := by
    intro x
    rw [metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff]
    intro n c v w
    have hg := (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      g (Phi.symm x)).mp (hcone (Phi.symm x)) n c
      (fun i => mfderiv J I Phi.symm x (v i)) (fun i => mfderiv J I Phi.symm x (w i))
    change 0 ≤ ∑ i, ∑ j, c i * c j * metricRm04StandardAt
      (Diffeomorph.pullbackMetricCross g Phi.symm) x (v i) (w i) (w j) (v j)
    rw [Diffeomorph.pullbackMetricCross_eq_localPullMetric]
    simp_rw [metricRm04StandardAt_localPullMetric]
    exact hg
  obtain ⟨cover, hcover⟩ := cylinder_cover_of_nonnegative_of_rank_one_morseModel hu hconek hrankk
  refine ⟨cover, hcover.1, h, ?_, hcover.2.2.2.1, hcover.2.2.2.2.1, ?_, ?_⟩
  · change IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) I ∞ ((Phi.symm : M → M) ∘ cover)
    exact isLocalDiffeomorph_comp Phi.symm.isLocalDiffeomorph hcover.2.2.1
  · intro x v w
    have hm := solitonModelCovering_metric hcover x v w
    rw [show k = g.transContinuousLinearEquiv L from rfl,
      SmoothRiemannianMetric.transContinuousLinearEquiv_inner] at hm
    have hchain := mfderiv_comp x
      (Phi.symm.contMDiff.mdifferentiableAt (by simp))
      ((solitonModelCovering_contMDiff hcover).mdifferentiableAt (by simp))
    change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I cover x =
      (mfderiv J I id (cover x)).comp (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) J cover x) at hchain
    rw [DifferentialGeometry.Manifold.mfderiv_id_transContinuousLinearEquiv] at hchain
    rw [hchain]
    exact hm
  · intro x
    exact solitonModelCovering_potential hcover x

end DifferentialGeometry.Geometry

set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

open Curvature Curvature.DimensionThree Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [ConnectedSpace M]

omit [ConnectedSpace M] in
private theorem normalized_euclidean_model_change
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    normalizedGradientRicciSoliton (g.transContinuousLinearEquiv L)
      (f.comp (ContinuousLinearEquiv.toTransContinuousLinearEquiv I M L).symm.toContMDiffMap) := by
  let Phi := (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M L).symm
  refine ⟨RiemannianMetricComplete.pullbackCross g Phi h.1,
    gradientRicciSoliton_pullbackCross h.2.1 Phi, ?_⟩
  intro x
  change metricScalarAt (g.transContinuousLinearEquiv L) x +
    normGradSqFun (g.transContinuousLinearEquiv L) f x = f x
  rw [metricScalarAt_transContinuousLinearEquiv,
    normGradSqFun_transContinuousLinearEquiv g L f x (f.contMDiff.mdifferentiableAt (by simp))]
  exact h.2.2 x

theorem exists_roundThreeSphere_solitonModelCovering_of_rank_three_of_nonnegative
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank ℝ E = 3) {x₀ : M}
    (hrank : metricCurvatureOperatorRankAt g x₀ hdim = 3)
    (hcone : ∀ x : M, metricAlgebraicCurvatureTensorAt g x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    ∃ cover : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
      solitonModelCovering roundThreeSphereShrinkerMetric roundThreeSphereShrinkerPotential g f cover := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := (toEuclidean (E := E)).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim)).toContinuousLinearEquiv
  let J := I.transContinuousLinearEquiv L
  let Phi : M ≃ₘ⟮I, J⟯ M := ContinuousLinearEquiv.toTransContinuousLinearEquiv I M L
  let k : SmoothRiemannianMetric J M := g.transContinuousLinearEquiv L
  let u : C^∞⟮J, M; ℝ⟯ := f.comp Phi.symm.toContMDiffMap
  have hu : normalizedGradientRicciSoliton k u := normalized_euclidean_model_change h L
  have hrankk : ∀ x : M, metricCurvatureOperatorRankAt k x (by change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3; simp) = 3 := by
    intro x
    have hrankg := (gradientRicciSoliton_metricCurvatureOperatorRankAt_eq_of_nonnegative g f 1
      h.1 h.2.1 hdim hcone x x₀).trans hrank
    change metricCurvatureOperatorRankAt (Diffeomorph.pullbackMetricCross g Phi.symm) x _ = 3
    rw [Diffeomorph.pullbackMetricCross_eq_localPullMetric,
      metricCurvatureOperatorRankAt_localPull g Phi.symm Phi.symm.isLocalDiffeomorph x (by change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3; simp) hdim]
    exact hrankg
  have hconek : ∀ x : M, metricAlgebraicCurvatureTensorAt k x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := J) (M := M) := by
    intro x
    rw [metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff]
    intro n c v w
    change 0 ≤ ∑ i, ∑ j, c i * c j * metricRm04StandardAt
      (Diffeomorph.pullbackMetricCross g Phi.symm) x (v i) (w i) (w j) (v j)
    simp_rw [metricRm04Standard_pullbackCross]
    exact (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      g (Phi.symm x)).mp (hcone (Phi.symm x)) n c
      (fun i => mfderiv J I Phi.symm x (v i)) (fun i => mfderiv J I Phi.symm x (w i))
  have hsec : ∀ (x : M) (v w : TangentSpace J x),
      LinearIndependent ℝ (vec2 (I := J) v w) →
        0 < metricRm04StandardAt k x v w w v := by
    intro x v w hlin
    exact metricRm04StdAt_pos_of_metricCurvatureOperatorRankAt_eq_three_of_nonnegative
      k x (by change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3; simp) (hrankk x) (hconek x) v w hlin
  let _ : CompactSpace M := positive_sectional_gradientRicciSoliton_compactness
    (by simp : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) hu.1 hu.2.1 zero_lt_one hsec
  obtain ⟨cover, hcover⟩ :=
    exists_roundThreeSphere_solitonModelCovering_of_compact_of_finrank_eq_three_of_sectional_pos
      hu (by simp) hsec
  refine ⟨cover, hcover.1, h, ?_, hcover.2.2.2.1, hcover.2.2.2.2.1, ?_, ?_⟩
  · change IsLocalDiffeomorph (𝓡 3) I ∞ ((Phi.symm : M → M) ∘ cover)
    exact isLocalDiffeomorph_comp Phi.symm.isLocalDiffeomorph hcover.2.2.1
  · intro x v w
    have hm := solitonModelCovering_metric hcover x v w
    rw [show k = g.transContinuousLinearEquiv L from rfl,
      SmoothRiemannianMetric.transContinuousLinearEquiv_inner] at hm
    have hchain := mfderiv_comp x
      (Phi.symm.contMDiff.mdifferentiableAt (by simp))
      ((solitonModelCovering_contMDiff hcover).mdifferentiableAt (by simp))
    change mfderiv (𝓡 3) I cover x =
      (mfderiv J I id (cover x)).comp (mfderiv (𝓡 3) J cover x) at hchain
    rw [DifferentialGeometry.Manifold.mfderiv_id_transContinuousLinearEquiv] at hchain
    rw [hchain]
    exact hm
  · intro x
    exact solitonModelCovering_potential hcover x

end DifferentialGeometry.Geometry
end
end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/NonnegativeModelCovers.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/ClassificationNonnegative.lean ======
section


set_option autoImplicit false

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry
open Curvature Curvature.DimensionThree

private instance euclideanThreeFinrankFact :
    Fact (Module.finrank Real (EuclideanSpace Real (Fin 3)) = 2 + 1) := ⟨by simp⟩

private instance euclideanFourFinrankFact :
    Fact (Module.finrank Real (EuclideanSpace Real (Fin 4)) = 3 + 1) := ⟨by simp⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem normalizedGradientRicciSoliton_solitonModelCovering_trichotomy_of_nonnegative
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank ℝ E = 3)
    (hcone : ∀ x : M, metricAlgebraicCurvatureTensorAt g x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    (∃ cover : EuclideanSpace ℝ (Fin 3) → M,
      solitonModelCovering (euclideanMetric (E := EuclideanSpace ℝ (Fin 3)))
        (gaussianPotential (E := EuclideanSpace ℝ (Fin 3))) g f cover) ∨
    (∃ cover : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
      solitonModelCovering roundThreeSphereShrinkerMetric roundThreeSphereShrinkerPotential g f cover) ∨
    (∃ cover : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) → M,
      solitonModelCovering roundThreeCylinderShrinkerMetric roundThreeCylinderShrinkerPotential g f cover) := by
  let x : M := Classical.choice (inferInstance : Nonempty M)
  rcases gradientRicciSoliton_metricCurvatureOperatorRankAt_trichotomy_of_nonnegative g f
    1 h.1 h.2.1 hdim hcone x with hzero | hone | hthree
  · exact Or.inl (exists_gaussian_solitonModelCovering_of_rank_zero h hdim hzero)
  · exact Or.inr (Or.inr (exists_roundThreeCylinder_solitonModelCovering_of_nonnegative_of_rank_one h hdim hcone hone))
  · exact Or.inr (Or.inl (exists_roundThreeSphere_solitonModelCovering_of_rank_three_of_nonnegative h hdim hthree hcone))

theorem normalizedGradientRicciSoliton_solitonModelCovering_classification_of_nonnegative
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank ℝ E = 3)
    (hcone : ∀ x : M, metricAlgebraicCurvatureTensorAt g x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    let gaussian := ∃ cover : EuclideanSpace ℝ (Fin 3) → M,
      solitonModelCovering (euclideanMetric (E := EuclideanSpace ℝ (Fin 3)))
        (gaussianPotential (E := EuclideanSpace ℝ (Fin 3))) g f cover
    let sphere := ∃ cover : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
      solitonModelCovering roundThreeSphereShrinkerMetric roundThreeSphereShrinkerPotential g f cover
    let cylinder := ∃ cover : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) → M,
      solitonModelCovering roundThreeCylinderShrinkerMetric roundThreeCylinderShrinkerPotential g f cover
    (gaussian ∧ ¬ sphere ∧ ¬ cylinder) ∨
      (sphere ∧ ¬ gaussian ∧ ¬ cylinder) ∨
      (cylinder ∧ ¬ gaussian ∧ ¬ sphere) := by
  intro gaussian sphere cylinder
  have hgs : ¬ (gaussian ∧ sphere) := by
    rintro ⟨⟨_, hg⟩, ⟨_, hs⟩⟩
    exact not_solitonModelCovering_gaussian_and_roundThreeSphere hg hs
  have hgc : ¬ (gaussian ∧ cylinder) := by
    rintro ⟨⟨_, hg⟩, ⟨_, hc⟩⟩
    exact not_solitonModelCovering_gaussian_and_roundThreeCylinder hg hc
  have hsc : ¬ (sphere ∧ cylinder) := by
    rintro ⟨⟨_, hs⟩, ⟨_, hc⟩⟩
    exact not_solitonModelCovering_roundThreeSphere_and_roundThreeCylinder hs hc
  rcases normalizedGradientRicciSoliton_solitonModelCovering_trichotomy_of_nonnegative h hdim hcone with hg | hs | hc
  · exact Or.inl ⟨hg, fun hs => hgs ⟨hg, hs⟩, fun hc => hgc ⟨hg, hc⟩⟩
  · exact Or.inr (Or.inl ⟨hs, fun hg => hgs ⟨hg, hs⟩, fun hc => hsc ⟨hs, hc⟩⟩)
  · exact Or.inr (Or.inr ⟨hc, fun hg => hgc ⟨hg, hc⟩, fun hs => hsc ⟨hs, hc⟩⟩)

theorem gradientRicciSoliton_classification_of_nonnegative
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {sigma : ℝ}
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f sigma)
    (hsigma : 0 < sigma)
    (hdim : Module.finrank ℝ E = 3)
    (hcone : ∀ x : M, metricAlgebraicCurvatureTensorAt g x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    ∃! C : ℝ,
      (∀ x : M, metricScalarAt g x +
        Operator.normGradSqFun g f x - sigma * f x = C) ∧
      let gnorm := scaleMetric (I := I) sigma hsigma g
      let fnorm := f + ContMDiffMap.const (I := I)
        (I' := modelWithCornersSelf ℝ ℝ) (M := M) (n := ∞) (C / sigma)
      normalizedGradientRicciSoliton (I := I) gnorm fnorm ∧
      let gaussian := ∃ e : M ≃ₘ⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3),
        Diffeomorph.pullbackMetricCross (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) e = gnorm ∧
        fnorm = gaussianPotential.comp e.toContMDiffMap
      let sphere := ∃ cover : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
        solitonModelCovering roundThreeSphereShrinkerMetric roundThreeSphereShrinkerPotential
          gnorm fnorm cover
      let cylinder := ∃ cover : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) → M,
        solitonModelCovering roundThreeCylinderShrinkerMetric roundThreeCylinderShrinkerPotential
          gnorm fnorm cover
      (gaussian ∧ ¬ sphere ∧ ¬ cylinder) ∨
        (sphere ∧ ¬ gaussian ∧ ¬ cylinder) ∨
        (cylinder ∧ ¬ gaussian ∧ ¬ sphere) := by
  obtain ⟨C, ⟨hC, hn⟩, hu⟩ := gradientRicciSoliton_existsUnique_normalized hcomplete hsol hsigma
  have hcone' : ∀ x : M, metricAlgebraicCurvatureTensorAt (scaleMetric sigma hsigma g) x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) := by
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    intro x
    rw [metricAlgebraicCurvatureTensorAt_scaleMetric]
    exact algebraicCurvatureOperatorNonnegativeCone.smul_mem (hcone x) hsigma.le
  refine ⟨C, ⟨hC, hn, ?_⟩, ?_⟩
  · intro gaussian sphere cylinder
    have hgaussian : (∃ cover : EuclideanSpace ℝ (Fin 3) → M,
        solitonModelCovering (euclideanMetric (E := EuclideanSpace ℝ (Fin 3)))
          (gaussianPotential (E := EuclideanSpace ℝ (Fin 3)))
          (scaleMetric sigma hsigma g)
          (f + ContMDiffMap.const (I := I) (I' := modelWithCornersSelf ℝ ℝ)
            (M := M) (n := ∞) (C / sigma)) cover) ↔ gaussian :=
      exists_solitonModelCovering_gaussian_iff
    rcases normalizedGradientRicciSoliton_solitonModelCovering_classification_of_nonnegative
      hn hdim hcone' with ⟨hg, hs, hc⟩ | ⟨hs, hg, hc⟩ | ⟨hc, hg, hs⟩
    · exact Or.inl ⟨hgaussian.mp hg, hs, hc⟩
    · exact Or.inr (Or.inl ⟨hs, fun hg' => hg (hgaussian.mpr hg'), hc⟩)
    · exact Or.inr (Or.inr ⟨hc, fun hg' => hg (hgaussian.mpr hg'), hs⟩)
  · intro D hD
    exact hu D ⟨hD.1, hD.2.1⟩

theorem normalizedGradientRicciSoliton_isometry_classification_of_nonnegative
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank ℝ E = 3)
    (hcone : ∀ x : M, metricAlgebraicCurvatureTensorAt g x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    let gaussian := ∃ e : M ≃ₘ⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3),
      Diffeomorph.pullbackMetricCross (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) e = g ∧
      f = gaussianPotential.comp e.toContMDiffMap
    let sphere := ∃ G : Subgroup (Equiv.Perm (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ∃ (_ : Finite G)
        (_ : IsCancelSMul G (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (_ : ContinuousConstSMul G (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (_ : ContMDiffConstSMul (𝓡 3) ∞ G (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ∃ hmetric : ∀ gamma : G, Diffeomorph.pullbackMetric roundThreeSphereShrinkerMetric
          (MulAction.smulDiffeomorph (n := ∞) (𝓡 3) gamma) = roundThreeSphereShrinkerMetric,
      ∃ e : MulAction.orbitRel.Quotient G
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ⟮𝓡 3, I⟯ M,
        Diffeomorph.pullbackMetricCross g e =
          solitonModelQuotientMetric roundThreeSphereShrinkerMetric hmetric ∧
        (∀ x : M, f x = (3 / 2 : ℝ))
    let cylinder := ∃ cover : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) → M,
      solitonModelCovering roundThreeCylinderShrinkerMetric roundThreeCylinderShrinkerPotential g f cover ∧
      ((coveringDeckGroup cover = ⊥ ∧
      ∃ e : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) ≃ₘ⟮
          (𝓡 2).prod 𝓘(Real, Real), I⟯ M,
        (∀ x, e x = cover x) ∧
        Diffeomorph.pullbackMetricCross g e = roundThreeCylinderShrinkerMetric ∧
        ∀ x, f (e x) = 1 + x.2 ^ 2 / 4) ∨
    (coveringDeckGroup cover = cylinderAntipodalGroup ∧
      ∃ e : (RealProjectivePlane × Real) ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), I⟯ M,
        (∀ x, e (realProjectivePlaneQuotientMap x.1, x.2) = cover x) ∧
        Diffeomorph.pullbackMetricCross g e =
          (scaleMetric 2 (by norm_num)
            (roundProjectiveMetric (E := EuclideanSpace Real (Fin 3)) (n := 2))).prod
              (euclideanMetric (E := Real)) ∧
        ∀ x, f (e x) = 1 + x.2 ^ 2 / 4) ∨
    (coveringDeckGroup cover = cylinderDiagonalGroup ∧
      ∃ e : PuncturedRealProjectiveThreeSpace ≃ₘ⟮𝓡 3, I⟯ M,
        (∀ x, e (cylinderDiagonalQuotientDiffeomorph
          (cylinderDiagonalQuotientMap x)) = cover x) ∧
        Diffeomorph.pullbackMetricCross g
          (cylinderDiagonalQuotientDiffeomorph.trans e) = cylinderDiagonalQuotientMetric ∧
        ∀ x, f (e (cylinderDiagonalQuotientDiffeomorph x)) =
          cylinderDiagonalQuotientPotential x))
    (gaussian ∧ ¬ sphere ∧ ¬ cylinder) ∨
      (sphere ∧ ¬ gaussian ∧ ¬ cylinder) ∨
      (cylinder ∧ ¬ gaussian ∧ ¬ sphere) := by
  intro gaussian sphere cylinder
  have hgaussian : (∃ cover : EuclideanSpace ℝ (Fin 3) → M,
      solitonModelCovering (euclideanMetric (E := EuclideanSpace ℝ (Fin 3)))
        (gaussianPotential (E := EuclideanSpace ℝ (Fin 3))) g f cover) ↔ gaussian :=
    exists_solitonModelCovering_gaussian_iff
  have hsphere : (∃ cover : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
      solitonModelCovering roundThreeSphereShrinkerMetric roundThreeSphereShrinkerPotential g f cover) ↔
      sphere := exists_solitonModelCovering_roundThreeSphere_iff h
  have hcylinder : (∃ cover : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) → M,
      solitonModelCovering roundThreeCylinderShrinkerMetric roundThreeCylinderShrinkerPotential g f cover) ↔
      cylinder := by
    constructor
    · rintro ⟨cover, hcover⟩
      exact ⟨cover, hcover, solitonModelCovering_roundThreeCylinder_target_isometry_trichotomy hcover⟩
    · rintro ⟨cover, hcover, _⟩
      exact ⟨cover, hcover⟩
  rcases normalizedGradientRicciSoliton_solitonModelCovering_classification_of_nonnegative h hdim hcone with
    ⟨hg, hs, hc⟩ | ⟨hs, hg, hc⟩ | ⟨hc, hg, hs⟩
  · exact Or.inl ⟨hgaussian.mp hg, fun hh => hs (hsphere.mpr hh), fun hh => hc (hcylinder.mpr hh)⟩
  · exact Or.inr (Or.inl
      ⟨hsphere.mp hs, fun hh => hg (hgaussian.mpr hh), fun hh => hc (hcylinder.mpr hh)⟩)
  · exact Or.inr (Or.inr
      ⟨hcylinder.mp hc, fun hh => hg (hgaussian.mpr hh), fun hh => hs (hsphere.mpr hh)⟩)

theorem normalizedGradientRicciSoliton_isometry_classification_of_nonnegative_of_nonflat
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank ℝ E = 3)
    (hcone : ∀ x : M, metricAlgebraicCurvatureTensorAt g x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (hnonflat : ∃ x : M, metricRm04At g x ≠ 0) :
    let gaussian := ∃ e : M ≃ₘ⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3),
      Diffeomorph.pullbackMetricCross (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) e = g ∧
      f = gaussianPotential.comp e.toContMDiffMap
    let sphere := ∃ G : Subgroup (Equiv.Perm (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ∃ (_ : Finite G)
        (_ : IsCancelSMul G (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (_ : ContinuousConstSMul G (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (_ : ContMDiffConstSMul (𝓡 3) ∞ G (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ∃ hmetric : ∀ gamma : G, Diffeomorph.pullbackMetric roundThreeSphereShrinkerMetric
          (MulAction.smulDiffeomorph (n := ∞) (𝓡 3) gamma) = roundThreeSphereShrinkerMetric,
      ∃ e : MulAction.orbitRel.Quotient G
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ⟮𝓡 3, I⟯ M,
        Diffeomorph.pullbackMetricCross g e =
          solitonModelQuotientMetric roundThreeSphereShrinkerMetric hmetric ∧
        (∀ x : M, f x = (3 / 2 : ℝ))
    let cylinder := ∃ cover : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) → M,
      solitonModelCovering roundThreeCylinderShrinkerMetric roundThreeCylinderShrinkerPotential g f cover ∧
      ((coveringDeckGroup cover = ⊥ ∧
      ∃ e : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) ≃ₘ⟮
          (𝓡 2).prod 𝓘(Real, Real), I⟯ M,
        (∀ x, e x = cover x) ∧
        Diffeomorph.pullbackMetricCross g e = roundThreeCylinderShrinkerMetric ∧
        ∀ x, f (e x) = 1 + x.2 ^ 2 / 4) ∨
    (coveringDeckGroup cover = cylinderAntipodalGroup ∧
      ∃ e : (RealProjectivePlane × Real) ≃ₘ⟮(𝓡 2).prod 𝓘(Real, Real), I⟯ M,
        (∀ x, e (realProjectivePlaneQuotientMap x.1, x.2) = cover x) ∧
        Diffeomorph.pullbackMetricCross g e =
          (scaleMetric 2 (by norm_num)
            (roundProjectiveMetric (E := EuclideanSpace Real (Fin 3)) (n := 2))).prod
              (euclideanMetric (E := Real)) ∧
        ∀ x, f (e x) = 1 + x.2 ^ 2 / 4) ∨
    (coveringDeckGroup cover = cylinderDiagonalGroup ∧
      ∃ e : PuncturedRealProjectiveThreeSpace ≃ₘ⟮𝓡 3, I⟯ M,
        (∀ x, e (cylinderDiagonalQuotientDiffeomorph
          (cylinderDiagonalQuotientMap x)) = cover x) ∧
        Diffeomorph.pullbackMetricCross g
          (cylinderDiagonalQuotientDiffeomorph.trans e) = cylinderDiagonalQuotientMetric ∧
        ∀ x, f (e (cylinderDiagonalQuotientDiffeomorph x)) =
          cylinderDiagonalQuotientPotential x))
    ¬ gaussian ∧ ((sphere ∧ ¬ cylinder) ∨ (cylinder ∧ ¬ sphere)) := by
  intro gaussian sphere cylinder
  have hnot : ¬ gaussian := by
    rintro ⟨e, hmetric, _⟩
    obtain ⟨x, hx⟩ := hnonflat
    apply hx
    ext v
    have hv : v = vec4 (I := I) (v 0) (v 1) (v 2) (v 3) := by
      ext i
      fin_cases i <;> rfl
    rw [hv]
    change metricRm04StandardAt g x (v 0) (v 1) (v 2) (v 3) = 0
    have hpull := metricRm04Standard_pullbackCross (euclideanMetric (E := EuclideanSpace ℝ (Fin 3)))
      e x (v 0) (v 1) (v 2) (v 3)
    rw [hmetric] at hpull
    simp only [metricRm04StandardAt_apply, euclideanMetric_metricRm04At_eq_zero] at hpull
    exact hpull
  refine ⟨hnot, ?_⟩
  rcases normalizedGradientRicciSoliton_isometry_classification_of_nonnegative h hdim hcone with
    ⟨hg, _, _⟩ | ⟨hs, _, hc⟩ | ⟨hc, _, hs⟩
  · exact (hnot hg).elim
  · exact Or.inl ⟨hs, hc⟩
  · exact Or.inr ⟨hc, hs⟩


theorem normalizedGradientRicciSoliton_isometry_classification_of_nonnegative_of_nonvanishing_top_form
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank ℝ E = 3)
    (hcone : ∀ x : M, metricAlgebraicCurvatureTensorAt g x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (hΩ : ∃ Ω : DifferentialForm I M 3, ∀ x, Ω x ≠ 0) :
    let gaussian := ∃ e : M ≃ₘ⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3),
      Diffeomorph.pullbackMetricCross (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) e = g ∧
      f = gaussianPotential.comp e.toContMDiffMap
    let sphere := ∃ G : Subgroup (Equiv.Perm (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ∃ (_ : Finite G)
        (_ : IsCancelSMul G (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (_ : ContinuousConstSMul G (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (_ : ContMDiffConstSMul (𝓡 3) ∞ G (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ∃ hmetric : ∀ gamma : G, Diffeomorph.pullbackMetric roundThreeSphereShrinkerMetric
          (MulAction.smulDiffeomorph (n := ∞) (𝓡 3) gamma) = roundThreeSphereShrinkerMetric,
      ∃ e : MulAction.orbitRel.Quotient G
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ⟮𝓡 3, I⟯ M,
        Diffeomorph.pullbackMetricCross g e =
          solitonModelQuotientMetric roundThreeSphereShrinkerMetric hmetric ∧
        (∀ x : M, f x = (3 / 2 : ℝ))
    let cylinder := ∃ cover : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) → M,
      solitonModelCovering roundThreeCylinderShrinkerMetric roundThreeCylinderShrinkerPotential g f cover ∧
      ((coveringDeckGroup cover = ⊥ ∧
      ∃ e : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) ≃ₘ⟮
          (𝓡 2).prod 𝓘(Real, Real), I⟯ M,
        (∀ x, e x = cover x) ∧
        Diffeomorph.pullbackMetricCross g e = roundThreeCylinderShrinkerMetric ∧
        ∀ x, f (e x) = 1 + x.2 ^ 2 / 4) ∨
    (coveringDeckGroup cover = cylinderDiagonalGroup ∧
      ∃ e : PuncturedRealProjectiveThreeSpace ≃ₘ⟮𝓡 3, I⟯ M,
        (∀ x, e (cylinderDiagonalQuotientDiffeomorph
          (cylinderDiagonalQuotientMap x)) = cover x) ∧
        Diffeomorph.pullbackMetricCross g
          (cylinderDiagonalQuotientDiffeomorph.trans e) = cylinderDiagonalQuotientMetric ∧
        ∀ x, f (e (cylinderDiagonalQuotientDiffeomorph x)) =
          cylinderDiagonalQuotientPotential x))
    (gaussian ∧ ¬ sphere ∧ ¬ cylinder) ∨
      (sphere ∧ ¬ gaussian ∧ ¬ cylinder) ∨
      (cylinder ∧ ¬ gaussian ∧ ¬ sphere) := by
  intro gaussian sphere cylinder
  have hgaussian : (∃ cover : EuclideanSpace ℝ (Fin 3) → M,
      solitonModelCovering (euclideanMetric (E := EuclideanSpace ℝ (Fin 3)))
        (gaussianPotential (E := EuclideanSpace ℝ (Fin 3))) g f cover) ↔ gaussian :=
    exists_solitonModelCovering_gaussian_iff
  have hsphere : (∃ cover : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
      solitonModelCovering roundThreeSphereShrinkerMetric roundThreeSphereShrinkerPotential g f cover) ↔
      sphere := exists_solitonModelCovering_roundThreeSphere_iff h
  have hcylinder : (∃ cover : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) → M,
      solitonModelCovering roundThreeCylinderShrinkerMetric roundThreeCylinderShrinkerPotential g f cover) ↔
      cylinder := by
    constructor
    · rintro ⟨cover, hcover⟩
      exact ⟨cover, hcover, solitonModelCovering_roundThreeCylinder_target_isometry_dichotomy_of_exists_nonvanishing_top_form
        hcover hΩ⟩
    · rintro ⟨cover, hcover, _⟩
      exact ⟨cover, hcover⟩
  rcases normalizedGradientRicciSoliton_solitonModelCovering_classification_of_nonnegative h hdim hcone with
    ⟨hg, hs, hc⟩ | ⟨hs, hg, hc⟩ | ⟨hc, hg, hs⟩
  · exact Or.inl ⟨hgaussian.mp hg, fun hh => hs (hsphere.mpr hh), fun hh => hc (hcylinder.mpr hh)⟩
  · exact Or.inr (Or.inl
      ⟨hsphere.mp hs, fun hh => hg (hgaussian.mpr hh), fun hh => hc (hcylinder.mpr hh)⟩)
  · exact Or.inr (Or.inr
      ⟨hcylinder.mp hc, fun hh => hg (hgaussian.mpr hh), fun hh => hs (hsphere.mpr hh)⟩)



end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/ClassificationNonnegative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/NoncompactShrinkerMassClassification.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (L : PointedRiemannianManifold.{u, uE, uH} (I := I))

local instance noncompactMassClassificationTopology : TopologicalSpace L.M := L.topology
local instance noncompactMassClassificationCharted : ChartedSpace H L.M := L.charted
local instance noncompactMassClassificationSmooth : IsManifold I ∞ L.M := L.smooth
local instance noncompactMassClassificationT2 : T2Space L.M := L.t2
local instance noncompactMassClassificationSigma : SigmaCompactSpace L.M := L.sigmaCompact

theorem noncompactShrinkerIsometryModels_of_noncompact_of_nonflat_three_shrinker
    (hdim : Module.finrank ℝ E = 3) (hcomplete : MetricComplete (I := I) L)
    (hconnected : ConnectedSpace L.M)
    (hnonflat : ∃ x : L.M, metricScalarAt L.metric x ≠ 0)
    (hnco : ∀ x : L.M, ∀ (n : ℕ) (c : Fin n → ℝ) (v w : Fin n → TangentSpace I x),
      0 ≤ ∑ i, ∑ j, c i * c j * metricRm04StandardAt L.metric x (v i) (w i) (w j) (v j))
    (f : C^∞⟮I, L.M; ℝ⟯) (hsoliton : gradientRicciSoliton L.metric f 1)
    (hnormal : IsHamiltonNormalizedPotential L.metric f)
    (hnoncompact : ¬ CompactSpace L.M) :
    NoncompactShrinkerIsometryModels (I := I) L L.metric f := by
  let _ : ConnectedSpace L.M := hconnected
  have hmetricComplete : RiemannianMetricComplete (I := I) L.metric := ⟨hcomplete⟩
  have hnorm : normalizedGradientRicciSoliton (I := I) L.metric f :=
    ⟨hmetricComplete, hsoliton, hnormal⟩
  have hcone : ∀ x : L.M,
      metricAlgebraicCurvatureTensorAt (I := I) (M := L.M) L.metric x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := L.M) :=
    fun x => (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      (I := I) (M := L.M) L.metric x).mpr (hnco x)
  have hnonflatRm : ∃ x : L.M, metricRm04At (I := I) (M := L.M) L.metric x ≠ 0 := by
    obtain ⟨x, hx⟩ := hnonflat
    exact ⟨x, fun hzero => hx (metricScalarAt_eq_zero_of_metricRm04At_eq_zero
      (I := I) (M := L.M) L.metric x hzero)⟩
  have hclass :=
    normalizedGradientRicciSoliton_isometry_classification_of_nonnegative_of_nonflat
      (I := I) (M := L.M) hnorm hdim hcone hnonflatRm
  rcases hclass.2 with hsphere | hcylinder
  · exfalso
    obtain ⟨G, hfin, hcancel, hsync, hcmdiff, hmetric, e, hpull, hconst⟩ := hsphere.1
    have hQc : CompactSpace (MulAction.orbitRel.Quotient G
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := Quotient.compactSpace
    have hsurj : Function.Surjective (e : MulAction.orbitRel.Quotient G
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → L.M) := e.surjective
    have hcompactM : CompactSpace L.M := by
      refine ⟨?_⟩
      have h := hQc.isCompact_univ.image e.contMDiff.continuous
      rwa [Set.image_univ_of_surjective hsurj] at h
    exact hnoncompact hcompactM
  · obtain ⟨cover, -, hdisj⟩ := hcylinder.1
    rcases hdisj with ⟨-, e, -, hmetric, hpot⟩ | ⟨-, e, -, hmetric, hpot⟩
      | ⟨-, e, -, hmetric, hpot⟩
    · exact Or.inl ⟨e, hmetric, hpot⟩
    · exact Or.inr (Or.inl ⟨e, hmetric, hpot⟩)
    · exact Or.inr (Or.inr ⟨cylinderDiagonalQuotientDiffeomorph.trans e, hmetric, hpot⟩)

theorem normalized_nonflat_three_shrinker_classification
    (hdim : Module.finrank ℝ E = 3) (hcomplete : MetricComplete (I := I) L)
    (hconnected : ConnectedSpace L.M)
    (hnonflat : ∃ x : L.M, metricScalarAt L.metric x ≠ 0)
    (hnco : ∀ x : L.M, ∀ (n : ℕ) (c : Fin n → ℝ) (v w : Fin n → TangentSpace I x),
      0 ≤ ∑ i, ∑ j, c i * c j * metricRm04StandardAt L.metric x (v i) (w i) (w j) (v j))
    (f : C^∞⟮I, L.M; ℝ⟯) (hsoliton : gradientRicciSoliton L.metric f 1)
    (hnormal : IsHamiltonNormalizedPotential L.metric f) :
    (CompactSpace L.M ∧ (∀ x : L.M, metricScalarAt L.metric x = (3 : ℝ) / 2) ∧
      ∀ x : L.M, ∀ v : TangentSpace I x,
        ricciTensor L.metric x v v = ((3 / 2 : ℝ) / 3) * L.metric.inner x v v) ∨
    normalizedShrinkerMass L.metric f = ENNReal.ofReal (2 * Real.exp (-1)) ∨
    normalizedShrinkerMass L.metric f = ENNReal.ofReal (Real.exp (-1)) := by
  by_cases hcompact : CompactSpace L.M
  · exact Or.inl ⟨hcompact, normalized_nonflat_three_shrinker_round L hdim hconnected
      hnonflat hnco f hsoliton hnormal hcompact⟩
  · exact normalized_nonflat_three_shrinker_round_or_mass_of_noncompactModels L hdim f
      (noncompactShrinkerIsometryModels_of_noncompact_of_nonflat_three_shrinker L hdim
        hcomplete hconnected hnonflat hnco f hsoliton hnormal hcompact)
      noncompactShrinkerModelMasses

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/NoncompactShrinkerMassClassification.lean ======
