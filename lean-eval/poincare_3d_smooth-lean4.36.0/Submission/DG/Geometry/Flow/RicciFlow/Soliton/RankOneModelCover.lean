-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/CurvatureKernel.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/RankOneSplitting.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/RankOneModelCover.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.DimensionThree.CurvatureKernel
import Submission.DG.Geometry.Flow.RicciFlow.DimensionThree.HamiltonIvey.Complete
import Submission.DG.Geometry.Flow.RicciFlow.Soliton.Solution
import Submission.DG.Geometry.Curvature.DimensionThree.CompleteTrichotomy
import Submission.DG.Geometry.Flow.RicciFlow.Soliton.Curvature
import Submission.DG.Geometry.Flow.RicciFlow.Soliton.CurvatureRank
import Submission.DG.Geometry.Metric.RicciSoliton.ProductCover
import Submission.DG.Geometry.Curvature.ModelChange
import Submission.DG.Geometry.Operator.ModelChange
import Submission.DG.Geometry.Metric.PullbackCompleteness

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/CurvatureKernel.lean ======
section


noncomputable section
open Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem canonicalMetric_curvatureOperatorKernelAt_parallel
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) {σ : ℝ} (hσ : 0 ≤ σ)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f σ)
    (hdim : Module.finrank ℝ E = 3)
    {t : ℝ} (ht : t ∈ canonicalTimeDomain σ) :
    IsParallelContinuousAlternatingSubmoduleFamily
      (canonicalMetric g f σ hcomplete hsol ht)
      (fun x => curvatureOperatorKernelAt (canonicalMetric g f σ hcomplete hsol ht) x
        ⟨metricRm04At (canonicalMetric g f σ hcomplete hsol ht) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (canonicalMetric g f σ hcomplete hsol ht) x⟩) := by
  let q : ℝ := 1 - σ * t
  let b : ℝ := t + q / (2 * (σ + 1))
  have hσ1 : 0 < σ + 1 := by linarith
  have hq : 0 < q := mem_canonicalTimeDomain_iff.mp ht
  have hden : 0 < (2 : ℝ) * (σ + 1) := mul_pos two_pos hσ1
  have htb : t < b := by
    dsimp [b]
    exact lt_add_of_pos_right t (div_pos hq hden)
  have hb : b ∈ canonicalTimeDomain σ := by
    rw [mem_canonicalTimeDomain_iff]
    dsimp [b, q]
    have hfactor : 0 < 1 - σ / (2 * (σ + 1)) := by
      apply sub_pos.mpr
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hEq : 1 - σ * b = (1 - σ * t) * (1 - σ / (2 * (σ + 1))) := by
      dsimp [b, q]
      field_simp
      ring
    rw [hEq]
    exact mul_pos hq hfactor
  have hD : Set.Iio b ⊆ canonicalTimeDomain σ := by
    intro r hr
    rw [mem_canonicalTimeDomain_iff]
    have hsigma : σ * r ≤ σ * b := mul_le_mul_of_nonneg_left hr.le hσ
    have hbpos := mem_canonicalTimeDomain_iff.mp hb
    linarith
  let D := RealTimeInterval.infiniteOpen b t htb
  have hD' : D.carrier ⊆ canonicalTimeDomain σ := by
    change Set.Iio b ⊆ canonicalTimeDomain σ
    exact hD
  let S := canonicalSolutionOn (I := I) g f σ hcomplete hsol D
  have hS : IsSolutionOn S := canonicalSolutionOn_isSolutionOn g f σ hcomplete hsol D hD'
  have hreg : Set.Icc (t - 1) t ⊆ D.regular := by
    intro r hr
    change r < b
    exact lt_of_le_of_lt hr.2 htb
  have hst : t - 1 < t := by linarith
  have hR : ∀ r ∈ Set.Icc (t - 1) t, ∀ x,
      (⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) := by
    intro r hr x
    apply curvatureOperator_nonnegative_of_complete_ancient S hS
    · intro s hs
      change s < b
      exact lt_of_le_of_lt hs (lt_of_le_of_lt hr.2 htb)
    · intro s hs
      change s < b
      exact lt_of_lt_of_le hs (le_of_lt (lt_of_le_of_lt hr.2 htb))
    · intro s hs
      have hsD : s ∈ D.carrier := by
        change s < b
        exact lt_of_le_of_lt hs (lt_of_le_of_lt hr.2 htb)
      exact canonicalSolutionOn_complete g f σ hcomplete hsol D hD' hsD
    · exact hdim
  have hpar := curvatureOperatorKernelAt_parallel_at_later_time S hS hdim hst hreg hR
  have hmetric : S.family.metric t = canonicalMetric g f σ hcomplete hsol ht := by
    change canonicalMetricFamily (I := I) g f σ hcomplete hsol t = _
    exact canonicalMetricFamily_eq g f σ hcomplete hsol ht
  rw [hmetric] at hpar
  exact hpar

end DifferentialGeometry.PDE.RicciFlow.Soliton

namespace DifferentialGeometry.Geometry
open Curvature Connection
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Soliton
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem gradientRicciSoliton_curvatureOperatorKernelAt_parallel
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f σ) (hdim : Module.finrank ℝ E = 3) :
    IsParallelContinuousAlternatingSubmoduleFamily g
      (fun x => curvatureOperatorKernelAt g x
        ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩) := by
  let b : ℝ := (σ + 1)⁻¹
  have hden : 0 < σ + 1 := by linarith
  have hb : 0 < b := inv_pos.mpr hden
  have hσb : σ * b < 1 := by
    have hdiv : σ * b = σ / (σ + 1) := by
      dsimp [b]
      rw [div_eq_mul_inv]
    rw [hdiv]
    exact (div_lt_iff₀ hden).2 (by linarith)
  let D := RealTimeInterval.infiniteOpen b 0 hb
  have hD : D.carrier ⊆ canonicalTimeDomain σ := by
    intro t ht
    change 0 < 1 - σ * t
    have ht' : t < b := ht
    have hmul : σ * t ≤ σ * b := mul_le_mul_of_nonneg_left ht'.le hσ
    linarith
  let S := canonicalSolutionOn (I := I) g f σ hcomplete hsol D
  have hS : IsSolutionOn S := canonicalSolutionOn_isSolutionOn g f σ hcomplete hsol D hD
  have hreg : Icc (-1 : ℝ) 0 ⊆ D.regular := by
    intro t ht
    change t < b
    exact ht.2.trans_lt hb
  have hR : ∀ r ∈ Icc (-1 : ℝ) 0, ∀ x,
      (⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩ :
        algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) := by
    intro r hr x
    exact curvatureOperator_nonnegative_of_complete_ancient S hS
      (fun t ht => ht.trans_lt (hr.2.trans_lt hb))
      (fun t ht => ht.trans (hr.2.trans_lt hb))
      (fun t ht => canonicalSolutionOn_complete g f σ hcomplete hsol D hD
        (ht.trans_lt (hr.2.trans_lt hb))) hdim x
  have hk := curvatureOperatorKernelAt_parallel_at_later_time S hS hdim
    (show (-1 : ℝ) < 0 by norm_num) hreg hR
  have hzero : S.family.metric 0 = g :=
    canonicalSolutionOn_metric_zero g f σ hcomplete hsol D
  rw [hzero] at hk
  exact hk
end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/CurvatureKernel.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/RankOneSplitting.lean ======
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

theorem gradientRicciSoliton_hasCurvatureSurfaceProductSplitting_of_rank_one
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯)
    {σ : Real} (hσ : 0 ≤ σ)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsol : gradientRicciSoliton (I := I) g f σ)
    {x₀ : M} (hrank : metricCurvatureOperatorRankAt g x₀ (by change Module.finrank Real (DifferentialGeometry.Topology.Morse.MorseModel 3) = 3; simp [DifferentialGeometry.Topology.Morse.MorseModel]) = 1)
    :
    HasCurvatureSurfaceProductSplitting (I := I) (M := M) g := by
  have hkern := gradientRicciSoliton_curvatureOperatorKernelAt_parallel g f hσ hcomplete hsol
    (by simp [DifferentialGeometry.Topology.Morse.MorseModel])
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
    exact (gradientRicciSoliton_curvatureOperatorImageAt_finrank_eq g f hσ hcomplete hsol hdim x x₀).trans hrank'
  have hscalar : ∀ x, 0 < metricScalarAt g x := by
    intro x
    exact metricScalarAt_pos_of_mem_nonnegativeCone_of_curvatureOperator_rank_one
      hdim g x (gradientRicciSoliton_curvatureOperator_nonnegative g f hσ hcomplete hsol hdim x) (hrankall x)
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
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/RankOneSplitting.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/RankOneModelCover.lean ======
section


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

private theorem cylinder_cover_of_rank_one_morseModel
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    {x₀ : M} (hrank : metricCurvatureOperatorRankAt g x₀
      (by change Module.finrank Real (DifferentialGeometry.Topology.Morse.MorseModel 3) = 3
          simp [DifferentialGeometry.Topology.Morse.MorseModel]) = 1) :
    ∃ cover : (Metric.sphere (0 : EuclideanSpace Real (Fin 3)) 1 × Real) → M,
      solitonModelCovering roundThreeCylinderShrinkerMetric
        roundThreeCylinderShrinkerPotential g f cover := by
  have hsplit := gradientRicciSoliton_hasCurvatureSurfaceProductSplitting_of_rank_one
    g f (show (0 : Real) ≤ 1 by norm_num) h.1 h.2.1 hrank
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
private theorem normalized_model_change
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

theorem exists_roundThreeCylinder_solitonModelCovering_of_rank_one
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank ℝ E = 3) {x₀ : M}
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
  have hu : normalizedGradientRicciSoliton k u := normalized_model_change h L
  have hrankk : metricCurvatureOperatorRankAt k x₀ (by
      change Module.finrank ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) = 3
      simp [DifferentialGeometry.Topology.Morse.MorseModel]) = 1 := by
    change metricCurvatureOperatorRankAt (Diffeomorph.pullbackMetricCross g Phi.symm) x₀ _ = 1
    rw [Diffeomorph.pullbackMetricCross_eq_localPullMetric,
      metricCurvatureOperatorRankAt_localPull g Phi.symm Phi.symm.isLocalDiffeomorph x₀
        (by change Module.finrank ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) = 3
            simp [DifferentialGeometry.Topology.Morse.MorseModel]) hdim]
    exact hrank
  obtain ⟨cover, hcover⟩ := cylinder_cover_of_rank_one_morseModel hu hrankk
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
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Soliton/RankOneModelCover.lean ======
