-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/SystemRank.lean, DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/SystemSource.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/ClosedMetricGauge.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/ClosedCurvatureEvolution.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/ClosedRank.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.RankSpreading
import Submission.DG.Analysis.Spectral.BundleLowerKyFan
import Submission.DG.Analysis.TimeInterval
import Submission.DG.Geometry.Metric.Family.Regularity.DifferentialOperator
import Submission.DG.Bundle.HomNorm
import Submission.DG.Geometry.Metric.BundleContinuity
import Submission.DG.Geometry.Metric.Family.JointSmoothness
import Submission.DG.Geometry.Metric.Family.Regularity.JointDifferentialOperator
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.CurvatureOperatorEvolution
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Metric.ClosedRegularity
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Metric.ClosedIntervalDerivative
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.CurvatureOperatorSectionEvolution
import Submission.DG.Geometry.Curvature.DimensionThree.ExteriorRank
import Submission.DG.Geometry.Curvature.CurvatureOperator.ExteriorPositivity
import Submission.DG.Geometry.Curvature.DimensionThree.CurvatureReactionRegularity
import Submission.DG.Geometry.Curvature.DimensionThree.CurvatureReactionPositivity
import Submission.DG.Geometry.Metric.BundleMultilinear
import Submission.DG.Geometry.Connection.ModelNorm
import Submission.DG.Geometry.Flow.RicciFlow.DimensionThree.RankContinuity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/SystemRank.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Set CovariantDerivative Filter
open scoped Manifold ContDiff Topology InnerProductSpace

namespace PositiveSystem

open DifferentialGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] in
private theorem lowerKyFanSum_continuousOn_of_endomorphism_continuous
    [IsContinuousRiemannianBundle F V]
    [fiberFinite : ∀ z, FiniteDimensional ℝ (V z)]
    {T : ℝ}
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯)
    (hAsymm : ∀ q z,
      ((A q z : V z →L[ℝ] V z) : V z →ₗ[ℝ] V z).IsSymmetric)
    (hAcont : ContinuousOn (fun p : ℝ × M =>
      TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        ℝ × M → TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x))
      (Icc 0 T ×ˢ (Set.univ : Set M))) :
    ∀ k, k ≤ Module.finrank ℝ F →
      ContinuousOn (fun p : ℝ × M =>
        (hAsymm p.1 p.2).lowerKyFanSum k)
        (Icc 0 T ×ˢ (Set.univ : Set M)) := by
  let _ := fiberFinite
  intro k hk
  exact hAcont.lowerKyFanSum_bundle (fun p => hAsymm p.1 p.2) hk

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V] in
private theorem endomorphism_norm_bound_on_compact_time_interval
    [IsContinuousRiemannianBundle F V]
    {T : ℝ}
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯)
    (hAcont : ContinuousOn (fun p : ℝ × M =>
      TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        ℝ × M → TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x))
      (Icc 0 T ×ˢ (Set.univ : Set M))) :
    ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ {K : Set M}, IsCompact K →
        ∃ R, ∀ q ∈ Icc s t, ∀ z ∈ K, ‖A q z‖ ≤ R := by
  intro s t hs hst ht K hK
  obtain ⟨R, -, hR⟩ := (isCompact_Icc.prod hK).exists_hom_bundle_opNorm_bound
    (hAcont.mono fun p hp =>
      ⟨⟨hs.trans hp.1.1, hp.1.2.trans ht⟩, Set.mem_univ p.2⟩)
  exact ⟨R, fun q hq z hz => hR (q, z) ⟨hq, hz⟩⟩

theorem finrank_range_spatially_constant_and_locally_constant_of_continuous_endomorphism
    [I.Boundaryless] [ConnectedSpace M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ q, ContMDiffCovariantDerivative (cov q) ∞]
    (hcov : ∀ q, (cov q).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯)
    (hAsymm : ∀ q z,
      ((A q z : V z →L[ℝ] V z) : V z →ₗ[ℝ] V z).IsSymmetric)
    (hApos : ∀ q ∈ Icc 0 T, ∀ z, (A q z).IsPositive)
    (hAcont : ContinuousOn (fun p : ℝ × M =>
      TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        ℝ × M → TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (X : ℝ → (z : M) → TangentSpace I z)
    (reaction : ℝ → (z : M) →
      (V z →L[ℝ] V z) → V z →L[ℝ] V z)
    (hreactionNull : ∀ q z,
      satisfiesNullEigenvectorCondition (reaction q z))
    (hreactionLip : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset → ∀ R,
        ∃ Klip : NNReal, ∀ q ∈ Ioc s t, ∀ z ∈ Kset,
          LipschitzOnWith Klip (reaction q z)
            {B : V z →L[ℝ] V z | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    {D : RealTimeInterval}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hreg : Icc 0 T ⊆ D.regular)
    (hX : ContinuousOn (fun p : ℝ × M =>
      (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hGconnClosed : ∀ q ∈ Icc 0 T,
      G.connection q = LeviCivita (I := I) (G.metric q))
    (hevolution : ∀ q ∈ Ioc 0 T, ∀ z,
      HasDerivAt (fun r ↦ A r z)
        (rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov q)
            (fun w ↦ A q w) z +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov q) (cov q) (fun w ↦ A q w) z (X q z) +
          reaction q z (A q z)) q) :
    (∀ t ∈ Ioc 0 T, ∀ x y,
      Module.finrank ℝ (A t x).range =
        Module.finrank ℝ (A t y).range) ∧
      (∀ x, MonotoneOn
        (fun t ↦ Module.finrank ℝ (A t x).range) (Ioc 0 T)) ∧
      (∀ t ∈ Ioc 0 T, ∀ x,
        ∃ ε ∈ Ioc 0 t, ∀ s ∈ Ioc (t - ε) t,
          Module.finrank ℝ (A s x).range =
            Module.finrank ℝ (A t x).range) ∧
      ∃ δ ∈ Ioc 0 T, ∃ q : Nat, ∀ t ∈ Ioc 0 δ, ∀ x,
        Module.finrank ℝ (A t x).range = q := by
  let _ : ∀ z, FiniteDimensional ℝ (V z) :=
    fun z ↦ VectorBundle.finiteDimensional ℝ F V z
  let _ : IsContinuousRiemannianBundle F V :=
    IsContMDiffRiemannianBundle.isContinuousRiemannianBundle (I := I) (n := ∞)
  exact finrank_range_spatially_constant_and_locally_constant_of_metricFamilySmoothOn
    G cov hcov hT A hAsymm hApos
    (lowerKyFanSum_continuousOn_of_endomorphism_continuous A hAsymm hAcont)
    (endomorphism_norm_bound_on_compact_time_interval A hAcont)
    X reaction hreactionNull hreactionLip hG hreg hX hGconnClosed
    (fun q hq z => (hevolution q hq z).differentiableAt)
    (fun q hq z => (hevolution q hq z).deriv)

theorem rank_finite_interval_partition_of_continuous_endomorphism
    [I.Boundaryless] [ConnectedSpace M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ q, ContMDiffCovariantDerivative (cov q) ∞]
    (hcov : ∀ q, (cov q).IsMetricCompatible)
    {T : ℝ} (hT : 0 < T)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯)
    (hAsymm : ∀ q z,
      ((A q z : V z →L[ℝ] V z) : V z →ₗ[ℝ] V z).IsSymmetric)
    (hApos : ∀ q ∈ Icc 0 T, ∀ z, (A q z).IsPositive)
    (hAcont : ContinuousOn (fun p : ℝ × M =>
      TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        ℝ × M → TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (X : ℝ → (z : M) → TangentSpace I z)
    (reaction : ℝ → (z : M) →
      (V z →L[ℝ] V z) → V z →L[ℝ] V z)
    (hreactionNull : ∀ q z,
      satisfiesNullEigenvectorCondition (reaction q z))
    (hreactionLip : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset → ∀ R,
        ∃ Klip : NNReal, ∀ q ∈ Ioc s t, ∀ z ∈ Kset,
          LipschitzOnWith Klip (reaction q z)
            {B : V z →L[ℝ] V z | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    {D : RealTimeInterval}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hreg : Icc 0 T ⊆ D.regular)
    (hX : ContinuousOn (fun p : ℝ × M =>
      (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hGconnClosed : ∀ q ∈ Icc 0 T,
      G.connection q = LeviCivita (I := I) (G.metric q))
    (hevolution : ∀ q ∈ Ioc 0 T, ∀ z,
      HasDerivAt (fun r ↦ A r z)
        (rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov q)
            (fun w ↦ A q w) z +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov q) (cov q) (fun w ↦ A q w) z (X q z) +
          reaction q z (A q z)) q)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T) :
    ∃ Q : Finset ℕ,
      Icc a b = ⋃ q ∈ Q, {t | t ∈ Icc a b ∧ ∀ x,
        Module.finrank ℝ (A t x).range = q} ∧
      (Q : Set ℕ).PairwiseDisjoint
        (fun q => {t | t ∈ Icc a b ∧ ∀ x,
          Module.finrank ℝ (A t x).range = q}) ∧
      ∀ q ∈ Q, {t | t ∈ Icc a b ∧ ∀ x,
        Module.finrank ℝ (A t x).range = q}.Nonempty ∧
        ∃ l u : ℝ, a ≤ l ∧ l ≤ u ∧ u ≤ b ∧
          ({t | t ∈ Icc a b ∧ ∀ x,
            Module.finrank ℝ (A t x).range = q} = Icc a u ∧
              (∀ x, Module.finrank ℝ (A a x).range = q) ∨
            {t | t ∈ Icc a b ∧ ∀ x,
              Module.finrank ℝ (A t x).range = q} = Ioc l u ∧
              ¬ ∀ x, Module.finrank ℝ (A a x).range = q) := by
  let _ : ∀ z, FiniteDimensional ℝ (V z) :=
    fun z ↦ VectorBundle.finiteDimensional ℝ F V z
  let _ : IsContinuousRiemannianBundle F V :=
    IsContMDiffRiemannianBundle.isContinuousRiemannianBundle (I := I) (n := ∞)
  have hspread : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T → ∀ x y,
      Module.finrank ℝ (A s x).range ≤
        Module.finrank ℝ (A t y).range := by
    intro s t hs hst ht x y
    exact finrank_range_le_at_later_time_of_metricFamilySmoothOn
      G cov hcov hT A hAsymm hApos
      (lowerKyFanSum_continuousOn_of_endomorphism_continuous A hAsymm hAcont)
      (endomorphism_norm_bound_on_compact_time_interval A hAcont)
      X reaction hreactionNull hreactionLip hG hreg hX hGconnClosed
      (fun q hq z => (hevolution q hq z).differentiableAt)
      (fun q hq z => (hevolution q hq z).deriv) hs hst ht x y
  exact rank_finite_interval_partition_of_spreading
    hT (fun t ht x =>
      (ContinuousAt.eventually_finrank_range_ge (hevolution t ht x).continuousAt).filter_mono inf_le_left)
    hspread ha hab hb

theorem finrank_range_le_at_later_time_of_continuous_endomorphism_on_Ioo
    [I.Boundaryless] [ConnectedSpace M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    {T : ℝ}
    (hcovsmooth : ∀ q ∈ Ico 0 T, ContMDiffCovariantDerivative (cov q) ∞)
    (hcov : ∀ q ∈ Ico 0 T, (cov q).IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯)
    (hApos : ∀ q ∈ Ico 0 T, ∀ z, (A q z).IsPositive)
    (hAcont : ContinuousOn (fun p : ℝ × M => TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) : ℝ × M → TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x)) (Ico 0 T ×ˢ (Set.univ : Set M)))
    (X : ℝ → (z : M) → TangentSpace I z)
    (reaction : ℝ → (z : M) → (V z →L[ℝ] V z) → V z →L[ℝ] V z)
    (hreactionNull : ∀ q ∈ Ico 0 T, ∀ z, satisfiesNullEigenvectorCondition (reaction q z))
    (hreactionLip : ∀ {s t : ℝ}, 0 ≤ s → s < t → t < T → ∀ {Kset : Set M}, IsCompact Kset → ∀ R, ∃ Klip : NNReal, ∀ q ∈ Ioc s t, ∀ z ∈ Kset, LipschitzOnWith Klip (reaction q z) {B : V z →L[ℝ] V z | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    {D : RealTimeInterval}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hreg : Ico 0 T ⊆ D.regular)
    (hX : ContinuousOn (fun p : ℝ × M => (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M)) (Ico 0 T ×ˢ (Set.univ : Set M)))
    (hGconnClosed : ∀ q ∈ Ico 0 T, G.connection q = LeviCivita (I := I) (G.metric q))
    (hevolution : ∀ q ∈ Ioo 0 T, ∀ z, HasDerivAt (fun r ↦ A r z) (rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov q) (fun w ↦ A q w) z + HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V (cov q) (cov q) (fun w ↦ A q w) z (X q z) + reaction q z (A q z)) q)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t < T) (x y : M) :
    Module.finrank ℝ (A s x).range ≤ Module.finrank ℝ (A t y).range := by
  classical
  let _ : ∀ z, FiniteDimensional ℝ (V z) :=
    fun z => VectorBundle.finiteDimensional ℝ F V z
  let _ : IsContinuousRiemannianBundle F V :=
    IsContMDiffRiemannianBundle.isContinuousRiemannianBundle (I := I) (n := ∞)
  have hT : 0 < T := (hs.trans_lt hst).trans ht
  have hzero : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have htpos : 0 < t := hs.trans_lt hst
  have hsub : Icc 0 t ⊆ Ico 0 T := fun q hq => ⟨hq.1, hq.2.trans_lt ht⟩
  let A' : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯ :=
    fun q => if q ∈ Ico 0 T then A q else 0
  have hAeq : ∀ q ∈ Ico 0 T, A' q = A q := by
    intro q hq
    exact ite_eq_left hq
  have hAsymm' : ∀ q z, ((A' q z : V z →L[ℝ] V z) : V z →ₗ[ℝ] V z).IsSymmetric := by
    intro q z
    by_cases hq : q ∈ Ico 0 T
    · rw [hAeq q hq]
      exact (hApos q hq z).toLinearMap.isSymmetric
    · simp only [A', ite_eq_right hq]
      change (0 : V z →ₗ[ℝ] V z).IsSymmetric
      exact LinearMap.IsSymmetric.zero
  have hApos' : ∀ q ∈ Icc 0 t, ∀ z, (A' q z).IsPositive := by
    intro q hq z
    rw [hAeq q (hsub hq)]
    exact hApos q (hsub hq) z
  have hAcont' : ContinuousOn (fun p : ℝ × M =>
      TotalSpace.mk' (F →L[ℝ] F) p.2 (A' p.1 p.2) :
        ℝ × M → TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x))
      (Icc 0 t ×ˢ (Set.univ : Set M)) := by
    apply (hAcont.mono (t := Icc 0 t ×ˢ (Set.univ : Set M)) (fun p hp => ⟨hsub hp.1, hp.2⟩)).congr
    intro p hp
    exact congrArg (fun B : Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯ =>
      (TotalSpace.mk' (F →L[ℝ] F) p.2 (B p.2) :
        TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x))) (hAeq p.1 (hsub hp.1))
  let cov' : ℝ → CovariantDerivative I F V :=
    fun q => if q ∈ Ico 0 T then cov q else cov 0
  let _ : ∀ q, ContMDiffCovariantDerivative (cov' q) ∞ := by
    intro q
    dsimp only [cov']
    split_ifs with hq
    · exact hcovsmooth q hq
    · exact hcovsmooth 0 hzero
  have hcov' : ∀ q, (cov' q).IsMetricCompatible := by
    intro q
    dsimp only [cov']
    split_ifs with hq
    · exact hcov q hq
    · exact hcov 0 hzero
  let reaction' : ℝ → (z : M) → (V z →L[ℝ] V z) → V z →L[ℝ] V z :=
    fun q z => if q ∈ Ico 0 T then reaction q z else fun _ => 0
  have hnull : ∀ q z, satisfiesNullEigenvectorCondition (reaction' q z) := by
    intro q z
    by_cases hq : q ∈ Ico 0 T
    · simpa only [reaction', ite_eq_left hq] using hreactionNull q hq z
    · intro B hB v hv
      simp only [reaction', ite_eq_right hq, zero_apply, inner_zero_left, le_refl]
  have hlip : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ t → ∀ {K : Set M},
      IsCompact K → ∀ R, ∃ Klip : NNReal, ∀ q ∈ Ioc a b, ∀ z ∈ K,
        LipschitzOnWith Klip (reaction' q z)
          {B : V z →L[ℝ] V z | B.IsPositive ∧ ‖B‖ ≤ 2 * R} := by
    intro a b ha hab hb K hK R
    obtain ⟨Klip, hKlip⟩ := hreactionLip ha hab (hb.trans_lt ht) hK R
    refine ⟨Klip, ?_⟩
    intro q hq z hz
    have hqT : q ∈ Ico 0 T := ⟨(ha.trans_lt hq.1).le, hq.2.trans_lt (hb.trans_lt ht)⟩
    simpa only [reaction', ite_eq_left hqT] using hKlip q hq z hz
  have hevol : ∀ q ∈ Ioc 0 t, ∀ z,
      HasDerivAt (fun r ↦ A' r z)
        (rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov' q)
            (fun w ↦ A' q w) z +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov' q) (cov' q) (fun w ↦ A' q w) z (X q z) +
          reaction' q z (A' q z)) q := by
    intro q hq z
    have hqT : q ∈ Ioo 0 T := ⟨hq.1, hq.2.trans_lt ht⟩
    have hqT' : q ∈ Ico 0 T := ⟨hqT.1.le, hqT.2⟩
    have hev : (fun r => A' r z) =ᶠ[𝓝 q] (fun r => A r z) := by
      filter_upwards [isOpen_Ioo.mem_nhds hqT] with r hr
      rw [hAeq r ⟨hr.1.le, hr.2⟩]
    simpa only [hAeq q hqT', cov', reaction', ite_eq_left hqT'] using
      (hevolution q hqT z).congr_of_eventuallyEq hev
  have hbound : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ t → ∀ {K : Set M},
      IsCompact K → ∃ R, ∀ q ∈ Icc a b, ∀ z ∈ K, ‖A' q z‖ ≤ R := by
    intro a b ha hab hb K hK
    obtain ⟨R, -, hR⟩ := (isCompact_Icc.prod hK).exists_hom_bundle_opNorm_bound
      (hAcont'.mono fun p hp => ⟨⟨ha.trans hp.1.1, hp.1.2.trans hb⟩, mem_univ p.2⟩)
    exact ⟨R, fun q hq z hz => hR (q, z) ⟨hq, hz⟩⟩
  have hmain := finrank_range_le_at_later_time_of_metricFamilySmoothOn
    G cov' hcov' htpos A' hAsymm' hApos'
    (fun k hk => hAcont'.lowerKyFanSum_bundle (fun p => hAsymm' p.1 p.2) hk)
    hbound X reaction' hnull hlip hG (hsub.trans hreg)
    (hX.mono fun p hp => ⟨hsub hp.1, hp.2⟩)
    (fun q hq => hGconnClosed q (hsub hq))
    (fun q hq z => (hevol q hq z).differentiableAt)
    (fun q hq z => (hevol q hq z).deriv) hs hst le_rfl x y
  rw [hAeq s ⟨hs, hst.trans ht⟩, hAeq t ⟨htpos.le, ht⟩] at hmain
  exact hmain

theorem finrank_range_spatially_constant_and_locally_constant_on_Ioo
    [I.Boundaryless] [ConnectedSpace M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    {T : ℝ} (hT : 0 < T)
    (hcovsmooth : ∀ q ∈ Ico 0 T, ContMDiffCovariantDerivative (cov q) ∞)
    (hcov : ∀ q ∈ Ico 0 T, (cov q).IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯)
    (hApos : ∀ q ∈ Ico 0 T, ∀ z, (A q z).IsPositive)
    (hAcont : ContinuousOn (fun p : ℝ × M => TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) : ℝ × M → TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x)) (Ico 0 T ×ˢ (Set.univ : Set M)))
    (X : ℝ → (z : M) → TangentSpace I z)
    (reaction : ℝ → (z : M) → (V z →L[ℝ] V z) → V z →L[ℝ] V z)
    (hreactionNull : ∀ q ∈ Ico 0 T, ∀ z, satisfiesNullEigenvectorCondition (reaction q z))
    (hreactionLip : ∀ {s t : ℝ}, 0 ≤ s → s < t → t < T → ∀ {Kset : Set M}, IsCompact Kset → ∀ R, ∃ Klip : NNReal, ∀ q ∈ Ioc s t, ∀ z ∈ Kset, LipschitzOnWith Klip (reaction q z) {B : V z →L[ℝ] V z | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    {D : RealTimeInterval}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hreg : Ico 0 T ⊆ D.regular)
    (hX : ContinuousOn (fun p : ℝ × M => (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M)) (Ico 0 T ×ˢ (Set.univ : Set M)))
    (hGconnClosed : ∀ q ∈ Ico 0 T, G.connection q = LeviCivita (I := I) (G.metric q))
    (hevolution : ∀ q ∈ Ioo 0 T, ∀ z, HasDerivAt (fun r ↦ A r z) (rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov q) (fun w ↦ A q w) z + HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V (cov q) (cov q) (fun w ↦ A q w) z (X q z) + reaction q z (A q z)) q)
 :
    (∀ t ∈ Ioo 0 T, ∀ x y,
      Module.finrank ℝ (A t x).range = Module.finrank ℝ (A t y).range) ∧
    (∀ x, MonotoneOn (fun t => Module.finrank ℝ (A t x).range) (Ioo 0 T)) ∧
    (∀ t ∈ Ioo 0 T, ∀ x,
      ∃ ε ∈ Ioc 0 t, ∀ s ∈ Ioc (t - ε) t,
        Module.finrank ℝ (A s x).range = Module.finrank ℝ (A t x).range) ∧
    ∃ δ ∈ Ioo 0 T, ∃ q : ℕ, ∀ t ∈ Ioc 0 δ, ∀ x,
      Module.finrank ℝ (A t x).range = q := by
  let _ : ∀ z, FiniteDimensional ℝ (V z) :=
    fun z => VectorBundle.finiteDimensional ℝ F V z
  have hspread : ∀ {s t : ℝ}, 0 ≤ s → s < t → t < T → ∀ x y,
      Module.finrank ℝ (A s x).range ≤ Module.finrank ℝ (A t y).range := by
    intro s t hs hst ht x y
    exact finrank_range_le_at_later_time_of_continuous_endomorphism_on_Ioo
      G cov hcovsmooth hcov A hApos hAcont X reaction hreactionNull hreactionLip
      hG hreg hX hGconnClosed hevolution hs hst ht x y
  have hrank {u : ℝ} (hu : u ∈ Ioo 0 T) :=
    rank_spatially_constant_and_locally_constant_from_left_of_spreading
      (rank := fun t x => Module.finrank ℝ (A t x).range) hu.1
      (fun t ht x =>
        (ContinuousAt.eventually_finrank_range_ge
          (hevolution t ⟨ht.1, ht.2.trans_lt hu.2⟩ x).continuousAt).filter_mono inf_le_left)
      (fun hs hst ht x y => hspread hs hst (ht.trans_lt hu.2) x y)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht x y
    exact (hrank ht).1 t ⟨ht.1, le_rfl⟩ x y
  · intro x s hs t ht hst
    rcases hst.eq_or_lt with rfl | hst
    · exact le_rfl
    · exact hspread hs.1.le hst ht.2 x x
  · intro t ht x
    exact (hrank ht).2.2.1 t ⟨ht.1, le_rfl⟩ x
  · have hh : T / 2 ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
    obtain ⟨δ, hδ, q, hq⟩ := (hrank hh).2.2.2
    exact ⟨δ, ⟨hδ.1, hδ.2.trans_lt hh.2⟩, q, hq⟩

theorem rank_finite_interval_partition_on_Ioo
    [I.Boundaryless] [ConnectedSpace M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    {T : ℝ}
    (hcovsmooth : ∀ q ∈ Ico 0 T, ContMDiffCovariantDerivative (cov q) ∞)
    (hcov : ∀ q ∈ Ico 0 T, (cov q).IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯)
    (hApos : ∀ q ∈ Ico 0 T, ∀ z, (A q z).IsPositive)
    (hAcont : ContinuousOn (fun p : ℝ × M => TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) : ℝ × M → TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x)) (Ico 0 T ×ˢ (Set.univ : Set M)))
    (X : ℝ → (z : M) → TangentSpace I z)
    (reaction : ℝ → (z : M) → (V z →L[ℝ] V z) → V z →L[ℝ] V z)
    (hreactionNull : ∀ q ∈ Ico 0 T, ∀ z, satisfiesNullEigenvectorCondition (reaction q z))
    (hreactionLip : ∀ {s t : ℝ}, 0 ≤ s → s < t → t < T → ∀ {Kset : Set M}, IsCompact Kset → ∀ R, ∃ Klip : NNReal, ∀ q ∈ Ioc s t, ∀ z ∈ Kset, LipschitzOnWith Klip (reaction q z) {B : V z →L[ℝ] V z | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    {D : RealTimeInterval}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (hreg : Ico 0 T ⊆ D.regular)
    (hX : ContinuousOn (fun p : ℝ × M => (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M)) (Ico 0 T ×ˢ (Set.univ : Set M)))
    (hGconnClosed : ∀ q ∈ Ico 0 T, G.connection q = LeviCivita (I := I) (G.metric q))
    (hevolution : ∀ q ∈ Ioo 0 T, ∀ z, HasDerivAt (fun r ↦ A r z) (rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov q) (fun w ↦ A q w) z + HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V (cov q) (cov q) (fun w ↦ A q w) z (X q z) + reaction q z (A q z)) q)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < T) :
    ∃ Q : Finset ℕ,
      Icc a b = ⋃ q ∈ Q, {t | t ∈ Icc a b ∧ ∀ x,
        Module.finrank ℝ (A t x).range = q} ∧
      (Q : Set ℕ).PairwiseDisjoint
        (fun q => {t | t ∈ Icc a b ∧ ∀ x,
          Module.finrank ℝ (A t x).range = q}) ∧
      ∀ q ∈ Q, {t | t ∈ Icc a b ∧ ∀ x,
        Module.finrank ℝ (A t x).range = q}.Nonempty ∧
        ∃ l u : ℝ, a ≤ l ∧ l ≤ u ∧ u ≤ b ∧
          ({t | t ∈ Icc a b ∧ ∀ x,
            Module.finrank ℝ (A t x).range = q} = Icc a u ∧
              (∀ x, Module.finrank ℝ (A a x).range = q) ∨
            {t | t ∈ Icc a b ∧ ∀ x,
              Module.finrank ℝ (A t x).range = q} = Ioc l u ∧
              ¬ ∀ x, Module.finrank ℝ (A a x).range = q) := by
  let _ : ∀ z, FiniteDimensional ℝ (V z) :=
    fun z => VectorBundle.finiteDimensional ℝ F V z
  have hbpos : 0 < b := ha.trans_le hab
  apply rank_finite_interval_partition_of_spreading
    (rank := fun t x => Module.finrank ℝ (A t x).range) hbpos
  · intro t ht x
    exact (ContinuousAt.eventually_finrank_range_ge
      (hevolution t ⟨ht.1, ht.2.trans_lt hb⟩ x).continuousAt).filter_mono inf_le_left
  · intro s t hs hst ht x y
    exact finrank_range_le_at_later_time_of_continuous_endomorphism_on_Ioo
      G cov hcovsmooth hcov A hApos hAcont X reaction hreactionNull hreactionLip
      hG hreg hX hGconnClosed hevolution hs hst (ht.trans_lt hb) x y
  · exact ha
  · exact hab
  · exact le_rfl

end PositiveSystem
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/SystemRank.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/SystemSource.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Set CovariantDerivative Filter
open scoped Manifold ContDiff Topology InnerProductSpace

namespace PositiveSystem

open DifferentialGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

theorem finrank_range_le_at_later_time_of_contMDiffOn
    [I.Boundaryless] [ConnectedSpace M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (g : ℝ → SmoothRiemannianMetric I M)
    (cov : ℝ → CovariantDerivative I F V)
    {T : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Ico 0 T ×ˢ (Set.univ : Set M)))
    (hcovsmooth : ∀ q ∈ Ioo 0 T, ContMDiffCovariantDerivative (cov q) ∞)
    (hcov : ∀ q ∈ Ioo 0 T, (cov q).IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯)
    (hApos : ∀ q ∈ Ico 0 T, ∀ z, (A q z).IsPositive)
    (hA : ContinuousOn
      (fun p : ℝ × M => (TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x)))
      (Ico 0 T ×ˢ (Set.univ : Set M)))
    (X : ℝ → (z : M) → TangentSpace I z)
    (hX : ContinuousOn
      (fun p : ℝ × M => (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M))
      (Ico 0 T ×ˢ (Set.univ : Set M)))
    (reaction : ℝ → (z : M) → (V z →L[ℝ] V z) → V z →L[ℝ] V z)
    (hreactionNull : ∀ q ∈ Ioo 0 T, ∀ z,
      satisfiesNullEigenvectorCondition (reaction q z))
    (hreactionLip : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t < T →
      ∀ {Kset : Set M}, IsCompact Kset → ∀ R, 0 ≤ R →
        ∃ L : ℝ, 0 ≤ L ∧ ∀ q ∈ Icc s t, ∀ z ∈ Kset,
          ∀ B C : V z →L[ℝ] V z,
            (B : V z →ₗ[ℝ] V z).IsSymmetric →
            (C : V z →ₗ[ℝ] V z).IsSymmetric →
            ‖B‖ ≤ R → ‖C‖ ≤ R →
            ‖reaction q z B - reaction q z C‖ ≤ L * ‖B - C‖)
    (hevolution : ∀ q ∈ Ioo 0 T, ∀ z,
      HasDerivAt (fun r ↦ A r z)
        (rawBundleEndomorphismConnLap (I := I) (g q) (cov q)
            (fun w ↦ A q w) z +
          HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V
            (cov q) (cov q) (fun w ↦ A q w) z (X q z) +
          reaction q z (A q z)) q)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t < T) (x y : M) :
    Module.finrank ℝ (A s x).range ≤ Module.finrank ℝ (A t y).range := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : ∀ z, FiniteDimensional ℝ (V z) :=
    fun z => VectorBundle.finiteDimensional ℝ F V z
  have hT : 0 < T := (hs.trans_lt hst).trans ht
  have hspread : ∀ {a b : ℝ}, 0 < a → a < b → b < T → ∀ z w,
      Module.finrank ℝ (A a z).range ≤ Module.finrank ℝ (A b w).range := by
    intro a b ha hab hb z w
    let D := (RealTimeInterval.closedOpen 0 T hT).timeShift a
    let G : MetricConnectionFamily (I := I) (M := M) ℝ :=
      { metric := fun q => g (q + a)
        connection := fun q => LeviCivita (g (q + a))
        metricCompatible := fun q => by
          rw [LeviCivita_eq_leviCivitaConnectionOfMetric]
          exact leviCivitaConnectionOfMetric_isMetricCompatible (g (q + a)) }
    have hshift : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × M => (p.1 + a, p.2)) :=
      (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
    have hgshift : MetricFamilySmoothOn (I := I) (M := M) D G.metric := by
      apply metricFamilySmoothOn_of_contMDiffOn
      exact hg.comp hshift.contMDiffOn (fun p hp => ⟨hp.1, hp.2⟩)
    have hshiftmem {q : ℝ} (hq : q ∈ Ico 0 (T - a)) : q + a ∈ Ioo 0 T := by
      constructor <;> linarith [hq.1, hq.2]
    have hAshift := hA.comp hshift.continuous.continuousOn
      (s := Ico 0 (T - a) ×ˢ (Set.univ : Set M))
      (fun p hp => ⟨⟨(hshiftmem hp.1).1.le, (hshiftmem hp.1).2⟩, hp.2⟩)
    have hXshift := hX.comp hshift.continuous.continuousOn
      (s := Ico 0 (T - a) ×ˢ (Set.univ : Set M))
      (fun p hp => ⟨⟨(hshiftmem hp.1).1.le, (hshiftmem hp.1).2⟩, hp.2⟩)
    have hlip : ∀ {c d : ℝ}, 0 ≤ c → c < d → d < T - a →
        ∀ {Kset : Set M}, IsCompact Kset → ∀ R,
          ∃ Klip : NNReal, ∀ q ∈ Ioc c d, ∀ v ∈ Kset,
            LipschitzOnWith Klip (reaction (q + a) v)
              {B : V v →L[ℝ] V v | B.IsPositive ∧ ‖B‖ ≤ 2 * R} := by
      intro c d hc hcd hd K hK R
      obtain ⟨L, hL, hLbound⟩ := hreactionLip
        (s := c + a) (t := d + a) (by linarith) (by linarith) (by linarith)
        hK (max (2 * R) 0) (le_max_right _ _)
      let Klip : NNReal := ⟨L, hL⟩
      refine ⟨Klip, ?_⟩
      intro q hq v hv
      apply LipschitzOnWith.of_dist_le_mul
      intro B hB C hC
      rw [dist_eq_norm, dist_eq_norm]
      have hcoe : (Klip : ℝ) = L := rfl
      rw [hcoe]
      exact hLbound (q + a) ⟨by linarith [hq.1], by linarith [hq.2]⟩ v hv
          B C hB.1.isSymmetric hC.1.isSymmetric
          (hB.2.trans (le_max_left _ _)) (hC.2.trans (le_max_left _ _))
    have hevol : ∀ q ∈ Ioo 0 (T - a), ∀ v,
        HasDerivAt (fun r => A (r + a) v)
          (rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov (q + a))
              (fun w => A (q + a) w) v +
            HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V
              (cov (q + a)) (cov (q + a)) (fun w => A (q + a) w) v (X (q + a) v) +
            reaction (q + a) v (A (q + a) v)) q := by
      intro q hq v
      have hq' : q + a ∈ Ioo 0 T := by constructor <;> linarith [hq.1, hq.2]
      simpa only [Function.comp_def, id_eq, one_smul, G] using
        (hevolution (q + a) hq' v).scomp q ((hasDerivAt_id q).add_const a)
    have hmain := finrank_range_le_at_later_time_of_continuous_endomorphism_on_Ioo
      G (fun q => cov (q + a))
      (fun q hq => hcovsmooth (q + a) (hshiftmem hq))
      (fun q hq => hcov (q + a) (hshiftmem hq))
      (fun q => A (q + a))
      (fun q hq v => hApos (q + a) ⟨(hshiftmem hq).1.le, (hshiftmem hq).2⟩ v)
      hAshift (fun q => X (q + a)) (fun q => reaction (q + a))
      (fun q hq v => hreactionNull (q + a) (hshiftmem hq) v)
      hlip hgshift (fun q hq => hshiftmem hq) hXshift (fun _ _ => rfl) hevol
      (s := 0) (t := b - a) le_rfl (sub_pos.mpr hab) (by linarith) z w
    have hmain' : Module.finrank ℝ (A (0 + a) z).range ≤
        Module.finrank ℝ (A (b - a + a) w).range := hmain
    rw [zero_add, sub_add_cancel] at hmain'
    exact hmain'
  rcases hs.eq_or_lt with rfl | hspos
  · have hAcont : ContinuousWithinAt (fun q => A q x) (Ico 0 T) 0 := by
      have hc : ContinuousOn (fun q : ℝ =>
          (TotalSpace.mk' (F →L[ℝ] F) x (A q x) :
            TotalSpace (F →L[ℝ] F) (fun z => V z →L[ℝ] V z))) (Ico 0 T) :=
        hA.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun q hq => ⟨hq, mem_univ x⟩)
      exact (FiberBundle.totalSpaceMk_isInducing (F →L[ℝ] F)
        (fun z => V z →L[ℝ] V z) x).continuousWithinAt_iff.mpr
          (hc 0 ⟨le_rfl, hT⟩)
    have hlower := hAcont.eventually_finrank_range_ge
    have hev : ∀ᶠ q in 𝓝[Ioo 0 t] 0,
        Module.finrank ℝ (A 0 x).range ≤ Module.finrank ℝ (A q x).range :=
      hlower.filter_mono (nhdsWithin_mono 0 (show Ioo 0 t ⊆ Ico 0 T from
        fun q hq => ⟨hq.1.le, hq.2.trans ht⟩))
    let _ : (𝓝[Ioo 0 t] (0 : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot hst
    have hmem : ∀ᶠ q in 𝓝[Ioo 0 t] (0 : ℝ), q ∈ Ioo 0 t := self_mem_nhdsWithin
    obtain ⟨q, hq, hqrank⟩ := (hmem.and hev).exists
    exact hqrank.trans (hspread hq.1 hq.2 ht x y)
  · exact hspread hspos hst ht x y

theorem finrank_range_spatially_constant_and_locally_constant_of_contMDiffOn
    [I.Boundaryless] [ConnectedSpace M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (g : ℝ → SmoothRiemannianMetric I M)
    (cov : ℝ → CovariantDerivative I F V)
    {T : ℝ} (hT : 0 < T)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Ico 0 T ×ˢ (Set.univ : Set M)))
    (hcovsmooth : ∀ q ∈ Ioo 0 T, ContMDiffCovariantDerivative (cov q) ∞)
    (hcov : ∀ q ∈ Ioo 0 T, (cov q).IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯)
    (hApos : ∀ q ∈ Ico 0 T, ∀ z, (A q z).IsPositive)
    (hA : ContinuousOn
      (fun p : ℝ × M => (TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x)))
      (Ico 0 T ×ˢ (Set.univ : Set M)))
    (X : ℝ → (z : M) → TangentSpace I z)
    (hX : ContinuousOn
      (fun p : ℝ × M => (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M))
      (Ico 0 T ×ˢ (Set.univ : Set M)))
    (reaction : ℝ → (z : M) → (V z →L[ℝ] V z) → V z →L[ℝ] V z)
    (hreactionNull : ∀ q ∈ Ioo 0 T, ∀ z,
      satisfiesNullEigenvectorCondition (reaction q z))
    (hreactionLip : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t < T →
      ∀ {Kset : Set M}, IsCompact Kset → ∀ R, 0 ≤ R →
        ∃ L : ℝ, 0 ≤ L ∧ ∀ q ∈ Icc s t, ∀ z ∈ Kset,
          ∀ B C : V z →L[ℝ] V z,
            (B : V z →ₗ[ℝ] V z).IsSymmetric →
            (C : V z →ₗ[ℝ] V z).IsSymmetric →
            ‖B‖ ≤ R → ‖C‖ ≤ R →
            ‖reaction q z B - reaction q z C‖ ≤ L * ‖B - C‖)
    (hevolution : ∀ q ∈ Ioo 0 T, ∀ z,
      HasDerivAt (fun r ↦ A r z)
        (rawBundleEndomorphismConnLap (I := I) (g q) (cov q)
            (fun w ↦ A q w) z +
          HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V
            (cov q) (cov q) (fun w ↦ A q w) z (X q z) +
          reaction q z (A q z)) q)
 :
    (∀ t ∈ Ioo 0 T, ∀ x y,
      Module.finrank ℝ (A t x).range = Module.finrank ℝ (A t y).range) ∧
    (∀ x, MonotoneOn (fun t => Module.finrank ℝ (A t x).range) (Ioo 0 T)) ∧
    (∀ t ∈ Ioo 0 T, ∀ x,
      ∃ ε ∈ Ioc 0 t, ∀ s ∈ Ioc (t - ε) t,
        Module.finrank ℝ (A s x).range = Module.finrank ℝ (A t x).range) ∧
    ∃ δ ∈ Ioo 0 T, ∃ q : ℕ, ∀ t ∈ Ioc 0 δ, ∀ x,
      Module.finrank ℝ (A t x).range = q := by
  let _ : ∀ z, FiniteDimensional ℝ (V z) :=
    fun z => VectorBundle.finiteDimensional ℝ F V z
  have hspread : ∀ {s t : ℝ}, 0 ≤ s → s < t → t < T → ∀ x y,
      Module.finrank ℝ (A s x).range ≤ Module.finrank ℝ (A t y).range := by
    intro s t hs hst ht x y
    exact finrank_range_le_at_later_time_of_contMDiffOn
      g cov hg hcovsmooth hcov A hApos hA X hX reaction hreactionNull hreactionLip
      hevolution hs hst ht x y
  have hrank {u : ℝ} (hu : u ∈ Ioo 0 T) :=
    rank_spatially_constant_and_locally_constant_from_left_of_spreading
      (rank := fun t x => Module.finrank ℝ (A t x).range) hu.1
      (fun t ht x =>
        (ContinuousAt.eventually_finrank_range_ge
          (hevolution t ⟨ht.1, ht.2.trans_lt hu.2⟩ x).continuousAt).filter_mono inf_le_left)
      (fun hs hst ht x y => hspread hs hst (ht.trans_lt hu.2) x y)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht x y
    exact (hrank ht).1 t ⟨ht.1, le_rfl⟩ x y
  · intro x s hs t ht hst
    rcases hst.eq_or_lt with rfl | hst
    · exact le_rfl
    · exact hspread hs.1.le hst ht.2 x x
  · intro t ht x
    exact (hrank ht).2.2.1 t ⟨ht.1, le_rfl⟩ x
  · have hh : T / 2 ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
    obtain ⟨δ, hδ, q, hq⟩ := (hrank hh).2.2.2
    exact ⟨δ, ⟨hδ.1, hδ.2.trans_lt hh.2⟩, q, hq⟩

theorem rank_finite_interval_partition_of_contMDiffOn
    [I.Boundaryless] [ConnectedSpace M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (g : ℝ → SmoothRiemannianMetric I M)
    (cov : ℝ → CovariantDerivative I F V)
    {T : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Ico 0 T ×ˢ (Set.univ : Set M)))
    (hcovsmooth : ∀ q ∈ Ioo 0 T, ContMDiffCovariantDerivative (cov q) ∞)
    (hcov : ∀ q ∈ Ioo 0 T, (cov q).IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯)
    (hApos : ∀ q ∈ Ico 0 T, ∀ z, (A q z).IsPositive)
    (hA : ContinuousOn
      (fun p : ℝ × M => (TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x)))
      (Ico 0 T ×ˢ (Set.univ : Set M)))
    (X : ℝ → (z : M) → TangentSpace I z)
    (hX : ContinuousOn
      (fun p : ℝ × M => (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M))
      (Ico 0 T ×ˢ (Set.univ : Set M)))
    (reaction : ℝ → (z : M) → (V z →L[ℝ] V z) → V z →L[ℝ] V z)
    (hreactionNull : ∀ q ∈ Ioo 0 T, ∀ z,
      satisfiesNullEigenvectorCondition (reaction q z))
    (hreactionLip : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t < T →
      ∀ {Kset : Set M}, IsCompact Kset → ∀ R, 0 ≤ R →
        ∃ L : ℝ, 0 ≤ L ∧ ∀ q ∈ Icc s t, ∀ z ∈ Kset,
          ∀ B C : V z →L[ℝ] V z,
            (B : V z →ₗ[ℝ] V z).IsSymmetric →
            (C : V z →ₗ[ℝ] V z).IsSymmetric →
            ‖B‖ ≤ R → ‖C‖ ≤ R →
            ‖reaction q z B - reaction q z C‖ ≤ L * ‖B - C‖)
    (hevolution : ∀ q ∈ Ioo 0 T, ∀ z,
      HasDerivAt (fun r ↦ A r z)
        (rawBundleEndomorphismConnLap (I := I) (g q) (cov q)
            (fun w ↦ A q w) z +
          HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V
            (cov q) (cov q) (fun w ↦ A q w) z (X q z) +
          reaction q z (A q z)) q)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < T) :
    ∃ Q : Finset ℕ,
      Icc a b = ⋃ q ∈ Q, {t | t ∈ Icc a b ∧ ∀ x,
        Module.finrank ℝ (A t x).range = q} ∧
      (Q : Set ℕ).PairwiseDisjoint
        (fun q => {t | t ∈ Icc a b ∧ ∀ x,
          Module.finrank ℝ (A t x).range = q}) ∧
      ∀ q ∈ Q, {t | t ∈ Icc a b ∧ ∀ x,
        Module.finrank ℝ (A t x).range = q}.Nonempty ∧
        ∃ l u : ℝ, a ≤ l ∧ l ≤ u ∧ u ≤ b ∧
          ({t | t ∈ Icc a b ∧ ∀ x,
            Module.finrank ℝ (A t x).range = q} = Icc a u ∧
              (∀ x, Module.finrank ℝ (A a x).range = q) ∨
            {t | t ∈ Icc a b ∧ ∀ x,
              Module.finrank ℝ (A t x).range = q} = Ioc l u ∧
              ¬ ∀ x, Module.finrank ℝ (A a x).range = q) := by
  let _ : ∀ z, FiniteDimensional ℝ (V z) :=
    fun z => VectorBundle.finiteDimensional ℝ F V z
  have hbpos : 0 < b := ha.trans_le hab
  apply rank_finite_interval_partition_of_spreading
    (rank := fun t x => Module.finrank ℝ (A t x).range) hbpos
  · intro t ht x
    exact (ContinuousAt.eventually_finrank_range_ge
      (hevolution t ⟨ht.1, ht.2.trans_lt hb⟩ x).continuousAt).filter_mono inf_le_left
  · intro s t hs hst ht x y
    exact finrank_range_le_at_later_time_of_contMDiffOn
      g cov hg hcovsmooth hcov A hApos hA X hX reaction hreactionNull hreactionLip
      hevolution hs hst (ht.trans_lt hb) x y
  · exact ha
  · exact hab
  · exact le_rfl

theorem finrank_range_le_at_later_time_of_contMDiffOn_on_Icc
    [I.Boundaryless] [ConnectedSpace M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (g : ℝ → SmoothRiemannianMetric I M)
    (cov : ℝ → CovariantDerivative I F V)
    {T : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hcovsmooth : ∀ q ∈ Ioo 0 T, ContMDiffCovariantDerivative (cov q) ∞)
    (hcov : ∀ q ∈ Ioo 0 T, (cov q).IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯)
    (hApos : ∀ q ∈ Icc 0 T, ∀ z, (A q z).IsPositive)
    (hA : ContinuousOn
      (fun p : ℝ × M => (TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x)))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (X : ℝ → (z : M) → TangentSpace I z)
    (hX : ContinuousOn
      (fun p : ℝ × M => (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (reaction : ℝ → (z : M) → (V z →L[ℝ] V z) → V z →L[ℝ] V z)
    (hreactionNull : ∀ q ∈ Ioo 0 T, ∀ z,
      satisfiesNullEigenvectorCondition (reaction q z))
    (hreactionLip : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset → ∀ R, 0 ≤ R →
        ∃ L : ℝ, 0 ≤ L ∧ ∀ q ∈ Icc s t, ∀ z ∈ Kset,
          ∀ B C : V z →L[ℝ] V z,
            (B : V z →ₗ[ℝ] V z).IsSymmetric →
            (C : V z →ₗ[ℝ] V z).IsSymmetric →
            ‖B‖ ≤ R → ‖C‖ ≤ R →
            ‖reaction q z B - reaction q z C‖ ≤ L * ‖B - C‖)
    (hevolution : ∀ q ∈ Ioo 0 T, ∀ z,
      HasDerivAt (fun r ↦ A r z)
        (rawBundleEndomorphismConnLap (I := I) (g q) (cov q)
            (fun w ↦ A q w) z +
          HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V
            (cov q) (cov q) (fun w ↦ A q w) z (X q z) +
          reaction q z (A q z)) q)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (x y : M) :
    Module.finrank ℝ (A s x).range ≤ Module.finrank ℝ (A t y).range := by
  classical
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : ∀ z, FiniteDimensional ℝ (V z) :=
    fun z => VectorBundle.finiteDimensional ℝ F V z
  let _ : IsContinuousRiemannianBundle F V :=
    IsContMDiffRiemannianBundle.isContinuousRiemannianBundle (I := I) (n := ∞)
  have hT : 0 < T := (hs.trans_lt hst).trans_le ht
  have hmid : T / 2 ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  let G : MetricConnectionFamily (I := I) (M := M) ℝ :=
    { metric := g
      connection := fun q => LeviCivita (g q)
      metricCompatible := fun q => by
        rw [LeviCivita_eq_leviCivitaConnectionOfMetric]
        exact leviCivitaConnectionOfMetric_isMetricCompatible (g q) }
  let A' : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯ :=
    fun q => if q ∈ Icc 0 T then A q else 0
  have hAeq : ∀ q ∈ Icc 0 T, A' q = A q := fun _ hq => ite_eq_left hq
  have hAsymm' : ∀ q z,
      ((A' q z : V z →L[ℝ] V z) : V z →ₗ[ℝ] V z).IsSymmetric := by
    intro q z
    by_cases hq : q ∈ Icc 0 T
    · rw [hAeq q hq]
      exact (hApos q hq z).isSymmetric
    · simp only [A', ite_eq_right hq]
      change (0 : V z →ₗ[ℝ] V z).IsSymmetric
      exact LinearMap.IsSymmetric.zero
  have hApos' : ∀ q ∈ Icc 0 T, ∀ z, (A' q z).IsPositive := by
    intro q hq z
    rw [hAeq q hq]
    exact hApos q hq z
  have hAcont' : ContinuousOn (fun p : ℝ × M =>
      TotalSpace.mk' (F →L[ℝ] F) p.2 (A' p.1 p.2) :
        ℝ × M → TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x))
      (Icc 0 T ×ˢ (Set.univ : Set M)) := by
    apply hA.congr
    intro p hp
    exact congrArg (fun B : Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯ =>
      (TotalSpace.mk' (F →L[ℝ] F) p.2 (B p.2) :
        TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x))) (hAeq p.1 hp.1)
  let cov' : ℝ → CovariantDerivative I F V :=
    fun q => if q ∈ Ioo 0 T then cov q else cov (T / 2)
  let _ : ∀ q, ContMDiffCovariantDerivative (cov' q) ∞ := by
    intro q
    dsimp only [cov']
    split_ifs with hq
    · exact hcovsmooth q hq
    · exact hcovsmooth (T / 2) hmid
  have hcov' : ∀ q, (cov' q).IsMetricCompatible := by
    intro q
    dsimp only [cov']
    split_ifs with hq
    · exact hcov q hq
    · exact hcov (T / 2) hmid
  let reaction' : ℝ → (z : M) → (V z →L[ℝ] V z) → V z →L[ℝ] V z :=
    fun q z => if q ∈ Ioo 0 T then reaction q z else fun _ => 0
  have hnull : ∀ q z, satisfiesNullEigenvectorCondition (reaction' q z) := by
    intro q z
    by_cases hq : q ∈ Ioo 0 T
    · simpa only [reaction', ite_eq_left hq] using hreactionNull q hq z
    · intro B hB v hv
      simp only [reaction', ite_eq_right hq, zero_apply, inner_zero_left, le_refl]
  have hlip : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ T →
      ∀ {K : Set M}, IsCompact K → ∀ R, ∃ Klip : NNReal,
        ∀ q ∈ Ioc a b, ∀ z ∈ K, LipschitzOnWith Klip (reaction' q z)
          {B : V z →L[ℝ] V z | B.IsPositive ∧ ‖B‖ ≤ 2 * R} := by
    intro a b ha hab hb K hK R
    obtain ⟨L, hL, hbound⟩ := hreactionLip ha hab.le hb hK (max (2 * R) 0)
      (le_max_right _ _)
    let Klip : NNReal := ⟨L, hL⟩
    refine ⟨Klip, ?_⟩
    intro q hq z hz
    by_cases hqT : q ∈ Ioo 0 T
    · simp only [reaction', ite_eq_left hqT]
      apply LipschitzOnWith.of_dist_le_mul
      intro B hB C hC
      rw [dist_eq_norm, dist_eq_norm]
      have hcoe : (Klip : ℝ) = L := rfl
      rw [hcoe]
      exact hbound q ⟨hq.1.le, hq.2⟩ z hz B C hB.1.isSymmetric hC.1.isSymmetric
        (hB.2.trans (le_max_left _ _)) (hC.2.trans (le_max_left _ _))
    · simpa only [reaction', ite_eq_right hqT] using
        (LipschitzWith.const (0 : V z →L[ℝ] V z)).weaken
          (show (0 : NNReal) ≤ Klip from zero_le) |>.lipschitzOnWith
  have hevol : ∀ q ∈ Ioo 0 T, ∀ z,
      HasDerivAt (fun r => A' r z)
        (rawBundleEndomorphismConnLap (I := I) (G.metric q) (cov' q)
            (fun w => A' q w) z +
          HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V
            (cov' q) (cov' q) (fun w => A' q w) z (X q z) +
          reaction' q z (A' q z)) q := by
    intro q hq z
    have hq' : q ∈ Icc 0 T := ⟨hq.1.le, hq.2.le⟩
    have hev : (fun r => A' r z) =ᶠ[𝓝 q] (fun r => A r z) := by
      filter_upwards [isOpen_Ioo.mem_nhds hq] with r hr
      rw [hAeq r ⟨hr.1.le, hr.2.le⟩]
    simpa only [G, hAeq q hq', cov', reaction', ite_eq_left hq] using
      (hevolution q hq z).congr_of_eventuallyEq hev
  have hbound : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ T → ∀ {K : Set M},
      IsCompact K → ∃ R, ∀ q ∈ Icc a b, ∀ z ∈ K, ‖A' q z‖ ≤ R := by
    intro a b ha hab hb K hK
    obtain ⟨R, -, hR⟩ := (isCompact_Icc.prod hK).exists_hom_bundle_opNorm_bound
      (hAcont'.mono fun p hp => ⟨⟨ha.trans hp.1.1, hp.1.2.trans hb⟩, mem_univ p.2⟩)
    exact ⟨R, fun q hq z hz => hR (q, z) ⟨hq, hz⟩⟩
  have hmain := finrank_range_le_at_later_time_of_interior_evolution
    G cov' hcov' hT A' hAsymm' hApos'
    (fun k hk => hAcont'.lowerKyFanSum_bundle (fun p => hAsymm' p.1 p.2) hk)
    hbound X reaction' hnull hlip
    (fun rho hrho => gradient_norm_sq_continuousOn_of_contMDiffOn g hg hrho)
    (fun rho hrho => G.heatOperatorWithDrift_continuousOn_of_contMDiffOn
      hg (uniqueDiffOn_Icc hT) (fun _ _ => rfl) X hX hrho)
    (fun _ _ => rfl)
    (fun q hq z => (hevol q hq z).differentiableAt)
    (fun q hq z => (hevol q hq z).deriv) hs hst ht x y
  rw [hAeq s ⟨hs, hst.le.trans ht⟩, hAeq t ⟨hs.trans hst.le, ht⟩] at hmain
  exact hmain

theorem finrank_range_spatially_constant_and_locally_constant_of_contMDiffOn_on_Icc
    [I.Boundaryless] [ConnectedSpace M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (g : ℝ → SmoothRiemannianMetric I M)
    (cov : ℝ → CovariantDerivative I F V)
    {T : ℝ} (hT : 0 < T)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hcovsmooth : ∀ q ∈ Ioo 0 T, ContMDiffCovariantDerivative (cov q) ∞)
    (hcov : ∀ q ∈ Ioo 0 T, (cov q).IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯)
    (hApos : ∀ q ∈ Icc 0 T, ∀ z, (A q z).IsPositive)
    (hA : ContinuousOn
      (fun p : ℝ × M => (TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x)))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (X : ℝ → (z : M) → TangentSpace I z)
    (hX : ContinuousOn
      (fun p : ℝ × M => (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (reaction : ℝ → (z : M) → (V z →L[ℝ] V z) → V z →L[ℝ] V z)
    (hreactionNull : ∀ q ∈ Ioo 0 T, ∀ z,
      satisfiesNullEigenvectorCondition (reaction q z))
    (hreactionLip : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset → ∀ R, 0 ≤ R →
        ∃ L : ℝ, 0 ≤ L ∧ ∀ q ∈ Icc s t, ∀ z ∈ Kset,
          ∀ B C : V z →L[ℝ] V z,
            (B : V z →ₗ[ℝ] V z).IsSymmetric →
            (C : V z →ₗ[ℝ] V z).IsSymmetric →
            ‖B‖ ≤ R → ‖C‖ ≤ R →
            ‖reaction q z B - reaction q z C‖ ≤ L * ‖B - C‖)
    (hevolution : ∀ q ∈ Ioo 0 T, ∀ z,
      HasDerivAt (fun r ↦ A r z)
        (rawBundleEndomorphismConnLap (I := I) (g q) (cov q)
            (fun w ↦ A q w) z +
          HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V
            (cov q) (cov q) (fun w ↦ A q w) z (X q z) +
          reaction q z (A q z)) q)
 :
    (∀ t ∈ Ioc 0 T, ∀ x y,
      Module.finrank ℝ (A t x).range = Module.finrank ℝ (A t y).range) ∧
    (∀ x, MonotoneOn (fun t => Module.finrank ℝ (A t x).range) (Ioc 0 T)) ∧
    (∀ t ∈ Ioc 0 T, ∀ x,
      ∃ ε ∈ Ioc 0 t, ∀ s ∈ Ioc (t - ε) t,
        Module.finrank ℝ (A s x).range = Module.finrank ℝ (A t x).range) ∧
    ∃ δ ∈ Ioc 0 T, ∃ q : ℕ, ∀ t ∈ Ioc 0 δ, ∀ x,
      Module.finrank ℝ (A t x).range = q := by
  let _ : ∀ z, FiniteDimensional ℝ (V z) :=
    fun z => VectorBundle.finiteDimensional ℝ F V z
  apply rank_spatially_constant_and_locally_constant_from_left_of_spreading
    (rank := fun t x => Module.finrank ℝ (A t x).range) hT
  · intro t ht x
    have hc : ContinuousOn (fun q : ℝ =>
        (TotalSpace.mk' (F →L[ℝ] F) x (A q x) :
          TotalSpace (F →L[ℝ] F) (fun z => V z →L[ℝ] V z))) (Icc 0 T) :=
      hA.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun q hq => ⟨hq, mem_univ x⟩)
    have hAx : ContinuousWithinAt (fun q => A q x) (Icc 0 T) t :=
      (FiberBundle.totalSpaceMk_isInducing (F →L[ℝ] F)
        (fun z => V z →L[ℝ] V z) x).continuousWithinAt_iff.mpr
          (hc t ⟨ht.1.le, ht.2⟩)
    exact hAx.eventually_finrank_range_ge
  · intro s t hs hst ht x y
    exact finrank_range_le_at_later_time_of_contMDiffOn_on_Icc
      g cov hg hcovsmooth hcov A hApos hA X hX reaction hreactionNull hreactionLip
      hevolution hs hst ht x y

theorem rank_finite_interval_partition_of_contMDiffOn_on_Icc
    [I.Boundaryless] [ConnectedSpace M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (g : ℝ → SmoothRiemannianMetric I M)
    (cov : ℝ → CovariantDerivative I F V)
    {T : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hcovsmooth : ∀ q ∈ Ioo 0 T, ContMDiffCovariantDerivative (cov q) ∞)
    (hcov : ∀ q ∈ Ioo 0 T, (cov q).IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯)
    (hApos : ∀ q ∈ Icc 0 T, ∀ z, (A q z).IsPositive)
    (hA : ContinuousOn
      (fun p : ℝ × M => (TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x)))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (X : ℝ → (z : M) → TangentSpace I z)
    (hX : ContinuousOn
      (fun p : ℝ × M => (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M))
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (reaction : ℝ → (z : M) → (V z →L[ℝ] V z) → V z →L[ℝ] V z)
    (hreactionNull : ∀ q ∈ Ioo 0 T, ∀ z,
      satisfiesNullEigenvectorCondition (reaction q z))
    (hreactionLip : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset → ∀ R, 0 ≤ R →
        ∃ L : ℝ, 0 ≤ L ∧ ∀ q ∈ Icc s t, ∀ z ∈ Kset,
          ∀ B C : V z →L[ℝ] V z,
            (B : V z →ₗ[ℝ] V z).IsSymmetric →
            (C : V z →ₗ[ℝ] V z).IsSymmetric →
            ‖B‖ ≤ R → ‖C‖ ≤ R →
            ‖reaction q z B - reaction q z C‖ ≤ L * ‖B - C‖)
    (hevolution : ∀ q ∈ Ioo 0 T, ∀ z,
      HasDerivAt (fun r ↦ A r z)
        (rawBundleEndomorphismConnLap (I := I) (g q) (cov q)
            (fun w ↦ A q w) z +
          HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V
            (cov q) (cov q) (fun w ↦ A q w) z (X q z) +
          reaction q z (A q z)) q)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T) :
    ∃ Q : Finset ℕ,
      Icc a b = ⋃ q ∈ Q, {t | t ∈ Icc a b ∧ ∀ x,
        Module.finrank ℝ (A t x).range = q} ∧
      (Q : Set ℕ).PairwiseDisjoint
        (fun q => {t | t ∈ Icc a b ∧ ∀ x,
          Module.finrank ℝ (A t x).range = q}) ∧
      ∀ q ∈ Q, {t | t ∈ Icc a b ∧ ∀ x,
        Module.finrank ℝ (A t x).range = q}.Nonempty ∧
        ∃ l u : ℝ, a ≤ l ∧ l ≤ u ∧ u ≤ b ∧
          ({t | t ∈ Icc a b ∧ ∀ x,
            Module.finrank ℝ (A t x).range = q} = Icc a u ∧
              (∀ x, Module.finrank ℝ (A a x).range = q) ∨
            {t | t ∈ Icc a b ∧ ∀ x,
              Module.finrank ℝ (A t x).range = q} = Ioc l u ∧
              ¬ ∀ x, Module.finrank ℝ (A a x).range = q) := by
  let _ : ∀ z, FiniteDimensional ℝ (V z) :=
    fun z => VectorBundle.finiteDimensional ℝ F V z
  have hT : 0 < T := (ha.trans_le hab).trans_le hb
  apply rank_finite_interval_partition_of_spreading
    (rank := fun t x => Module.finrank ℝ (A t x).range) hT
  · intro t ht x
    have hc : ContinuousOn (fun q : ℝ =>
        (TotalSpace.mk' (F →L[ℝ] F) x (A q x) :
          TotalSpace (F →L[ℝ] F) (fun z => V z →L[ℝ] V z))) (Icc 0 T) :=
      hA.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun q hq => ⟨hq, mem_univ x⟩)
    have hAx : ContinuousWithinAt (fun q => A q x) (Icc 0 T) t :=
      (FiberBundle.totalSpaceMk_isInducing (F →L[ℝ] F)
        (fun z => V z →L[ℝ] V z) x).continuousWithinAt_iff.mpr
          (hc t ⟨ht.1.le, ht.2⟩)
    exact hAx.eventually_finrank_range_ge
  · intro s t hs hst ht x y
    exact finrank_range_le_at_later_time_of_contMDiffOn_on_Icc
      g cov hg hcovsmooth hcov A hApos hA X hX reaction hreactionNull hreactionLip
      hevolution hs hst ht x y
  · exact ha
  · exact hab
  · exact hb

end PositiveSystem
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/SystemSource.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/ClosedMetricGauge.lean ======
section


noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem exists_uhlenbeck_isometry_on_closed_interval [I.Boundaryless] [SigmaCompactSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc c b)
    (h : RiemannianMetric V) (ι₀ : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => (⟨x, (ι₀ x).toContinuousLinearMap⟩ : TotalSpace (F →L[ℝ] E)
        (fun x => V x →L[ℝ] TangentSpace I x))))
    (h₀ : ∀ x v w, (S.family.metric t₀).inner x (ι₀ x v) (ι₀ x w) = h.inner x v w) :
    ∃ ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x,
      (∀ x, ι t₀ x = ι₀ x) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
        (fun p : ℝ × M => (⟨p.2, (ι p.1 p.2).toContinuousLinearMap⟩ :
          TotalSpace (F →L[ℝ] E) (fun x => V x →L[ℝ] TangentSpace I x)))
        (Icc c b ×ˢ (univ : Set M)) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
        (fun p : ℝ × M => (⟨p.2, (ι p.1 p.2).symm.toContinuousLinearMap⟩ :
          TotalSpace (E →L[ℝ] F) (fun x => TangentSpace I x →L[ℝ] V x)))
        (Icc c b ×ˢ (univ : Set M)) ∧
      (∀ x v, ∀ t ∈ Icc c b, HasDerivWithinAt (fun s => ι s x v)
        (ricciSharp (I := I) (S.family.metric t) x (ι t x v)) (Icc c b) t) ∧
      ∀ t ∈ Icc c b, ∀ x v w,
        (S.family.metric t).inner x (ι t x v) (ι t x w) = h.inner x v w := by
  apply exists_uhlenbeck_isometry_on_interval_of_hasDerivWithinAt ordConnected_Icc ht₀
    S.family.metric (solution_metricCLMSection_contMDiffOn_closed S hS hac hcb hslab hreg)
    (h := h) (ι₀ := ι₀) (hι₀ := hι₀) (h₀ := h₀)
  intro t ht x v w
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
    metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using
    metric_inner_hasDerivWithinAt_on_closed_interval S hS hcb
      (fun r hr => hslab ⟨hac.le.trans hr.1, hr.2⟩)
      (fun r hr => hreg ⟨hac.trans hr.1, hr.2⟩) ht x v w

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/ClosedMetricGauge.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/ClosedCurvatureEvolution.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open CovariantDerivative
open scoped Bundle Manifold ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

theorem exists_uhlenbeck_curvatureOperator_sections_evolution_on_closed_interval
    [SigmaCompactSpace M] {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Set.Icc a b ⊆ D.carrier) (hreg : Set.Ioo a b ⊆ D.regular)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc c b) (hdim : Module.finrank ℝ F = 3)
    (ι₀ : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι₀ x).toContinuousLinearMap))
    (h₀ : ∀ x v w, (S.family.metric t₀).inner x (ι₀ x v) (ι₀ x w) = ⟪v, w⟫) :
    letI : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
    letI := Bundle.ExteriorPower.totalSpaceTopology F V 2
    letI := Bundle.ExteriorPower.fiberBundle F V 2
    letI := Bundle.ExteriorPower.vector_bundle F V 2
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
    letI := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V 2
    ∃ ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x,
      (∀ x, ι t₀ x = ι₀ x) ∧
      (∀ t ∈ Set.Icc c b, ∀ x v w, (S.family.metric t).inner x (ι t x v) (ι t x w) = ⟪v, w⟫) ∧
      let R := fun t x => exteriorPower.traceNormalizedCurvatureEndomorphism
        ((S.base.rm04 t x).compContinuousLinearMap (fun _ => (ι t x).toContinuousLinearMap))
        (by
          have hT := mem_algebraicCurvatureTensorSubmodule.mp
            (metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (S.base.metric t) x)
          exact hT.compContinuousLinearMap (ι t x).toContinuousLinearMap)
      ∃ A : ℝ → Cₛ^∞⟮I; (⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F,
        (fun x : M => (⋀[ℝ]^2 (V x)) →L[ℝ] ⋀[ℝ]^2 (V x))⟯,
      (∀ t ∈ Set.Icc c b, ∀ x, A t x = R t x) ∧
      (∀ t x, (A t x).toLinearMap.IsSymmetric) ∧
      ContMDiffOnSpacetimeEndomorphism (I := I) (F := ⋀[ℝ]^2 F)
        (V := fun x => ⋀[ℝ]^2 (V x)) (n := ∞) (fun t x => A t x)
        (Set.Ioo c b ×ˢ (Set.univ : Set M)) ∧
      ContinuousOn (fun p : ℝ × M =>
        TotalSpace.mk' ((⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F)
          (E := fun x => (⋀[ℝ]^2 (V x)) →L[ℝ] ⋀[ℝ]^2 (V x)) p.2 (A p.1 p.2))
        (Set.Icc c b ×ˢ (Set.univ : Set M)) ∧
      ∀ t ∈ Set.Ioo c b, ∃ cov : CovariantDerivative I (⋀[ℝ]^2 F) (fun y => ⋀[ℝ]^2 (V y)),
        CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧ cov.IsMetricCompatible ∧
        ∀ x, HasDerivAt (fun s => A s x)
          (rawBundleEndomorphismConnLap (S.family.metric t) cov (fun y => A t y) x +
            (curvatureOperatorReactionEndomorphism3 (A t x).toLinearMap).toContinuousLinearMap) t := by
  let _ : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  let _ := Bundle.ExteriorPower.totalSpaceTopology F V 2
  let _ := Bundle.ExteriorPower.fiberBundle F V 2
  let _ := Bundle.ExteriorPower.vector_bundle F V 2
  let _ := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
  let _ := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V 2
  obtain ⟨ι, hinit, hι, _, hder, hmetric⟩ :=
    exists_uhlenbeck_isometry_on_closed_interval (F := F) (V := V) S hS
      hac hcb hslab hreg ht₀ (RiemannianMetric.ofInnerProductSpace V) ι₀ hι₀ h₀
  have hclosed : Set.Icc c b ⊆ D.carrier :=
    fun _ ht => hslab ⟨hac.le.trans ht.1, ht.2⟩
  have hopen : Set.Ioo c b ⊆ D.regular :=
    fun _ ht => hreg ⟨hac.trans ht.1, ht.2⟩
  obtain ⟨A, hA, hAsym, hAspace, hAcont⟩ := exists_traceNormalizedCurvatureEndomorphism_pullback_sections_on_carrier
    (F := F) (V := V) S hS ι hclosed Set.Ioo_subset_Icc_self hopen hι
  refine ⟨ι, hinit, hmetric, A, hA, hAsym, ?_, hAcont, ?_⟩
  · exact hAspace
  intro t ht
  have htclosed : t ∈ Set.Icc c b := ⟨ht.1.le, ht.2.le⟩
  have hpair : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ (fun y : M => (t, y)) :=
    contMDiff_const.prodMk contMDiff_id
  have hιt : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun y => TotalSpace.mk' (F →L[ℝ] E) y (ι t y).toContinuousLinearMap) :=
    hι.comp_contMDiff hpair (fun y => ⟨htclosed, Set.mem_univ y⟩)
  let cov := CovariantDerivative.pullbackFiberwiseLinearEquiv
    (fun y => (ι t y).toLinearEquiv)
    (hιt.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).clm_bundle_map
    (LeviCivita (S.family.metric t))
  have hp := traceNormalizedCurvatureEndomorphism_pullback_section_hasDerivWithinAt_of_ricci_ode
    (F := F) (V := V) S hS ι hopen ht hιt (hmetric t htclosed) hdim
    (fun x v => (hder x v t htclosed).mono Set.Ioo_subset_Icc_self)
  refine ⟨cov.exteriorPower 2, hp.1, hp.2.1, ?_⟩
  intro x
  exact (hp.2.2 A (fun s hs => hA s ⟨hs.1.le, hs.2.le⟩) x).hasDerivAt
    (isOpen_Ioo.mem_nhds ht)

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/ClosedCurvatureEvolution.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/ClosedRank.lean ======
section


noncomputable section

open Bundle Set CovariantDerivative
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle (MetricFiberData)

section IsometricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

private theorem curvature_rank_spreading_on_closed_interval
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a T : ℝ} (ha : a < 0) (hT : 0 < T)
    (hslab : Icc a T ⊆ D.carrier) (hreg : Ioo a T ⊆ D.regular)
    (hdim : Module.finrank ℝ F = 3)
    (ι₀ : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι₀ x).toContinuousLinearMap))
    (h₀ : ∀ x v w, (S.family.metric 0).inner x (ι₀ x v) (ι₀ x w) = ⟪v, w⟫)
    (hR : ∀ t ∈ Icc 0 T, ∀ x,
      metricAlgebraicCurvatureTensorAt (S.family.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    ∀ s t, 0 ≤ s → s < t → t ≤ T → ∀ x y,
      Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric s) x
        (metricAlgebraicCurvatureTensorAt (S.family.metric s) x)) ≤
      Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric t) y
        (metricAlgebraicCurvatureTensorAt (S.family.metric t) y)) := by
  classical
  let _ : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let _ := Bundle.ExteriorPower.totalSpaceTopology F V 2
  let _ := Bundle.ExteriorPower.fiberBundle F V 2
  let _ := Bundle.ExteriorPower.vector_bundle F V 2
  let _ := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
  let _ := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V 2
  obtain ⟨ι, _, hmetric, A, hA, _, _, hAcont, hevol⟩ :=
    exists_uhlenbeck_curvatureOperator_sections_evolution_on_closed_interval
      (F := F) (V := V) S hS ha hT hslab hreg ⟨le_rfl, hT.le⟩ hdim ι₀ hι₀ h₀
  let cov₀ (q : ℝ) (hq : q ∈ Ioo 0 T) := (hevol q hq).choose
  have hmid : T / 2 ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  let cov := fun q => if hq : q ∈ Ioo 0 T then cov₀ q hq else cov₀ (T / 2) hmid
  have hcovsmooth : ∀ q ∈ Ioo 0 T, ContMDiffCovariantDerivative (cov q) ∞ := by
    intro q hq
    simpa only [cov, dite_eq_left hq, cov₀] using (hevol q hq).choose_spec.1
  have hcovmetric : ∀ q ∈ Ioo 0 T, (cov q).IsMetricCompatible := by
    intro q hq
    simpa only [cov, dite_eq_left hq, cov₀] using (hevol q hq).choose_spec.2.1
  have hpos : ∀ q ∈ Icc 0 T, ∀ x, (A q x).IsPositive := by
    intro q hq x
    rw [hA q hq x]
    exact traceNormalizedCurvatureEndomorphism_pullback_isPositive_of_mem_nonnegativeCone
      (metricAlgebraicCurvatureTensorAt (S.family.metric q) x) (hR q hq x)
      (ι q x).toContinuousLinearMap
  let reaction := fun (_ : ℝ) (x : M) (B : (⋀[ℝ]^2 (V x)) →L[ℝ] ⋀[ℝ]^2 (V x)) =>
    (curvatureOperatorReactionEndomorphism3 B.toLinearMap).toContinuousLinearMap
  have hzero : ContinuousOn (fun p : ℝ × M =>
      (TotalSpace.mk' E p.2 (0 : TangentSpace I p.2) : TangentBundle I M))
      (Icc 0 T ×ˢ (univ : Set M)) :=
    ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I) (IB := I) (F := E)
      (n := ∞)).continuous.comp continuous_snd).continuousOn
  intro s t hs hst ht x y
  have hmain := PositiveSystem.finrank_range_le_at_later_time_of_contMDiffOn_on_Icc
    S.family.metric cov (solution_metricCLMSection_contMDiffOn_closed S hS ha hT hslab hreg)
    hcovsmooth hcovmetric A hpos hAcont (fun _ _ => 0) hzero reaction
    (fun q _ z B hB v _ =>
      (curvatureOperatorReactionEndomorphism3_isPositive hB.toLinearMap).inner_nonneg_left v)
    (by
      intro l u hl hlu hu K hK R hR
      obtain ⟨L, hL⟩ := curvatureOperatorReactionEndomorphism3_exists_uniform_lipschitzOn_closedBall
        (fun z => ⋀[ℝ]^2 (V z)) (Module.finrank ℝ (⋀[ℝ]^2 F))
        (fun z => VectorBundle.finrank_eq ℝ (⋀[ℝ]^2 F) (fun z => ⋀[ℝ]^2 (V z)) z) R
      refine ⟨L, L.coe_nonneg, ?_⟩
      intro q hq z hz B C hB hC hBn hCn
      exact (hL z).norm_sub_le (mem_closedBall_zero_iff.mpr hBn)
        (mem_closedBall_zero_iff.mpr hCn))
    (by
      intro q hq z
      simpa only [cov, dite_eq_left hq, cov₀, map_zero, add_zero, reaction] using
        (hevol q hq).choose_spec.2.2 z) hs hst ht x y
  have hsT : s ∈ Icc 0 T := ⟨hs, hst.le.trans ht⟩
  have htT : t ∈ Icc 0 T := ⟨hs.trans hst.le, ht⟩
  rw [hA s hsT x, hA t htT y] at hmain
  have hx := traceNormalizedCurvatureEndomorphism_pullback_finrank_range
    ((VectorBundle.finrank_eq ℝ F V x).trans hdim) (S.family.metric s) x
    (metricAlgebraicCurvatureTensorAt (S.family.metric s) x) (ι s x) (hmetric s hsT x)
  have hy := traceNormalizedCurvatureEndomorphism_pullback_finrank_range
    ((VectorBundle.finrank_eq ℝ F V y).trans hdim) (S.family.metric t) y
    (metricAlgebraicCurvatureTensorAt (S.family.metric t) y) (ι t y) (hmetric t htT y)
  exact hx ▸ hy ▸ hmain

end IsometricBundle

section MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [oldNorm : NormedAddCommGroup F] [oldSpace : NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

private theorem curvature_rank_spreading_metric_on_closed_interval
    [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ F = 3)
    {a T : ℝ} (ha : a < 0) (hT : 0 < T)
    (hslab : Set.Icc a T ⊆ D.carrier) (hreg : Set.Ioo a T ⊆ D.regular)
    (h : ContMDiffRiemannianMetric I ∞ F V)
    (ι₀ : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι₀ x).toContinuousLinearMap))
    (h₀ : ∀ x v w, (S.family.metric 0).inner x (ι₀ x v) (ι₀ x w) = h.inner x v w)
    (hR : ∀ t ∈ Set.Icc 0 T, ∀ x,
      metricAlgebraicCurvatureTensorAt (S.family.metric t) x ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    ∀ s t, 0 ≤ s → s < t → t ≤ T → ∀ x y,
      Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric s) x
        (metricAlgebraicCurvatureTensorAt (S.family.metric s) x)) ≤
      Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric t) y
        (metricAlgebraicCurvatureTensorAt (S.family.metric t) y)) := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
  let sourceNorm : ∀ y, NormedAddCommGroup (V y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let : ∀ y, NormedAddCommGroup (V y) := sourceNorm
  let : ∀ y, SeminormedAddCommGroup (V y) := fun y => (sourceNorm y).toSeminormedAddCommGroup
  let : ∀ y, InnerProductSpace ℝ (V y) := fun y => Bundle.instInnerProductSpaceReal y
  let : IsContMDiffRiemannianBundle I ∞ F V := ⟨h.inner, h.contMDiff, fun _ _ _ => rfl⟩
  let m := MetricFiberData.ofFiniteDimensional F
  have hιwithin := fun y =>
    (contMDiffWithinAt_hom_totalSpace_domain_model_metric_iff
      (IA := I) (IB := I) (F := E) (V := TangentSpace I) (W := V) m
      (n := ∞) (f := fun z => TotalSpace.mk' (F →L[ℝ] E) z (ι₀ z).toContinuousLinearMap)
      (s := Set.univ) (x := y)).mpr ((hι₀ y).contMDiffWithinAt (s := Set.univ))
  let vb := vector_bundle_model_metric (V := V) m
  let svb := contMDiffVectorBundle_model_metric (IB := I) (V := V) (n := ∞) m
  let rm := isContMDiffRiemannianBundle_model_metric (IB := I) (V := V) (n := ∞) m
  let : NormedAddCommGroup F := m.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ F := @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
      _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
              let : NormedSpace ℝ F := oldSpace
              infer_instance) _ _ m
  let : VectorBundle ℝ F V := vb
  let : ContMDiffVectorBundle ∞ F V I := svb
  let : IsContMDiffRiemannianBundle I ∞ F V := rm
  have hιnew : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun y => TotalSpace.mk' (F →L[ℝ] E) y (ι₀ y).toContinuousLinearMap) :=
    fun y => contMDiffWithinAt_univ.mp (hιwithin y)
  exact curvature_rank_spreading_on_closed_interval (F := F) (V := V)
    S hS ha hT hslab hreg hdim ι₀ hιnew h₀ hR

end MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]

theorem curvatureOperatorImageAt_finrank_le_at_later_time_on_closed_interval
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3)
    {a s t : ℝ} (has : a < s) (hst : s < t)
    (hslab : Icc a t ⊆ D.carrier) (hreg : Ioo a t ⊆ D.regular)
    (hR : ∀ r ∈ Icc s t, ∀ x,
      metricAlgebraicCurvatureTensorAt (S.family.metric r) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    ∀ x y,
      Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric s) x
        (metricAlgebraicCurvatureTensorAt (S.family.metric s) x)) ≤
      Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric t) y
        (metricAlgebraicCurvatureTensorAt (S.family.metric t) y)) := by
  let U := S.timeShift s
  have hU := isSolutionOn_timeShift hS s
  have hcar : Icc (a - s) (t - s) ⊆ (D.timeShift s).carrier := by
    intro r hr
    exact hslab ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hregular : Ioo (a - s) (t - s) ⊆ (D.timeShift s).regular := by
    intro r hr
    exact hreg ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hcone : ∀ r ∈ Icc 0 (t - s), ∀ x,
      metricAlgebraicCurvatureTensorAt (U.family.metric r) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) := by
    intro r hr x
    exact hR (r + s) ⟨by linarith [hr.1], by linarith [hr.2]⟩ x
  have h := curvature_rank_spreading_metric_on_closed_interval (F := E) (V := TangentSpace I)
    U hU hdim (sub_neg.mpr has) (sub_pos.mpr hst) hcar hregular (U.family.metric 0)
    (fun x => ContinuousLinearEquiv.refl ℝ (TangentSpace I x))
    (show ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E) x
        (ContinuousLinearMap.id ℝ (TangentSpace I x))) from
      (contMDiff_id : ContMDiff I I ∞ (fun x : M => x)).clm_bundle_id)
    (fun _ _ _ => rfl) hcone
  let q (r : ℝ) (z : M) := Module.finrank ℝ
    (curvatureOperatorImageAt (S.family.metric r) z
      (metricAlgebraicCurvatureTensorAt (S.family.metric r) z))
  intro x y
  have hout : q (0 + s) x ≤ q (t - s + s) y :=
    h 0 (t - s) le_rfl (sub_pos.mpr hst) le_rfl x y
  simpa only [zero_add, sub_add_cancel] using hout

theorem curvatureOperatorImageAt_finrank_eq_at_right_endpoint
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3)
    {a b : ℝ} (hab : a < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hR : ∀ r ∈ Icc a b, ∀ x,
      metricAlgebraicCurvatureTensorAt (S.family.metric r) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    ∀ x y,
      Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric b) x
        (metricAlgebraicCurvatureTensorAt (S.family.metric b) x)) =
      Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric b) y
        (metricAlgebraicCurvatureTensorAt (S.family.metric b) y)) := by
  let c := (a + b) / 2
  let T := b - c
  have hac : a < c := by dsimp only [c]; linarith
  have hcb : c < b := by dsimp only [c]; linarith
  have hT : 0 < T := sub_pos.mpr hcb
  let U := S.timeShift c
  have hU := isSolutionOn_timeShift hS c
  let rank := fun r x => Module.finrank ℝ (curvatureOperatorImageAt (U.family.metric r) x
    (metricAlgebraicCurvatureTensorAt (U.family.metric r) x))
  have hcar : Icc 0 T ⊆ (D.timeShift c).carrier := by
    intro r hr
    exact hslab ⟨by linarith [hr.1], by dsimp only [T] at hr; linarith [hr.2]⟩
  have hlower : ∀ r ∈ Ioc 0 T, ∀ x,
      ∀ᶠ s in 𝓝[Icc 0 T] r, rank r x ≤ rank s x := by
    intro r hr x
    exact (curvatureOperatorImageAt_finrank_eventually_ge U hU hdim x
      (hcar ⟨hr.1.le, hr.2⟩)).filter_mono (nhdsWithin_mono r hcar)
  have hspread : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ T → ∀ x y,
      rank s x ≤ rank t y := by
    intro s t hs hst ht x y
    apply curvatureOperatorImageAt_finrank_le_at_later_time_on_closed_interval
      U hU hdim (a := a - c) (by linarith) hst
    · intro r hr
      exact hslab ⟨by linarith [hr.1], by dsimp only [T] at ht; linarith [hr.2]⟩
    · intro r hr
      exact hreg ⟨by linarith [hr.1], by dsimp only [T] at ht; linarith [hr.2]⟩
    · intro r hr z
      exact hR (r + c) ⟨by linarith [hr.1], by dsimp only [T] at ht; linarith [hr.2]⟩ z
  intro x y
  have heq := rank_eq_at_positive_time_of_spreading
    hlower hspread (show T ∈ Ioc 0 T from ⟨hT, le_rfl⟩) x y
  let q (r : ℝ) (z : M) := Module.finrank ℝ
    (curvatureOperatorImageAt (S.family.metric r) z
      (metricAlgebraicCurvatureTensorAt (S.family.metric r) z))
  change q (T + c) x = q (T + c) y at heq
  have hTc : T + c = b := sub_add_cancel b c
  simpa only [hTc] using heq

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/ClosedRank.lean ======
