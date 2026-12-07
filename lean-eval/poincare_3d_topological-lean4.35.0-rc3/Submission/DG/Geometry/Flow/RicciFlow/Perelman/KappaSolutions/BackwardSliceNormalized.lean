-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/ModelChange/PullbackIdentities.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/ModelChange.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardFlowRigidity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardFlowNormalized.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/ShrinkerMassNaturality.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardSliceNormalized.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.ModelChange
import Submission.DG.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.ModelChange
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Compactness.MetricExtension
import Submission.DG.Geometry.Metric.Convergence.Naturality.PullbackCrossConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardFlowDensityRegularity
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.WeakEquation
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.RicciSoliton
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedVolumeRigidity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ShrinkerMassNonflat
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedVolumeNormalization
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.ModelChange
import Submission.DG.Geometry.Curvature.ModelChange
import Submission.DG.Geometry.Operator.ModelChange
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientPullback
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.MetricJetScaling
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedCurvatureOperator
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientAsymptoticReducedVolume
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Norm.ReferenceChange

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/ModelChange/PullbackIdentities.lean ======
section


namespace DifferentialGeometry.SmoothRiemannianMetric

open scoped _root_.Manifold ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem transContinuousLinearEquiv_restrictOpen
    (g : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (U : TopologicalSpace.Opens M) :
    (g.transContinuousLinearEquiv e).restrictOpen U =
      (g.restrictOpen U).transContinuousLinearEquiv e := by
  exact g.restrictOpen_transContinuousLinearEquiv e U

theorem transContinuousLinearEquiv_pullbackMetric
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
    (g : SmoothRiemannianMetric I N) (e : E ≃L[ℝ] F)
    (d : M ≃ₘ⟮I, I⟯ N)
    (dJ : M ≃ₘ⟮I.transContinuousLinearEquiv e, I.transContinuousLinearEquiv e⟯ N)
    (hd : (dJ : M → N) = (d : M → N)) :
    (Diffeomorph.pullbackMetric g d).transContinuousLinearEquiv e =
      Diffeomorph.pullbackMetric (g.transContinuousLinearEquiv e) dJ := by
  let aM := (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e).symm
  let aN := (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I N e).symm
  change Diffeomorph.pullbackMetricCross (Diffeomorph.pullbackMetric g d) aM =
    Diffeomorph.pullbackMetric (Diffeomorph.pullbackMetricCross g aN) dJ
  rw [← Diffeomorph.pullbackMetricCross_eq_pullbackMetric g d,
    ← Diffeomorph.pullbackMetricCross_eq_pullbackMetric
      (Diffeomorph.pullbackMetricCross g aN) dJ,
    Diffeomorph.pullbackMetricCross_trans, Diffeomorph.pullbackMetricCross_trans]
  congr 1
  ext x
  exact (congrFun hd x).symm

end

end DifferentialGeometry.SmoothRiemannianMetric
end
-- ====== end DifferentialGeometry/Geometry/Metric/ModelChange/PullbackIdentities.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/ModelChange.lean ======
section



noncomputable section

universe u uE uF uH

namespace DifferentialGeometry.CheegerGromovCompactness

open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

private theorem metricDerivNormSupOn_model_change
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (e : E ≃L[ℝ] F) (K : Set M) (p : ℕ)
    (gk gInf gRef : SmoothRiemannianMetric I M) :
    metricDerivNormSupOn (I := I.transContinuousLinearEquiv e) K p
        (gk.transContinuousLinearEquiv e) (gInf.transContinuousLinearEquiv e)
        (gRef.transContinuousLinearEquiv e) =
      metricDerivNormSupOn (I := I) K p gk gInf gRef := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : CompleteSpace F := FiniteDimensional.complete ℝ F
  change metricDerivNormSupOn (I := I.transContinuousLinearEquiv e) K p
      (Diffeomorph.pullbackMetricCross gk
        (ContinuousLinearEquiv.toTransContinuousLinearEquiv I M e).symm)
      (Diffeomorph.pullbackMetricCross gInf
        (ContinuousLinearEquiv.toTransContinuousLinearEquiv I M e).symm)
      (Diffeomorph.pullbackMetricCross gRef
        (ContinuousLinearEquiv.toTransContinuousLinearEquiv I M e).symm) = _
  rw [PDE.RicciFlow.Perelman.KappaSolutions.metricDerivNormSupOn_pullbackCross_image]
  change metricDerivNormSupOn (I := I) ((id : M → M) '' K) p gk gInf gRef = _
  rw [Set.image_id]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

theorem canonicalSourceData_derivNormSupOn_transContinuousLinearEquiv
    (Phi : PointedRiemannianConvergenceMaps X P phi) (e : E ≃L[ℝ] F)
    (k : ℕ) (K : Set P.M) (p : ℕ) :
    (CanonicalMetricCompactness.canonicalSourceData
        (Phi.transContinuousLinearEquiv e) k).derivNormSupOn K p =
      (CanonicalMetricCompactness.canonicalSourceData Phi k).derivNormSupOn K p := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : CompleteSpace F := FiniteDimensional.complete ℝ F
  let J := I.transContinuousLinearEquiv e
  let Psi := Phi.transContinuousLinearEquiv e
  let U : TopologicalSpace.Opens P.M := metricSourceOpenSubset Phi k
  let V : TopologicalSpace.Opens (X.obj (phi k)).M := metricTargetOpenSubset Phi k
  let _ : SigmaCompactSpace U := metric_source_domain_sigma_compact Phi k
    (Phi.isSigmaCompact_source k)
  let old : SmoothRiemannianMetric I V := (X.obj (phi k)).metric.restrictOpen V
  let d : U ≃ₘ⟮I, I⟯ V := metricSourceTargetDiffeomorph Phi k
  let d' : U ≃ₘ⟮J, J⟯ V := metricSourceTargetDiffeomorph Psi k
  have hd : (d' : U → V) = d := by
    funext x
    rfl
  change metricDerivNormSupOn (I := J) (Subtype.val ⁻¹' K : Set U) p
      (Diffeomorph.pullbackMetric
        (((X.obj (phi k)).metric.transContinuousLinearEquiv e).restrictOpen V) d')
      ((P.metric.transContinuousLinearEquiv e).restrictOpen U)
      ((P.metric.transContinuousLinearEquiv e).restrictOpen U) =
    metricDerivNormSupOn (I := I) (Subtype.val ⁻¹' K : Set U) p
      (Diffeomorph.pullbackMetric old d)
      (P.metric.restrictOpen U) (P.metric.restrictOpen U)
  rw [SmoothRiemannianMetric.transContinuousLinearEquiv_restrictOpen
      (X.obj (phi k)).metric e V,
    SmoothRiemannianMetric.transContinuousLinearEquiv_restrictOpen P.metric e U,
    ← SmoothRiemannianMetric.transContinuousLinearEquiv_pullbackMetric old e d d' hd]
  exact metricDerivNormSupOn_model_change e (Subtype.val ⁻¹' K : Set U) p _ _ _

theorem MetricConvergenceData.exists_transContinuousLinearEquiv
    (Phi : PointedRiemannianConvergenceMaps X P phi)
    (C : MetricConvergenceData Phi)
    (hcanonical : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Phi k)
    (e : E ≃L[ℝ] F) :
    ∃ C' : MetricConvergenceData (Phi.transContinuousLinearEquiv e),
      (∀ k, C'.domain k = CanonicalMetricCompactness.canonicalSourceData
        (Phi.transContinuousLinearEquiv e) k) ∧
      (∀ k,
        let D := C'.domain k
        letI : TopologicalSpace
          (MetricSourceDomain (Phi.transContinuousLinearEquiv e) k) := D.topology
        letI : ChartedSpace H
          (MetricSourceDomain (Phi.transContinuousLinearEquiv e) k) := D.charted
        letI : IsManifold (I.transContinuousLinearEquiv e) ∞
          (MetricSourceDomain (Phi.transContinuousLinearEquiv e) k) := D.smooth
        D.referenceMetric = D.limitMetric) := by
  let _ : CompleteSpace F := FiniteDimensional.complete ℝ F
  apply exists_metricConvergenceData_canonicalSourceData (Phi.transContinuousLinearEquiv e)
  intro K hK p epsilon hepsilon
  obtain ⟨N, hN⟩ := C.converges K hK p epsilon hepsilon
  refine ⟨N, fun k hk => ?_⟩
  rw [canonicalSourceData_derivNormSupOn_transContinuousLinearEquiv Phi e k K p]
  have h := (hN k hk).2
  rwa [hcanonical k] at h

theorem exists_canonicalMetricConvergenceData_transContinuousLinearEquiv
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {P : PointedRiemannianManifold.{u, uE, uH} I} {phi : ℕ → ℕ}
    {Phi : PointedRiemannianConvergenceMaps X P phi}
    (C : MetricConvergenceData Phi)
    (hC : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Phi k)
    (e : E ≃L[ℝ] F) :
    ∃ C' : MetricConvergenceData (Phi.transContinuousLinearEquiv e),
      (∀ k, C'.domain k = CanonicalMetricCompactness.canonicalSourceData
        (Phi.transContinuousLinearEquiv e) k) ∧
      (∀ k, (C'.domain k).referenceMetric = (C'.domain k).limitMetric) := by
  exact MetricConvergenceData.exists_transContinuousLinearEquiv Phi C hC e

theorem exists_canonicalMetricConvergenceData_of_transContinuousLinearEquiv
    (e : E ≃L[ℝ] F)
    {Phi : PointedRiemannianConvergenceMaps (X.transContinuousLinearEquiv e)
      (P.transContinuousLinearEquiv e) phi}
    (C : MetricConvergenceData Phi)
    (hC : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Phi k) :
    ∃ C' : MetricConvergenceData (Phi.ofTransContinuousLinearEquiv e),
      (∀ k, C'.domain k = CanonicalMetricCompactness.canonicalSourceData
        (Phi.ofTransContinuousLinearEquiv e) k) ∧
      (∀ k, (C'.domain k).referenceMetric = (C'.domain k).limitMetric) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply exists_metricConvergenceData_canonicalSourceData (Phi.ofTransContinuousLinearEquiv e)
  intro K hK p epsilon hepsilon
  obtain ⟨N, hN⟩ := C.converges K hK p epsilon hepsilon
  refine ⟨N, fun k hk => ?_⟩
  have h := (hN k hk).2
  rw [hC k] at h
  have heq := canonicalSourceData_derivNormSupOn_transContinuousLinearEquiv
    (Phi.ofTransContinuousLinearEquiv e) e k K p
  exact heq.symm.trans_lt h


end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/ModelChange.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardFlowRigidity.lean ======
section


noncomputable section
open Set Filter MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped _root_.Manifold ContDiff _root_.Topology NNReal
universe u uH
variable {n : ℕ} {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} [I.Boundaryless]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem backward_flow_limit_perelmanDensity_contMDiffOn
    (F : PointedFlowData.{u, 0, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 < tau n) (q : ℕ → F.M)
    (L : PointedFlowData.{u, 0, uH} (I := I) ancientTimeInterval)
    [PreconnectedSpace L.M]
    {subseq : ℕ → ℕ}
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source n ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (((backwardFlowSequence F tau htau q).term (subseq n)).S.base.metric t).inner
            (Phi.map n x) (mfderiv I I (Phi.map n) x v) (mfderiv I I (Phi.map n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K r (G n t) (L.S.base.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi.map n w.1) (tau (subseq n) * w.2)) ell atTop Q)
    (hLip : ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ≥0,
      ∀ x ∈ riemannianClosedBallOf (L.S.base.metric 0) L.basepoint B,
      ∀ y ∈ riemannianClosedBallOf (L.S.base.metric 0) L.basepoint B,
      ∀ s t : Icc (1 : ℝ) T, |ell (x, s) - ell (y, t)| ≤
        (K : ℝ) * ((riemannianEDistOf (L.S.base.metric 0) x y).toReal + |(s : ℝ) - t|))
    (hescape : Tendsto (tau ∘ subseq) atTop atTop)
    (hconv : ∀ t ∈ Icc (1 - T) (0 : ℝ),
      ∃ C : MetricConvergenceData (Phi.atTime
        (X := backwardFlowSequence F tau htau q) (L := L) t),
      ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData
        (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) t) i)
    (hcomplete : ∀ t ∈ Icc (1 - T) (0 : ℝ), MetricComplete (L.atTime t))
    : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun w : ℝ × L.M => perelmanDensity (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) w.1
        (fun x => ell (x, projIcc 1 T hT.le w.1)) w.2) (Ioo 1 T ×ˢ univ) := by
  intro w hw
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff_source, ModelWithCorners.Boundaryless.range_eq_univ,
    contMDiffWithinAt_univ]
  have hz : (w.1, extChartAt I w.2 w.2) ∈ Ioo 1 T ×ˢ (extChartAt I w.2).target :=
    ⟨hw.1, mem_extChartAt_target (I := I) w.2⟩
  have h := ((backward_flow_limit_perelmanDensity_contDiffOn_in_chart
    F hF p tau htau q L Phi R G hG hmetric hT ell hell hLip hescape hconv hcomplete w.2).contDiffAt
      ((isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) w.2)).mem_nhds hz)).contMDiffAt
  simpa only [Function.comp_def, extChartAt_prod, PartialEquiv.prod_coe_symm,
    extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    extChartAt_coe_symm, Function.id_def, PartialEquiv.prod_coe] using h

theorem backward_flow_limit_perelmanDensity_isHeatPotOn
    (F : PointedFlowData.{u, 0, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 < tau n) (q : ℕ → F.M)
    (L : PointedFlowData.{u, 0, uH} (I := I) ancientTimeInterval)
    [PreconnectedSpace L.M]
    {subseq : ℕ → ℕ}
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source n ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (((backwardFlowSequence F tau htau q).term (subseq n)).S.base.metric t).inner
            (Phi.map n x) (mfderiv I I (Phi.map n) x v) (mfderiv I I (Phi.map n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K r (G n t) (L.S.base.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi.map n w.1) (tau (subseq n) * w.2)) ell atTop Q)
    (hLip : ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ≥0,
      ∀ x ∈ riemannianClosedBallOf (L.S.base.metric 0) L.basepoint B,
      ∀ y ∈ riemannianClosedBallOf (L.S.base.metric 0) L.basepoint B,
      ∀ s t : Icc (1 : ℝ) T, |ell (x, s) - ell (y, t)| ≤
        (K : ℝ) * ((riemannianEDistOf (L.S.base.metric 0) x y).toReal + |(s : ℝ) - t|))
    (hescape : Tendsto (tau ∘ subseq) atTop atTop)
    (hconv : ∀ t ∈ Icc (1 - T) (0 : ℝ),
      ∃ C : MetricConvergenceData (Phi.atTime
        (X := backwardFlowSequence F tau htau q) (L := L) t),
      ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData
        (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) t) i)
    (hcomplete : ∀ t ∈ Icc (1 - T) (0 : ℝ), MetricComplete (L.atTime t))
    : Analysis.Parabolic.IsHeatPotOn
      (RealTimeInterval.openInterval 1 T ((1 + T) / 2) ⟨by linarith, by linarith⟩)
      (reverseFamily (flowG L.S) 1) (fun r x => -L.S.scalar (1 - r) x)
      (fun r => perelmanDensity (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) r
        (fun x => ell (x, projIcc 1 T hT.le r))) := by
  have hu := backward_flow_limit_perelmanDensity_contMDiffOn
    F hF p tau htau q L Phi R G hG hmetric hT ell hell hLip hescape hconv hcomplete
  refine ⟨hu, hu.continuousOn, ?_, ?_⟩
  · intro t ht
    have h := hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (s := (univ : Set L.M)) (fun y _ => ⟨ht, mem_univ y⟩)
    exact contMDiffOn_univ.mp h
  · intro t ht x
    have he := hasDerivAt_of_conjugate_heat_weak_equation L.S L.isSolution 1
      (u := fun r => perelmanDensity (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) r
        (fun x => ell (x, projIcc 1 T hT.le r))) isOpen_Ioo
      (fun r hr => show 1 - r < 0 from sub_neg.mpr hr.1) hu (by
        intro a φ hφ hφc hφs
        exact (backward_flow_limit_perelmanDensity_weak_eq_in_chart
          F hF p tau htau q L Phi R G hG hmetric hT ell hell hLip hescape hconv hcomplete
          a hφ hφc hφs).symm) ht x
    simpa only [neg_mul, sub_eq_add_neg] using he

theorem backward_flow_reducedLength_limit_hamilton_jacobi_eq
    (F : PointedFlowData.{u, 0, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 < tau n) (q : ℕ → F.M)
    (L : PointedFlowData.{u, 0, uH} (I := I) ancientTimeInterval)
    [PreconnectedSpace L.M]
    {subseq : ℕ → ℕ}
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source n ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (((backwardFlowSequence F tau htau q).term (subseq n)).S.base.metric t).inner
            (Phi.map n x) (mfderiv I I (Phi.map n) x v) (mfderiv I I (Phi.map n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K r (G n t) (L.S.base.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi.map n w.1) (tau (subseq n) * w.2)) ell atTop Q)
    (hLip : ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ≥0,
      ∀ x ∈ riemannianClosedBallOf (L.S.base.metric 0) L.basepoint B,
      ∀ y ∈ riemannianClosedBallOf (L.S.base.metric 0) L.basepoint B,
      ∀ s t : Icc (1 : ℝ) T, |ell (x, s) - ell (y, t)| ≤
        (K : ℝ) * ((riemannianEDistOf (L.S.base.metric 0) x y).toReal + |(s : ℝ) - t|))
    (hescape : Tendsto (tau ∘ subseq) atTop atTop)
    (hconv : ∀ t ∈ Icc (1 - T) (0 : ℝ),
      ∃ C : MetricConvergenceData (Phi.atTime
        (X := backwardFlowSequence F tau htau q) (L := L) t),
      ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData
        (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) t) i)
    (hcomplete : ∀ t ∈ Icc (1 - T) (0 : ℝ), MetricComplete (L.atTime t))
    {t : ℝ} (ht : t ∈ Ioo 1 T) (x : L.M) :
    let f := fun r y => ell (y, projIcc 1 T hT.le r)
    2 * deriv (fun r => f r x) t + normGradSqFun (L.S.base.metric (1 - t)) (f t) x -
      L.S.scalar (1 - t) x + f t x / t = 0 := by
  let f := fun r y => ell (y, projIcc 1 T hT.le r)
  let U := fun w : ℝ × EuclideanSpace ℝ (Fin n) => f w.1 ((extChartAt I x).symm w.2)
  let z := extChartAt I x x
  have hz : z ∈ (extChartAt I x).target := mem_extChartAt_target (I := I) x
  have hi : z ∈ interior (extChartAt I x).target :=
    (isOpen_extChartAt_target (I := I) x).interior_eq.symm ▸ hz
  have hU : DifferentiableAt ℝ U (t, z) :=
    ((backward_flow_reducedLength_limit_contDiffOn_in_chart
      F hF p tau htau q L Phi R G hG hmetric hT ell hell hLip hescape hconv hcomplete x).contDiffAt
        ((isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) x)).mem_nhds ⟨ht, hz⟩)).differentiableAt (by simp)
  have htime : deriv (fun r => f r x) t = fderiv ℝ U (t, z) (1, 0) := by
    have h := hU.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
    simpa only [Function.comp_def, id_eq, U, z, extChartAt_to_inv] using h.deriv
  have hpartial (j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
      partialDeriv j (scalarOnE (I := I) x (f t)) z =
        fderiv ℝ U (t, z) (0, chartModelBasis (EuclideanSpace ℝ (Fin n)) j) := by
    have h := Analysis.fderiv_const_prod hU
    change fderiv ℝ (fun y => f t ((extChartAt I x).symm y)) z _ = _
    simpa only [U, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using
      congrArg (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => A (chartModelBasis (EuclideanSpace ℝ (Fin n)) j)) h
  have hgrad := normGradSqFun_eq_chartInvGram_sum (L.S.base.metric (1 - t)) x (f := f t)
    (show x ∈ (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) x).baseSet from
      by
        rw [trivializationAt_baseSet_eq_chartAt_source]
        exact mem_chart_source H x) hi
  dsimp only [z] at hpartial
  simp_rw [hpartial] at hgrad
  have hchart := backward_flow_reducedLength_limit_hamilton_jacobi_eq_in_chart
    F hF p tau htau q L Phi R G hG hmetric hT ell hell hLip hescape hconv hcomplete x
      (z := (t, z)) ⟨ht, hz⟩
  change fderiv ℝ U (t, z) (1, 0) + (1 / 2 : ℝ) *
    ∑ k, ∑ j, chartInvGramOnE (L.S.base.metric (1 - t)) x k j z *
      fderiv ℝ U (t, z) (0, chartModelBasis (EuclideanSpace ℝ (Fin n)) j) *
      fderiv ℝ U (t, z) (0, chartModelBasis (EuclideanSpace ℝ (Fin n)) k) -
    (1 / 2 : ℝ) * metricScalarAt (L.S.base.metric (1 - t)) ((extChartAt I x).symm z) +
    U (t, z) / (2 * t) = 0 at hchart
  simp only [chartInvGramOnE_def, U, z, extChartAt_to_inv] at hchart
  change 2 * deriv (fun r => f r x) t + normGradSqFun (L.S.base.metric (1 - t)) (f t) x -
    metricScalarAt (L.S.base.metric (1 - t)) x + f t x / t = 0
  rw [htime, hgrad]
  have hdiv : f t x / (2 * t) = f t x / t / 2 := by ring
  rw [hdiv] at hchart
  linarith

theorem backward_flow_reducedLength_limit_gradientRicciSoliton_and_hamiltonNormalized
    (F : PointedFlowData.{u, 0, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 < tau n) (q : ℕ → F.M)
    (L : PointedFlowData.{u, 0, uH} (I := I) ancientTimeInterval)
    [PreconnectedSpace L.M]
    {subseq : ℕ → ℕ}
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source n ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (((backwardFlowSequence F tau htau q).term (subseq n)).S.base.metric t).inner
            (Phi.map n x) (mfderiv I I (Phi.map n) x v) (mfderiv I I (Phi.map n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K r (G n t) (L.S.base.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi.map n w.1) (tau (subseq n) * w.2)) ell atTop Q)
    (hLip : ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ≥0,
      ∀ x ∈ riemannianClosedBallOf (L.S.base.metric 0) L.basepoint B,
      ∀ y ∈ riemannianClosedBallOf (L.S.base.metric 0) L.basepoint B,
      ∀ s t : Icc (1 : ℝ) T, |ell (x, s) - ell (y, t)| ≤
        (K : ℝ) * ((riemannianEDistOf (L.S.base.metric 0) x y).toReal + |(s : ℝ) - t|))
    (hescape : Tendsto (tau ∘ subseq) atTop atTop)
    (hconv : ∀ t ∈ Icc (1 - T) (0 : ℝ),
      ∃ C : MetricConvergenceData (Phi.atTime
        (X := backwardFlowSequence F tau htau q) (L := L) t),
      ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData
        (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) t) i)
    (hcomplete : ∀ t ∈ Icc (1 - T) (0 : ℝ), MetricComplete (L.atTime t))
    {t : ℝ} (ht : t ∈ Ioo 1 T) :
    ∃ hf : ContMDiff I 𝓘(ℝ) ∞ (fun x => ell (x, projIcc 1 T hT.le t)),
      Geometry.gradientRicciSoliton (L.S.base.metric (1 - t))
        ⟨(fun x => ell (x, projIcc 1 T hT.le t)), hf⟩ (1 / t) ∧
      Geometry.hamiltonNormalized (L.S.base.metric (1 - t))
        ⟨(fun x => ell (x, projIcc 1 T hT.le t)), hf⟩ (1 / t) := by
  have hu := backward_flow_limit_perelmanDensity_isHeatPotOn
    F hF p tau htau q L Phi R G hG hmetric hT ell hell hLip hescape hconv hcomplete
  apply gradientRicciSoliton_and_hamiltonNormalized_of_conjugate_density_and_hamilton_jacobi
    L.S L.isSolution 1 (fun r x => ell (x, projIcc 1 T hT.le r)) hu ht
    (zero_lt_one.trans ht.1) (show 1 - t < 0 from sub_neg.mpr ht.1)
  intro r hr hrpos x
  have h := backward_flow_reducedLength_limit_hamilton_jacobi_eq
    F hF p tau htau q L Phi R G hG hmetric hT ell hell hLip hescape hconv hcomplete hr x
  simpa only [reverseFamily, flowG, normGradSqFun_def, DifferentialGeometry.Geometry.Connection.gradient_eq_gradFun] using h

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardFlowRigidity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardFlowNormalized.lean ======
section


noncomputable section

open Set Filter MeasureTheory

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped _root_.Manifold ContDiff _root_.Topology NNReal
universe u uH
variable {n : ℕ} {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} [I.Boundaryless]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem backward_flow_reducedLength_limit_normalized_shrinker_and_mass
    (F : PointedFlowData.{u, 0, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 < tau n) (q : ℕ → F.M)
    (L : PointedFlowData.{u, 0, uH} (I := I) ancientTimeInterval)
    [PreconnectedSpace L.M]
    {subseq : ℕ → ℕ}
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source n ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (((backwardFlowSequence F tau htau q).term (subseq n)).S.base.metric t).inner
            (Phi.map n x) (mfderiv I I (Phi.map n) x v) (mfderiv I I (Phi.map n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K r (G n t) (L.S.base.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi.map n w.1) (tau (subseq n) * w.2)) ell atTop Q)
    (hLip : ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ≥0,
      ∀ x ∈ riemannianClosedBallOf (L.S.base.metric 0) L.basepoint B,
      ∀ y ∈ riemannianClosedBallOf (L.S.base.metric 0) L.basepoint B,
      ∀ s t : Icc (1 : ℝ) T, |ell (x, s) - ell (y, t)| ≤
        (K : ℝ) * ((riemannianEDistOf (L.S.base.metric 0) x y).toReal + |(s : ℝ) - t|))
    (hescape : Tendsto (tau ∘ subseq) atTop atTop)
    (hconv : ∀ t ∈ Icc (1 - T) (0 : ℝ),
      ∃ C : MetricConvergenceData (Phi.atTime
        (X := backwardFlowSequence F tau htau q) (L := L) t),
      ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData
        (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) t) i)
    (hcomplete : ∀ t ∈ Icc (1 - T) (0 : ℝ), MetricComplete (L.atTime t))
    {t : ℝ} (ht : t ∈ Ioo 1 T) :
    ∃ hf : ContMDiff I 𝓘(ℝ) ∞ (fun x => ell (x, projIcc 1 T hT.le t)),
      Geometry.normalizedGradientRicciSoliton
        (scaleMetric t⁻¹ (inv_pos.mpr (zero_lt_one.trans ht.1)) (L.S.base.metric (1 - t)))
        ⟨(fun x => ell (x, projIcc 1 T hT.le t)), hf⟩ ∧
      normalizedShrinkerMass
        (scaleMetric t⁻¹ (inv_pos.mpr (zero_lt_one.trans ht.1)) (L.S.base.metric (1 - t)))
        (fun x => ell (x, projIcc 1 T hT.le t)) = asymptoticReducedVolume F.S 0 p := by
  have htpos := zero_lt_one.trans ht.1
  have hs : 1 - t ∈ Icc (1 - T) (0 : ℝ) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨hf, hsol, hham⟩ :=
    backward_flow_reducedLength_limit_gradientRicciSoliton_and_hamiltonNormalized
      F hF p tau htau q L Phi R G hG hmetric hT ell hell hLip hescape hconv hcomplete ht
  refine ⟨hf, ?_, ?_⟩
  · have hc : RiemannianMetricComplete (L.S.base.metric (1 - t)) := ⟨hcomplete (1 - t) hs⟩
    simpa only [one_div] using Geometry.normalizedGradientRicciSoliton_scaleMetric_of_hamiltonNormalized
      hc hsol hham (one_div_pos.mpr htpos)
  · rw [normalizedShrinkerMass_scaleMetric_inv_eq_lintegral_perelmanDensity _ htpos]
    obtain ⟨C, hcanonical⟩ := hconv (1 - t) hs
    apply lintegral_perelmanDensity_eq_asymptoticReducedVolume_of_backward_flow_limit
      F hF p tau htau q htpos (L.atTime (1 - t)) hescape
      (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) (1 - t))
      C hcanonical (hcomplete (1 - t) hs)
    intro x
    let theta : Icc (1 : ℝ) T := ⟨t, ht.1.le, ht.2.le⟩
    have h := (hell {(x, theta)} isCompact_singleton).tendsto_at (x := (x, theta)) (mem_singleton _)
    change Tendsto (fun i => redLength F.S 0 p (Phi.map i x) (tau (subseq i) * t)) atTop
      (𝓝 (ell (x, projIcc 1 T hT.le t)))
    rw [projIcc_of_mem hT.le ⟨ht.1.le, ht.2.le⟩]
    convert h using 1
    rfl

theorem backward_flow_reducedLength_limit_scalar_pos
    (F : PointedFlowData.{u, 0, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 < tau n) (q : ℕ → F.M)
    (L : PointedFlowData.{u, 0, uH} (I := I) ancientTimeInterval)
    [PreconnectedSpace L.M]
    {subseq : ℕ → ℕ}
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source n ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (((backwardFlowSequence F tau htau q).term (subseq n)).S.base.metric t).inner
            (Phi.map n x) (mfderiv I I (Phi.map n) x v) (mfderiv I I (Phi.map n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K r (G n t) (L.S.base.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi.map n w.1) (tau (subseq n) * w.2)) ell atTop Q)
    (hLip : ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ≥0,
      ∀ x ∈ riemannianClosedBallOf (L.S.base.metric 0) L.basepoint B,
      ∀ y ∈ riemannianClosedBallOf (L.S.base.metric 0) L.basepoint B,
      ∀ s t : Icc (1 : ℝ) T, |ell (x, s) - ell (y, t)| ≤
        (K : ℝ) * ((riemannianEDistOf (L.S.base.metric 0) x y).toReal + |(s : ℝ) - t|))
    (hescape : Tendsto (tau ∘ subseq) atTop atTop)
    (hconv : ∀ t ∈ Icc (1 - T) (0 : ℝ),
      ∃ C : MetricConvergenceData (Phi.atTime
        (X := backwardFlowSequence F tau htau q) (L := L) t),
      ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData
        (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) t) i)
    (hcomplete : ∀ t ∈ Icc (1 - T) (0 : ℝ), MetricComplete (L.atTime t))
    {t : ℝ} (ht : t ∈ Ioo 1 T) (x : L.M) :
    0 < metricScalarAt (L.S.base.metric (1 - t)) x := by
  have hmass : asymptoticReducedVolume F.S 0 p ≠ 1 :=
    (ancient_asymptoticReducedVolume_lt_one F hF p).ne
  let _ : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := neZero_finrank_of_isAncientKappaSolution F hF
  let _ : ConnectedSpace L.M := { toNonempty := ⟨L.basepoint⟩ }
  obtain ⟨hf, hsol, heq⟩ := backward_flow_reducedLength_limit_normalized_shrinker_and_mass
    F hF p tau htau q L Phi R G hG hmetric hT ell hell hLip hescape hconv hcomplete ht
  have hs := scalar_pos_of_normalizedShrinkerMass_ne_one hsol (by
    change normalizedShrinkerMass _ (fun x => ell (x, projIcc 1 T hT.le t)) ≠ 1
    rwa [heq]) x
  rw [metricScalarAt_scaleMetric, inv_inv] at hs
  exact (mul_pos_iff.mp hs).resolve_right (fun h => (not_lt_of_ge (zero_lt_one.trans ht.1).le) h.1) |>.2

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardFlowNormalized.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/ShrinkerMassNaturality.lean ======
section


open scoped ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem normalizedShrinkerMass_transContinuousLinearEquiv
    (g : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F) (f : M → ℝ) :
    normalizedShrinkerMass (g.transContinuousLinearEquiv e) f = normalizedShrinkerMass g f := by
  unfold normalizedShrinkerMass
  rw [← e.toLinearEquiv.finrank_eq,
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_transContinuousLinearEquiv]

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/ShrinkerMassNaturality.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardSliceNormalized.lean ======
section


noncomputable section
open Set Filter
namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology
universe u uE uH
section EuclideanModel
variable {n : ℕ} {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} [I.Boundaryless]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

private theorem exists_backward_slice_normalized_shrinker_of_euclidean_model
    (F : PointedFlowData.{u, 0, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i)
    (hescape : Tendsto tau atTop atTop) (q : ℕ → F.M)
    {A : ℝ} (hbase : ∀ i, redLength F.S 0 p (q i) (tau i) ≤ A) :
    ∃ (P : PointedRiemannianManifold.{u, 0, uH} (I := I)) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ (Psi : PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q) P phi)
        (C : MetricConvergenceData Psi),
        (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Psi i) ∧
        (∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric) ∧
        MetricComplete P ∧ ConnectedSpace P.M ∧
        (∀ x : P.M, 0 < metricScalarAt P.metric x) ∧
        (∀ x : P.M, metricAlgebraicCurvatureTensorAt P.metric x ∈
          algebraicCurvatureOperatorNonnegativeCone) ∧
        ∃ f : C^∞⟮I, P.M; ℝ⟯,
          Geometry.normalizedGradientRicciSoliton P.metric f ∧
          normalizedShrinkerMass P.metric f = asymptoticReducedVolume F.S 0 p ∧
          ∀ K : Set P.M, IsCompact K → TendstoUniformlyOn
            (fun i x => redLength F.S 0 p (Psi.map i x) (tau (phi i))) f atTop K := by
  let _ : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := neZero_finrank_of_isAncientKappaSolution F hF
  let sigma := fun i => tau i / 2
  have hsigma (i : ℕ) : 0 < sigma i := half_pos (htau i)
  have hsbase (i : ℕ) : redLength F.S 0 p (q i) (sigma i) ≤
      2 * (1 + Real.sqrt 3) ^ 2 * A := by
    have h := redLength_le_of_backward_time_le F hF p (q i)
      (s := tau i / 2) (hsigma i) (by linarith [htau i]) (hbase i)
    have heq : tau i / (tau i / 2) = 2 := by field_simp [(htau i).ne']
    simpa only [sigma, heq, mul_comm ((1 + Real.sqrt 3) ^ 2) 2] using h
  have hses : Tendsto sigma atTop atTop := hescape.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  obtain ⟨L, phi, hphi, Phi, hconn, hcomp, hconv, R, G, hG, hmetric,
    ell, _hnonneg, _hellbase, hLip, hell⟩ :=
    exists_backward_flow_reducedLength_limit_with_uniform_metric_convergence
      F hF p sigma hsigma q hsbase (T := 3) (by norm_num)
  let _ : ConnectedSpace L.M := hconn
  have hconv' (t : ℝ) (ht : t ∈ Icc (1 - 3) (0 : ℝ)) :=
    (hconv t ht.2).imp (fun C hC => hC.1)
  have hcomp' (t : ℝ) (ht : t ∈ Icc (1 - 3) (0 : ℝ)) := hcomp t ht.2
  have hsescape := hses.comp hphi.tendsto_atTop
  obtain ⟨hf, hsol, hmass⟩ := backward_flow_reducedLength_limit_normalized_shrinker_and_mass
    F hF p sigma hsigma q L Phi R G hG hmetric (by norm_num : (1 : ℝ) < 3)
    ell hell hLip hsescape hconv' hcomp' (t := 2) (by norm_num)
  have hpos := backward_flow_reducedLength_limit_scalar_pos
    F hF p sigma hsigma q L Phi R G hG hmetric (by norm_num : (1 : ℝ) < 3)
    ell hell hLip hsescape hconv' hcomp' (t := 2) (by norm_num)
  let P : PointedRiemannianManifold.{u, 0, uH} (I := I) :=
    { L.atTime (-1) with metric := scaleMetric (2 : ℝ)⁻¹ (by norm_num) (L.S.base.metric (-1)) }
  let Psi : PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q) P phi := {
    partialDiffeomorph := Phi.partialDiffeomorph
    source_exhausts := Phi.source_exhausts
    base_mem := Phi.base_mem
    basepoint_map := Phi.basepoint_map }
  have hmetric' : MetricCInfConvergenceOnCompacts (fun i => G i (-1))
      (L.S.base.metric (-1)) R := by
    intro K hK r epsilon hepsilon
    obtain ⟨N, hN⟩ := hmetric (-1) (-1) (fun _ ht => ht.2.trans (by norm_num)) K hK r epsilon hepsilon
    exact ⟨N, fun i hi => hN i hi (-1) ⟨le_rfl, le_rfl⟩⟩
  let GS := fun i => scaleMetric (2 : ℝ)⁻¹ (by norm_num) (G i (-1))
  have hscaled : MetricCInfConvergenceOnCompacts GS P.metric P.metric :=
    (metricCInfConvOnCompacts_scale_all (2 : ℝ)⁻¹ (by norm_num)
      (fun i => G i (-1)) (L.S.base.metric (-1)) R hmetric').change_reference P.metric
  have hscaledG : ∀ K : Set P.M, IsCompact K → ∀ᶠ i in atTop,
      ∃ U : Set P.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Psi.source i ∧
        ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (GS i).inner x v w = ((backwardSliceSequence F tau htau q).obj (phi i)).metric.inner
            (Psi.map i x) (mfderiv I I (Psi.map i) x v) (mfderiv I I (Psi.map i) x w) := by
    intro K hK
    filter_upwards [hG K hK] with i hi
    obtain ⟨U, hU, hKU, hUsrc, hGi⟩ := hi
    refine ⟨U, hU, hKU, hUsrc, ?_⟩
    intro x hx v w
    change (2 : ℝ)⁻¹ * (G i (-1)).inner x v w = _
    rw [hGi (-1) x hx v w, backwardFlowSequence_metric]
    have htime : sigma (phi i) * ((-1 : ℝ) - 1) = -tau (phi i) := by dsimp [sigma]; ring
    rw [htime]
    change (2 : ℝ)⁻¹ * ((sigma (phi i))⁻¹ *
      (F.S.base.metric (-tau (phi i))).inner (Phi.map i x)
        (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w)) =
      (tau (phi i))⁻¹ * (F.S.base.metric (-tau (phi i))).inner (Phi.map i x)
        (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w)
    dsimp only [sigma]
    field_simp
  obtain ⟨C, hcanonical, href⟩ :=
    exists_canonicalMetricConvergenceData_of_metric_extension Psi GS hscaled hscaledG
  have hcone : ∀ x : P.M, metricAlgebraicCurvatureTensorAt P.metric x ∈
      algebraicCurvatureOperatorNonnegativeCone := by
    apply curvatureOperator_nonnegative_of_canonical_metricCGConvergence C hcanonical
    intro K _hK
    filter_upwards [] with i
    intro y _hy _hysrc
    change metricAlgebraicCurvatureTensorAt
      (scaleMetric (tau (phi i))⁻¹ (inv_pos.mpr (htau _))
        (F.S.base.metric (-tau (phi i)))) (Psi.map i y) ∈ _
    rw [metricAlgebraicCurvatureTensorAt_scaleMetric]
    apply algebraicCurvatureOperatorNonnegativeCone.smul_mem ?_ (inv_pos.mpr (htau _)).le
    apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff _ _).mpr
    intro m c v w
    simpa only [SolutionFamily.rm04, metricRm04StandardAt_apply, metricRm04_apply] using
      hF.nonnegativeCurvatureOperator (-tau (phi i)) (neg_nonpos.mpr (htau _).le)
        (Psi.map i y) m c v w
  have hcomplete : MetricComplete P := by
    have hc : RiemannianMetricComplete (L.S.base.metric (-1)) := ⟨hcomp (-1) (by norm_num)⟩
    exact (hc.of_lower (by norm_num : (0 : ℝ) < 2⁻¹) (fun _ _ => le_rfl)).complete
  refine ⟨P, phi, hphi, Psi, C, hcanonical, href, hcomplete, hconn, ?_, hcone,
    ⟨fun x => ell (x, projIcc 1 3 (by norm_num) 2), hf⟩, ?_, ?_, ?_⟩
  · intro x
    change L.M at x
    change 0 < metricScalarAt (scaleMetric (2 : ℝ)⁻¹ (by norm_num) (L.S.base.metric (-1))) x
    rw [metricScalarAt_scaleMetric, inv_inv]
    exact mul_pos (by norm_num) (by simpa only [show (1 : ℝ) - 2 = -1 by norm_num] using hpos x)
  · change Geometry.normalizedGradientRicciSoliton
      (scaleMetric (2 : ℝ)⁻¹ (by norm_num) (L.S.base.metric (-1)))
      ⟨fun x => ell (x, projIcc 1 3 (by norm_num) 2), hf⟩
    convert hsol using 1
    norm_num
  · change normalizedShrinkerMass
      (scaleMetric (2 : ℝ)⁻¹ (by norm_num) (L.S.base.metric (-1)))
      (fun x => ell (x, projIcc 1 3 (by norm_num) 2)) = _
    convert hmass using 1
    norm_num
  · intro K hK
    let theta : Icc (1 : ℝ) 3 := ⟨2, by norm_num, by norm_num⟩
    have hc : Continuous (fun x : P.M => (x, theta)) := continuous_id.prodMk continuous_const
    have h := (hell ((fun x : P.M => (x, theta)) '' K) (hK.image hc)).comp (fun x : P.M => (x, theta))
    have h' := h.mono (show K ⊆ (fun x : P.M => (x, theta)) ⁻¹'
      ((fun x : P.M => (x, theta)) '' K) from fun x hx => mem_image_of_mem _ hx)
    have hscale (i : ℕ) : sigma (phi i) * (theta : ℝ) = tau (phi i) := by dsimp [sigma, theta]; ring
    change TendstoUniformlyOn
      (fun i x => redLength F.S 0 p (Phi.map i x) (tau (phi i)))
      (fun x => ell (x, projIcc 1 3 (by norm_num) 2)) atTop K
    rw [projIcc_of_mem (by norm_num : (1 : ℝ) ≤ 3) (show (2 : ℝ) ∈ Icc 1 3 by norm_num)]
    dsimp only [P, PointedFlowData.atTime] at h' ⊢
    simpa only [Function.comp_def, hscale, theta] using h'


end EuclideanModel

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem exists_backward_slice_normalized_shrinker_of_reducedLength_bound
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i)
    (hescape : Tendsto tau atTop atTop) (q : ℕ → F.M)
    {A : ℝ} (hbase : ∀ i, redLength F.S 0 p (q i) (tau i) ≤ A) :
    ∃ (P : PointedRiemannianManifold.{u, uE, uH} (I := I)) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ (Psi : PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q) P phi)
        (C : MetricConvergenceData Psi),
        (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Psi i) ∧
        (∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric) ∧
        MetricComplete P ∧ ConnectedSpace P.M ∧
        (∀ x : P.M, 0 < metricScalarAt P.metric x) ∧
        (∀ x : P.M, metricAlgebraicCurvatureTensorAt P.metric x ∈
          algebraicCurvatureOperatorNonnegativeCone) ∧
        ∃ f : C^∞⟮I, P.M; ℝ⟯,
          Geometry.normalizedGradientRicciSoliton P.metric f ∧
          normalizedShrinkerMass P.metric f = asymptoticReducedVolume F.S 0 p ∧
          ∀ K : Set P.M, IsCompact K → TendstoUniformlyOn
            (fun i x => redLength F.S 0 p (Psi.map i x) (tau (phi i))) f atTop K := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  let J := I.transContinuousLinearEquiv e
  let Phi : F.M ≃ₘ⟮I, J⟯ F.M := ContinuousLinearEquiv.toTransContinuousLinearEquiv I F.M e
  let G := F.pullback Phi.symm
  have hG : IsAncientKappaSolution kappa G := F.pullback_isAncientKappaSolution Phi.symm hF
  have hell (x : F.M) (t : ℝ) : redLength G.S 0 p x t = redLength F.S 0 p x t := by
    exact congrArg (fun a => a / (2 * Real.sqrt t)) (lCost_pullback_cross F.S Phi.symm 0 p x t)
  obtain ⟨P, phi, hphi, Psi, C, hcanonical, _href, hcomplete, hconnected,
    hpos, hcone, f, hsol, hmass, hpotential⟩ :=
    exists_backward_slice_normalized_shrinker_of_euclidean_model G hG p tau htau hescape q
      (fun i => (hell (q i) (tau i)).trans_le (hbase i))
  obtain ⟨L, rfl⟩ := PointedRiemannianManifold.transContinuousLinearEquiv_surjective e P
  change PointedRiemannianConvergenceMaps ((backwardSliceSequence F tau htau q).transContinuousLinearEquiv e)
    (L.transContinuousLinearEquiv e) phi at Psi
  obtain ⟨C', hcanonical', href'⟩ :=
    exists_canonicalMetricConvergenceData_of_transContinuousLinearEquiv e C hcanonical
  let Xi : L.M ≃ₘ⟮I, J⟯ L.M := ContinuousLinearEquiv.toTransContinuousLinearEquiv I L.M e
  let f' : C^∞⟮I, L.M; ℝ⟯ := f.comp Xi.toContMDiffMap
  have hcomplete' : RiemannianMetricComplete L.metric := by
    have h := RiemannianMetricComplete.pullbackCross (L.metric.transContinuousLinearEquiv e)
      Xi ⟨hcomplete⟩
    rwa [SmoothRiemannianMetric.pullback_transContinuousLinearEquiv] at h
  have hsol' : Geometry.normalizedGradientRicciSoliton L.metric f' := by
    refine ⟨hcomplete', ?_, ?_⟩
    · have h := Geometry.gradientRicciSoliton_pullbackCross hsol.2.1 Xi
      change Geometry.gradientRicciSoliton
        (Diffeomorph.pullbackMetricCross (L.metric.transContinuousLinearEquiv e) Xi) f' 1 at h
      rwa [SmoothRiemannianMetric.pullback_transContinuousLinearEquiv] at h
    · intro x
      have h := hsol.2.2 x
      change metricScalarAt (L.metric.transContinuousLinearEquiv e) x +
        Geometry.Operator.normGradSqFun (L.metric.transContinuousLinearEquiv e) f' x = f' x at h
      rwa [metricScalarAt_transContinuousLinearEquiv,
        Geometry.Operator.normGradSqFun_transContinuousLinearEquiv L.metric e f' x
          (f'.contMDiff.mdifferentiableAt (by simp))] at h
  refine ⟨L, phi, hphi, Psi.ofTransContinuousLinearEquiv e, C', hcanonical', href',
    hcomplete'.complete, hconnected, ?_, ?_, f', hsol', ?_, ?_⟩
  · intro x
    exact (metricScalarAt_transContinuousLinearEquiv L.metric e x).symm ▸ hpos x
  · intro x
    have hc : metricAlgebraicCurvatureTensorAt
        (Diffeomorph.pullbackMetricCross (L.metric.transContinuousLinearEquiv e) Xi) x ∈
          algebraicCurvatureOperatorNonnegativeCone := by
      apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff _ x).mpr
      intro m c v w
      simp_rw [metricRm04Standard_pullbackCross]
      exact (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
        (L.metric.transContinuousLinearEquiv e) x).mp (hcone x) m c _ _
    rwa [SmoothRiemannianMetric.pullback_transContinuousLinearEquiv] at hc
  · have hv : asymptoticReducedVolume G.S 0 p = asymptoticReducedVolume F.S 0 p := by
      unfold asymptoticReducedVolume
      apply iInf_congr
      intro t
      exact redVolume_transContinuousLinearEquiv F.S e 0 p t
    exact (normalizedShrinkerMass_transContinuousLinearEquiv L.metric e f').symm.trans
      (hmass.trans hv)
  · intro K hK
    apply (hpotential K hK).congr
    exact Filter.Eventually.of_forall fun i x _ => hell (Psi.map i x) (tau (phi i))

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardSliceNormalized.lean ======
