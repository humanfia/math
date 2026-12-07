-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/ChartGramContinuity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/VolumeContinuity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/VolumeGrowth.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/EndpointAntitone.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.Family.Basic
import Submission.DG.Geometry.Metric.Coordinates.ChartGram
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Basic
import Submission.DG.Analysis.Integration.Measure.Family.CompactSupportContinuity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalVolumeVariation
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.EventData

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/ChartGramContinuity.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

theorem tensor0SFamilyContinuousOnSet.continuousOn_chartGram
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : tensor0SFamilyContinuousOnSet 2 J (fun t x => metricTensorField (g t) x))
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun q : ℝ × M => chartGramMatrix (g q.1) α q.2 i j)
      (J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
  let Q := ↥(J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet)
  have hframe (l : Fin 2) : Continuous (fun q : Q =>
      TotalSpace.mk' E q.1.2
        (chartBasisVecFiber (I := I) α (![i, j] l) q.1.2)) :=
    (chartBasisVec_contMDiffOn (I := I) α (![i, j] l)).continuousOn.comp_continuous
      (continuous_snd.comp continuous_subtype_val) (fun q : Q => q.2.2)
  have heval := hg.eval_continuous (P := Q)
    (τ := fun q : Q => q.1.1) (b := fun q : Q => q.1.2)
    (v := fun l (q : Q) => chartBasisVecFiber (I := I) α (![i, j] l) q.1.2)
    (continuous_fst.comp continuous_subtype_val) (fun q : Q => q.2.1)
    (continuous_snd.comp continuous_subtype_val) hframe
  rw [continuousOn_iff_continuous_domRestrict]
  exact heval.congr (fun q => by
    simp only [metricTensorField_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      chartGramMatrix_apply]
    rfl)

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.SolutionOn

open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

omit [SigmaCompactSpace M] in
theorem continuousOn_chartGram (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun q : ℝ × M => chartGramMatrix (S.family.metric q.1) α q.2 i j)
      (D.carrier ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
  hS.smoothMetric.metricTensor_cont.continuousOn_chartGram α i j

end DifferentialGeometry.PDE.RicciFlow.SolutionOn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/ChartGramContinuity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/VolumeContinuity.lean ======
section


noncomputable section

open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {D : RealTimeInterval}

namespace SolutionOn

theorem continuousOn_volume (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) :
    ContinuousOn (fun t => (riemannianVolumeMeasure I M (S.family.metric t) univ).toReal)
      D.carrier := by
  have hi := continuousOn_integral_riemannianVolumeMeasure_of_compact_support
    S.family.metric
    hS.smoothMetric.metricTensor_cont.continuousOn_chartGram
    (fun _ _ => (1 : ℝ)) continuousOn_const isCompact_univ
    (fun _ _ _ hx => (hx (mem_univ _)).elim)
  simpa only [integral_const, smul_eq_mul, mul_one, Measure.real_def] using hi

end SolutionOn

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/VolumeContinuity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/VolumeGrowth.lean ======
section


set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
  (compact_ricciFlow_volumeVariation_on_regular)
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {D : RealTimeInterval}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

namespace SolutionOn

theorem hasDerivAt_volume (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (ht : t ∈ D.regular) :
    HasDerivAt
      (fun s : ℝ => (riemannianVolumeMeasure I M (S.family.metric s) univ).toReal)
      (-(∫ x, S.scalar t x ∂riemannianVolumeMeasure I M (S.family.metric t))) t := by
  have h := compact_ricciFlow_volumeVariation_on_regular S hS
    (fun _ _ => (1 : ℝ)) contMDiffOn_const ht
  simpa only [deriv_const, mul_one, zero_sub, integral_neg, integral_const,
    smul_eq_mul, Measure.real_def] using h

theorem hasDerivAt_exp_mul_volume (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (K : ℝ) {t : ℝ} (ht : t ∈ D.regular) :
    HasDerivAt
      (fun s : ℝ => Real.exp (-K * s) *
        (riemannianVolumeMeasure I M (S.family.metric s) univ).toReal)
      (∫ x, (Real.exp (-K * t) * (-K) - S.scalar t x * Real.exp (-K * t))
        ∂riemannianVolumeMeasure I M (S.family.metric t)) t := by
  have hweight : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1
      (fun s : ℝ => Real.exp (-K * s)) := by
    rw [contMDiff_iff_contDiff]
    exact Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hweight' : HasDerivAt (fun s : ℝ => Real.exp (-K * s))
      (Real.exp (-K * t) * (-K)) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (-K)).exp
  have h := compact_ricciFlow_volumeVariation_on_regular S hS
    (fun s _ => Real.exp (-K * s)) (hweight.comp contMDiff_fst).contMDiffOn ht
  simp only [hweight'.deriv, integral_const, smul_eq_mul, Measure.real_def] at h
  convert h using 1
  funext s
  exact mul_comm _ _

theorem antitoneOn_exp_mul_volume (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (K : ℝ) {J : Set ℝ} (hJ : Convex ℝ J)
    (hregular : J ⊆ D.regular) (hscalar : ∀ t ∈ J, ∀ x : M, -K ≤ S.scalar t x) :
    AntitoneOn
      (fun t : ℝ => Real.exp (-K * t) *
        (riemannianVolumeMeasure I M (S.family.metric t) univ).toReal) J := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos hJ
  · intro t ht
    exact (S.hasDerivAt_exp_mul_volume hS K (hregular ht)).continuousAt.continuousWithinAt
  · intro t ht
    exact (S.hasDerivAt_exp_mul_volume hS K
      (hregular (interior_subset ht))).hasDerivWithinAt
  · intro t ht
    apply integral_nonpos
    intro x
    have hbound := hscalar t (interior_subset ht) x
    have hmul := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (-K * t)).le
    change Real.exp (-K * t) * (-K) - S.scalar t x * Real.exp (-K * t) ≤ 0
    nlinarith

end SolutionOn

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/VolumeGrowth.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/EndpointAntitone.lean ======
section


noncomputable section

open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.PDE.RicciFlow

universe u

variable {P : OrientedThreeStage.{u}} {a b : ℝ}

theorem OrientedThreeStage.ClosedSlab.antitoneOn_exp_mul_volume
    (G : P.ClosedSlab a b) (K : ℝ)
    (hscalar : ∀ t ∈ Icc a b, ∀ x : P.Carrier,
      -K ≤ metricScalarAt (G.flow.base.metric t) x) :
    AntitoneOn
      (fun t : ℝ => Real.exp (-K * t) *
        (riemannianVolumeMeasure (𝓡 3) P.Carrier (G.flow.base.metric t) univ).toReal)
      (Icc a b) := by
  let F : ℝ → ℝ := fun t => Real.exp (-K * t) *
    (riemannianVolumeMeasure (𝓡 3) P.Carrier (G.flow.base.metric t) univ).toReal
  have hcontV := SolutionOn.continuousOn_volume G.flow G.equation
  have hcont : ContinuousOn F (Icc a b) := by
    exact ContinuousOn.mul (Real.continuous_exp.comp_continuousOn
      ((continuous_const.mul continuous_id).continuousOn)) hcontV
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hcont
  · intro t ht
    have hti : t ∈ Ioo a b := by simpa only [interior_Icc] using ht
    have hreg : t ∈ (RealTimeInterval.closed a b G.lt.le).regular :=
      ⟨hti.1, hti.2⟩
    exact (G.flow.hasDerivAt_exp_mul_volume G.equation K hreg).hasDerivWithinAt
  · intro t ht
    have hti : t ∈ Ioo a b := by simpa only [interior_Icc] using ht
    apply integral_nonpos
    intro x
    have hbound := hscalar t (by exact ⟨hti.1.le, hti.2.le⟩) x
    have hmul := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (-K * t)).le
    change Real.exp (-K * t) * (-K) -
      metricScalarAt (G.flow.base.metric t) x * Real.exp (-K * t) ≤ 0
    nlinarith

theorem OrientedThreeStage.ClosedSlab.exp_mul_volume_le_endpoint
    (G : P.ClosedSlab a b) (K : ℝ)
    (hscalar : ∀ t ∈ Icc a b, ∀ x : P.Carrier,
      -K ≤ metricScalarAt (G.flow.base.metric t) x) :
    ∀ t ∈ Icc a b,
      Real.exp (-K * t) *
          (riemannianVolumeMeasure (𝓡 3) P.Carrier (G.flow.base.metric t) univ).toReal ≤
        Real.exp (-K * a) *
          (riemannianVolumeMeasure (𝓡 3) P.Carrier (G.flow.base.metric a) univ).toReal := by
  intro t ht
  exact G.antitoneOn_exp_mul_volume K hscalar ⟨le_rfl, G.lt.le⟩ ⟨ht.1, ht.2⟩ ht.1

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/EndpointAntitone.lean ======
