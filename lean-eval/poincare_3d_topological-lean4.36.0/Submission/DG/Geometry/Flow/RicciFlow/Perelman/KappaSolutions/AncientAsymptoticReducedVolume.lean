-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Measure/SandwichConvergence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/TerminalPoleCenters.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedVolume/Scaling.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedVolume/Asymptotic.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientReducedVolumeLowerBound.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AsymptoticShrinkerNormalizationReduction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientGaussianIntegrability.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientReducedDensityContinuity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientReducedVolumeConvergence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientAsymptoticReducedVolume.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RegularPoleCenters
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.BaseTimeSemicontinuity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientCostBaseTime
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientTerminalBounds
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedDensityGaussian
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientCostContinuity
import Submission.DG.Geometry.Comparison.HopfRinow.Proper
import Submission.DG.Geometry.Metric.Distance.Finiteness
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedVolumeNormalization
import Mathlib.Topology.Order.MonotoneConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Measure
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientRescaledVolume
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticShrinkerBlowdown
import Submission.DG.Geometry.Curvature.DimensionOne.Flat
import Submission.DG.Analysis.Integration.Measure.Riemannian.GaussianTail
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Defs
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedVolumeMonotonicity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedDensityMeasurability
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.UpperBound

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/SandwichConvergence.lean ======
section


set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology ENNReal

namespace MeasureTheory

theorem tendsto_lintegral_of_dominated_convergence_of_measure_sandwich
    {X ι : Type*} [MeasurableSpace X] {l : Filter ι} [l.IsCountablyGenerated]
    {μ : Measure X} {ν : ι → Measure X} {c : ι → ℝ≥0∞}
    {F : ι → X → ℝ≥0∞} {f : X → ℝ≥0∞} (bound : X → ℝ≥0∞)
    (hmeas : ∀ᶠ i in l, Measurable (F i))
    (hbound : ∀ᶠ i in l, ∀ᵐ x ∂μ, F i x ≤ bound x)
    (hfin : ∫⁻ x, bound x ∂μ ≠ ∞)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 (f x)))
    (hc : Tendsto c l (𝓝 1))
    (hlower : ∀ᶠ i in l, μ ≤ ν i)
    (hupper : ∀ᶠ i in l, ν i ≤ c i • μ) :
    Tendsto (fun i => ∫⁻ x, F i x ∂ν i) l (𝓝 (∫⁻ x, f x ∂μ)) := by
  have hfixed := tendsto_lintegral_filter_of_dominated_convergence bound hmeas hbound hfin hlim
  have hright : Tendsto (fun i => c i * ∫⁻ x, F i x ∂μ) l (𝓝 (∫⁻ x, f x ∂μ)) := by
    simpa only [one_mul] using
      ENNReal.Tendsto.mul hc (Or.inl one_ne_zero) hfixed (Or.inr ENNReal.one_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hfixed hright
  · filter_upwards [hlower] with i hi
    exact lintegral_mono' hi (fun _ => le_rfl)
  · filter_upwards [hupper] with i hi
    simpa only [lintegral_smul_measure, smul_eq_mul] using
      (lintegral_mono' hi (fun x => le_rfl : ∀ x, F i x ≤ F i x))

end MeasureTheory
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/SandwichConvergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/TerminalPoleCenters.lean ======
section



noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Set
open CanonicalNeighborhood
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff _root_.Manifold _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

private local instance terminalCenterComplete : CompleteSpace E :=
  FiniteDimensional.complete ℝ E
private local instance terminalCenterTopology : TopologicalSpace F.M := F.topology
private local instance terminalCenterCharted : ChartedSpace H F.M := F.charted
private local instance terminalCenterSmooth : IsManifold I ∞ F.M := F.smooth
private local instance terminalCenterC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance terminalCenterT2 : T2Space F.M := F.t2
private local instance terminalCenterSigma : SigmaCompactSpace F.M := F.sigmaCompact

private theorem exists_terminal_redLength_comparison
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) {tau : ℝ} (htau : 0 < tau) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ≤ 0, ∀ q : F.M,
      redLength F.S 0 p q tau ≤ redLength F.S b p q tau + C * (-b) := by
  let _ : ConnectedSpace F.M := hF.connected
  let _ : NeZero (Module.finrank ℝ E) := by
    obtain ⟨t, _, x, hx⟩ := hF.notFlat
    exact ⟨DifferentialGeometry.Tensor0SBundle.finrank_ne_zero_of_normSq0S_ne_zero
      (F.S.base.metric t) x (by norm_num : 0 < 4) _ hx⟩
  obtain ⟨B, hB⟩ := ancientKappa_rmNormSqBounded_finrank F hF
  let K := |B| + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  have hBK : B ≤ K ^ 2 := by
    dsimp only [K]
    nlinarith [le_abs_self B, abs_nonneg B, sq_nonneg (|B|)]
  obtain ⟨C, hC, hscalarTime⟩ :=
    exists_scalar_time_lipschitz_bound_of_complete_ancient_bounded_curvature
      F.S F.isSolution hF.carrier_eq hF.regular_eq hK
      (fun t ht => ⟨hF.complete t ht⟩) (fun t ht x => (hB t ht x).trans hBK)
  have hmetric (x : F.M) (v : TangentSpace I x) :
      AntitoneOn (fun t => (F.S.base.metric t).inner x v v) (Iic 0) := by
    intro s hs t ht hst
    have hRic : ∀ r ∈ Ioo s t, ∀ y : F.M, ∀ w : TangentSpace I y,
        0 ≤ F.S.ricciAt r y (vec2 w w) := by
      intro r hr y w
      apply metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
      apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
        (I := I) (F.S.base.metric r) y).mpr
      intro n c a b
      simpa only [SolutionFamily.rm04, metricRm04StandardAt_apply, metricRm04_apply] using
        hF.nonnegativeCurvatureOperator r (hr.2.le.trans ht) y n c a b
    exact CanonicalNeighborhood.metric_inner_antitoneOn_of_ricci_nonnegative_interior
      F.S F.isSolution (fun _ hr => hr.2.trans ht) (fun _ hr => hr.2.trans_le ht)
      hRic x v ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  obtain ⟨Bscalar, hBscalar⟩ := hF.globalScalarBound
  let A : ℝ := (2 * Real.sqrt tau ^ 3 * C) / (2 * Real.sqrt tau)
  have hden : 0 < 2 * Real.sqrt tau := by positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨A, hA, fun b hb q => ?_⟩
  have hcost := lCost_le_add_of_metric_antitone_of_scalar_time_lipschitz
    F.S F.isSolution hF.carrier_eq hC hmetric hscalarTime
    (fun t ht x => (hBscalar t ht x).1) hb le_rfl htau p q
  have hquot := div_le_div_of_nonneg_right hcost hden.le
  change lCost F.S 0 p q tau / (2 * Real.sqrt tau) ≤
    lCost F.S b p q tau / (2 * Real.sqrt tau) + A * (-b)
  calc
    lCost F.S 0 p q tau / (2 * Real.sqrt tau)
        ≤ (lCost F.S b p q tau +
          2 * Real.sqrt tau ^ 3 * C * (0 - b)) / (2 * Real.sqrt tau) := hquot
    _ = lCost F.S b p q tau / (2 * Real.sqrt tau) + A * (-b) := by
      dsimp only [A]
      ring

private theorem exists_terminal_redLength_lt_half_finrank_add
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) {tau eps : ℝ} (htau : 0 < tau) (heps : 0 < eps) :
    ∃ q : F.M, redLength F.S 0 p q tau < (Module.finrank ℝ E : ℝ) / 2 + eps := by
  obtain ⟨C, hC, hcompare⟩ := exists_terminal_redLength_comparison F hF p htau
  have hC1 : 0 < C + 1 := by linarith
  let b : ℝ := -(eps / (C + 1))
  have hb : b < 0 := by
    dsimp only [b]
    exact neg_lt_zero.mpr (div_pos heps hC1)
  obtain ⟨q, hq⟩ := exists_redLength_le_half_finrank_of_ancient_of_neg F hF p hb htau
  refine ⟨q, ?_⟩
  have herr : C * (-b) < eps := by
    dsimp only [b]
    rw [neg_neg, ← mul_div_assoc]
    exact (div_lt_iff₀ hC1).mpr (by nlinarith)
  exact (hcompare b hb.le q).trans_lt (add_lt_add_of_le_of_lt hq herr)

theorem exists_redLength_minimizer_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) {tau : ℝ} (htau : 0 < tau) :
    ∃ q : F.M, ∀ y : F.M, redLength F.S 0 p q tau ≤ redLength F.S 0 p y tau := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : ConnectedSpace F.M := hF.connected
  let _ : NeZero (Module.finrank ℝ E) := by
    obtain ⟨t, _ht, x, hx⟩ := hF.notFlat
    exact ⟨Tensor0SBundle.finrank_ne_zero_of_normSq0S_ne_zero
      (F.S.base.metric t) x (by decide : 0 < 4) (F.S.base.rm04 t x) hx⟩
  let f : F.M → ℝ := fun q => redLength F.S 0 p q tau
  let R : ℝ := |4 * tau * f p| + 1
  have hcompact := RiemannianMetricComplete.closedEBall_isCompact (I := I)
    (g := F.S.base.metric 0) ⟨hF.complete 0 (by simp [ancientTimeInterval_carrier])⟩ p R
  apply (continuous_redLength_of_ancient F hF p htau).exists_forall_le' p
  filter_upwards [hcompact.compl_mem_cocompact] with q hq
  by_contra hlt
  have hlt' : f q < f p := lt_of_not_ge hlt
  have hlower := ancient_redLength_ge_terminal_distance_sq F hF le_rfl p q htau
  have hsquare : (riemannianEDistOf (F.S.base.metric 0) p q).toReal ^ 2 ≤
      4 * tau * f p := by
    have := (div_le_iff₀ (show 0 < 4 * tau by positivity)).mp hlower
    change _ ≤ f q * (4 * tau) at this
    nlinarith
  have hdist : (riemannianEDistOf (F.S.base.metric 0) p q).toReal ≤ R := by
    dsimp only [R]
    nlinarith [sq_nonneg ((riemannianEDistOf (F.S.base.metric 0) p q).toReal - 1 / 2),
      le_abs_self (4 * tau * f p)]
  apply hq
  change riemannianEDistOf (F.S.base.metric 0) p q ≤ ENNReal.ofReal R
  rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top (F.S.base.metric 0) p q)]
  exact ENNReal.ofReal_le_ofReal hdist

theorem exists_redLength_le_half_finrank_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) {tau : ℝ} (htau : 0 < tau) :
    ∃ q : F.M, redLength F.S 0 p q tau ≤ (Module.finrank ℝ E : ℝ) / 2 := by
  let _ : ConnectedSpace F.M := hF.connected
  let _ : T2Space (TangentBundle I F.M) := F.t2TangentBundle
  let _ : NeZero (Module.finrank ℝ E) := by
    obtain ⟨t, _, x, hx⟩ := hF.notFlat
    exact ⟨Tensor0SBundle.finrank_ne_zero_of_normSq0S_ne_zero
      (F.S.base.metric t) x (by decide : 0 < 4) (F.S.base.rm04 t x) hx⟩
  have hg : RiemannianMetricComplete (I := I) (F.S.base.metric 0) :=
    ⟨hF.complete 0 (by simp only [ancientTimeInterval_carrier, mem_Iic, le_refl])⟩
  let f : F.M → ℝ := fun q => redLength F.S 0 p q tau
  have hf : Continuous f := continuous_redLength_of_ancient F hF p htau
  have hden : 0 < 4 * tau := by positivity
  have hcompact : IsCompact {q : F.M | f q ≤ f p} := by
    refine (hg.closedEBall_isCompact p (Real.sqrt (f p * (4 * tau)))).of_isClosed_subset
      (isClosed_le hf continuous_const) ?_
    intro q hq
    have hlower := ancient_redLength_ge_terminal_distance_sq F hF le_rfl p q htau
    have hsq : (riemannianEDistOf (F.S.base.metric 0) p q).toReal ^ 2 ≤
        f p * (4 * tau) :=
      (div_le_iff₀ hden).mp (hlower.trans hq)
    have hdist := Real.le_sqrt_of_sq_le hsq
    have hfin := riemannianEDistOf_ne_top (F.S.base.metric 0) p q
    change riemannianEDistOf (F.S.base.metric 0) p q ≤
      ENNReal.ofReal (Real.sqrt (f p * (4 * tau)))
    calc
      riemannianEDistOf (F.S.base.metric 0) p q =
          ENNReal.ofReal (riemannianEDistOf (F.S.base.metric 0) p q).toReal :=
        (ENNReal.ofReal_toReal hfin).symm
      _ ≤ ENNReal.ofReal (Real.sqrt (f p * (4 * tau))) :=
        ENNReal.ofReal_le_ofReal hdist
  obtain ⟨q, hq, hmin⟩ := hcompact.exists_isMinOn
    ⟨p, by change f p ≤ f p; exact le_rfl⟩ hf.continuousOn
  have hglobal : ∀ x : F.M, f q ≤ f x := by
    intro x
    by_cases hx : f x ≤ f p
    · exact hmin hx
    · exact hq.trans (lt_of_not_ge hx).le
  refine ⟨q, ?_⟩
  change f q ≤ (Module.finrank ℝ E : ℝ) / 2
  by_contra h
  have heps : 0 < (f q - (Module.finrank ℝ E : ℝ) / 2) / 2 := by linarith
  obtain ⟨x, hx⟩ := exists_terminal_redLength_lt_half_finrank_add F hF p htau heps
  have hqx := hglobal x
  change f x < (Module.finrank ℝ E : ℝ) / 2 +
    (f q - (Module.finrank ℝ E : ℝ) / 2) / 2 at hx
  linarith

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/TerminalPoleCenters.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedVolume/Scaling.lean ======
section


set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open MeasureTheory
open DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem intrinsicReducedVolume_eq_normalizedShrinkerMass
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ) (p : M) {tau : ℝ} (htau : 0 < tau) :
    intrinsicReducedVolume S T p tau =
      normalizedShrinkerMass (scaleMetric tau⁻¹ (inv_pos.mpr htau) (S.base.metric (T - tau)))
        (fun q => redLength S T p q tau) := by
  rw [normalizedShrinkerMass_scaleMetric_inv_eq_lintegral_perelmanDensity _ htau]
  apply lintegral_congr
  intro q
  apply congrArg ENNReal.ofReal
  rw [perelmanDensity, ← Real.exp_log (prefactor_pos (Module.finrank ℝ E) htau),
    log_prefactor (Module.finrank ℝ E) htau, ← Real.exp_add,
    Real.log_mul (show 4 * Real.pi ≠ 0 by positivity) htau.ne']
  congr 1
  dsimp only [redLength]
  ring

theorem intrinsicReducedVolume_eq_lintegral_perelmanDensity_scaled
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ) (p : M)
    {c tau : ℝ} (hc : 0 < c) (htau : 0 < tau) :
    intrinsicReducedVolume S T p (c * tau) =
      ∫⁻ x, ENNReal.ofReal (perelmanDensity (Module.finrank ℝ E) tau
        (fun y => redLength S T p y (c * tau)) x)
        ∂riemannianVolumeMeasure (I := I) (M := M)
          (scaleMetric c⁻¹ (inv_pos.mpr hc) (S.base.metric (T - c * tau))) := by
  let g := scaleMetric (c * tau)⁻¹ (inv_pos.mpr (mul_pos hc htau))
    (S.base.metric (T - c * tau))
  have hg : scaleMetric c⁻¹ (inv_pos.mpr hc) (S.base.metric (T - c * tau)) =
      scaleMetric tau htau g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [g, scaleMetric_inner]
    field_simp
  rw [intrinsicReducedVolume_eq_normalizedShrinkerMass S T p (mul_pos hc htau),
    normalizedShrinkerMass_eq_lintegral_perelmanDensity_one, hg]
  have h := setLIntegral_perelmanDensity_scaleMetric g htau zero_lt_one
    (fun y => redLength S T p y (c * tau)) Set.univ
  simpa only [mul_one, setLIntegral_univ] using h.symm

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedVolume/Scaling.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedVolume/Asymptotic.lean ======
section


set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.PDE.RicciFlow.Perelman
open Filter Set
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff ENNReal _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

def asymptoticReducedVolume (S : SolutionOn (I := I) (M := M) D) (T : ℝ) (p : M) : ℝ≥0∞ :=
  ⨅ tau : Set.Ioi (0 : ℝ), redVolume S T p tau

theorem asymptoticReducedVolume_le_redVolume
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ) (p : M) {tau : ℝ} (htau : 0 < tau) :
    asymptoticReducedVolume S T p ≤ redVolume S T p tau :=
  iInf_le (fun r : Set.Ioi (0 : ℝ) => redVolume S T p r) ⟨tau, htau⟩

theorem redVolume_tendsto_atTop_of_antitone
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ) (p : M)
    (hmono : AntitoneOn (redVolume S T p) (Ioi 0)) :
    Tendsto (redVolume S T p) atTop (𝓝 (asymptoticReducedVolume S T p)) := by
  apply tendsto_comp_val_Ioi_atTop.mp
  exact tendsto_atTop_iInf (fun a b hab => hmono a.property b.property hab)

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedVolume/Asymptotic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientReducedVolumeLowerBound.lean ======
section


set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open CanonicalNeighborhood
open scoped ContDiff ENNReal _root_.Topology
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : T2Space F.M := F.t2
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

theorem exists_pos_le_ancient_reducedVolume
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) :
    ∃ v : ℝ, 0 < v ∧ ∀ (p : F.M) (tau : ℝ), 0 < tau →
      ENNReal.ofReal v ≤ intrinsicReducedVolume F.S 0 p tau := by
  let A : ℝ := (Module.finrank ℝ E : ℝ) / 2
  let L : ℝ := (Real.sqrt A + Real.sqrt 3 / 2) ^ 2
  let K : ℝ := 1 + (Module.finrank ℝ E : ℝ) ^ 2 * (3 * L)
  have hK : 0 < K := by dsimp only [K, L]; positivity
  let r : ℝ := min 1 (1 / Real.sqrt K)
  have hr : 0 < r := lt_min zero_lt_one (one_div_pos.mpr (Real.sqrt_pos.mpr hK))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrK : r ^ 2 * ((Module.finrank ℝ E : ℝ) ^ 2 * (3 * L)) ≤ 1 := by
    have hm : r * Real.sqrt K ≤ 1 :=
      (le_div_iff₀ (Real.sqrt_pos.mpr hK)).mp (min_le_right _ _)
    have hs := (sq_le_sq₀ (mul_nonneg hr.le (Real.sqrt_nonneg K)) zero_le_one).2 hm
    rw [mul_pow, Real.sq_sqrt hK.le, one_pow] at hs
    have hB : (Module.finrank ℝ E : ℝ) ^ 2 * (3 * L) ≤ K := by dsimp only [K]; linarith
    exact (mul_le_mul_of_nonneg_left hB (sq_nonneg r)).trans hs
  let c : ℝ := Real.exp (-L - ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))
  have hc : 0 < c := Real.exp_pos _
  refine ⟨kappa * r ^ Module.finrank ℝ E * c, by positivity [hF.kappa_pos], ?_⟩
  intro p tau htau
  obtain ⟨q, hq⟩ := exists_redLength_le_half_finrank_of_ancient F hF p htau
  let g := scaleMetric tau⁻¹ (inv_pos.mpr htau) (F.S.base.metric (-tau))
  let B : Set F.M := {y | riemannianEDistOf g q y < ENNReal.ofReal r}
  let mu := riemannianVolumeMeasure (I := I) (M := F.M) g
  have hB : MeasurableSet B :=
    (isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist g q)
      continuous_const).measurableSet
  have hvol : ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤ mu B := by
    apply volume_lower_bound_of_rescaled_distance_le F hF p q q htau (D := 0) le_rfl hq
    · simp only [riemannianEDistOf_self, ENNReal.ofReal_zero, le_refl]
    · exact hr
    · exact hr1
    · simpa only [zero_add, mul_one] using hrK
  have hlength : ∀ y ∈ B, redLength F.S 0 p y tau ≤ L := by
    intro y hy
    have hd : riemannianEDistOf g q y ≤ ENNReal.ofReal 1 :=
      hy.le.trans (ENNReal.ofReal_le_ofReal hr1)
    simpa only [mul_one] using redLength_le_of_rescaled_distance_le F hF p q y htau
      zero_le_one hq hd
  have hmass : mu B * ENNReal.ofReal c ≤ normalizedShrinkerMass g (fun y => redLength F.S 0 p y tau) := by
    calc
      _ = ∫⁻ _ in B, ENNReal.ofReal c ∂mu := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in B, ENNReal.ofReal (Real.exp (-redLength F.S 0 p y tau -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))) ∂mu := by
        apply lintegral_mono_ae
        apply ae_restrict_of_forall_mem hB
        intro y hy
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have hl := hlength y hy
        linarith
      _ ≤ normalizedShrinkerMass g (fun y => redLength F.S 0 p y tau) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
  have hscale : intrinsicReducedVolume F.S 0 p tau =
      normalizedShrinkerMass g (fun y => redLength F.S 0 p y tau) := by
    simpa only [zero_sub] using intrinsicReducedVolume_eq_normalizedShrinkerMass F.S 0 p htau
  rw [hscale]
  calc
    ENNReal.ofReal (kappa * r ^ Module.finrank ℝ E * c) =
        (ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E) * ENNReal.ofReal c := by
      rw [ENNReal.ofReal_mul (mul_nonneg hF.kappa_pos.le (pow_nonneg hr.le _)),
        ENNReal.ofReal_mul hF.kappa_pos.le, ENNReal.ofReal_pow hr.le]
    _ ≤ mu B * ENNReal.ofReal c := mul_le_mul_of_nonneg_right hvol (by positivity)
    _ ≤ _ := hmass

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientReducedVolumeLowerBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AsymptoticShrinkerNormalizationReduction.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance reductionSourceTopology : TopologicalSpace F.M := F.topology
local instance reductionSourceCharted : ChartedSpace H F.M := F.charted
local instance reductionSourceSmooth : IsManifold I ∞ F.M := F.smooth
local instance reductionSourceT2 : T2Space F.M := F.t2
local instance reductionSourceSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem ancientReducedVolume_rmNormSq_eq_zero_of_finrank_le_one
    (hE : Module.finrank ℝ E ≤ 1) (t : ℝ) (x : F.M) :
    F.rmNormSq t x = 0 := by
  have hzero : F.S.base.rm04 t x = 0 := by
    simpa only [SolutionFamily.rm04, metricRm04_apply] using
      metricRm04At_eq_zero_of_finrank_le_one (I := I) (M := F.M) (F.S.base.metric t) hE x
  rw [PointedFlowData.rmNormSq, hzero]
  simp only [SolutionOn.family_metric]
  simp [Tensor0SBundle.normSq0S, Tensor0SBundle.inner0S,
    Tensor0SBundle.MetricFiberData.inner]

theorem not_isAncientKappaSolution_of_finrank_le_one
    {kappa : ℝ} (hE : Module.finrank ℝ E ≤ 1) :
    ¬ IsAncientKappaSolution kappa F := by
  intro hF
  obtain ⟨t, _ht, x, hx⟩ := hF.notFlat
  exact hx (ancientReducedVolume_rmNormSq_eq_zero_of_finrank_le_one F hE t x)

theorem two_le_finrank_of_isAncientKappaSolution
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) :
    2 ≤ Module.finrank ℝ E := by
  by_contra h
  exact not_isAncientKappaSolution_of_finrank_le_one F (by omega) hF

theorem neZero_finrank_of_isAncientKappaSolution
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) :
    NeZero (Module.finrank ℝ E) :=
  ⟨by have h := two_le_finrank_of_isAncientKappaSolution F hF; omega⟩

theorem ancient_reducedVolume_antitone_of_finrank_le_one
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (hE : Module.finrank ℝ E ≤ 1) (p : F.M) :
    AntitoneOn (intrinsicReducedVolume F.S 0 p) (Ioi 0) :=
  (not_isAncientKappaSolution_of_finrank_le_one F hE hF).elim

omit [I.Boundaryless] in
theorem ancient_reducedVolume_antitone_of_terminalLimits
    (p : F.M)
    (hregular : ∀ T : ℝ, T < 0 →
      AntitoneOn (intrinsicReducedVolume F.S T p) (Ioi 0))
    (hlower : ∀ tau ∈ Ioi 0,
      intrinsicReducedVolume F.S 0 p tau ≤
        liminf (fun T : ℝ => intrinsicReducedVolume F.S T p tau) (𝓝[<] (0 : ℝ)))
    (hupper : ∀ tau ∈ Ioi 0,
      limsup (fun T : ℝ => intrinsicReducedVolume F.S T p tau) (𝓝[<] (0 : ℝ)) ≤
        intrinsicReducedVolume F.S 0 p tau) :
    AntitoneOn (intrinsicReducedVolume F.S 0 p) (Ioi 0) := by
  intro tau1 h1 tau2 h2 h12
  have hcompare : ∀ᶠ T in 𝓝[<] (0 : ℝ),
      intrinsicReducedVolume F.S T p tau2 ≤ intrinsicReducedVolume F.S T p tau1 := by
    filter_upwards [self_mem_nhdsWithin] with T hT
    exact (hregular T hT) h1 h2 h12
  have hliminf := Filter.liminf_le_liminf hcompare
  have hlimsup := Filter.liminf_le_limsup (f := 𝓝[<] (0 : ℝ))
    (u := fun T : ℝ => intrinsicReducedVolume F.S T p tau1)
  exact (hlower tau2 h2).trans (hliminf.trans (hlimsup.trans (hupper tau1 h1)))

section NormalizedShrinker

variable [NeZero (Module.finrank ℝ E)]

theorem exists_samePole_normalized_asymptotic_shrinker_of_limit_shrinker
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    (hcost : ∀ i, lCost F.S 0 p (q i) (tau i) / (2 * Real.sqrt (tau i)) ≤
      (Module.finrank ℝ E : ℝ) / 2)
    (hcompact : backwardSliceApproximateMetricCompactness F hF tau htau q)
    (hlimit : ∀ (phi : ℕ → ℕ) (L : PointedRiemannianManifold.{u, uE, uH} (I := I)),
      StrictMono phi →
      ∀ (Phi : PointedRiemannianConvergenceMaps (I := I)
        (backwardSliceSequence F tau htau q) L phi)
        (C : MetricConvergenceData (I := I) Phi),
      (∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData (I := I) Phi k) →
      MetricComplete (I := I) L →
      (let _ : TopologicalSpace L.M := L.topology
       let _ : ChartedSpace H L.M := L.charted
       let _ : IsManifold I ∞ L.M := L.smooth
       let _ : T2Space L.M := L.t2
       let _ : SigmaCompactSpace L.M := L.sigmaCompact
       ConnectedSpace L.M →
       (∃ x : L.M, metricScalarAt L.metric x ≠ 0) ∧
       (∀ x : L.M, ∀ (n : ℕ) (c : Fin n → ℝ)
           (v w : Fin n → TangentSpace I x),
         0 ≤ ∑ i, ∑ j,
           c i * c j * metricRm04StandardAt L.metric x (v i) (w i) (w j) (v j)) ∧
       ∃ f : C^∞⟮I, L.M; ℝ⟯,
         gradientRicciSoliton L.metric f 1 ∧
         IsHamiltonNormalizedPotential L.metric f ∧
         Tendsto (fun i => intrinsicReducedVolume F.S 0 p (tau (phi i)))
           atTop (𝓝 (normalizedShrinkerMass L.metric f)))) :
    ∃ (q : ℕ → F.M) (L : PointedRiemannianManifold.{u, uE, uH} (I := I)) (phi : ℕ → ℕ),
      StrictMono phi ∧
      (∀ i, lCost F.S 0 p (q i) (tau i) / (2 * Real.sqrt (tau i)) ≤
        (Module.finrank ℝ E : ℝ) / 2) ∧
      ∃ (Phi : PointedRiemannianConvergenceMaps (I := I)
            (backwardSliceSequence F tau htau q) L phi)
        (C : MetricConvergenceData (I := I) Phi),
        (∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Phi k) ∧
        MetricComplete (I := I) L ∧
        (let _ : TopologicalSpace L.M := L.topology
         let _ : ChartedSpace H L.M := L.charted
         let _ : IsManifold I ∞ L.M := L.smooth
         let _ : T2Space L.M := L.t2
         let _ : SigmaCompactSpace L.M := L.sigmaCompact
         ConnectedSpace L.M ∧
         (∃ x : L.M, metricScalarAt L.metric x ≠ 0) ∧
         (∀ x : L.M, ∀ (n : ℕ) (c : Fin n → ℝ)
             (v w : Fin n → TangentSpace I x),
           0 ≤ ∑ i, ∑ j,
             c i * c j * metricRm04StandardAt L.metric x (v i) (w i) (w j) (v j)) ∧
         ∃ f : C^∞⟮I, L.M; ℝ⟯,
           gradientRicciSoliton L.metric f 1 ∧
           IsHamiltonNormalizedPotential L.metric f ∧
           Tendsto (fun i => intrinsicReducedVolume F.S 0 p (tau (phi i)))
             atTop (𝓝 (normalizedShrinkerMass L.metric f))) := by
  obtain ⟨L, phi, hphi, Phi, C, hdomain, hreference, hcomplete, hconnected⟩ :=
    exists_backward_slice_pointed_limit F hF tau htau q hcompact
  obtain ⟨hnonflat, hnco, hlimit⟩ := hlimit phi L hphi Phi C hdomain hcomplete hconnected
  exact ⟨q, L, phi, hphi, hcost, Phi, C, hdomain, hcomplete,
    hconnected, hnonflat, hnco, hlimit⟩

end NormalizedShrinker

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AsymptoticShrinkerNormalizationReduction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientGaussianIntegrability.lean ======
section


noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Analysis.Measure
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open CanonicalNeighborhood

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance terminalFiniteTopology : TopologicalSpace F.M := F.topology
local instance terminalFiniteCharted : ChartedSpace H F.M := F.charted
local instance terminalFiniteSmooth : IsManifold I ∞ F.M := F.smooth
local instance terminalFiniteT2 : T2Space F.M := F.t2
local instance terminalFiniteSigma : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

theorem ancient_lintegral_terminal_gaussian_ne_top
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    {s decay A : ℝ} (hs : s ≤ 0) (hdecay : 0 < decay) (hA : 0 ≤ A) :
    (∫⁻ q, ENNReal.ofReal (A * Real.exp
      (-decay * (riemannianEDistOf (I := I) (F.S.base.metric 0) p q).toReal ^ 2))
      ∂riemannianVolumeMeasure (I := I) (M := F.M) (F.S.base.metric s)) ≠ (⊤ : ENNReal) := by
  let : ConnectedSpace F.M := hF.connected
  let : TopologicalSpace.MetrizableSpace F.M := Manifold.metrizableSpace I F.M
  let : PseudoMetricSpace F.M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric F.M
  have hdim' : Module.finrank ℝ E ≠ 0 := by
    intro hzero
    obtain ⟨t, ht, x, hx⟩ := hF.notFlat
    have hb := ancientKappa_rmNormLeScalar_finrank F hF t ht x
    rw [hzero, Nat.cast_zero] at hb
    norm_num at hb
    have hn : 0 ≤ F.rmNormSq (I := I) t x := by
      simpa only [PointedFlowData.rmNormSq, SolutionOn.family] using
        DifferentialGeometry.Tensor0SBundle.normSq0S_nonneg
          (I := I) (F.S.base.metric t) x 4 (F.S.base.rm04 t x)
    have hz : Real.sqrt (F.rmNormSq (I := I) t x) = 0 :=
      le_antisymm hb (Real.sqrt_nonneg _)
    exact hx ((Real.sqrt_eq_zero hn).mp hz)
  let : NeZero (Module.finrank ℝ E) := ⟨hdim'⟩
  obtain ⟨K, hK, hvol⟩ := exists_ancientKappa_volumeMeasure_le_exp F hF
  have hmeasure := hvol s 0 hs le_rfl
  let f : F.M → ENNReal := fun q => ENNReal.ofReal (A * Real.exp
    (-decay * (riemannianEDistOf (I := I) (F.S.base.metric 0) p q).toReal ^ 2))
  have hmono := MeasureTheory.lintegral_mono' hmeasure (le_refl f)
  rw [MeasureTheory.lintegral_smul_measure] at hmono
  have hcomplete : RiemannianMetricComplete (I := I) (F.S.base.metric 0) :=
    ⟨hF.complete 0 (by simp [ancientTimeInterval_carrier])⟩
  have hRic : RicciBoundedBelow (I := I) (F.S.base.metric 0) 0 := by
    intro x v
    rw [zero_mul, ← metricRicciAt_apply_eq_ricciTensor]
    apply metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
    apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      (F.S.base.metric 0) x).mpr
    intro n c a b
    simpa only [SolutionFamily.rm04, metricRm04StandardAt_apply, metricRm04_apply] using
      hF.nonnegativeCurvatureOperator 0 (by simp [ancientTimeInterval_carrier]) x n c a b
  have hgauss := lintegral_gaussian_riemannianEDistOf_le
    (F.S.base.metric 0) hcomplete p hdecay hRic 0
  have hgauss' : (∫⁻ q, ENNReal.ofReal (Real.exp
      (-decay * (riemannianEDistOf (I := I) (F.S.base.metric 0) p q).toReal ^ 2))
      ∂riemannianVolumeMeasure (I := I) (M := F.M) (F.S.base.metric 0)) ≤
      (((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ *
        ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹)) * gaussianTail
          (Module.finrank ℝ E) decay 0) := by
    have htailset : {q : F.M | (0 : ℝ) ≤
        (riemannianEDistOf (I := I) (F.S.base.metric 0) p q).toReal} = Set.univ := by
      ext q
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact ENNReal.toReal_nonneg
    rw [← MeasureTheory.setLIntegral_univ, ← htailset]
    simpa only [Nat.cast_zero] using hgauss
  have hAint : (∫⁻ q, f q ∂riemannianVolumeMeasure (I := I) (M := F.M)
      (F.S.base.metric 0)) ≤ ENNReal.ofReal A *
      ((((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ *
        ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹)) * gaussianTail
          (Module.finrank ℝ E) decay 0)) := by
    have hf : (fun q => f q) = (fun q => ENNReal.ofReal A * ENNReal.ofReal
        (Real.exp (-decay * (riemannianEDistOf (I := I) (F.S.base.metric 0) p q).toReal ^ 2))) := by
      funext q
      dsimp only [f]
      rw [ENNReal.ofReal_mul hA]
    rw [hf]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_of_nonneg_left hgauss' (by positivity)
  have htail : gaussianTail (Module.finrank ℝ E) decay 0 ≠ (⊤ : ENNReal) := by
    dsimp [gaussianTail]
    exact (summable_gaussianShell (Module.finrank ℝ E) hdecay).tsum_ofReal_ne_top
  have hfinite : ENNReal.ofReal A *
      (((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ *
        ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹)) * gaussianTail
          (Module.finrank ℝ E) decay 0 ) ≠ (⊤ : ENNReal) := by
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (measure_ne_top (volume.toSphere) univ) ENNReal.ofReal_ne_top) htail
  have hc : ENNReal.ofReal (Real.sqrt (Real.exp (2 * K * (0 - s)) ^ Module.finrank ℝ E)) ≠ (⊤ : ENNReal) := ENNReal.ofReal_ne_top
  have hfinite' := ENNReal.mul_ne_top hc hfinite
  apply ne_top_of_le_ne_top hfinite'
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt (Real.exp (2 * K * (0 - s)) ^ Module.finrank ℝ E)) •
        (∫⁻ q, f q ∂riemannianVolumeMeasure (I := I) (M := F.M) (F.S.base.metric 0)) := hmono
    _ ≤ ENNReal.ofReal (Real.sqrt (Real.exp (2 * K * (0 - s)) ^ Module.finrank ℝ E)) •
        (ENNReal.ofReal A *
          (((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ *
            ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹)) * gaussianTail
              (Module.finrank ℝ E) decay 0)) := by
      exact smul_le_smul_left _ hAint
    _ = _ := by simp only [smul_eq_mul]


end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientGaussianIntegrability.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientReducedDensityContinuity.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Set Filter
open CanonicalNeighborhood
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff _root_.Manifold _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

private local instance terminalCostTopology : TopologicalSpace F.M := F.topology
private local instance terminalCostCharted : ChartedSpace H F.M := F.charted
private local instance terminalCostSmooth : IsManifold I ∞ F.M := F.smooth
private local instance terminalCostC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance terminalCostT2 : T2Space F.M := F.t2
private local instance terminalCostSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem ancient_lCost_lowerSemicontinuousWithinAt_terminal
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {tau : ℝ} (htau : 0 < tau) (p q : F.M) :
    LowerSemicontinuousWithinAt (fun T => lCost F.S T p q tau) (Iic 0) 0 := by
  obtain ⟨C, _hC, hbound⟩ := exists_lCost_base_time_bound_of_ancient F hF
  intro A hA
  have hcont : Continuous (fun R : ℝ =>
      lCost F.S 0 p q tau - 2 * Real.sqrt tau ^ 3 * C * (0 - R)) := by fun_prop
  have hevent : ∀ᶠ R in nhdsWithin 0 (Iic 0),
      A < lCost F.S 0 p q tau - 2 * Real.sqrt tau ^ 3 * C * (0 - R) :=
    (hcont.continuousAt.eventually (Ioi_mem_nhds (by simpa using hA))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hevent] with R hR hRA
  have hle := hbound hR le_rfl htau p q
  linarith

theorem ancient_lCost_continuousWithinAt_terminal
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {tau : ℝ} (htau : 0 < tau) (p q : F.M) :
    ContinuousWithinAt (fun T => lCost F.S T p q tau) (Iic 0) 0 := by
  let _ : ConnectedSpace F.M := hF.connected
  obtain ⟨B, hB⟩ := hF.globalScalarBound
  refine continuousWithinAt_iff_lower_upperSemicontinuousWithinAt.mpr ⟨?_, ?_⟩
  · exact ancient_lCost_lowerSemicontinuousWithinAt_terminal F hF htau p q
  · exact lCost_upperSemicontinuousWithinAt_of_scalar_nonneg F.S F.isSolution
      (fun {_ _} hb hab => hab.trans hb) (fun t ht x => (hB t ht x).1)
      (T := 0) (by simp only [ancientTimeInterval_carrier, mem_Iic, le_refl]) htau p q

theorem ancient_redDensity_continuousWithinAt_terminal
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {tau : ℝ} (htau : 0 < tau) (p q : F.M) :
    ContinuousWithinAt (fun T => redDensity F.S T p q tau) (Iic 0) 0 := by
  have hcost := ancient_lCost_continuousWithinAt_terminal F hF htau p q
  have harg := (((hcost.div_const (2 * Real.sqrt tau)).neg.sub_const
    ((Module.finrank ℝ E : ℝ) / 2 * Real.log tau)).sub_const
    ((Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi)))
  change ContinuousWithinAt (fun T => Real.exp
    (-(lCost F.S T p q tau / (2 * Real.sqrt tau)) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log tau -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))) (Iic 0) 0
  exact Real.continuous_exp.continuousAt.comp_continuousWithinAt harg

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientReducedDensityContinuity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientReducedVolumeConvergence.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Filter Set MeasureTheory
open CanonicalNeighborhood
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped ContDiff _root_.Manifold _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

private local instance terminalVolumeLimitTopology : TopologicalSpace F.M := F.topology
private local instance terminalVolumeLimitCharted : ChartedSpace H F.M := F.charted
private local instance terminalVolumeLimitSmooth : IsManifold I ∞ F.M := F.smooth
private local instance terminalVolumeLimitT2 : T2Space F.M := F.t2
private local instance terminalVolumeLimitSigma : SigmaCompactSpace F.M := F.sigmaCompact
private local instance terminalVolumeLimitMeasurable : MeasurableSpace F.M := borel F.M
private local instance terminalVolumeLimitBorel : BorelSpace F.M := ⟨rfl⟩

theorem ancient_reducedVolume_tendsto_terminal
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {tau : ℝ} (htau : 0 < tau) (p : F.M) :
    Tendsto (fun T : ℝ => intrinsicReducedVolume F.S T p tau) (𝓝[<] (0 : ℝ))
      (𝓝 (intrinsicReducedVolume F.S 0 p tau)) := by
  let mu : Measure F.M := riemannianVolumeMeasure (I := I) (M := F.M)
    (F.S.base.metric (0 - tau))
  let nu : ℝ → Measure F.M := fun T => riemannianVolumeMeasure (I := I) (M := F.M)
    (F.S.base.metric (T - tau))
  let density : ℝ → F.M → ℝ≥0∞ := fun T q => ENNReal.ofReal (redDensity F.S T p q tau)
  let A : ℝ := Real.exp (-((Module.finrank ℝ E : ℝ) / 2) * Real.log tau -
    ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))
  let bound : F.M → ℝ≥0∞ := fun q => ENNReal.ofReal (A * Real.exp
    (-(1 / (4 * tau)) * (riemannianEDistOf (I := I) (F.S.base.metric 0) p q).toReal ^ 2))
  obtain ⟨K, hK, hvol⟩ := exists_ancientKappa_volumeMeasure_le_exp F hF
  let c : ℝ → ℝ≥0∞ := fun T =>
    ENNReal.ofReal (Real.sqrt (Real.exp (2 * K * (0 - T)) ^ Module.finrank ℝ E))
  have hmeas : ∀ᶠ T in 𝓝[<] (0 : ℝ), Measurable (density T) := by
    filter_upwards [self_mem_nhdsWithin] with T hT
    exact ENNReal.measurable_ofReal.comp
      (ancient_measurable_redDensity F hF hT.le htau p)
  have hbound : ∀ᶠ T in 𝓝[<] (0 : ℝ), ∀ᵐ q ∂mu, density T q ≤ bound q := by
    filter_upwards [self_mem_nhdsWithin] with T hT
    exact ae_of_all _ (fun q => ENNReal.ofReal_le_ofReal
      (ancient_redDensity_le_terminal_gaussian F hF hT.le p q htau))
  have hfin : ∫⁻ q, bound q ∂mu ≠ (⊤ : ℝ≥0∞) :=
    ancient_lintegral_terminal_gaussian_ne_top F hF p (by linarith : 0 - tau ≤ 0)
      (by positivity : 0 < 1 / (4 * tau)) (Real.exp_pos _).le
  have hpoint : ∀ᵐ q ∂mu,
      Tendsto (fun T => density T q) (𝓝[<] (0 : ℝ)) (𝓝 (density 0 q)) := by
    exact ae_of_all _ (fun q => ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((ancient_redDensity_continuousWithinAt_terminal F hF htau p q).mono
        Iio_subset_Iic_self))
  have hc : Tendsto c (𝓝[<] (0 : ℝ)) (𝓝 1) := by
    have hcont : Continuous c := by
      exact ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.comp
        ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_id))).pow _))
    have hzero : c 0 = 1 := by simp only [c, sub_self, mul_zero, Real.exp_zero,
      one_pow, Real.sqrt_one, ENNReal.ofReal_one]
    rw [← hzero]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlower : ∀ᶠ T in 𝓝[<] (0 : ℝ), mu ≤ nu T := by
    filter_upwards [self_mem_nhdsWithin] with T hT
    exact ancient_volumeMeasure_le_of_time_le F hF (sub_le_sub_right hT.le tau)
      (by linarith : 0 - tau ≤ 0)
  have hupper : ∀ᶠ T in 𝓝[<] (0 : ℝ), nu T ≤ c T • mu := by
    filter_upwards [self_mem_nhdsWithin] with T hT
    have h := hvol (T - tau) (0 - tau) (sub_le_sub_right hT.le tau)
      (by linarith : 0 - tau ≤ 0)
    have hdiff : 0 - tau - (T - tau) = 0 - T := by ring
    simpa only [hdiff] using h
  exact tendsto_lintegral_of_dominated_convergence_of_measure_sandwich bound
    hmeas hbound hfin hpoint hc hlower hupper

theorem ancient_reducedVolume_upperSemicontinuousWithinAt_terminal
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {tau : ℝ} (htau : 0 < tau) (p : F.M) :
    UpperSemicontinuousWithinAt (fun T => intrinsicReducedVolume F.S T p tau) (Iio 0) 0 := by
  have hcont : ContinuousWithinAt (fun T => intrinsicReducedVolume F.S T p tau) (Iio 0) 0 :=
    ancient_reducedVolume_tendsto_terminal F hF htau p
  exact hcont.upperSemicontinuousWithinAt


theorem ancient_reducedVolume_antitone
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M) :
    AntitoneOn (intrinsicReducedVolume F.S 0 p) (Ioi 0) := by
  have hdim : Module.finrank ℝ E ≠ 0 := by
    intro hzero
    obtain ⟨t, ht, x, hx⟩ := hF.notFlat
    have hb := ancientKappa_rmNormLeScalar_finrank F hF t ht x
    rw [hzero, Nat.cast_zero] at hb
    norm_num at hb
    have hn : 0 ≤ F.rmNormSq (I := I) t x := by
      simpa only [PointedFlowData.rmNormSq, SolutionOn.family] using
        DifferentialGeometry.Tensor0SBundle.normSq0S_nonneg
          (I := I) (F.S.base.metric t) x 4 (F.S.base.rm04 t x)
    have hz : Real.sqrt (F.rmNormSq (I := I) t x) = 0 :=
      le_antisymm hb (Real.sqrt_nonneg _)
    exact hx ((Real.sqrt_eq_zero hn).mp hz)
  let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  intro tau₁ h₁ tau₂ h₂ h₁₂
  apply le_of_tendsto_of_tendsto
    (ancient_reducedVolume_tendsto_terminal F hF h₂ p)
    (ancient_reducedVolume_tendsto_terminal F hF h₁ p)
  filter_upwards [self_mem_nhdsWithin] with T hT
  exact (ancient_reducedVolume_antitone_of_regular_base F hF p
    (T := T) hT) h₁ h₂ h₁₂


end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientReducedVolumeConvergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientAsymptoticReducedVolume.lean ======
section


set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped ContDiff _root_.Topology
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : T2Space F.M := F.t2
private local instance : SigmaCompactSpace F.M := F.sigmaCompact

private theorem ancient_reducedVolume_le_one_of_regular_base
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {T : ℝ} (hT : T < 0) (p : F.M) {tau : ℝ} (htau : 0 < tau) :
    intrinsicReducedVolume F.S T p tau ≤ 1 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : ConnectedSpace F.M := hF.connected
  let _ : NeZero (Module.finrank ℝ E) := neZero_finrank_of_isAncientKappaSolution F hF
  have hcomplete : RiemannianMetricComplete (I := I) (F.S.base.metric T) :=
    ⟨hF.complete T hT.le⟩
  apply Perelman.redVolume_le_one_of_rm F.S F.isSolution T hcomplete p
    (fun sigma _ hreg => ancientKappa_regularSlabBound_finrank F hF (T - sigma) T hreg) htau
  exact fun t ht => ht.2.trans_lt hT

theorem ancient_reducedVolume_le_one
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {T : ℝ} (hT : T ≤ 0) (p : F.M) {tau : ℝ} (htau : 0 < tau) :
    intrinsicReducedVolume F.S T p tau ≤ 1 := by
  rcases hT.lt_or_eq with hT | rfl
  · exact ancient_reducedVolume_le_one_of_regular_base F hF hT p htau
  · let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    apply le_of_tendsto (ancient_reducedVolume_tendsto_terminal F hF htau p)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ancient_reducedVolume_le_one_of_regular_base F hF ht p htau

theorem ancient_reducedVolume_tendsto_atTop
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M) :
    Tendsto (intrinsicReducedVolume F.S 0 p) atTop
      (𝓝 (asymptoticReducedVolume F.S 0 p)) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact redVolume_tendsto_atTop_of_antitone F.S 0 p (ancient_reducedVolume_antitone F hF p)

theorem ancient_reducedVolume_tendsto_rescaled
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    {α : Type*} {l : Filter α} {tau : α → ℝ} (hescape : Tendsto tau l atTop)
    {theta : ℝ} (htheta : 0 < theta) :
    Tendsto (fun i => intrinsicReducedVolume F.S 0 p (tau i * theta)) l
      (𝓝 (asymptoticReducedVolume F.S 0 p)) :=
  (ancient_reducedVolume_tendsto_atTop F hF p).comp (hescape.atTop_mul_const htheta)

theorem ancient_asymptoticReducedVolume_le_one
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M) :
    asymptoticReducedVolume F.S 0 p ≤ 1 :=
  (asymptoticReducedVolume_le_redVolume F.S 0 p one_pos).trans
    (ancient_reducedVolume_le_one F hF le_rfl p one_pos)

theorem ancient_asymptoticReducedVolume_pos
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M) :
    0 < asymptoticReducedVolume F.S 0 p := by
  obtain ⟨v, hv, hbound⟩ := exists_pos_le_ancient_reducedVolume F hF
  exact (ENNReal.ofReal_pos.mpr hv).trans_le
    (le_iInf fun tau : Set.Ioi (0 : ℝ) => hbound p tau tau.property)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientAsymptoticReducedVolume.lean ======
