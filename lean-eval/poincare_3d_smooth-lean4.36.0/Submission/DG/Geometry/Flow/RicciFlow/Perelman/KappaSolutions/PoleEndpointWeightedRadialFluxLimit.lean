-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Integral/WeightedFluxLimit.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/Open/HalfLineGramContinuity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientUniformTimeRatio.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointWeightedDensityConvergence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointSelectedWeightedDensityConvergence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointUniformWeightedDensityLimit.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointIntegratedRadialCutoffFlux.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointRadialCutoffFluxIntegrable.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointRadialCutoffTimeIntegral.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointWeightedRadialFluxLimit.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineExistence
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Limits.Regularity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedLengthTimeRatio
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Fields.MeasureConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientWeightedClosedBallDensityTail
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointDensityTails
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointDensityMeasure
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TensorNormFinrankNeZero
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientCostContinuity
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointDensityConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointRadialCutoffFlux
import Submission.DG.Analysis.Integration.Measure.Riemannian.GradientFlux
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Submission.DG.Geometry.Metric.Distance.RadialCutoff

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/WeightedFluxLimit.lean ======
section



noncomputable section

namespace MeasureTheory

open Filter Set
open scoped Topology

variable {T : Type*} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]

theorem integrable_mul_and_abs_integral_le_of_ae_abs_le
    {f eta : T → ℝ} (hf : Integrable f μ) (heta : AEStronglyMeasurable eta μ)
    {C K : ℝ}
    (hfbound : ∀ᵐ t ∂μ, |f t| ≤ C) (hetabound : ∀ᵐ t ∂μ, |eta t| ≤ K) :
    Integrable (fun t => eta t * f t) μ ∧
      |∫ t, eta t * f t ∂μ| ≤ K * C * μ.real univ := by
  have hetaNorm : ∀ᵐ t ∂μ, ‖eta t‖ ≤ K := by
    simpa only [Real.norm_eq_abs] using hetabound
  have hnorm : ∀ᵐ t ∂μ, ‖eta t * f t‖ ≤ K * C := by
    filter_upwards [hfbound, hetabound] with t ht hetaT
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hetaT ht (abs_nonneg _) ((abs_nonneg _).trans hetaT)
  exact ⟨hf.bdd_mul heta hetaNorm,
    by simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hnorm⟩

theorem tendsto_integral_mul_of_uniform_abs_bound_div
    {F : ℝ → T → ℝ} (hF : ∀ r : ℝ, 0 < r → Integrable (F r) μ)
    {C : ℝ} (hbound : ∀ r : ℝ, 0 < r → ∀ᵐ t ∂μ, |F r t| ≤ C / r)
    {eta : T → ℝ} (heta : AEStronglyMeasurable eta μ)
    {K : ℝ} (hetabound : ∀ᵐ t ∂μ, |eta t| ≤ K)
    {ι : Type*} {l : Filter ι} {R : ι → ℝ} (hR : Tendsto R l atTop) :
    Tendsto (fun i => ∫ t, eta t * F (R i) t ∂μ) l (𝓝 0) := by
  have hlarge : ∀ᶠ i in l, 0 < R i := hR.eventually (eventually_gt_atTop 0)
  have hb : ∀ᶠ i in l,
      ‖∫ t, eta t * F (R i) t ∂μ‖ ≤ K * (C / R i) * μ.real univ := by
    filter_upwards [hlarge] with i hi
    simpa only [Real.norm_eq_abs] using
      (integrable_mul_and_abs_integral_le_of_ae_abs_le
        (hF (R i) hi) heta (hbound (R i) hi) hetabound).2
  apply squeeze_zero_norm' hb
  have hz := ((hR.const_div_atTop C).const_mul K).mul_const (μ.real univ)
  simpa only [mul_zero, zero_mul] using hz

end MeasureTheory
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/WeightedFluxLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/Open/HalfLineGramContinuity.lean ======
section


noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Bundle Filter Set
open DifferentialGeometry.Tensor.Coordinates
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedFlowSeq (I := I)} {P : PointedRiemannianManifold (I := I)}
  {phi : ℕ → ℕ}

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

namespace HalfLineMetricConvergenceData

theorem continuousOn_chartGramMatrix
    (Phi : PointedCGHMaps X P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi} {htgt : TargetIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt)
    (hcarrier : Iic (0 : ℝ) ⊆ X.D.carrier)
    (alpha : P.M) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun z : ℝ × P.M => chartGramMatrix (co.gInf z.1) alpha z.2 i j)
      (Iic (0 : ℝ) ×ˢ (chartAt H alpha).source) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace P.M := ChartedSpace.locallyCompactSpace H P.M
  apply continuousOn_of_locally_continuousOn
  intro z hz
  obtain ⟨n, hn⟩ := exists_nat_gt (-z.1)
  have hlow : -(n : ℝ) < z.1 := by linarith
  have htime : z.1 < 1 := lt_of_le_of_lt hz.1 zero_lt_one
  refine ⟨Ioo (-(n : ℝ)) 1 ×ˢ (univ : Set P.M),
    isOpen_Ioo.prod isOpen_univ, ⟨⟨hlow, htime⟩, mem_univ _⟩, ?_⟩
  have hwin : Icc (-(n : ℝ)) 0 ⊆ X.D.carrier := fun _ ht => hcarrier ht.2
  have hgram : ContinuousOn
      (fun q : ℝ × P.M => chartGramMatrix (co.gInf q.1) alpha q.2 i j)
      (Icc (-(n : ℝ)) 0 ×ˢ (trivializationAt E (TangentSpace I) alpha).baseSet) := by
    refine chartGramLim_contOn (I := I)
      (fun k t => gSeqExt Phi R bf hsrc htgt (co.φ k) t) co.gInf R (-(n : ℝ)) 0
      ?_ alpha i j ?_
    · intro K hK ε hε
      obtain ⟨k₀, hk₀⟩ := (co.convergenceOn n).convergencePt K hK 0 ε hε
      exact ⟨k₀, fun k hk t ht y hy => hk₀ k hk t ht 0 le_rfl y hy⟩
    · intro k
      exact (gSeqExt_gram_cont Phi R bf hsrc htgt (co.φ k) alpha i j).mono
        (prod_mono hwin Subset.rfl)
  exact hgram.mono (by
    intro q hq
    exact ⟨⟨hq.2.1.1.le, hq.1.1⟩, hq.1.2⟩)

end HalfLineMetricConvergenceData

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/Open/HalfLineGramContinuity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientUniformTimeRatio.lean ======
section



noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Set
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : T2Space F.M := F.t2
private local instance : SigmaCompactSpace F.M := F.sigmaCompact

theorem ancient_redLength_le_uniform_time_ratio
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q : F.M) {a b tau A : ℝ} (ha : 0 < a)
    (htau : tau ∈ Icc a b) (hbase : redLength F.S 0 p q 1 ≤ A) :
    redLength F.S 0 p q tau ≤ max (b ^ 2) ((1 / a) ^ 2) * A := by
  have htau0 : 0 < tau := ha.trans_le htau.1
  have hb0 : 0 < b := htau0.trans_le htau.2
  have hnonneg : 0 ≤ redLength F.S 0 p q 1 := by
    obtain ⟨C, hC⟩ := hF.globalScalarBound
    apply div_nonneg _ (by positivity)
    apply lCost_nonneg_of_scalar_nonneg F.S 0 zero_le_one
    intro r hr x
    exact (hC (0 - r) (by
      simpa only [ancientTimeInterval_carrier, mem_Iic, zero_sub] using
        neg_nonpos.mpr hr.1) x).1
  have hsquare : tau ^ 2 ≤ b ^ 2 := by
    simpa only [pow_two] using mul_le_mul htau.2 htau.2 htau0.le hb0.le
  have hinv : 1 / tau ≤ 1 / a := one_div_le_one_div_of_le ha htau.1
  have hinv0 : 0 < 1 / tau := one_div_pos.mpr htau0
  have hia0 : 0 < 1 / a := one_div_pos.mpr ha
  have hinvSquare : (1 / tau) ^ 2 ≤ (1 / a) ^ 2 := by
    simpa only [pow_two] using mul_le_mul hinv hinv hinv0.le hia0.le
  have hratioBound : max (tau ^ 2) ((1 / tau) ^ 2) ≤ max (b ^ 2) ((1 / a) ^ 2) :=
    max_le_max hsquare hinvSquare
  have hratio := ancient_redLength_le_mul_time_ratio F hF p q zero_lt_one htau0
  simp only [div_one] at hratio
  exact hratio.trans ((mul_le_mul_of_nonneg_right hratioBound hnonneg).trans
    (mul_le_mul_of_nonneg_left hbase ((sq_nonneg b).trans (le_max_left _ _))))

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientUniformTimeRatio.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointWeightedDensityConvergence.lean ======
section



noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

private local instance : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

theorem HalfLineMetricConvergenceData.tendsto_lintegral_poleEndpoint_sqrt_redLength_mul_redDensity
    (Phi : PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi} {htgt : TargetIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    {t : ℝ} (ht : t ≤ 0)
    (hcomplete : MetricComplete (I := I)
      ({ P with metric := co.gInf t } : PointedRiemannianManifold (I := I)))
    (ell : P.M → ℝ) (hell : Continuous ell)
    (hconv : TendstoLocallyUniformly
      (fun k y => redLength ((U).term (phi (co.φ k))).S 0 p
        (Phi.map (co.φ k) y) (1 - t)) ell atTop) :
    (∀ y, 0 ≤ ell y) ∧
    Integrable (fun y => Real.sqrt (ell y) * Real.exp (-ell y -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (1 - t) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)))
      (riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t)) ∧
    Tendsto (fun k => ∫⁻ y : F.M,
      ENNReal.ofReal (Real.sqrt (redLength ((U).term (phi (co.φ k))).S 0 p y (1 - t)) *
        redDensity ((U).term (phi (co.φ k))).S 0 p y (1 - t))
        ∂riemannianVolumeMeasure (I := I) (M := F.M)
          (((U).term (phi (co.φ k))).S.base.metric (-(1 - t)))) atTop
      (𝓝 (∫⁻ y, ENNReal.ofReal (Real.sqrt (ell y) * Real.exp (-ell y -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (1 - t) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)))
        ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t))) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by
    obtain ⟨s, _, x, hx⟩ := (hancient 0).notFlat
    exact Tensor0SBundle.finrank_ne_zero_of_normSq0S_ne_zero
      (((U).term 0).S.base.metric s) x (by norm_num : 0 < 4)
      (((U).term 0).S.base.rm04 s x) hx⟩
  have hlag : 0 < 1 - t := by linarith
  let f : ℝ → ℝ := fun r => Real.sqrt r * Real.exp (-r -
    ((Module.finrank ℝ E : ℝ) / 2) * Real.log (1 - t) -
    ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))
  have hf : Continuous f := by dsimp only [f]; fun_prop
  let density (k : ℕ) (y : F.M) :=
    Real.sqrt (redLength ((U).term (phi (co.φ k))).S 0 p y (1 - t)) *
      redDensity ((U).term (phi (co.φ k))).S 0 p y (1 - t)
  have hDensity (k : ℕ) : Measurable (density k) := by
    have hcost := continuous_redLength_of_ancient ((U).term (phi (co.φ k)))
      (hancient (phi (co.φ k))) p hlag
    change Measurable (fun y => f (redLength ((U).term (phi (co.φ k))).S 0 p y (1 - t)))
    exact (hf.comp hcost).measurable
  have hnonneg (k : ℕ) (y : P.M) :
      0 ≤ redLength ((U).term (phi (co.φ k))).S 0 p (Phi.map (co.φ k) y) (1 - t) := by
    obtain ⟨B, hB⟩ := (hancient (phi (co.φ k))).globalScalarBound
    apply div_nonneg _ (by positivity)
    apply lCost_nonneg_of_scalar_nonneg _ 0 hlag.le
    intro s hs w
    simpa only [zero_sub] using (hB (-s) (by
      rw [ancientTimeInterval_carrier]
      exact neg_nonpos.mpr hs.1) w).1
  have hellNonneg (y : P.M) : 0 ≤ ell y :=
    ge_of_tendsto (hconv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ y))
      (Eventually.of_forall fun k => hnonneg k y)
  have hdensityConv : TendstoLocallyUniformly
      (fun k y => density k (Phi.map (co.φ k) y)) (fun y => f (ell y)) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_tendsto] at hconv ⊢
    intro x
    have hleft : Tendsto (fun z : ℕ × P.M => ell z.2) (atTop ×ˢ 𝓝 x) (𝓝 (ell x)) :=
      hell.continuousAt.tendsto.comp tendsto_snd
    have hright : Tendsto
        (fun z : ℕ × P.M => redLength ((U).term (phi (co.φ z.1))).S 0 p
          (Phi.map (co.φ z.1) z.2) (1 - t)) (atTop ×ˢ 𝓝 x) (𝓝 (ell x)) :=
      hleft.congr_uniformity (hconv x)
    have hpair := (hf.continuousAt.tendsto.comp hleft).prodMk_nhds
      (hf.continuousAt.tendsto.comp hright)
    simpa only [f, density, redDensity, Function.comp_def] using
      hpair.mono_right (nhds_le_uniformity (f (ell x)))
  let K : ℝ := max ((1 - t) ^ 2) ((1 / (1 - t)) ^ 2)
  have hK : 0 ≤ K := (sq_nonneg (1 - t)).trans (le_max_left _ _)
  have hcost (i : ℕ) : redLength ((U).term i).S 0 p (q i) (1 - t) ≤ K * A := by
    have hratio := ancient_redLength_le_mul_time_ratio ((U).term i) (hancient i)
      p (q i) zero_lt_one hlag
    simp only [div_one] at hratio
    exact hratio.trans (mul_le_mul_of_nonneg_left (hbase i) hK)
  obtain ⟨C, hC, hbound⟩ := exists_uniform_ancient_sqrt_redLength_mul_redDensity_integral_bound
    (I := I) (a := 1 - t) (b := 1 - t) (B := K * A) hlag le_rfl
  have htime : -(1 - t) = t - 1 := by ring
  have hmass (k : ℕ) :
      (∫⁻ y : ((Y).term (phi (co.φ k))).M, ENNReal.ofReal (density k y)
        ∂riemannianVolumeMeasure (I := I) (M := ((Y).term (phi (co.φ k))).M)
          (((Y).term (phi (co.φ k))).S.base.metric t)) =
      ∫⁻ y : F.M, ENNReal.ofReal (density k y)
        ∂riemannianVolumeMeasure (I := I) (M := F.M)
          (((U).term (phi (co.φ k))).S.base.metric (-(1 - t))) := by
    rw [poleEndpointRescaledFlowSeq_metric_eq_shift, htime]
    rfl
  have htail (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ r : ℝ, 0 ≤ r ∧ ∀ᶠ k in atTop,
      (∫⁻ y in (riemannianClosedBallOf (I := I) (M := F.M)
        (((Y).term (phi (co.φ k))).S.base.metric t) (Phi.map (co.φ k) P.basepoint) r)ᶜ,
        ENNReal.ofReal (density k y)
          ∂riemannianVolumeMeasure (I := I) (M := ((Y).term (phi (co.φ k))).M)
            (((Y).term (phi (co.φ k))).S.base.metric t)) < ε := by
    obtain ⟨N, hN⟩ := exists_uniform_ancient_sqrt_redLength_mul_redDensity_closedBall_compl_bound
      (I := I) (a := 1 - t) (b := 1 - t) (B := K * A) hlag le_rfl hε
    refine ⟨N, Nat.cast_nonneg N, Eventually.of_forall ?_⟩
    intro k
    have hcenter : Phi.map (co.φ k) P.basepoint = q (phi (co.φ k)) :=
      Phi.basepoint_map (co.φ k)
    rw [hcenter, poleEndpointRescaledFlowSeq_metric_eq_shift, ← htime]
    exact hN ((U).term (phi (co.φ k))) (hancient (phi (co.φ k))) p
      (q (phi (co.φ k))) ⟨le_rfl, le_rfl⟩ (hcost (phi (co.φ k)))
  have hmain := HalfLineMetricConvergenceData.tendsto_lintegral_density_of_ball_tails
    Phi co ht hcomplete P.basepoint density (fun y => f (ell y))
    hDensity (hf.comp hell) hdensityConv hC
    (fun k => (hmass k).le.trans
      (hbound ((U).term (phi (co.φ k))) (hancient (phi (co.φ k))) p
        (q (phi (co.φ k))) ⟨le_rfl, le_rfl⟩ (hcost (phi (co.φ k))))) htail
  refine ⟨hellNonneg, ?_, ?_⟩
  · refine ⟨(hf.comp hell).aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall
      (fun y => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)))).2
    exact hmain.1.trans_lt hC
  · simpa only [hmass, f, density] using hmain.2

end DifferentialGeometry.CheegerGromovCompactness

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointWeightedDensityConvergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointSelectedWeightedDensityConvergence.lean ======
section



noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

private local instance : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

theorem tendsto_lintegral_poleEndpoint_sqrt_redLength_mul_redDensity_of_redLength
    (Phi : PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi} {htgt : TargetIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    (psi : ℕ → ℕ) (hpsi : StrictMono psi) (ell : C(P.M × Ici (1 : ℝ), ℝ))
    (hconv : TendstoLocallyUniformly
      (fun k (z : P.M × Ici (1 : ℝ)) =>
        redLength ((U).term (phi (co.φ (psi k)))).S 0 p
          (Phi.map (co.φ (psi k)) z.1) z.2) ell atTop)
    {t : ℝ} (ht : t ≤ 0)
    (hcomplete : MetricComplete (I := I)
      ({ P with metric := co.gInf t } : PointedRiemannianManifold (I := I))) :
    let lag : Ici (1 : ℝ) := ⟨1 - t, by change 1 ≤ 1 - t; linarith⟩
    (∀ y, 0 ≤ ell (y, lag)) ∧
    Integrable (fun y => Real.sqrt (ell (y, lag)) * Real.exp (-ell (y, lag) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (1 - t) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)))
      (riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t)) ∧
    Tendsto (fun k => ∫⁻ y : F.M,
      ENNReal.ofReal (Real.sqrt (redLength ((U).term (phi (co.φ (psi k)))).S 0 p y (1 - t)) *
        redDensity ((U).term (phi (co.φ (psi k)))).S 0 p y (1 - t))
        ∂riemannianVolumeMeasure (I := I) (M := F.M)
          (((U).term (phi (co.φ (psi k)))).S.base.metric (-(1 - t)))) atTop
      (𝓝 (∫⁻ y, ENNReal.ofReal (Real.sqrt (ell (y, lag)) * Real.exp (-ell (y, lag) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (1 - t) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)))
        ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t))) := by
  dsimp only
  let lag : Ici (1 : ℝ) := ⟨1 - t, by change 1 ≤ 1 - t; linarith⟩
  let co' := co.compSubseq Phi psi hpsi
  have hslice : Continuous (fun y : P.M => (y, lag)) :=
    continuous_id.prodMk continuous_const
  have hell : Continuous (fun y : P.M => ell (y, lag)) := ell.continuous.comp hslice
  have hcost : TendstoLocallyUniformly
      (fun k y => redLength ((U).term (phi (co'.φ k))).S 0 p
        (Phi.map (co'.φ k) y) (1 - t)) (fun y => ell (y, lag)) atTop := by
    simpa only [Function.comp_def, co', HalfLineMetricConvergenceData.compSubseq, lag]
      using hconv.comp (fun y : P.M => (y, lag)) hslice
  have hmain :=
    HalfLineMetricConvergenceData.tendsto_lintegral_poleEndpoint_sqrt_redLength_mul_redDensity
      F hcar hreg b hbmem tau q hsigma Phi co' kappa hancient p hbase ht hcomplete
      (fun y => ell (y, lag)) hell hcost
  simpa only [co', HalfLineMetricConvergenceData.compSubseq, Function.comp_apply, lag] using hmain

end HalfLineMetricConvergenceData

end DifferentialGeometry.CheegerGromovCompactness

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointSelectedWeightedDensityConvergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointUniformWeightedDensityLimit.lean ======
section



noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

private local instance : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

theorem exists_uniform_poleEndpoint_sqrt_redLength_limit_integral_bound
    (Phi : PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi} {htgt : TargetIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    (psi : ℕ → ℕ) (hpsi : StrictMono psi) (ell : C(P.M × Ici (1 : ℝ), ℝ))
    (hconv : TendstoLocallyUniformly
      (fun k (z : P.M × Ici (1 : ℝ)) =>
        redLength ((U).term (phi (co.φ (psi k)))).S 0 p
          (Phi.map (co.φ (psi k)) z.1) z.2) ell atTop)
    {a c : ℝ} (ha : 1 ≤ a) (hac : a ≤ c)
    (hcomplete : ∀ s ∈ Icc a c, MetricComplete (I := I)
      ({ P with metric := co.gInf (1 - s) } : PointedRiemannianManifold (I := I))) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ s : Ici (1 : ℝ), (s : ℝ) ∈ Icc a c →
      (∫⁻ y, ENNReal.ofReal (Real.sqrt (ell (y, s)) * Real.exp (-ell (y, s) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)))
        ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - s))) ≤ C := by
  let K : ℝ := max (c ^ 2) ((1 / a) ^ 2)
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  obtain ⟨C, hC, hbound⟩ :=
    exists_uniform_ancient_sqrt_redLength_mul_redDensity_integral_bound
      (I := I) (a := a) (b := c) (B := K * A) ha0 hac
  refine ⟨C, hC, ?_⟩
  intro s hs
  have ht : 1 - (s : ℝ) ≤ 0 := sub_nonpos.mpr s.property
  have hmass := tendsto_lintegral_poleEndpoint_sqrt_redLength_mul_redDensity_of_redLength
    F hcar hreg b hbmem tau q hsigma Phi co kappa hancient p hbase psi hpsi ell hconv
    ht (hcomplete s hs)
  have hlag : (1 : ℝ) - (1 - (s : ℝ)) = (s : ℝ) := by ring
  dsimp only at hmass
  have hmassConv := hmass.2.2
  simp only [hlag] at hmassConv
  apply le_of_tendsto hmassConv
  apply Eventually.of_forall
  intro k
  apply hbound ((U).term (phi (co.φ (psi k)))) (hancient (phi (co.φ (psi k))))
    p (q (phi (co.φ (psi k)))) hs
  exact ancient_redLength_le_uniform_time_ratio
    ((U).term (phi (co.φ (psi k)))) (hancient (phi (co.φ (psi k))))
    p (q (phi (co.φ (psi k)))) ha0 hs (hbase (phi (co.φ (psi k))))

end HalfLineMetricConvergenceData

end DifferentialGeometry.CheegerGromovCompactness

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointUniformWeightedDensityLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointIntegratedRadialCutoffFlux.lean ======
section



noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

private local instance : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

theorem exists_uniform_redDensity_limit_radialDistanceCutoff_flux_lintegral_bound
    [ConnectedSpace P.M]
    (Phi : PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi} {htgt : TargetIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    (psi : ℕ → ℕ) (hpsi : StrictMono psi) (ell : C(P.M × Ici (1 : ℝ), ℝ))
    (hconv : TendstoLocallyUniformly
      (fun k (z : P.M × Ici (1 : ℝ)) =>
        redLength ((U).term (phi (co.φ (psi k)))).S 0 p
          (Phi.map (co.φ (psi k)) z.1) z.2) ell atTop)
    {a c : ℝ} (ha : 1 ≤ a) (hac : a ≤ c)
    (hcomplete : ∀ s ∈ Icc a c, MetricComplete (I := I)
      ({ P with metric := co.gInf (1 - s) } : PointedRiemannianManifold (I := I))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : P.M,
      ∀ s : Ici (1 : ℝ), (s : ℝ) ∈ Icc a c → ∀ r : ℝ, 0 < r →
        (∫⁻ y, ENNReal.ofReal |Real.exp (-ell (y, s) -
            ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
            ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) *
          (co.gInf (1 - s)).inner y
            (gradientFun (co.gInf (1 - s)) (fun x => ell (x, s)) y)
            (gradientFun (co.gInf (1 - s))
              (radialDistanceCutoff (co.gInf (1 - a)) z r) y)|
          ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - s))) ≤
        ENNReal.ofReal (C / r) := by
  obtain ⟨C, hC, hweight⟩ :=
    HalfLineMetricConvergenceData.exists_uniform_poleEndpoint_sqrt_redLength_limit_integral_bound
      F hcar hreg b hbmem tau q hsigma Phi co kappa hancient p hbase psi hpsi ell hconv
      ha hac hcomplete
  let K : ℝ := Real.sqrt 3 / Real.sqrt a
  have hK : 0 ≤ K := by positivity
  refine ⟨K * C.toReal, mul_nonneg hK ENNReal.toReal_nonneg, ?_⟩
  intro z s hs r hr
  have hpointConv (x : P.M) : Tendsto
      (fun k => redLength ((U).term (phi (co.φ (psi k)))).S 0 p
        (Phi.map (co.φ (psi k)) x) (s : ℝ)) atTop (𝓝 (ell (x, s))) := by
    have hp := hconv.tendstoLocallyUniformlyOn.tendsto_at
      (a := (x, s)) (mem_univ (x, s))
    exact hp
  have hpoint (y : P.M) :=
    HalfLineMetricConvergenceData.abs_redDensity_limit_mul_inner_radialDistanceCutoff_le
      F hcar hreg b hbmem tau q hsigma Phi co kappa hancient p
      (a := a) (s := (s : ℝ)) ha hs.1 psi hpsi.tendsto_atTop
      (fun x => ell (x, s)) hpointConv (hcomplete s hs) z hr y
  have hKR : 0 ≤ K / r := div_nonneg hK hr.le
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal ((K / r) *
        (Real.sqrt (ell (y, s)) * Real.exp (-ell (y, s) -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))))
        ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - s)) :=
      lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hpoint y)
    _ = ENNReal.ofReal (K / r) *
        (∫⁻ y, ENNReal.ofReal (Real.sqrt (ell (y, s)) * Real.exp (-ell (y, s) -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)))
        ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - s))) := by
      simp_rw [ENNReal.ofReal_mul hKR]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (K / r) * C := mul_le_mul_right (hweight s hs) _
    _ = ENNReal.ofReal (K / r) * ENNReal.ofReal C.toReal := by
      rw [ENNReal.ofReal_toReal hC.ne]
    _ = ENNReal.ofReal ((K / r) * C.toReal) := (ENNReal.ofReal_mul hKR).symm
    _ = ENNReal.ofReal ((K * C.toReal) / r) := congrArg ENNReal.ofReal (by ring)

end HalfLineMetricConvergenceData

end DifferentialGeometry.CheegerGromovCompactness

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointIntegratedRadialCutoffFlux.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointRadialCutoffFluxIntegrable.lean ======
section



noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

private local instance : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

theorem exists_uniform_redDensity_limit_radialDistanceCutoff_flux_integral_bound
    [ConnectedSpace P.M]
    (Phi : PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi} {htgt : TargetIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    (psi : ℕ → ℕ) (hpsi : StrictMono psi) (ell : C(P.M × Ici (1 : ℝ), ℝ))
    (hconv : TendstoLocallyUniformly
      (fun k (z : P.M × Ici (1 : ℝ)) =>
        redLength ((U).term (phi (co.φ (psi k)))).S 0 p
          (Phi.map (co.φ (psi k)) z.1) z.2) ell atTop)
    {a c : ℝ} (ha : 1 ≤ a) (hac : a ≤ c)
    (hcomplete : ∀ s ∈ Icc a c, MetricComplete (I := I)
      ({ P with metric := co.gInf (1 - s) } : PointedRiemannianManifold (I := I))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : P.M,
      ∀ s : Ici (1 : ℝ), (s : ℝ) ∈ Icc a c → ∀ r : ℝ, 0 < r →
        Integrable (fun y => Real.exp (-ell (y, s) -
            ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
            ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) *
          (co.gInf (1 - s)).inner y
            (gradientFun (co.gInf (1 - s)) (fun x => ell (x, s)) y)
            (gradientFun (co.gInf (1 - s))
              (radialDistanceCutoff (co.gInf (1 - a)) z r) y))
          (riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - s))) ∧
        |∫ y, Real.exp (-ell (y, s) -
            ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
            ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) *
          (co.gInf (1 - s)).inner y
            (gradientFun (co.gInf (1 - s)) (fun x => ell (x, s)) y)
            (gradientFun (co.gInf (1 - s))
              (radialDistanceCutoff (co.gInf (1 - a)) z r) y)
          ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - s))| ≤ C / r := by
  obtain ⟨C, hC, hbound⟩ :=
    co.exists_uniform_redDensity_limit_radialDistanceCutoff_flux_lintegral_bound
      F hcar hreg b hbmem tau q hsigma Phi kappa hancient p hbase psi hpsi ell hconv
      ha hac hcomplete
  refine ⟨C, hC, ?_⟩
  intro z s hs r hr
  let flux : P.M → ℝ := fun y => Real.exp (-ell (y, s) -
            ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
            ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) *
          (co.gInf (1 - s)).inner y
            (gradientFun (co.gInf (1 - s)) (fun x => ell (x, s)) y)
            (gradientFun (co.gInf (1 - s))
              (radialDistanceCutoff (co.gInf (1 - a)) z r) y)
  let μ := riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - s))
  change Integrable flux μ ∧ |∫ y, flux y ∂μ| ≤ C / r
  have hell : Continuous (fun y : P.M => ell (y, s)) :=
    ell.continuous.comp (continuous_id.prodMk continuous_const)
  have hdensity : Measurable (fun y : P.M => Real.exp (-ell (y, s) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))) :=
    (Real.continuous_exp.comp
      ((hell.neg.sub continuous_const).sub continuous_const)).measurable
  have hmeas : AEStronglyMeasurable flux μ := by
    have hm := hdensity.mul (measurable_inner_gradientFun (co.gInf (1 - s))
      (fun y => ell (y, s)) (radialDistanceCutoff (co.gInf (1 - a)) z r))
    exact hm.aemeasurable.aestronglyMeasurable
  have hlintegral : (∫⁻ y, ENNReal.ofReal |flux y| ∂μ) ≤ ENNReal.ofReal (C / r) :=
    hbound z s hs r hr
  have hintegrable : Integrable flux μ := by
    refine ⟨hmeas, (hasFiniteIntegral_iff_norm flux).mpr ?_⟩
    simpa only [Real.norm_eq_abs] using hlintegral.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hintegrable, ?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlintegral
  rw [ENNReal.toReal_ofReal (div_nonneg hC hr.le)] at hreal
  have hnorm := norm_integral_le_lintegral_norm (μ := μ) flux
  rw [Real.norm_eq_abs] at hnorm
  exact hnorm.trans hreal

end HalfLineMetricConvergenceData

end DifferentialGeometry.CheegerGromovCompactness

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointRadialCutoffFluxIntegrable.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointRadialCutoffTimeIntegral.lean ======
section



noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

private local instance : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace

namespace HalfLineMetricConvergenceData

private theorem continuousOn_chartGramMatrix_time_sub
    {X : PointedFlowSeq (I := I)} (Phi : PointedCGHMaps X P phi)
    {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi} {htgt : TargetIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt)
    (hcarrier : Iic (0 : ℝ) ⊆ X.D.carrier) {a c : ℝ} (ha : 1 ≤ a)
    (alpha : P.M) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun v : Ioo a c × P.M =>
      Tensor.Coordinates.chartGramMatrix (co.gInf (1 - (v.1 : ℝ))) alpha v.2 i j)
      (univ ×ˢ (chartAt H alpha).source) := by
  have hc := continuousOn_chartGramMatrix
    (I := I) (X := X) (P := P) (phi := phi) Phi
    (R := R) (bf := bf) (hsrc := hsrc) (htgt := htgt) co hcarrier alpha i j
  have hmap : Continuous (fun v : Ioo a c × P.M => (1 - (v.1 : ℝ), v.2)) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
  have hmaps : MapsTo (fun v : Ioo a c × P.M => (1 - (v.1 : ℝ), v.2))
      (univ ×ˢ (chartAt H alpha).source)
      (Iic (0 : ℝ) ×ˢ (chartAt H alpha).source) := by
    intro v hv
    exact ⟨sub_nonpos.mpr (ha.trans v.1.property.1.le), hv.2⟩
  have hcomp := ContinuousOn.comp'
    (g := fun q : ℝ × P.M =>
      Tensor.Coordinates.chartGramMatrix (co.gInf q.1) alpha q.2 i j)
    (f := fun v : Ioo a c × P.M => (1 - (v.1 : ℝ), v.2))
    (s := univ ×ˢ (chartAt H alpha).source)
    (t := Iic (0 : ℝ) ×ˢ (chartAt H alpha).source)
    hc hmap.continuousOn hmaps
  exact hcomp

private theorem integrable_integral_gaussian_gradient_pairing
    {a c : ℝ} (ha : 1 ≤ a) (qref : SmoothRiemannianMetric I P.M)
    (G : Ioo a c → SmoothRiemannianMetric I P.M)
    (ell : C(P.M × Ici (1 : ℝ), ℝ)) (cutoff : P.M → ℝ) (hcutoff : Continuous cutoff)
    (hgram : ∀ (alpha : P.M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn (fun v : Ioo a c × P.M =>
        Tensor.Coordinates.chartGramMatrix (G v.1) alpha v.2 i j)
        (univ ×ˢ (chartAt H alpha).source)) (C : ℝ)
    (hbound : ∀ s : Ioo a c,
      ∫ y, |Real.exp (-ell (y, (⟨(s : ℝ), ha.trans s.property.1.le⟩ : Ici (1 : ℝ))) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) *
        (G s).inner y (gradientFun (G s)
          (fun x => ell (x, (⟨(s : ℝ), ha.trans s.property.1.le⟩ : Ici (1 : ℝ)))) y)
          (gradientFun (G s) cutoff y)|
        ∂riemannianVolumeMeasure (I := I) (M := P.M) (G s) ≤ C) :
    let f : Ioo a c → P.M → ℝ := fun s y =>
      ell (y, (⟨(s : ℝ), ha.trans s.property.1.le⟩ : Ici (1 : ℝ)))
    let w : Ioo a c × P.M → ℝ := fun v => Real.exp (-f v.1 v.2 -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (v.1 : ℝ) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))
    let flux : Ioo a c → P.M → ℝ := fun s y =>
      w (s, y) * (G s).inner y (gradientFun (G s) (f s) y)
        (gradientFun (G s) cutoff y)
    Integrable (fun s => ∫ y, flux s y
      ∂riemannianVolumeMeasure (I := I) (M := P.M) (G s)) volume ∧
      |∫ s : Ioo a c, ∫ y, flux s y
        ∂riemannianVolumeMeasure (I := I) (M := P.M) (G s)| ≤
        C * volume.real (univ : Set (Ioo a c)) := by
  intro f w flux
  have hf : Continuous (Function.uncurry f) :=
    ell.continuous.comp (continuous_snd.prodMk
      ((continuous_subtype_val.comp continuous_fst).subtype_mk _))
  have hh : Continuous (Function.uncurry (fun _ : Ioo a c => cutoff)) :=
    hcutoff.comp continuous_snd
  have hw : Continuous w := by
    have hlog : Continuous (fun v : Ioo a c × P.M => Real.log (v.1 : ℝ)) :=
      (continuous_subtype_val.comp continuous_fst).log (fun v =>
        ne_of_gt (zero_lt_one.trans_le (ha.trans v.1.property.1.le)))
    exact Real.continuous_exp.comp
      ((hf.neg.sub (continuous_const.mul hlog)).sub continuous_const)
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology P.M := ChartedSpace.secondCountable_of_sigmaCompact H P.M
  let : IsFiniteMeasure (volume : Measure (Ioo a c)) := ⟨by
    rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Ioo.nullMeasurableSet]
    exact measure_Ioo_lt_top⟩
  obtain ⟨hi, hb⟩ := integrable_integral_mul_inner_gradientFun_family
    qref G volume f (fun _ => cutoff) w hf hh hgram hw.aestronglyMeasurable
    (integrable_const C) (Eventually.of_forall hbound)
  have hconst : (∫ _ : Ioo a c, C) = C * volume.real (univ : Set (Ioo a c)) := by
    rw [integral_const, smul_eq_mul, mul_comm]
  rw [hconst] at hb
  exact ⟨hi, hb⟩

theorem exists_uniform_redDensity_limit_radialDistanceCutoff_time_integral_bound
    [ConnectedSpace P.M]
    (Phi : PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi} {htgt : TargetIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    (psi : ℕ → ℕ) (hpsi : StrictMono psi) (ell : C(P.M × Ici (1 : ℝ), ℝ))
    (hconv : TendstoLocallyUniformly
      (fun k (z : P.M × Ici (1 : ℝ)) =>
        redLength ((U).term (phi (co.φ (psi k)))).S 0 p
          (Phi.map (co.φ (psi k)) z.1) z.2) ell atTop)
    {a c : ℝ} (ha : 1 ≤ a) (hac : a ≤ c)
    (hcomplete : ∀ s ∈ Icc a c, MetricComplete (I := I)
      ({ P with metric := co.gInf (1 - s) } : PointedRiemannianManifold (I := I))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : P.M, ∀ r : ℝ, 0 < r →
      let flux := fun (s : Ioo a c) (y : P.M) =>
        Real.exp (-ell (y, (⟨(s : ℝ), ha.trans s.property.1.le⟩ : Ici (1 : ℝ))) -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) *
        (co.gInf (1 - (s : ℝ))).inner y
          (gradientFun (co.gInf (1 - (s : ℝ)))
            (fun x => ell (x, (⟨(s : ℝ), ha.trans s.property.1.le⟩ : Ici (1 : ℝ)))) y)
          (gradientFun (co.gInf (1 - (s : ℝ)))
            (radialDistanceCutoff (co.gInf (1 - a)) z r) y)
      (∀ s, Integrable (flux s)
        (riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - (s : ℝ))))) ∧
      Integrable (fun s : Ioo a c => ∫ y, flux s y
        ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - (s : ℝ)))) volume ∧
      |∫ s : Ioo a c, ∫ y, flux s y
        ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - (s : ℝ)))| ≤
        (C / r) * volume.real (univ : Set (Ioo a c)) := by
  obtain ⟨C, hC, hlintegral⟩ :=
    co.exists_uniform_redDensity_limit_radialDistanceCutoff_flux_lintegral_bound
      F hcar hreg b hbmem tau q hsigma Phi kappa hancient p hbase psi hpsi ell hconv
      ha hac hcomplete
  obtain ⟨_, _, hspatial⟩ :=
    co.exists_uniform_redDensity_limit_radialDistanceCutoff_flux_integral_bound
      F hcar hreg b hbmem tau q hsigma Phi kappa hancient p hbase psi hpsi ell hconv
      ha hac hcomplete
  refine ⟨C, hC, ?_⟩
  intro z r hr
  let G : Ioo a c → SmoothRiemannianMetric I P.M := fun s => co.gInf (1 - (s : ℝ))
  let f : Ioo a c → P.M → ℝ := fun s y =>
    ell (y, (⟨(s : ℝ), ha.trans s.property.1.le⟩ : Ici (1 : ℝ)))
  let w : Ioo a c × P.M → ℝ := fun v => Real.exp (-f v.1 v.2 -
    ((Module.finrank ℝ E : ℝ) / 2) * Real.log (v.1 : ℝ) -
    ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))
  let cutoff := radialDistanceCutoff (co.gInf (1 - a)) z r
  let flux : Ioo a c → P.M → ℝ := fun s y =>
    w (s, y) * (G s).inner y (gradientFun (G s) (f s) y)
      (gradientFun (G s) cutoff y)
  change (∀ s, Integrable (flux s) (riemannianVolumeMeasure (I := I) (M := P.M) (G s))) ∧
    Integrable (fun s => ∫ y, flux s y
      ∂riemannianVolumeMeasure (I := I) (M := P.M) (G s)) volume ∧
    |∫ s : Ioo a c, ∫ y, flux s y
      ∂riemannianVolumeMeasure (I := I) (M := P.M) (G s)| ≤
      (C / r) * volume.real (univ : Set (Ioo a c))
  have hfi (s : Ioo a c) : Integrable (flux s)
      (riemannianVolumeMeasure (I := I) (M := P.M) (G s)) :=
    (hspatial z ⟨(s : ℝ), ha.trans s.property.1.le⟩
      ⟨s.property.1.le, s.property.2.le⟩ r hr).1
  have hnorm (s : Ioo a c) :
      (∫ y, |flux s y| ∂riemannianVolumeMeasure (I := I) (M := P.M) (G s)) ≤ C / r := by
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hlintegral z ⟨(s : ℝ), ha.trans s.property.1.le⟩
        ⟨s.property.1.le, s.property.2.le⟩ r hr)
    rw [ENNReal.toReal_ofReal (div_nonneg hC hr.le)] at hb
    have heq := integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun y => abs_nonneg (flux s y)) (hfi s).abs.aestronglyMeasurable
    exact heq.trans_le hb
  let : TopologicalSpace.MetrizableSpace P.M := Manifold.metrizableSpace I P.M
  have hcutoff : Continuous cutoff :=
    continuous_radialDistanceCutoff (co.gInf (1 - a)) z hr
  have hgram : ∀ (alpha : P.M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn (fun v : Ioo a c × P.M =>
        Tensor.Coordinates.chartGramMatrix (G v.1) alpha v.2 i j)
        (univ ×ˢ (chartAt H alpha).source) :=
    fun alpha i j => continuousOn_chartGramMatrix_time_sub Phi co
      (fun _ ht => ht) ha alpha i j
  exact ⟨hfi, integrable_integral_gaussian_gradient_pairing ha
    (co.gInf (1 - a)) G ell cutoff hcutoff hgram (C / r) hnorm⟩

end HalfLineMetricConvergenceData

end DifferentialGeometry.CheegerGromovCompactness

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointRadialCutoffTimeIntegral.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointWeightedRadialFluxLimit.lean ======
section



noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

private local instance : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace

namespace HalfLineMetricConvergenceData

theorem tendsto_integral_mul_redDensity_limit_radialDistanceCutoff_flux
    [ConnectedSpace P.M]
    (Phi : PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi} {htgt : TargetIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    (psi : ℕ → ℕ) (hpsi : StrictMono psi) (ell : C(P.M × Ici (1 : ℝ), ℝ))
    (hconv : TendstoLocallyUniformly
      (fun k (z : P.M × Ici (1 : ℝ)) =>
        redLength ((U).term (phi (co.φ (psi k)))).S 0 p
          (Phi.map (co.φ (psi k)) z.1) z.2) ell atTop)
    {a c : ℝ} (ha : 1 ≤ a) (hac : a ≤ c)
    (hcomplete : ∀ s ∈ Icc a c, MetricComplete (I := I)
      ({ P with metric := co.gInf (1 - s) } : PointedRiemannianManifold (I := I)))
    (z : P.M) (eta : Ioo a c → ℝ) (heta : AEStronglyMeasurable eta volume)
    {K : ℝ} (hetabound : ∀ᵐ s ∂volume, |eta s| ≤ K)
    {ι : Type*} {l : Filter ι} {radii : ι → ℝ} (hradii : Tendsto radii l atTop) :
    let flux := fun (r : ℝ) (s : Ioo a c) (y : P.M) =>
        Real.exp (-ell (y, (⟨(s : ℝ), ha.trans s.property.1.le⟩ : Ici (1 : ℝ))) -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) *
        (co.gInf (1 - (s : ℝ))).inner y
          (gradientFun (co.gInf (1 - (s : ℝ)))
            (fun x => ell (x, (⟨(s : ℝ), ha.trans s.property.1.le⟩ : Ici (1 : ℝ)))) y)
          (gradientFun (co.gInf (1 - (s : ℝ)))
            (radialDistanceCutoff (co.gInf (1 - a)) z r) y)
    Tendsto (fun i => ∫ s : Ioo a c, eta s *
      ∫ y, flux (radii i) s y
        ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - (s : ℝ)))) l (𝓝 0) := by
  intro flux
  obtain ⟨_, _, htime⟩ :=
    co.exists_uniform_redDensity_limit_radialDistanceCutoff_time_integral_bound
      F hcar hreg b hbmem tau q hsigma Phi kappa hancient p hbase psi hpsi ell hconv
      ha hac hcomplete
  obtain ⟨C, _, hspatial⟩ :=
    co.exists_uniform_redDensity_limit_radialDistanceCutoff_flux_integral_bound
      F hcar hreg b hbmem tau q hsigma Phi kappa hancient p hbase psi hpsi ell hconv
      ha hac hcomplete
  let innerFlux : ℝ → Ioo a c → ℝ := fun r s => ∫ y, flux r s y
    ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - (s : ℝ)))
  have hF (r : ℝ) (hr : 0 < r) : Integrable (innerFlux r) volume :=
    (htime z r hr).2.1
  have hb (r : ℝ) (hr : 0 < r) : ∀ᵐ s ∂volume, |innerFlux r s| ≤ C / r := by
    filter_upwards [] with s
    exact (hspatial z ⟨(s : ℝ), ha.trans s.property.1.le⟩
      ⟨s.property.1.le, s.property.2.le⟩ r hr).2
  let : IsFiniteMeasure (volume : Measure (Ioo a c)) := ⟨by
    rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Ioo.nullMeasurableSet]
    exact measure_Ioo_lt_top⟩
  exact tendsto_integral_mul_of_uniform_abs_bound_div hF hb heta hetabound hradii

end HalfLineMetricConvergenceData

end DifferentialGeometry.CheegerGromovCompactness

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointWeightedRadialFluxLimit.lean ======
