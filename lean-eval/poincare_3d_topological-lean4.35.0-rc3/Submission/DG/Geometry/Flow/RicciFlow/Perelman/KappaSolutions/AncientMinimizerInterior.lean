-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/ScalarCoordinates.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Scalar/CarrierRegularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Metric/CarrierRegularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientMinimizerC1.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientMinimizerInterior.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.Coordinates.ScalarTrace
import Submission.DG.Geometry.Connection.ChartBridge.Curvature.BasisIdentityOffCenter
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientLocalCoefficientBounds
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Scalar.JointRegularity
import Submission.DG.Geometry.Operator.Family.Gram.Smoothness
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalJointSpatialJets
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalAttainment
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.CarrierC1Regularity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Compactness.CarrierLowerSemicontinuity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Compactness.CarrierDensity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.Existence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.Congruence
import Submission.DG.Topology.Manifold.CurveIntervalExtension

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/ScalarCoordinates.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]

theorem SolutionOn.scalar_chartTrace_eq
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (t : ℝ) (p : M) {y : E} (hy : y ∈ (extChartAt I p).target) :
    S.scalar t ((extChartAt I p).symm y) =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (S.base.metric t) p i j y *
          chartRicciTensor (I := I) (S.base.metric t) p i j y := by
  have hx : (extChartAt I p).symm y ∈ chartLeviCivitaGoodSet (I := I) p := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    exact (extChartAt I p).map_target hy
  change metricScalarAt (I := I) (S.base.metric t) ((extChartAt I p).symm y) = _
  rw [metricScalar_chartTrace_eq (S.base.metric t) p hx]
  simp only [(extChartAt I p).right_inv hy]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simpa only [(extChartAt I p).right_inv hy] using
    ricciTensor_chartBasisVec_alpha_eq (S.base.metric t) p i j hx

end DifferentialGeometry.PDE.RicciFlow
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/ScalarCoordinates.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Scalar/CarrierRegularity.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open CanonicalNeighborhood.FiniteHorn Bundle Filter Set
open DifferentialGeometry.Analysis DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor.Coordinates
open scoped _root_.Manifold ContDiff _root_.Topology

private theorem continuousOn_of_uniform_time_sequences
    {E F : Type*} [NormedAddCommGroup E] [LocallyCompactSpace E]
    [NormedAddCommGroup F] {U : Set E} (hU : IsOpen U) {J : Set ℝ}
    {f : ℝ → E → F}
    (hspace : ∀ t ∈ J, ContinuousOn (f t) U)
    (htime : ∀ t ∈ J, ∀ τ : ℕ → ℝ, (∀ n, τ n ∈ J) → Tendsto τ atTop (𝓝 t) →
      ∀ K : Set E, IsCompact K → K ⊆ U →
        TendstoUniformlyOn (fun n => f (τ n)) (f t) atTop K) :
    ContinuousOn (fun q : ℝ × E => f q.1 q.2) (J ×ˢ U) := by
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ (s := J ×ˢ U)
    (x := (t, y)) ⟨ht, hy⟩]
  apply tendsto_iff_seq_tendsto.mpr
  intro q hq
  have hval := continuous_subtype_val.continuousAt.tendsto.comp hq
  have hτ : Tendsto (fun n => (q n).val.1) atTop (𝓝 t) :=
    continuous_fst.continuousAt.tendsto.comp hval
  have hyseq : Tendsto (fun n => (q n).val.2) atTop (𝓝 y) :=
    continuous_snd.continuousAt.tendsto.comp hval
  obtain ⟨K, hK, hyK, hKU⟩ := exists_compact_between isCompact_singleton hU
    (singleton_subset_iff.mpr hy)
  have hKnhds : K ∈ 𝓝 y := mem_of_superset
    (isOpen_interior.mem_nhds (hyK (mem_singleton y))) interior_subset
  have hunif := htime t ht (fun n => (q n).val.1)
    (fun n => (q n).property.1) hτ K hK hKU
  exact hunif.tendsto_comp ((hspace t ht y hy).mono hKU)
    (tendsto_nhdsWithin_iff.mpr ⟨hyseq, hyseq.eventually hKnhds⟩)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

private def scalarJetTrace (J : MatJet E (Module.finrank ℝ E)) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    (Matrix.of J.1)⁻¹ i j * jetRicci (chartModelBasis E) J i j

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private theorem scalarJetTrace_smooth
    (J : MatJet E (Module.finrank ℝ E)) (hJ : (Matrix.of J.1).det ≠ 0) :
    ContDiffAt ℝ ∞ scalarJetTrace J := by
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (contDiffAt_jetInvGram hJ i j).mul (contDiffAt_jetRicci (chartModelBasis E) hJ i j)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
private theorem mapCInfConvergence_scalarJetTrace
    (g : ℕ → SmoothRiemannianMetric I M) (g0 : SmoothRiemannianMetric I M)
    (p : M)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E), MapCInfConvergenceOnCompacts
      (extChartAt I p).target (fun n => chartGramOnE (I := I) (g n) p i j)
      (chartGramOnE (I := I) g0 p i j)) :
    MapCInfConvergenceOnCompacts (extChartAt I p).target
      (fun n y => scalarJetTrace (jet2 (chartGramPi (I := I) (g n) p) y))
      (fun y => scalarJetTrace (jet2 (chartGramPi (I := I) g0 p) y)) := by
  exact mapCInfConvergence_chartJetOperator g g0 p
    (isOpen_extChartAt_target (I := I) p) (fun _ h => h) hgram
    scalarJetTrace scalarJetTrace_smooth


omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem scalar_eq_scalarJetTrace
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (t : ℝ) (p : M) {y : E} (hy : y ∈ (extChartAt I p).target) :
    scalarOnE (I := I) p (S.scalar t) y =
      scalarJetTrace (jet2 (chartGramPi (I := I) (S.base.metric t) p) y) := by
  have hW := isOpen_extChartAt_target (I := I) p
  have hG : ContDiffOn ℝ ∞ (chartGramPi (I := I) (S.base.metric t) p)
      (extChartAt I p).target :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
      chartGramOnE_contDiffOn (I := I) (S.base.metric t) p i j
  have hGAt := hG.contDiffAt (hW.mem_nhds hy)
  have hGd := hG.fderiv_of_isOpen hW (m := ∞) (by simp)
  have hnear : ∀ᶠ z in 𝓝 y, z ∈ (extChartAt I p).target := hW.mem_nhds hy
  change S.scalar t ((extChartAt I p).symm y) = _
  rw [S.scalar_chartTrace_eq t p hy]
  unfold scalarJetTrace
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [jet2_chartGram_invGram]
  rw [chartRicci_eq_jet (S.base.metric t) p (hW.interior_eq.symm ▸ hy)
    (hGAt.differentiableAt (by simp))
    (hnear.mono fun z hz =>
      (hG.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp))
    ((hGd.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp))]

private theorem scalar_mapCInf_of_carrier_time_sequence
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {b t : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (ht : t ∈ Iic b) (p : M) (τ : ℕ → ℝ) (hτ : ∀ n, τ n ∈ Iic b)
    (hτt : Tendsto τ atTop (𝓝 t)) :
    MapCInfConvergenceOnCompacts (extChartAt I p).target
      (fun n => scalarOnE (I := I) p (S.scalar (τ n)))
      (scalarOnE (I := I) p (S.scalar t)) := by
  have hgram := solution_chartGram_mapCInf_of_carrier_time_sequence S hS
    hcarrier hregular ht p τ hτ hτt
  have h := mapCInfConvergence_scalarJetTrace (fun n => S.base.metric (τ n))
    (S.base.metric t) p hgram
  exact h.congr (isOpen_extChartAt_target (I := I) p)
    (fun n y hy => scalar_eq_scalarJetTrace S (τ n) p hy)
    (fun y hy => scalar_eq_scalarJetTrace S t p hy)

theorem solution_chartScalar_jets_continuousOn_carrier
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (p : M) (r : ℕ) :
    ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ r
      (scalarOnE (I := I) p (S.scalar q.1)) q.2)
      (Iic b ×ˢ (extChartAt I p).target) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hW := isOpen_extChartAt_target (I := I) p
  have hs (t : ℝ) : ContDiffOn ℝ ∞
      (scalarOnE (I := I) p (S.scalar t)) (extChartAt I p).target :=
    scalarOnE_contDiffOn (I := I) p (scalarSmoothOfSolution (I := I) S t)
  apply continuousOn_of_uniform_time_sequences hW (J := Iic b)
    (f := fun t y => iteratedFDeriv ℝ r (scalarOnE (I := I) p (S.scalar t)) y)
  · intro t _ y hy
    exact ((hs t).contDiffAt (hW.mem_nhds hy)).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top) |>.continuousWithinAt
  · intro t ht τ hτ hτt K hK hKW
    have h := scalar_mapCInf_of_carrier_time_sequence S hS hcarrier hregular ht p τ hτ hτt
    exact h.tendstoUniformlyOn_iteratedFDeriv hW hK hKW (fun n => hs (τ n)) (hs t) r

theorem solution_chartScalar_fderiv_continuousOn_carrier
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (p : M) :
    ContinuousOn (fun q : ℝ × E => fderiv ℝ
      (scalarOnE (I := I) p (S.scalar q.1)) q.2)
      (Iic b ×ˢ (extChartAt I p).target) := by
  have h := (continuousMultilinearCurryFin1 ℝ E ℝ).continuous.comp_continuousOn
    (solution_chartScalar_jets_continuousOn_carrier S hS hcarrier hregular p 1)
  refine h.congr fun q _ => ?_
  ext v
  simp only [Function.comp_apply, continuousMultilinearCurryFin1_apply,
    iteratedFDeriv_one_apply]
  rfl

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Scalar/CarrierRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Metric/CarrierRegularity.lean ======
section


set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Geometry.Curvature CanonicalNeighborhood.FiniteHorn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {D : RealTimeInterval}

theorem solution_chartGramOp_spatial_fderiv_continuousOn_closed
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular) (p : M) :
    ContinuousOn (fun z : ℝ × E => fderiv ℝ
      (fun y : E => chartGramOp S.family p (z.1, y)) z.2)
      (Icc c b ×ˢ (extChartAt I p).target) := by
  exact chartGramOp_spatial_fderiv_continuousOn S.family p (fun _ hz => hz.2)
    (solution_chartGram_jets_continuousOn_closed S hS hac hcb hslab hreg p 1)

end DifferentialGeometry.PDE.RicciFlow.Perelman

end

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Set Filter Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}

theorem solution_chartGramOp_spatial_fderiv_continuousOn_carrier
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b) (p : M) :
    ContinuousOn (fun z : ℝ × E => fderiv ℝ
      (fun y : E => chartGramOp S.family p (z.1, y)) z.2)
      (Iic b ×ˢ (extChartAt I p).target) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have ht1 : t - 1 < b := (sub_lt_self t (by norm_num : (0 : ℝ) < 1)).trans_le ht
  have hslab : Icc (t - 2) b ⊆ D.carrier := by
    rw [hcarrier]
    exact fun _ hz => hz.2
  have hreg : Ioo (t - 2) b ⊆ D.regular := by
    rw [hregular]
    exact fun _ hz => hz.2
  have hc := solution_chartGramOp_spatial_fderiv_continuousOn_closed S hS
    (a := t - 2) (c := t - 1) (b := b) (by linarith) ht1 hslab hreg p
  have hmem : (t, x) ∈ Icc (t - 1) b ×ˢ (extChartAt I p).target :=
    ⟨⟨by linarith, ht⟩, hx⟩
  refine (hc (t, x) hmem).mono_of_mem_nhdsWithin ?_
  have htend : Tendsto (fun z : ℝ × E => z.1)
      (𝓝[Iic b ×ˢ (extChartAt I p).target] (t, x)) (𝓝 t) :=
    continuous_fst.continuousAt.continuousWithinAt
  have hlow : ∀ᶠ z : ℝ × E in 𝓝[Iic b ×ˢ (extChartAt I p).target] (t, x),
      t - 1 < z.1 := htend.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hlow, self_mem_nhdsWithin] with z hz hzmem
  exact ⟨⟨hz.le, hzmem.1⟩, hzmem.2⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Metric/CarrierRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientMinimizerC1.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Filter MeasureTheory Set
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped ContDiff _root_.Manifold _root_.Topology

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
local instance ancientMinimizerC1Topology : TopologicalSpace F.M := F.topology
local instance ancientMinimizerC1Charted : ChartedSpace H F.M := F.charted
local instance ancientMinimizerC1Smooth : IsManifold I ∞ F.M := F.smooth
local instance ancientMinimizerC1T2 : T2Space F.M := F.t2
local instance ancientMinimizerC1Sigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem exists_lRegularizedMin_contMDiffOn_one_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (x y : F.M) {tau : ℝ} (htau : 0 < tau) :
    ∃ (gamma : ℝ → F.M) (m : ℕ) (t : Fin (m + 1) → ℝ) (p : Fin m → F.M)
      (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i)),
      ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma (Icc 0 (Real.sqrt tau)) ∧
      Continuous gamma ∧ gamma 0 = x ∧ gamma (Real.sqrt tau) = y ∧
      Monotone t ∧ t 0 = 0 ∧ t (Fin.last m) = Real.sqrt tau ∧
      (∀ i, MapsTo gamma (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source) ∧
      (∀ i, EqOn (u i).toFun
        (fun r => extChartAt I (p i) (gamma (t i.castSucc + r)))
        (Icc (0 : ℝ) (partitionIntervalLength t i))) ∧
      IntervalIntegrable (lRegularizedLagrangian F.S 0 gamma) volume 0 (Real.sqrt tau) ∧
      lRegularizedAction F.S 0 gamma 0 (Real.sqrt tau) = lCost F.S 0 x y tau ∧
      ∀ delta : ℝ → F.M, ContMDiff 𝓘(ℝ, ℝ) I 1 delta →
        delta 0 = x → delta (Real.sqrt tau) = y →
        lRegularizedAction F.S 0 gamma 0 (Real.sqrt tau) ≤
          lRegularizedAction F.S 0 delta 0 (Real.sqrt tau) := by
  let _ : NeZero (Module.finrank ℝ E) := by
    obtain ⟨t, ht, z, hz⟩ := hF.notFlat
    exact ⟨Tensor0SBundle.finrank_ne_zero_of_normSq0S_ne_zero
      (F.S.base.metric t) z (by norm_num : 0 < 4) _ hz⟩
  let : TopologicalSpace.MetrizableSpace F.M := Manifold.metrizableSpace I F.M
  let : PseudoMetricSpace F.M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric F.M
  obtain ⟨gamma, m, t, p, u, hgamma, hga, hgb, ht, ht0, htl, hsrc, hrep,
    hint, heq, hmin⟩ := exists_lRegularizedMin_of_ancient F hF x y htau
  have hmin' : ∀ delta : ℝ → F.M, ContMDiff 𝓘(ℝ, ℝ) I 1 delta →
      delta 0 = gamma 0 → delta (Real.sqrt tau) = gamma (Real.sqrt tau) →
      lRegularizedAction F.S 0 gamma 0 (Real.sqrt tau) ≤
        lRegularizedAction F.S 0 delta 0 (Real.sqrt tau) := by
    intro delta hd hda hdb
    exact hmin delta hd (hda.trans hga) (hdb.trans hgb)
  have hc1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma (Icc 0 (Real.sqrt tau)) := by
    apply lMinCurve_c1_of_spatial_derivatives F.S F.isSolution 0 0 (Real.sqrt tau)
      (Real.sqrt_pos.mpr htau) t ht ht0 htl p gamma hgamma u hsrc hrep
      (Iic 0) (by simpa only [ancientTimeInterval_carrier] using (Subset.rfl : Iic (0 : ℝ) ⊆ Iic 0))
      ?_ ?_ ?_ ?_ hmin'
    · intro r hr
      simpa only [zero_sub, mem_Iic] using neg_nonpos.mpr (sq_nonneg r)
    · intro r hr
      rw [ancientTimeInterval_regular, mem_Iio, zero_sub]
      exact neg_neg_of_pos (sq_pos_of_pos hr.1)
    · intro q
      exact (solution_chartGramOp_spatial_fderiv_continuousOn_carrier F.S F.isSolution
        ancientTimeInterval_carrier ancientTimeInterval_regular q).mono
        (fun _ hz => ⟨hz.1, interior_subset hz.2⟩)
    · intro q
      exact (solution_chartScalar_fderiv_continuousOn_carrier F.S F.isSolution
        ancientTimeInterval_carrier ancientTimeInterval_regular q).mono
        (fun _ hz => ⟨hz.1, interior_subset hz.2⟩)
  exact ⟨gamma, m, t, p, u, hc1, hgamma, hga, hgb, ht, ht0, htl,
    hsrc, hrep, hint, heq, hmin⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientMinimizerC1.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientMinimizerInterior.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Filter MeasureTheory Set
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped ContDiff _root_.Manifold _root_.Topology

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
local instance ancientMinimizerInteriorTopology : TopologicalSpace F.M := F.topology
local instance ancientMinimizerInteriorCharted : ChartedSpace H F.M := F.charted
local instance ancientMinimizerInteriorSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientMinimizerInteriorT2 : T2Space F.M := F.t2
local instance ancientMinimizerInteriorSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem exists_lRegularizedMin_contMDiffOn_one_regularizedGeodesicOn_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (x y : F.M) {tau : ℝ} (htau : 0 < tau) :
    ∃ (gamma : ℝ → F.M) (m : ℕ) (t : Fin (m + 1) → ℝ) (p : Fin m → F.M)
      (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i)),
      ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma (Icc 0 (Real.sqrt tau)) ∧
      IsLRegularizedGeodesicOn F.S 0 gamma (Ioo 0 (Real.sqrt tau)) ∧
      Continuous gamma ∧ gamma 0 = x ∧ gamma (Real.sqrt tau) = y ∧
      Monotone t ∧ t 0 = 0 ∧ t (Fin.last m) = Real.sqrt tau ∧
      (∀ i, MapsTo gamma (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source) ∧
      (∀ i, EqOn (u i).toFun
        (fun r => extChartAt I (p i) (gamma (t i.castSucc + r)))
        (Icc (0 : ℝ) (partitionIntervalLength t i))) ∧
      IntervalIntegrable (lRegularizedLagrangian F.S 0 gamma) volume 0 (Real.sqrt tau) ∧
      lRegularizedAction F.S 0 gamma 0 (Real.sqrt tau) = lCost F.S 0 x y tau ∧
      ∀ delta : ℝ → F.M, ContMDiff 𝓘(ℝ, ℝ) I 1 delta →
        delta 0 = x → delta (Real.sqrt tau) = y →
        lRegularizedAction F.S 0 gamma 0 (Real.sqrt tau) ≤
          lRegularizedAction F.S 0 delta 0 (Real.sqrt tau) := by
  let _ : NeZero (Module.finrank ℝ E) := by
    obtain ⟨t, ht, z, hz⟩ := hF.notFlat
    exact ⟨Tensor0SBundle.finrank_ne_zero_of_normSq0S_ne_zero
      (F.S.base.metric t) z (by norm_num : 0 < 4) _ hz⟩
  let : TopologicalSpace.MetrizableSpace F.M := Manifold.metrizableSpace I F.M
  let : PseudoMetricSpace F.M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric F.M
  obtain ⟨gamma, m, t, p, u, hc1, hgamma, hga, hgb, ht, ht0, htl, hsrc, hrep,
    hint, heq, hmin⟩ := exists_lRegularizedMin_contMDiffOn_one_of_ancient F hF x y htau
  have hmin' : ∀ delta : ℝ → F.M, ContMDiff 𝓘(ℝ, ℝ) I 1 delta →
      delta 0 = gamma 0 → delta (Real.sqrt tau) = gamma (Real.sqrt tau) →
      lRegularizedAction F.S 0 gamma 0 (Real.sqrt tau) ≤
        lRegularizedAction F.S 0 delta 0 (Real.sqrt tau) := by
    intro delta hd hda hdb
    exact hmin delta hd (hda.trans hga) (hdb.trans hgb)
  have hgeo : IsLRegularizedGeodesicOn F.S 0 gamma (Ioo 0 (Real.sqrt tau)) := by
    apply lMinCurve_regularizedGeodesicOn_of_spatial_derivatives F.S F.isSolution 0 0 (Real.sqrt tau)
      t ht ht0 htl p gamma hgamma u hsrc hrep
      (Iic 0) (by simpa only [ancientTimeInterval_carrier] using (Subset.rfl : Iic (0 : ℝ) ⊆ Iic 0))
      ?_ ?_ ?_ ?_ hmin'
    · intro r hr
      simpa only [zero_sub, mem_Iic] using neg_nonpos.mpr (sq_nonneg r)
    · intro r hr
      rw [ancientTimeInterval_regular, mem_Iio, zero_sub]
      exact neg_neg_of_pos (sq_pos_of_pos hr.1)
    · intro q
      exact (solution_chartGramOp_spatial_fderiv_continuousOn_carrier F.S F.isSolution
        ancientTimeInterval_carrier ancientTimeInterval_regular q).mono
        (fun _ hz => ⟨hz.1, interior_subset hz.2⟩)
    · intro q
      exact (solution_chartScalar_fderiv_continuousOn_carrier F.S F.isSolution
        ancientTimeInterval_carrier ancientTimeInterval_regular q).mono
        (fun _ hz => ⟨hz.1, interior_subset hz.2⟩)
  exact ⟨gamma, m, t, p, u, hc1, hgeo, hgamma, hga, hgb, ht, ht0, htl,
    hsrc, hrep, hint, heq, hmin⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Filter MeasureTheory Set
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped ContDiff _root_.Manifold _root_.Topology

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
local instance ancientGlobalMinimizerInteriorTopology : TopologicalSpace F.M := F.topology
local instance ancientGlobalMinimizerInteriorCharted : ChartedSpace H F.M := F.charted
local instance ancientGlobalMinimizerInteriorSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientGlobalMinimizerInteriorT2 : T2Space F.M := F.t2
local instance ancientGlobalMinimizerInteriorSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem exists_lRegularizedMin_contMDiff_one_regularizedGeodesicOn_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (x y : F.M) {tau : ℝ} (htau : 0 < tau) :
    ∃ alpha : ℝ → F.M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧
      IsLRegularizedGeodesicOn F.S 0 alpha (Ioo 0 (Real.sqrt tau)) ∧ alpha 0 = x ∧ alpha (Real.sqrt tau) = y ∧
      lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) = lCost F.S 0 x y tau ∧
      ∀ delta : ℝ → F.M, ContMDiff 𝓘(ℝ, ℝ) I 1 delta →
        delta 0 = x → delta (Real.sqrt tau) = y →
        lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) ≤
          lRegularizedAction F.S 0 delta 0 (Real.sqrt tau) := by
  obtain ⟨gamma, m, t, p, u, hc1, hgeo, hgamma, hga, hgb, ht, ht0, htl,
    hsrc, hrep, hint, heq, hmin⟩ := exists_lRegularizedMin_contMDiffOn_one_regularizedGeodesicOn_of_ancient F hF x y htau
  obtain ⟨alpha, halpha, heqOn⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_extension_Icc (k := 1) hc1
  have hact : lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) =
      lRegularizedAction F.S 0 gamma 0 (Real.sqrt tau) := by
    apply lRegularizedAction_congr F.S 0
    intro s hs
    rw [uIoo_of_le (Real.sqrt_nonneg tau)] at hs
    exact heqOn ⟨hs.1.le, hs.2.le⟩
  have hgeoAlpha : IsLRegularizedGeodesicOn F.S 0 alpha (Ioo 0 (Real.sqrt tau)) := by
    apply hgeo.congr_of_eventuallyEq
    intro r hr
    exact heqOn.eventuallyEq_of_mem (mem_of_superset (isOpen_Ioo.mem_nhds hr) Ioo_subset_Icc_self)
  refine ⟨alpha, halpha, hgeoAlpha,
    (heqOn ⟨le_rfl, Real.sqrt_nonneg tau⟩).trans hga,
    (heqOn ⟨Real.sqrt_nonneg tau, le_rfl⟩).trans hgb,
    hact.trans heq, ?_⟩
  intro delta hd hda hdb
  rw [hact]
  exact hmin delta hd hda hdb

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientMinimizerInterior.lean ======
