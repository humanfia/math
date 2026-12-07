-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Measure/OpenSubtype.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/TerminalVolume.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Integration.Measure.PullbackCross
import Submission.DG.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
import Submission.DG.Topology.SigmaCompactOpen
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalMetricCompactComparison
import Submission.DG.Geometry.Comparison.BallCapture
import Submission.DG.Topology.Manifold.OpenSubtypeDiffeomorph
import Submission.DG.Geometry.Measure.OpenSubtypeVolume
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.EventData
import Submission.DG.Analysis.Integration.Measure.Riemannian.MetricConvergence
import Submission.DG.Analysis.Integration.Measure.Riemannian.Properties
import Submission.DG.Geometry.Measure.BallComparison
import Submission.DG.Geometry.Metric.Distance.MetricLocality

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/OpenSubtype.lean ======
section


namespace DifferentialGeometry.Integral.Measure

open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private def openSubtypePartialDiffeomorphOne (U : TopologicalSpace.Opens M) (hU : Nonempty U) :
    PartialDiffeomorph I I U M 1 where
  toPartialEquiv := (U.openPartialHomeomorphSubtypeCoe hU).toPartialEquiv
  open_source := isOpen_univ
  open_target := by simpa using U.isOpen
  contMDiffOn_toFun := (contMDiff_subtype_val (I := I) (U := U) (n := 1)).contMDiffOn
  contMDiffOn_invFun := by
    intro x hx
    have hxU : x ∈ U := by simpa using hx
    have hs : ContMDiffAt I I ∞ (U.openPartialHomeomorphSubtypeCoe hU).symm x := by
      apply (ContMDiffAt.subtypeVal_comp_iff U _ x).mp
      apply contMDiffAt_id.congr_of_eventuallyEq
      filter_upwards [U.isOpen.mem_nhds hxU] with y hy
      exact (U.openPartialHomeomorphSubtypeCoe hU).right_inv (by simpa using hy)
    exact hs.contMDiffWithinAt.of_le (by norm_num)

theorem map_riemannianVolumeMeasure_restrictOpen
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    Measure.map (Subtype.val : U → M)
      (riemannianVolumeMeasure (I := I) (M := U) (g.restrictOpen U)) =
      (riemannianVolumeMeasure (I := I) (M := M) g).restrict U := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  by_cases hU : Nonempty U
  · let Φ := openSubtypePartialDiffeomorphOne (I := I) U hU
    have hm : ∀ x ∈ Φ.source, ∀ v w, (g.restrictOpen U).inner x v w =
        g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) := by
      intro x _ v w
      change g.inner (x : M) v w =
        g.inner (x : M) (mfderiv I I (Subtype.val : U → M) x v)
          (mfderiv I I (Subtype.val : U → M) x w)
      rw [mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
    have hv := riemannianVolumeMeasure_partialIsometry (g.restrictOpen U) g Φ hm
    have hs : Φ.source = Set.univ := rfl
    have ht : Φ.target = U := by simp [Φ, openSubtypePartialDiffeomorphOne]
    rw [hs, Measure.restrict_univ, ht] at hv
    have hi : AEMeasurable Φ.symm ((riemannianVolumeMeasure (I := I) (M := M) g).restrict U) := by
      have hi' : AEMeasurable Φ.symm
          ((riemannianVolumeMeasure (I := I) (M := M) g).restrict Φ.target) :=
        Φ.contMDiffOn_invFun.continuousOn.aemeasurable Φ.open_target.measurableSet
      rwa [ht] at hi'
    rw [hv, AEMeasurable.map_map_of_aemeasurable
      continuous_subtype_val.measurable.aemeasurable hi]
    calc
      _ = Measure.map id ((riemannianVolumeMeasure (I := I) (M := M) g).restrict U) := by
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with y hy
        exact Φ.toPartialEquiv.right_inv (by simpa only [ht] using hy)
      _ = _ := Measure.map_id
  · let : IsEmpty U := not_nonempty_iff.mp hU
    have hUe : (U : Set M) = ∅ := by
      ext x
      exact ⟨fun hx => isEmptyElim (⟨x, hx⟩ : U), fun hx => hx.elim⟩
    have hz : riemannianVolumeMeasure (I := I) (M := U) (g.restrictOpen U) = 0 :=
      Subsingleton.elim _ _
    rw [hz, Measure.map_zero]
    exact (show (riemannianVolumeMeasure (I := I) (M := M) g).restrict U = 0 by
      rw [hUe, Measure.restrict_empty]).symm

end

end DifferentialGeometry.Integral.Measure
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/OpenSubtype.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/TerminalVolume.lean ======
section


noncomputable section

open Set Filter Manifold MeasureTheory
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u

variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

private local instance : MeasurableSpace P.Carrier := borel P.Carrier
private local instance : BorelSpace P.Carrier := ⟨rfl⟩
private local instance : MeasurableSpace G.terminalRegularOpen := borel G.terminalRegularOpen
private local instance : BorelSpace G.terminalRegularOpen := ⟨rfl⟩
private local instance : SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      G.terminalRegularOpen.isOpen)

theorem TerminalLimitMetric.tendsto_riemannianVolumeMeasure_compact
    (L : G.TerminalLimitMetric) {K : Set G.terminalRegularOpen} (hK : IsCompact K) :
    Tendsto (fun t => riemannianVolumeMeasure (I := ThreeModel) (M := G.terminalRegularOpen)
      ((G.flow.base.metric t).restrictOpen G.terminalRegularOpen) K)
      (𝓝[<] s) (𝓝 (riemannianVolumeMeasure (I := ThreeModel) (M := G.terminalRegularOpen) L.metric K)) := by
  let : SecondCountableTopology P.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace P.Carrier
  let : LocallyCompactSpace G.terminalRegularOpen :=
    ChartedSpace.locallyCompactSpace ThreeSpace G.terminalRegularOpen
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := ThreeModel) (M := G.terminalRegularOpen) L.metric) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts L.metric
  have hmetric : TendstoUniformlyOn
      (fun t x => metricDerivNorm 0
        ((G.flow.base.metric t).restrictOpen G.terminalRegularOpen) L.metric L.metric x)
      (fun _ => 0) (𝓝[<] s) K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨d, hd, hbound⟩ := L.converges K hK 0 ε hε
    filter_upwards [Ioo_mem_nhdsLT hd.2] with t ht
    intro x hx
    have hn : 0 ≤ metricDerivNorm 0
        ((G.flow.base.metric t).restrictOpen G.terminalRegularOpen) L.metric L.metric x :=
      Real.sqrt_nonneg _
    simpa only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hn] using hbound t ht x hx
  have hconv := tendsto_setLIntegral_of_dominated_convergence_of_metricDerivNorm
    (fun t => (G.flow.base.metric t).restrictOpen G.terminalRegularOpen) L.metric
    hK.measurableSet hmetric (fs := fun _ _ => (1 : ℝ≥0∞)) (f := fun _ => 1)
    (fun _ => 1)
    (Eventually.of_forall fun _ => aemeasurable_const)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => le_rfl)
    (by simpa only [lintegral_const, one_mul, Measure.restrict_apply_univ] using
      hK.measure_lt_top.ne)
    (Eventually.of_forall fun _ => tendsto_const_nhds)
  simpa only [lintegral_const, one_mul, Measure.restrict_apply_univ] using hconv

theorem TerminalLimitMetric.volume_compact_le_of_eventually_volume_le
    (L : G.TerminalLimitMetric) {K : Set G.terminalRegularOpen} (hK : IsCompact K)
    {V : ℝ≥0∞}
    (hV : ∀ᶠ t in 𝓝[<] s,
      riemannianVolumeMeasure (I := ThreeModel) (M := P.Carrier) (G.flow.base.metric t) univ ≤ V) :
    riemannianVolumeMeasure (I := ThreeModel) (M := G.terminalRegularOpen) L.metric K ≤ V := by
  apply le_of_tendsto (L.tendsto_riemannianVolumeMeasure_compact hK)
  filter_upwards [hV] with t ht
  have hmap := congrArg (fun μ : Measure P.Carrier => μ univ)
    (map_riemannianVolumeMeasure_restrictOpen (G.flow.base.metric t) G.terminalRegularOpen)
  rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ] at hmap
  exact ((measure_mono (subset_univ K)).trans hmap.le).trans
    ((measure_mono (subset_univ _)).trans ht)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

end

noncomputable section
open Set Filter Manifold MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}
private local instance : MeasurableSpace P.Carrier := borel P.Carrier
private local instance : BorelSpace P.Carrier := ⟨rfl⟩
private local instance : MeasurableSpace G.terminalRegularOpen := borel G.terminalRegularOpen
private local instance : BorelSpace G.terminalRegularOpen := ⟨rfl⟩
private local instance : SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel G.terminalRegularOpen.isOpen)

private theorem TerminalLimitMetric.eventually_ball_subset_compact_terminal_ball
    (L : G.TerminalLimitMetric) (p : G.terminalRegularOpen) {ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R)
    (hcompact : IsCompact (riemannianClosedBallOf L.metric p R)) :
    ∀ᶠ t in 𝓝[<] s,
      riemannianBallOf (G.flow.base.metric t) p.val ρ ⊆
        Subtype.val '' riemannianClosedBallOf L.metric p R := by
  let B : ℝ := R / ρ
  have hB : 1 < B := (lt_div_iff₀ hρ).mpr (by simpa only [one_mul] using hρR)
  have heps : 0 < B ^ 2 - 1 := by nlinarith
  obtain ⟨d, hd, hbound⟩ := L.exists_compact_quad_bound hcompact heps
  let F := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph ThreeModel
    G.terminalRegularOpen ⟨p⟩
  have hsource : riemannianClosedBallOf L.metric p R ⊆ F.source := subset_univ _
  filter_upwards [Ioo_mem_nhdsLT hd.2] with t ht
  have hlow : ∀ y ∈ riemannianClosedBallOf L.metric p R,
      ∀ v : TangentSpace ThreeModel y, L.metric.inner y v v ≤
        B ^ 2 * (G.flow.base.metric t).inner (F y)
          (mfderiv ThreeModel ThreeModel F y v) (mfderiv ThreeModel ThreeModel F y v) := by
    intro y hy v
    have hb := hbound t ht y hy v
    change L.metric.inner y v v ≤ (1 + (B ^ 2 - 1)) *
      (G.flow.base.metric t).inner y.val v v at hb
    have hdf : mfderiv ThreeModel ThreeModel F y v = v :=
      DifferentialGeometry.mfderiv_subtype_val_apply G.terminalRegularOpen y v
    rw [hdf]
    change L.metric.inner y v v ≤ B ^ 2 * (G.flow.base.metric t).inner y.val v v
    convert hb using 1
    ring
  have hcapture := DifferentialGeometry.PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower
    L.metric (G.flow.base.metric t) F p (hρ.trans hρR) (zero_lt_one.trans hB) hcompact hsource hlow
  have hradius : R / B = ρ := by
    dsimp only [B]
    field_simp [ne_of_gt (hρ.trans hρR)]
  rw [hradius] at hcapture
  exact hcapture

private theorem TerminalLimitMetric.le_volume_compact_of_eventually_ball_volume_ge
    (L : G.TerminalLimitMetric) (p : G.terminalRegularOpen) {ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R)
    (hcompact : IsCompact (riemannianClosedBallOf L.metric p R))
    {V : ℝ≥0∞}
    (hV : ∀ᶠ t in 𝓝[<] s, V ≤
      riemannianVolumeMeasure ThreeModel P.Carrier (G.flow.base.metric t)
        (riemannianBallOf (G.flow.base.metric t) p.val ρ)) :
    V ≤ riemannianVolumeMeasure ThreeModel G.terminalRegularOpen L.metric
      (riemannianClosedBallOf L.metric p R) := by
  apply ge_of_tendsto (L.tendsto_riemannianVolumeMeasure_compact hcompact)
  filter_upwards [hV, L.eventually_ball_subset_compact_terminal_ball p hρ hρR hcompact] with t hvt hcapture
  refine hvt.trans ((measure_mono hcapture).trans_eq ?_)
  let K := riemannianClosedBallOf L.metric p R
  have hKimage : MeasurableSet ((Subtype.val : G.terminalRegularOpen → P.Carrier) '' K) :=
    (hcompact.image continuous_subtype_val).measurableSet
  have heq := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset
    (G.flow.base.metric t) G.terminalRegularOpen hKimage (by rintro _ ⟨x, _, rfl⟩; exact x.property)
  have hpre : (Subtype.val : G.terminalRegularOpen → P.Carrier) ⁻¹'
      (Subtype.val '' K) = K := Subtype.val_injective.preimage_image K
  rw [hpre] at heq
  exact heq.symm

theorem TerminalLimitMetric.volume_ball_ge_of_eventually_volume_ball_ge
    (L : G.TerminalLimitMetric) (p : G.terminalRegularOpen) {r κ : ℝ} (hr : 0 < r)
    (hcompact : IsCompact (riemannianClosedBallOf L.metric p r))
    (hvolume : ∀ ρ : ℝ, 0 < ρ → ρ < r → ∀ᶠ t in 𝓝[<] s,
      ENNReal.ofReal κ * ENNReal.ofReal ρ ^ 3 ≤
        riemannianVolumeMeasure ThreeModel P.Carrier (G.flow.base.metric t)
          (riemannianBallOf (G.flow.base.metric t) p.val ρ)) :
    ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤
      riemannianVolumeMeasure ThreeModel G.terminalRegularOpen L.metric
        (riemannianBallOf L.metric p r) := by
  have hsmall (ρ : ℝ) (hρ : 0 < ρ) (hρr : ρ < r) :
      ENNReal.ofReal κ * ENNReal.ofReal ρ ^ 3 ≤
        riemannianVolumeMeasure ThreeModel G.terminalRegularOpen L.metric
          (riemannianBallOf L.metric p r) := by
    obtain ⟨R, hρR, hRr⟩ := exists_between hρr
    have hclosed : IsClosed (riemannianClosedBallOf L.metric p R) :=
      isClosed_le (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist L.metric p)
        continuous_const
    have hcpt : IsCompact (riemannianClosedBallOf L.metric p R) :=
      hcompact.of_isClosed_subset hclosed (riemannianClosedBallOf_mono L.metric p hRr.le)
    have hbound := L.le_volume_compact_of_eventually_ball_volume_ge p hρ hρR hcpt
      (hvolume ρ hρ hρr)
    refine hbound.trans (measure_mono ?_)
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hRr)
  have hlimit : Tendsto (fun ρ : ℝ => ENNReal.ofReal κ * ENNReal.ofReal ρ ^ 3)
      (𝓝[<] r) (𝓝 (ENNReal.ofReal κ * ENNReal.ofReal r ^ 3)) := by
    have hp := ((ENNReal.continuous_pow 3).comp ENNReal.continuous_ofReal).continuousAt.tendsto.mono_left
      (show 𝓝[<] r ≤ 𝓝 r from nhdsWithin_le_nhds)
    exact ENNReal.Tendsto.const_mul hp (Or.inr ENNReal.ofReal_ne_top)
  apply le_of_tendsto hlimit
  filter_upwards [Ioo_mem_nhdsLT hr] with ρ hρ
  exact hsmall ρ hρ.1 hρ.2

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

end

noncomputable section
open Set Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u

private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩
private local instance {P : OrientedThreeStage.{u}} {t₀ s : ℝ}
    (G : P.IncomingSlab t₀ s) : MeasurableSpace G.terminalRegularOpen :=
  borel G.terminalRegularOpen
private local instance {P : OrientedThreeStage.{u}} {t₀ s : ℝ}
    (G : P.IncomingSlab t₀ s) : BorelSpace G.terminalRegularOpen := ⟨rfl⟩
private local instance {P : OrientedThreeStage.{u}} {t₀ s : ℝ}
    (G : P.IncomingSlab t₀ s) : SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      G.terminalRegularOpen.isOpen)

theorem TerminalLimitMetric.normalized_volume_ball_ge_of_eventually_volume_ball_ge
    {P : OrientedThreeStage.{u}} {t₀ s : ℝ} {G : P.IncomingSlab t₀ s}
    (L : G.TerminalLimitMetric) (x y : G.terminalRegularOpen)
    {Q r a R κ : ℝ} (hQ : 0 < Q) (hr : 0 ≤ r) (ha : 0 < a)
    (hra : r + a ≤ R)
    (hcompact : IsCompact (riemannianClosedBallOf (scaleMetric Q hQ L.metric) x R))
    (hy : y ∈ riemannianClosedBallOf (scaleMetric Q hQ L.metric) x r)
    (hvolume : ∀ b : ℝ, 0 < b → b < a / Real.sqrt Q → ∀ᶠ t in 𝓝[<] s,
      ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
        riemannianVolumeMeasure ThreeModel P.Carrier (G.flow.base.metric t)
          (riemannianBallOf (G.flow.base.metric t) y.val b)) :
    ENNReal.ofReal (κ * a ^ 3) ≤
      riemannianVolumeMeasure ThreeModel G.terminalRegularOpen (scaleMetric Q hQ L.metric)
        (riemannianBallOf (scaleMetric Q hQ L.metric) y a) := by
  have hsqrt : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hradius : Real.sqrt Q * (a / Real.sqrt Q) = a := by
    field_simp
  have hsmall : IsCompact
      (riemannianClosedBallOf (scaleMetric Q hQ L.metric) y a) :=
    hcompact.of_isClosed_subset
      (isClosed_le (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist
        (scaleMetric Q hQ L.metric) y) continuous_const)
      (riemannianClosedBallOf_subset_of_add_radius_le (scaleMetric Q hQ L.metric)
        hr ha.le hra hy)
  have hphysical : IsCompact (riemannianClosedBallOf L.metric y (a / Real.sqrt Q)) := by
    rw [← riemannianClosedBallOf_scaleMetric Q hQ, hradius]
    exact hsmall
  have hv := L.volume_ball_ge_of_eventually_volume_ball_ge y
    (div_pos ha hsqrt) hphysical hvolume
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hscaled := (DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_ball_ge_scaleMetric_iff
    L.metric Q hQ y (a / Real.sqrt Q) (ENNReal.ofReal κ)).mpr (by simpa only [hdim] using hv)
  rw [hradius, hdim] at hscaled
  simpa only [ENNReal.ofReal_mul' (pow_nonneg ha.le 3), ENNReal.ofReal_pow ha.le] using hscaled

theorem normalized_inner_ball_volume_lower_bound_of_eventually_volume_ball_ge
    (P : ℕ → OrientedThreeStage.{u}) (t₀ s : ℕ → ℝ)
    (G : ∀ n, (P n).IncomingSlab (t₀ n) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric) (x : ∀ n, (G n).terminalRegularOpen)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n) (rho : ℝ)
    (hcompact : ∀ R : ℝ, 0 < R → R < rho → ∀ᶠ n in atTop,
      IsCompact (riemannianClosedBallOf (scaleMetric (Q n) (hQ n) (L n).metric) (x n) R))
    (hvolume : ∀ r R : ℝ, 0 < r → r < R → R < rho → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop,
        ∀ y ∈ riemannianClosedBallOf (scaleMetric (Q n) (hQ n) (L n).metric) (x n) r,
        ∀ b : ℝ, 0 < b → b < a / Real.sqrt (Q n) → ∀ᶠ t in 𝓝[<] s n,
          ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
            riemannianVolumeMeasure ThreeModel (P n).Carrier ((G n).flow.base.metric t)
              (riemannianBallOf ((G n).flow.base.metric t) y.val b)) :
    ∀ r R : ℝ, 0 < r → r < R → R < rho → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop,
        ∀ y ∈ riemannianClosedBallOf (scaleMetric (Q n) (hQ n) (L n).metric) (x n) r,
          ENNReal.ofReal (κ * a ^ 3) ≤
            riemannianVolumeMeasure ThreeModel (G n).terminalRegularOpen
              (scaleMetric (Q n) (hQ n) (L n).metric)
              (riemannianBallOf (scaleMetric (Q n) (hQ n) (L n).metric) y a) := by
  intro r R hr hrR hR C hC
  obtain ⟨a, κ, ha, hκ, hra, hac, hv⟩ := hvolume r R hr hrR hR C hC
  refine ⟨a, κ, ha, hκ, hra, hac, ?_⟩
  filter_upwards [hv, hcompact R (hr.trans hrR) hR] with n hn hcn y hy
  exact (L n).normalized_volume_ball_ge_of_eventually_volume_ball_ge
    (x n) y (hQ n) hr.le ha hra hcn hy (hn y hy)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/TerminalVolume.lean ======
