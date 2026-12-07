-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornFineCutNecksLongSlab.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/UniformDebitSurgeryStepOfFactory.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Contract.HornFineCutNecks
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HornSeparationFrontierScalar
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceConstants
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryNoncollapsingToSlab
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalNeckNormalization
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalScalarBall
import Batteries.Tactic.OpenPrivate
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Contract.PoincareHornCutoffRecordOfFineCutNecks
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessMonotone
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.CanonicalNeighborhood.UniformEstimates
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalMetricExistence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornFineCutNecksLongSlab.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u

variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem TerminalLimitMetric.ofReal_lt_riemannianEDistOf_of_gradientBoundBefore
    (L : G.TerminalLimitMetric) {Cgrad : ℝ≥0} {q M A : ℝ} (hqM : q ≤ M) (hM : 0 < M)
    (hA : 0 < A) (hgrad : G.GradientBoundBefore Cgrad q s) (x w : G.terminalRegularOpen)
    (hw : metricScalarAt L.metric w ≤ M) (hx7 : 7 * M ≤ metricScalarAt L.metric x)
    (hx : 18 * A ^ 2 * M ≤ localPropagationRadius Cgrad ^ 2 * metricScalarAt L.metric x) :
    ENNReal.ofReal (2 * A / Real.sqrt (metricScalarAt L.metric x)) <
      riemannianEDistOf L.metric x w := by
  set R := metricScalarAt L.metric x with hRdef
  have hR : 0 < R := by linarith
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hρ0 : 0 < localPropagationRadius Cgrad := localPropagationRadius_pos Cgrad.coe_nonneg
  have h2M : 0 < 2 * M := by linarith
  have hs2M : 0 < Real.sqrt (2 * M) := Real.sqrt_pos.mpr h2M
  have hrad : 3 * A / Real.sqrt R ≤ localPropagationRadius Cgrad / Real.sqrt (2 * M) := by
    rw [div_le_div_iff₀ hsR hs2M]
    have hsq : (3 * A * Real.sqrt (2 * M)) ^ 2 ≤
        (localPropagationRadius Cgrad * Real.sqrt R) ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt h2M.le, Real.sq_sqrt hR.le]
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  by_contra hle
  push Not at hle
  have hlt : riemannianEDistOf L.metric x w < ENNReal.ofReal (3 * A / Real.sqrt R) :=
    hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (div_lt_div_of_pos_right (by linarith) hsR))
  have hwlim := (L.tendsto_metricScalarAt w).eventually_lt_const
    (show metricScalarAt L.metric w < 2 * M by linarith)
  have hxlim := (L.tendsto_metricScalarAt x).eventually_const_lt (show 6 * M < R by linarith)
  have hev : ∀ᶠ t in 𝓝[<] s, False := by
    filter_upwards [Ioo_mem_nhdsLT G.lt, hwlim, hxlim, L.eventually_riemannianEDistOf_lt x w hlt]
      with t ht hwt hxt hd
    have hgrad' : ∀ z : P.Carrier, 2 * (2 * M) ≤ G.flow.scalar t z →
        ∀ v : TangentSpace ThreeModel z, |scalarDifferential G.flow t z v| ≤
          2 * (Cgrad : ℝ) * (G.flow.scalar t z * Real.sqrt (G.flow.scalar t z)) *
            Real.sqrt ((G.flow.base.metric t).inner z v v) := by
      intro z hz v
      have hb := hgrad z t ht (by linarith) v
      have hz0 : 0 ≤ G.flow.scalar t z := by linarith
      have hnn : 0 ≤ (Cgrad : ℝ) * G.flow.scalar t z * Real.sqrt (G.flow.scalar t z) *
          Real.sqrt ((G.flow.base.metric t).inner z v v) :=
        mul_nonneg (mul_nonneg (mul_nonneg Cgrad.coe_nonneg hz0) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)
      have heq : 2 * (Cgrad : ℝ) * (G.flow.scalar t z * Real.sqrt (G.flow.scalar t z)) *
          Real.sqrt ((G.flow.base.metric t).inner z v v) =
        2 * ((Cgrad : ℝ) * G.flow.scalar t z * Real.sqrt (G.flow.scalar t z) *
          Real.sqrt ((G.flow.base.metric t).inner z v v)) := by ring
      rw [heq]
      linarith
    have hball : (x : P.Carrier) ∈ riemannianClosedBallOf (G.flow.base.metric t) (w : P.Carrier)
        (localPropagationRadius Cgrad / Real.sqrt (2 * M)) := by
      change riemannianEDistOf (G.flow.base.metric t) (w : P.Carrier) (x : P.Carrier) ≤ _
      rw [riemannianEDistOf_comm]
      exact hd.le.trans (ENNReal.ofReal_le_ofReal hrad)
    have hwt' : G.flow.scalar t (w : P.Carrier) ≤ 2 * M := hwt.le
    have h3 := scalar_le_on_ball_of_gradient_bound G.flow Cgrad.coe_nonneg h2M hgrad' hwt' hball
    have hxt' : 6 * M < G.flow.scalar t (x : P.Carrier) := hxt
    linarith
  obtain ⟨t, ht⟩ := hev.exists
  exact ht

theorem TerminalLimitMetric.exists_normalizedNeck_of_eventually_strongNeck
    (L : G.TerminalLimitMetric) {Ctime : ℝ≥0} {q : ℝ} (hq : 0 < q)
    (hderiv : G.DerivativeBoundBefore Ctime q s) {phi : ℝ → ℝ}
    (hphi : Perelman.AdmissiblePinchingFunction phi)
    (hpinch : Perelman.PhiAlmostNonnegative G.flow (Ico a s) phi)
    (x : G.terminalRegularOpen) (hx : 0 < metricScalarAt L.metric x) {εc : ℝ} (hεc : 0 < εc)
    (hεc2 : εc < 1 / 2)
    (hev : ∀ᶠ τ in 𝓝[<] s, Nonempty (FiniteHorn.StrongNeck G.flow (εc / 8) x.1 τ)) :
    ∃ N : NormalizedNeck L.metric εc (⌊εc⁻¹⌋₊ + 1), N.center = x := by
  obtain ⟨τs, hτs⟩ := (𝓝[<] s).exists_seq_tendsto
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hτs.eventually hev)
  have hτ' : Tendsto (fun n => τs (n + n₀)) atTop (𝓝[<] s) :=
    hτs.comp (tendsto_add_atTop_nat n₀)
  have hinv2 : 2 < εc⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hεc]
    linarith
  have hinv : (εc / 8)⁻¹ = 8 * εc⁻¹ := by
    rw [inv_div, div_eq_mul_inv]
  have hfit : εc⁻¹ + 1 ≤ (εc / 8)⁻¹ := by
    rw [hinv]
    linarith
  have hk : ⌊εc⁻¹⌋₊ + 1 ≤ ⌈(εc / 8)⁻¹⌉₊ := by
    have h1 : ((⌊εc⁻¹⌋₊ : ℕ) : ℝ) + 1 ≤ ((⌈(εc / 8)⁻¹⌉₊ : ℕ) : ℝ) := by
      have hf := Nat.floor_le (inv_nonneg.mpr hεc.le)
      have hc' := Nat.le_ceil ((εc / 8)⁻¹)
      linarith
    exact_mod_cast h1
  obtain ⟨n, N, hN, -, -⟩ := (L.eventually_normalizedNeck_of_strongNecks_of_scalar_control hτ'
    hq (fun y t ht hy => hderiv y t ht hy) hphi hpinch x hx hεc (by linarith) (by linarith)
    hfit _ hk (fun n => (hn₀ (n + n₀) (by omega)).some)).exists
  exact ⟨N, hN⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.RetainedCoreHistory

universe u

theorem exists_terminal_scalar_bound_on_ball_of_final_slab :
    ∃ εcone : ℝ, 0 < εcone ∧ ∀ (κ C1 C2 : ℝ), 0 < κ → ∀ (Ctime Cgrad : ℝ≥0) {phi : ℝ → ℝ},
      Perelman.AdmissiblePinchingFunction phi → ∀ ε : ℝ, ε ≤ εcone → ∀ A : ℝ, 0 < A →
      ∃ Q Λ : ℝ, 1 ≤ Q ∧ 1 ≤ Λ ∧
      ∀ (H : RetainedCoreHistory.{u})
        (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
        (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
        (L : G.TerminalLimitMetric)
        (hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
          H.initialMetric (Fin.last H.eventCount)) {q ρ : ℝ}, 1 ≤ q → 0 < ρ →
        H.EventSlabsDerivative Ctime q (Fin.last H.eventCount) →
        G.DerivativeBoundBefore Ctime q s → G.GradientBoundBefore Cgrad q s →
        H.EventSlabsPinched phi →
        Perelman.PhiAlmostNonnegative G.flow (Ico (H.time (Fin.last H.eventCount)) s) phi →
        G.SpatiallyCanonicalBefore ε C1 C2 q s →
        (∀ t₀ ∈ Ioo (H.time (Fin.last H.eventCount)) s,
          H.TerminalNoncollapsedBefore hend G hG κ ρ t₀) →
        ∀ x : G.terminalRegularOpen, 2 * Λ * q ≤ metricScalarAt L.metric x →
          2 * Λ ^ 2 ≤ ρ ^ 2 * metricScalarAt L.metric x →
          2 * Λ < metricScalarAt L.metric x * (s - H.time (Fin.last H.eventCount)) →
          ∀ z ∈ riemannianBallOf L.metric x (5 * A / Real.sqrt (metricScalarAt L.metric x)),
            metricScalarAt L.metric z ≤ 2 * Q * metricScalarAt L.metric x := by
  refine ⟨coneAccuracy, coneAccuracy_pos, fun κ C1 C2 hκ Ctime Cgrad phi hphi ε hε A hA => ?_⟩
  obtain ⟨Q, Λ, hQ1, hΛ1, hQ⟩ :=
    exists_scalar_bound_at_distance_of_final_slab_window_of_le_coneAccuracy.{u} hε κ C1 C2 hκ
      Ctime Cgrad hphi (6 * A) (by positivity)
  refine ⟨Q, Λ, hQ1, hΛ1, ?_⟩
  intro H hend s G L hG q ρ hq1 hρ hderivH hderivG hgradG hpinchH hpinchG hcan hnc x hxq
    hxρ hxwin z hz
  set R := metricScalarAt L.metric x with hRdef
  have hR : 0 < R := by nlinarith
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hgap : 2 * Λ / R < s - H.time (Fin.last H.eventCount) :=
    (div_lt_iff₀ hR).mpr (by linarith)
  have hscal := Metric.tendsto_nhds.mp (L.tendsto_metricScalarAt x) (R / 10) (by positivity)
  apply le_of_tendsto (L.tendsto_metricScalarAt z)
  filter_upwards [hscal, L.eventually_riemannianEDistOf_lt x z hz,
    Ioo_mem_nhdsLT (show H.time (Fin.last H.eventCount) + 2 * Λ / R < s by linarith)]
    with t ht hdt hlate
  rw [Real.dist_eq] at ht
  have hts : t < s := hlate.2
  have hΛR : 0 < 2 * Λ / R := by positivity
  have hT : H.time (Fin.last H.eventCount) < t := by linarith [hlate.1]
  have hRt1 := abs_lt.mp ht
  set Rt := metricScalarAt (G.flow.base.metric t) (x : (H.stage (Fin.last H.eventCount)).Carrier)
    with hRt
  have hRtlo : 9 / 10 * R ≤ Rt := by linarith [hRt1.1]
  have hRthi : Rt ≤ 11 / 10 * R := by linarith [hRt1.2]
  have hRtpos : 0 < Rt := by linarith
  let S := G.closedPrefix t hT hts
  have hΛq : Λ * q < S.flow.scalar t x.1 := by
    change Λ * q < Rt
    linarith
  have hwin : H.time (Fin.last H.eventCount) ≤ t - Λ / S.flow.scalar t x.1 := by
    change H.time (Fin.last H.eventCount) ≤ t - Λ / Rt
    have hdiv : Λ / Rt ≤ 2 * Λ / R := by
      rw [div_le_div_iff₀ hRtpos hR]
      nlinarith
    linarith [hlate.1]
  have hρt : Λ ≤ ρ * Real.sqrt (S.flow.scalar t x.1) := by
    change Λ ≤ ρ * Real.sqrt Rt
    have hsq : Λ ^ 2 ≤ (ρ * Real.sqrt Rt) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hRtpos.le]
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  have hzball : z.1 ∈ riemannianBallOf (S.flow.base.metric t) x.1
      (6 * A / Real.sqrt (S.flow.scalar t x.1)) := by
    change riemannianEDistOf (G.flow.base.metric t) x.1 z.1 <
      ENNReal.ofReal (6 * A / Real.sqrt Rt)
    have hsRt : 0 < Real.sqrt Rt := Real.sqrt_pos.mpr hRtpos
    have hsqrt : Real.sqrt Rt ≤ 6 / 5 * Real.sqrt R := by
      have hsq : Real.sqrt Rt ^ 2 ≤ (6 / 5 * Real.sqrt R) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hRtpos.le, Real.sq_sqrt hR.le]
        nlinarith
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
    have hrad : 5 * A / Real.sqrt R ≤ 6 * A / Real.sqrt Rt := by
      rw [div_le_div_iff₀ hsR hsRt]
      nlinarith
    exact hdt.trans_le (ENNReal.ofReal_le_ofReal hrad)
  have hball := hQ H hend S hG x.1 q ρ hq1 hΛq hwin
    (fun y hy => hcan y t ⟨hT, hts⟩ hy) hderivH
    (fun y t' ht' hy => hderivG y t' ⟨ht'.1, ht'.2.trans hts⟩ hy)
    (fun y t' ht' hy => hgradG y t' ⟨ht'.1, ht'.2.trans hts⟩ hy) hpinchH
    (fun t' ht' => hpinchG t' ⟨ht'.1, ht'.2.trans hts⟩)
    (fun T hT' hTs hTle => hnc t ⟨hT, hts⟩ T hT' (hTs.trans hts) hTle) hρt z.1 hzball
  change metricScalarAt (G.flow.base.metric t) z.1 ≤ Q * Rt at hball
  change metricScalarAt (G.flow.base.metric t) z.1 ≤ 2 * Q * R
  nlinarith

theorem eventually_strongNeck_of_terminal_window
    (H : RetainedCoreHistory.{u}) (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (L : G.TerminalLimitMetric)
    (hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) {κ ρ δ Q₀ θ : ℝ} (hκ : 0 < κ) {phi : ℝ → ℝ}
    (hpinch : Perelman.PhiAlmostNonnegative G.flow (Ico (H.time (Fin.last H.eventCount)) s) phi)
    (hnc : ∀ t₀ ∈ Ioo (H.time (Fin.last H.eventCount)) s,
      H.TerminalNoncollapsedBefore hend G hG κ ρ t₀)
    (x : G.terminalRegularOpen) (hθ : 0 < θ) (hR : 0 < metricScalarAt L.metric x)
    (hQ₀ : 2 * Q₀ ≤ metricScalarAt L.metric x)
    (hlong : 4 * θ ≤ metricScalarAt L.metric x * (s - H.time (Fin.last H.eventCount)))
    (hev : ∀ᶠ τ in 𝓝[<] s, Q₀ ≤ G.flow.scalar τ x.1 →
      H.time (Fin.last H.eventCount) ≤ τ - θ / G.flow.scalar τ x.1 →
      Perelman.PhiAlmostNonnegative G.flow (Icc (τ - θ / G.flow.scalar τ x.1) τ) phi →
      (∀ (τ' : (RealTimeInterval.closedOpen _ s G.lt).FlowTime)
        (B : Perelman.FlowMetricBall G.flow τ'),
        τ - θ / G.flow.scalar τ x.1 ≤ τ' → (τ' : ℝ) ≤ τ → B.radius ≤ ρ →
          B.IsParabolicallyRmControlled → B.IsKappaNoncollapsed κ) →
      Nonempty (FiniteHorn.StrongNeck G.flow δ x.1 τ)) :
    ∀ᶠ τ in 𝓝[<] s, Nonempty (FiniteHorn.StrongNeck G.flow δ x.1 τ) := by
  set R := metricScalarAt L.metric x with hRdef
  have hlate : H.time (Fin.last H.eventCount) + 2 * θ / R < s := by
    have h : 2 * θ / R < s - H.time (Fin.last H.eventCount) := by
      rw [div_lt_iff₀ hR]
      linarith
    linarith
  have hscal := Metric.tendsto_nhds.mp (L.tendsto_metricScalarAt x) (R / 10) (by positivity)
  filter_upwards [hev, hscal, Ioo_mem_nhdsLT hlate] with τ h hτ hl
  rw [Real.dist_eq] at hτ
  have hτ1 := abs_lt.mp hτ
  have hRτlo : 9 / 10 * R ≤ G.flow.scalar τ x.1 := by
    change 9 / 10 * R ≤ metricScalarAt (G.flow.base.metric τ) x.1
    linarith [hτ1.1]
  have hRτpos : 0 < G.flow.scalar τ x.1 := by linarith
  have hθ' : θ / G.flow.scalar τ x.1 ≤ 2 * θ / R := by
    rw [div_le_div_iff₀ hRτpos hR]
    nlinarith
  have hwin : H.time (Fin.last H.eventCount) ≤ τ - θ / G.flow.scalar τ x.1 := by
    linarith [hl.1]
  have hat : H.time (Fin.last H.eventCount) < τ :=
    lt_of_le_of_lt hwin (sub_lt_self _ (div_pos hθ hRτpos))
  exact h (by linarith) hwin (fun t ht => hpinch t ⟨hwin.trans ht.1, ht.2.trans_lt hl.2⟩)
    (fun τ' B _ hτ' hr hB => H.isKappaNoncollapsed_of_terminalNoncollapsedBefore hend G hG hκ
      (hnc τ ⟨hat, hl.2⟩) τ' B hτ' hr hB)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.RetainedCoreHistory

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.TerminalCorePresentation

open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u

private theorem long_slab_threshold_bounds {Λb Q₀ A ρ ρ0 θB M R Qc T : ℝ} (hΛb : 1 ≤ Λb)
    (hQ₀ : 0 < Q₀) (hρ : 0 < ρ) (hρ0 : 0 < ρ0) (hM1 : 1 ≤ M) (hT : 0 < T)
    (hK : (16 + 2 * Λb + 2 * Λb ^ 2 / ρ ^ 2 + 2 * Q₀ + 18 * A ^ 2 / ρ0 ^ 2) * M ≤ Qc)
    (hQR : Qc ≤ R) (hlong : 2 * (2 * (Λb + θB)) ≤ Qc * T) :
    16 * M ≤ R ∧ 2 * Λb * M ≤ R ∧ 2 * Λb ^ 2 ≤ ρ ^ 2 * R ∧ 2 * Q₀ ≤ R ∧
      18 * A ^ 2 * M ≤ ρ0 ^ 2 * R ∧ 4 * (Λb + θB) ≤ R * T := by
  have hM0 : 0 ≤ M := by linarith
  have hX : 0 ≤ 2 * Λb ^ 2 / ρ ^ 2 := by positivity
  have hY : 0 ≤ 18 * A ^ 2 / ρ0 ^ 2 := by positivity
  have hexp : (16 + 2 * Λb + 2 * Λb ^ 2 / ρ ^ 2 + 2 * Q₀ + 18 * A ^ 2 / ρ0 ^ 2) * M =
      16 * M + 2 * Λb * M + 2 * Λb ^ 2 / ρ ^ 2 * M + 2 * Q₀ * M + 18 * A ^ 2 / ρ0 ^ 2 * M := by
    ring
  rw [hexp] at hK
  have hXM : 2 * Λb ^ 2 / ρ ^ 2 ≤ 2 * Λb ^ 2 / ρ ^ 2 * M := le_mul_of_one_le_right hX hM1
  have hYM : 0 ≤ 18 * A ^ 2 / ρ0 ^ 2 * M := mul_nonneg hY hM0
  have hΛM : 0 ≤ 2 * Λb * M := mul_nonneg (by linarith) hM0
  have hQM : 2 * Q₀ ≤ 2 * Q₀ * M := le_mul_of_one_le_right (by linarith) hM1
  refine ⟨by linarith, by linarith, ?_, by linarith, ?_, ?_⟩
  · have h : 2 * Λb ^ 2 / ρ ^ 2 ≤ R := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  · have h : 18 * A ^ 2 / ρ0 ^ 2 * M ≤ R := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
    linarith
  · have h := mul_le_mul_of_nonneg_right hQR hT.le
    linarith

theorem exists_fineCutNecks_of_long_terminal_slab :
    ∃ eta εcone : ℝ, 0 < eta ∧ 0 < εcone ∧
    ∀ {κ ρ : ℝ}, 0 < κ → 0 < ρ → ∀ (C1 C2 : ℝ) (Ctime Cgrad : ℝ≥0) {phi : ℝ → ℝ},
      Perelman.AdmissiblePinchingFunction phi → ∀ εbar : ℝ, εbar ≤ εcone →
    ∀ {εc : ℝ}, 0 < εc → εc < 1 / 2 →
    ∃ K θ : ℝ, 1 ≤ K ∧ 0 < θ ∧
    ∀ (H : RetainedCoreHistory.{u})
      (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
      (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
      (L : G.TerminalLimitMetric) (hsing : G.SingularEndpoint) (parameters : CutoffParameters)
      (hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
        H.initialMetric (Fin.last H.eventCount)) (q : ℝ),
      H.EventSlabsDerivative Ctime q (Fin.last H.eventCount) →
      G.DerivativeBoundBefore Ctime q s → G.GradientBoundBefore Cgrad q s →
      H.EventSlabsPinched phi →
      Perelman.PhiAlmostNonnegative G.flow (Ico (H.time (Fin.last H.eventCount)) s) phi →
      G.SpatiallyCanonicalBefore εbar C1 C2 q s →
      (∀ t₀ ∈ Ioo (H.time (Fin.last H.eventCount)) s,
        H.TerminalNoncollapsedBefore hend G hG κ ρ t₀) →
      ∀ {ε Λ : ℝ} (P : TerminalCorePresentation
        { stage := H.stage (Fin.last H.eventCount)
          startTime := H.time (Fin.last H.eventCount)
          endTime := s
          startTime_nonneg := H.toHistory.time_nonneg (Fin.last H.eventCount)
          startTime_lt_endTime := G.lt
          slab := G
          terminal := L
          singular := hsing
          parameters := parameters } ε Λ), ε ≤ eta →
      ∀ Qc : ℝ, K * max (Λ * (P.coreRadius ^ 2)⁻¹) (max q 1) ≤ Qc →
        2 * θ ≤ Qc * (s - H.time (Fin.last H.eventCount)) → P.FineCutNecks εc Qc := by
  obtain ⟨eta, heta, hthr⟩ :=
    exists_strongNeck_threshold_of_horn_point_at_slice_of_frontier_scalar_lt.{u}
  obtain ⟨εcone, hεcone, hballs⟩ :=
    RetainedCoreHistory.exists_terminal_scalar_bound_on_ball_of_final_slab.{u}
  refine ⟨eta, εcone, heta, hεcone, ?_⟩
  intro κ ρ hκ hρ C1 C2 Ctime Cgrad phi hphi εbar hεbar εc hεc hεc2
  obtain ⟨A, Q₀, θB, hA, hQ₀, hθB, hstrong⟩ :=
    hthr (delta := εc / 8) (by positivity) (by linarith) hκ hρ hphi
  obtain ⟨Qb, Λb, hQb, hΛb, hballH⟩ := hballs κ C1 C2 hκ Ctime Cgrad hphi εbar hεbar A hA
  have hρ0 : 0 < localPropagationRadius Cgrad := localPropagationRadius_pos Cgrad.coe_nonneg
  have hX : 0 ≤ 2 * Λb ^ 2 / ρ ^ 2 := by positivity
  have hY : 0 ≤ 18 * A ^ 2 / localPropagationRadius Cgrad ^ 2 := by positivity
  refine ⟨16 + 2 * Λb + 2 * Λb ^ 2 / ρ ^ 2 + 2 * Q₀ + 18 * A ^ 2 / localPropagationRadius Cgrad ^ 2,
    2 * (Λb + θB), by linarith, by positivity, ?_⟩
  intro H hend s G L hsing parameters hG q hderivH hderivG hgradG hpinchH hpinchG hcan hnc
    ε Λ P hε Qc hQc hlong c e x hx hQx
  have hQx' : Qc ≤ metricScalarAt L.metric x := hQx
  have hq1M : max q 1 ≤ max (Λ * (P.coreRadius ^ 2)⁻¹) (max q 1) := le_max_right _ _
  have hM1 : 1 ≤ max (Λ * (P.coreRadius ^ 2)⁻¹) (max q 1) := (le_max_right q 1).trans hq1M
  have hΛM : Λ * (P.coreRadius ^ 2)⁻¹ ≤ max (Λ * (P.coreRadius ^ 2)⁻¹) (max q 1) :=
    le_max_left _ _
  have hmono : q ≤ max q 1 := le_max_left q 1
  obtain ⟨h16, hΛbM, hΛρ, hQ₀R, hAR, hlongR⟩ := long_slab_threshold_bounds hΛb hQ₀ hρ hρ0 hM1
    (sub_pos.mpr G.lt) hQc hQx' hlong
  have hc : c ∈ P.component := by
    by_contra h
    exact (P.hornIndex_empty c h).false e
  obtain ⟨δN, kN, N, hNx, hδN, hkN⟩ := P.horn_spatial_neck c e x hx
  subst hNx
  have hR : 0 < metricScalarAt L.metric N.center := by linarith only [h16, hM1]
  have hscale : N.scale = metricScalarAt L.metric N.center := N.scale_scalar
  have hfs : ∀ w ∈ frontier (P.core c), 2 * metricScalarAt L.metric w < N.scale := by
    intro w hw
    have h : metricScalarAt L.metric w ≤ Λ * (P.coreRadius ^ 2)⁻¹ := P.frontier_scalar_le c hc hw
    rw [hscale]
    linarith only [h, hΛM, h16, hM1]
  have hfd : ∀ w ∈ frontier (P.core c), ENNReal.ofReal
      (2 * A / Real.sqrt (metricScalarAt L.metric N.center)) <
        riemannianEDistOf L.metric N.center w := by
    intro w hw
    have h : metricScalarAt L.metric w ≤ Λ * (P.coreRadius ^ 2)⁻¹ := P.frontier_scalar_le c hc hw
    exact L.ofReal_lt_riemannianEDistOf_of_gradientBoundBefore
      ((le_max_left q 1).trans hq1M) (by linarith only [hM1]) hA hgradG N.center w
      (h.trans hΛM) (by linarith only [h16, hM1]) hAR
  have hΛq : 2 * Λb * max q 1 ≤ metricScalarAt L.metric N.center :=
    (mul_le_mul_of_nonneg_left hq1M (by linarith only [hΛb])).trans hΛbM
  have hbd := hballH H hend G L hG (q := max q 1) (le_max_right _ _) hρ
    (fun j hj y t ht hy => hderivH j hj y t ht (hmono.trans_lt hy))
    (fun y t ht hy => hderivG y t ht (hmono.trans_lt hy))
    (fun y t ht hy => hgradG y t ht (hmono.trans_lt hy)) hpinchH hpinchG
    (fun y t ht hy => hcan y t ht (hmono.trans_lt hy)) hnc N.center hΛq hΛρ
    (by linarith only [hlongR, hθB, hΛb])
  have hev := hstrong P hε c hc e N hδN hkN (interior_subset hx) hfs hfd hbd
  have hev2 := H.eventually_strongNeck_of_terminal_window hend G L hG hκ hpinchG hnc N.center hθB
    hR hQ₀R (by linarith only [hlongR, hΛb]) hev
  obtain ⟨Nf, hNf⟩ := L.exists_normalizedNeck_of_eventually_strongNeck
    (lt_of_lt_of_le one_pos (le_max_right q 1))
    (fun y t ht hy => hderivG y t ht (hmono.trans_lt hy)) hphi hpinchG N.center hR hεc hεc2 hev2
  exact ⟨εc, _, Nf, hNf, le_rfl, le_rfl⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.TerminalCorePresentation
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornFineCutNecksLongSlab.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/UniformDebitSurgeryStepOfFactory.lean ======
section


open private RetainedCoreHistory.hasCanonicalCutoffRecords_of_appendEvent_eq from
  Submission.DG.Geometry.Flow.RicciFlow.Surgery.Contract.PoincareHornCutoffRecord

open private exists_horn_cutoff_record_with_uniform_volume_debit_of_fineCutNecks
  exists_poincareStandardDiscarded_of_retainedEvent_heq_of_spatiallyCanonical from
Submission.DG.Geometry.Flow.RicciFlow.Surgery.Contract.PoincareHornCutoffRecordOfFineCutNecks

set_option autoImplicit false

noncomputable section

open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Manifold
open DifferentialGeometry.PDE.RicciFlow.StandardCap DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

private local instance {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen ThreeModel G.terminalRegularOpen.isOpen)

open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open OneStepIncoming in
private theorem exists_horn_cutoff_record_of_fineCutNecks_of_le
    (P₀ : OrientedThreeStage.{u}) (g₀ : P₀.Metric) (η : ℝ) (hη : 0 < η) :
    ∃ (fixed : StaticCapScaffold) (recenterConstant : ℝ), 4 ≤ recenterConstant ∧
    ∃ εP εbar : ℝ, 0 < εP ∧ εP ≤ η ∧ 0 < εbar ∧ εbar < 1 / 11 ∧
    ∀ (Dtrace Dbig r tol : ℝ) (Ctime : ℝ≥0), Dtrace + 1 ≤ Dbig → 0 < tol → tol ≤ 1 / 1000 →
      StandardCap.transitionEnd + tol⁻¹ + 1 < r → 64 * (r + tol⁻¹) < Dtrace →
    ∃ εold δold : ℝ, 0 < εold ∧ 0 < δold ∧
    ∀ m : ℕ, ∀ accuracy : ℝ, 0 < accuracy → ∀ ηrecord : ℝ, 0 < ηrecord →
    ∃ δ εcut : ℝ, 0 < δ ∧ δ < 1 ∧ δ ≤ ηrecord ∧ 0 < εcut ∧ εcut ≤ εP ∧
    ∀ C1 C2 : ℝ, 1 ≤ C2 →
    ∃ C Λ : ℝ, 1 ≤ C ∧ 1 ≤ Λ ∧
    ∀ qcan originalCoreFloor protectedFloor Kfine : ℝ,
      0 < qcan → 0 < originalCoreFloor → 0 < protectedFloor → 0 ≤ Kfine →
    ∃ Q v : ℝ, 0 < Q ∧ 0 < v ∧ v = Q ^ (-3 / 2 : ℝ) ∧
    ∀ (p₀ : CutoffParameters), p₀.modelRadius = Dbig →
      ⌈tol⁻¹⌉₊ + 2 ≤ p₀.modelOrder → p₀.modelAccuracy ≤ εold →
    ∀ (H : RetainedCoreHistory.{u}) (initial : InitialIdentification P₀ g₀ H.toHistory),
      H.time (Fin.last H.eventCount) = H.horizon →
    ∀ ρold : ℝ, H.hasCanonicalCutoffRecords p₀ δold ρold →
    ∀ (s : ℝ)
      (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
      (L : G.TerminalLimitMetric) (hsing : G.SingularEndpoint)
      (stepParameters : CutoffParameters),
    G.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount) →
    let D : OneStepIncoming := {
      stage := H.stage (Fin.last H.eventCount)
      startTime := H.time (Fin.last H.eventCount)
      endTime := s
      startTime_nonneg := H.toHistory.time_nonneg (Fin.last H.eventCount)
      startTime_lt_endTime := G.lt
      slab := G
      terminal := L
      singular := hsing
      parameters := stepParameters }
    (∀ j : Fin H.eventCount, ∀ y : (H.stage j.castSucc).Carrier,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        qcan < (H.toHistory.event j).incoming.flow.scalar t y →
        |derivWithin (fun v => (H.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * (H.toHistory.event j).incoming.flow.scalar t y ^ 2) →
    (∀ y, ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) s, qcan < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ Ctime * G.flow.scalar t y ^ 2) →
    originalCoreFloor ≤ D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime →
    protectedFloor ≤ D.parameters.protectedRadius D.endTime →
    G.SpatiallyCanonicalBefore εbar C1 C2 qcan s →
    (∀ (ρ : ℝ → ℝ) (hρ : ∀ t, 0 ≤ t → 0 < ρ t)
      (P : TerminalCorePresentation (D.withNeckRadius ρ hρ) εP Λ),
      Kfine * max (Λ * (P.coreRadius ^ 2)⁻¹) (max qcan 1) ≤ Q → P.FineCutNecks εcut Q) →
    ∃ (ρ : ℝ → ℝ) (hρ : ∀ t, 0 ≤ t → 0 < ρ t),
      (∀ t, 0 ≤ t → ρ t ≤ D.parameters.neckRadius t) ∧
      (Antitone D.parameters.neckRadius → Antitone ρ) ∧
      (AntitoneOn D.parameters.neckRadius (Ici 0) → AntitoneOn ρ (Ici 0)) ∧
      (HasRecenterConstants.{u} D.parameters →
        HasRecenterConstants.{u} (D.withNeckRadius ρ hρ).parameters) ∧
      D.parameters.delta D.endTime * ρ D.endTime ≤ D.parameters.protectedRadius D.endTime ∧
      let D' := D.withNeckRadius ρ hρ
      ∃ P : TerminalCorePresentation D' εP Λ,
        P.coreRadius = D.parameters.delta D.endTime * ρ D.endTime ∧
        qcan < (P.coreRadius ^ 2)⁻¹ ∧
        (P.coreRadius ^ 2)⁻¹ ≤
          max (max ((D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime)^2)⁻¹
            ((D.parameters.protectedRadius D.endTime)^2)⁻¹) (4 * (max (C * qcan) 0 + 1) / C) ∧
        (∀ x : D.slab.terminalRegularOpen,
          metricScalarAt D.terminal.metric x ≤ ((D.parameters.protectedRadius D.endTime)^2)⁻¹ →
            ∃ c ∈ P.component, x ∈ interior (P.core c)) ∧
        (∀ c e, ∃ (p : D.slab.terminalRegularOpen)
          (N : SpatialNeck D.terminal.metric (1 / 156000) p) (level : ℝ),
          |level| ≤ 3 ∧ metricScalarAt D.terminal.metric p ≤ 2 * Λ * (P.coreRadius ^ 2)⁻¹ ∧
          ∀ y, P.horn c e (y, 0) = N.map (y, level)) ∧
      ∃ (Qout : OrientedThreeStage.{u})
        (E : MetricCutCapEvent D'.stage Qout D'.startTime D'.endTime)
        (hOld : E.old = E.transition.trace.retainedCore)
        (K : RetainedCoreHistory.{u}) (initialK : InitialIdentification P₀ g₀ K.toHistory)
        (i : Fin K.eventCount) (parameters : CutoffParameters)
        (n : ℕ) (δOriginal : Fin n → ℝ) (kOriginal : Fin n → ℕ)
        (NOriginal : ∀ j, NormalizedNeck (K.toHistory.event i).terminal.metric
          (δOriginal j) (kOriginal j))
        (hδOriginal : ∀ j, δOriginal j ≤ δ)
        (rotation : Fin n → ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace)
        (hmark : ∀ j, DifferentialGeometry.Geometry.sphereDiffeo (n := 2) (rotation j)
          spherePoint = (NOriginal j).sphereMark)
        (side : Fin n → Bool)
        (horder : ∀ j, max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4) ≤ kOriginal j)
        (hδ1 : δ < 1)
        (Nrecord : (K.toHistory.event i).transition.trace.tubes.Index →
          NormalizedNeck (K.toHistory.event i).terminal.metric δ
            (max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)))
        (eOriginal : Fin n ≃ (K.toHistory.event i).transition.trace.tubes.Index),
        0 < Q ∧ E.incoming = D'.slab ∧ HEq E.terminal D'.terminal ∧
        E.transition.boundaryFrameReversing ∧
        initial.IsPrefixOf initialK ∧ K.horizon = D'.endTime ∧ K.eventCount = H.eventCount + 1 ∧
        K.time (Fin.last K.eventCount) = D'.endTime ∧ K.stage (Fin.last K.eventCount) = Qout ∧
        HEq (K.initialMetric (Fin.last K.eventCount)) E.outputMetric ∧
        i.val = H.eventCount ∧ K.stage i.castSucc = D'.stage ∧ K.time i.castSucc = D'.startTime ∧
        K.stage i.succ = Qout ∧ K.time i.succ = D'.endTime ∧
        HEq (K.coreEvent i) (E.toRetainedCoreEvent hOld) ∧
        (∃ (Eappend : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Qout
            (H.time (Fin.last H.eventCount)) D'.endTime)
          (hOldAppend : Eappend.old = Eappend.transition.trace.retainedCore)
          (hInitial : Eappend.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
            H.initialMetric (Fin.last H.eventCount)),
          HEq Eappend E ∧ K = H.appendEvent Eappend.incoming.lt
            (Eappend.toRetainedCoreEvent hOldAppend) hInitial) ∧
        parameters.delta = (fun _ => δ) ∧ parameters.protectedRadius = (fun _ => P.coreRadius) ∧
        parameters.neckRadius = (fun _ => D'.parameters.neckRadius D'.endTime) ∧
        parameters.fixed = fixed ∧ parameters.recenterConstant = recenterConstant ∧
        parameters.modelOrder = m ∧ parameters.modelRadius = Dbig ∧
        parameters.modelAccuracy = accuracy ∧
        (∀ x : E.incoming.terminalRegularOpen,
          metricScalarAt E.terminal.metric x ≤ ((parameters.protectedRadius D'.endTime) ^ 2)⁻¹ →
          x.val ∈ interior (Subtype.val '' E.old)) ∧
        (∀ c : ConnectedComponents E.transition.trace.tubes.core,
          (∃ x : E.transition.trace.tubes.core,
            ConnectedComponents.mk x = c ∧ x ∈ E.transition.trace.retainedCore) →
          ∃ x : E.incoming.terminalRegularOpen,
            ∃ hx : x.val ∈ E.transition.trace.tubes.core,
              ConnectedComponents.mk ⟨x.val, hx⟩ = c ∧ metricScalarAt E.terminal.metric x ≤
                ((parameters.protectedRadius D'.endTime) ^ 2)⁻¹) ∧
        (∀ j, (NOriginal j).scale = Q) ∧
        (∀ j, δOriginal j ≤ 2 * εcut ∧ ⌊εcut⁻¹⌋₊ + 1 ≤ kOriginal j) ∧
        (∀ j, Nrecord (eOriginal j) =
          (((NOriginal j).monoDelta (hδOriginal j) hδ1).rotatedDatum
            (rotation j) (hmark j) (side j)).oriented.toNormalizedNeck.lowerOrder (horder j)) ∧
        (∀ j (z : TubeDomain) (hz : (z.1, z.2.val) ∈ neckBuffer δ),
          (K.toHistory.event i).transition.trace.tubes.tube j z =
            ((Nrecord j).chart ⟨(z.1, z.2.val), hz⟩).val) ∧
        (∃ Record : GeometricCutoffRecord K.toHistory i parameters,
          Record.delta = (fun _ => δ) ∧
          Record.order = (fun _ => max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)) ∧
          HEq Record.neck Nrecord ∧ (∀ j, (Record.neck j).scale = Q) ∧
          (∀ b, (Record.static b).hasCanonicalWindow) ∧
          E.poincareStandardDiscarded ∧ (K.toHistory.event i).poincareStandardDiscarded ∧
          (p₀.fixed = fixed → p₀.recenterConstant = recenterConstant →
            p₀.modelOrder = m → p₀.modelAccuracy = accuracy → ηrecord ≤ δold →
            D.parameters.neckRadius D.endTime ≤ ρold →
              K.hasCanonicalCutoffRecords p₀ δold ρold)) ∧
        (∃ Kvol : Set D'.slab.terminalRegularOpen, IsCompact Kvol ∧
          riemannianVolumeMeasure ThreeModel Qout.Carrier E.outputMetric univ + ENNReal.ofReal
            ((Nat.card E.transition.trace.tubes.Index : ℝ) * v) ≤
          riemannianVolumeMeasure ThreeModel D'.slab.terminalRegularOpen D'.terminal.metric
            Kvol) ∧
        (∀ q ∈ E.capRegion, Q / 4 ≤ metricScalarAt E.outputMetric q) := by
  obtain ⟨fixed, c, hc, εcoarse, hεcoarse, hfactory⟩ :=
    exists_horn_cutoff_record_with_uniform_volume_debit_of_fineCutNecks P₀ g₀
  obtain ⟨eta, heta, htopology⟩ :=
    exists_poincareStandardDiscarded_of_retainedEvent_heq_of_spatiallyCanonical.{u}
  have hεP : 0 < min (min εcoarse eta) η := lt_min (lt_min hεcoarse heta) hη
  obtain ⟨εbar, hεbar, hεbarSmall, hεbarP, hgeometry⟩ :=
    exists_neckRadius_terminalCorePresentation_with_radius_lower_bound_of_spatiallyCanonical.{u}
      hεP
  have hεbarTop : εbar ≤ eta := by
    have hPeta : min (min εcoarse eta) η ≤ eta :=
      (min_le_left _ _).trans (min_le_right _ _)
    linarith
  refine ⟨fixed, c, hc, min (min εcoarse eta) η, εbar, hεP, min_le_right _ _, hεbar,
    hεbarSmall, ?_⟩
  intro Dtrace Dbig r tol Ctime hmargin htol htolsmall hr hfit
  obtain ⟨εold, δold, hεold, hδold, hfactory⟩ :=
    hfactory Dtrace Dbig r tol Ctime hmargin htol htolsmall hr hfit
  refine ⟨εold, δold, hεold, hδold, ?_⟩
  intro m accuracy haccuracy ηrecord hηrecord
  obtain ⟨δ, ε₀, Λq, hδ, hδ1, hδη, hε₀, hΛq, hmake⟩ :=
    hfactory m accuracy haccuracy (min ηrecord εbar) (lt_min hηrecord hεbar)
  have hδrecord : δ ≤ ηrecord := hδη.trans (min_le_left _ _)
  have hδbar : δ ≤ εbar := hδη.trans (min_le_right _ _)
  have hεcut : 0 < min (min (min εcoarse eta) η) ε₀ := lt_min hεP hε₀
  refine ⟨δ, min (min (min εcoarse eta) η) ε₀, hδ, hδ1, hδrecord, hεcut, min_le_left _ _, ?_⟩
  intro C1 C2 hC2
  obtain ⟨C, Λ, hC, hΛ, hgeometry⟩ := hgeometry C1 C2 hC2
  refine ⟨C, Λ, hC, hΛ, ?_⟩
  intro qcan originalCoreFloor protectedFloor Kfine hqcan hcoreFloor hprotectedFloor hKfine
  obtain ⟨radiusFloor, hradiusFloor, hgeometry⟩ :=
    hgeometry (C * qcan) originalCoreFloor protectedFloor
      (mul_pos (zero_lt_one.trans_le hC) hqcan) hcoreFloor hprotectedFloor
  obtain ⟨Q, v, hQ, hv, -, hQlower, hvQ, hmake⟩ :=
    hmake qcan hqcan Λ radiusFloor hΛ hradiusFloor
      (max (C2 ^ 2 * (radiusFloor ^ 2)⁻¹) (Kfine * max (Λ * (radiusFloor ^ 2)⁻¹) (max qcan 1)))
  refine ⟨Q, v, hQ, hv, hvQ, ?_⟩
  intro p₀ hpD hpm hpε H initial htime ρold hInv s G L hsing stepParameters hinit D
    hderiv hfinal hcore hprotected hcanonical hfine
  have hgeo : D.slab.SpatiallyCanonicalBefore εbar C1 C2 (C * qcan) D.endTime := by
    intro y t ht hy
    exact hcanonical y t ht ((le_mul_of_one_le_left hqcan.le hC).trans_lt hy)
  obtain ⟨ρ, hρ, hρle, hmono, hmonoOn, hrecenter, hprotect, P, hradius,
    hfloor, _, hscale, hupper, hlow, hbase⟩ := hgeometry D hcore hprotected hgeo
  have hqcore : qcan < (P.coreRadius ^ 2)⁻¹ :=
    (mul_lt_mul_iff_right₀ (zero_lt_one.trans_le hC)).mp hscale
  have hinvle : (P.coreRadius ^ 2)⁻¹ ≤ (radiusFloor ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hradiusFloor)
      ((sq_le_sq₀ hradiusFloor.le P.coreRadius_pos.le).mpr hfloor)
  have hQtop : C2 ^ 2 * (P.coreRadius ^ 2)⁻¹ < Q :=
    (mul_le_mul_of_nonneg_left hinvle (sq_nonneg C2)).trans_lt
      ((le_max_left _ _).trans_lt hQlower)
  have hfineP : Kfine * max (Λ * (P.coreRadius ^ 2)⁻¹) (max qcan 1) ≤ Q := by
    have hmax : max (Λ * (P.coreRadius ^ 2)⁻¹) (max qcan 1) ≤
        max (Λ * (radiusFloor ^ 2)⁻¹) (max qcan 1) :=
      max_le_max (mul_le_mul_of_nonneg_left hinvle (zero_le_one.trans hΛ)) le_rfl
    exact (mul_le_mul_of_nonneg_left hmax hKfine).trans
      ((le_max_right _ _).trans_lt hQlower).le
  refine ⟨ρ, hρ, hρle, hmono, hmonoOn, hrecenter, hprotect, P, hradius,
    hqcore, hupper, hlow, hbase, ?_⟩
  obtain ⟨Qout, E, hOld, K, initialK, i, parameters, n, δOriginal, kOriginal, NOriginal,
    hδOriginal, rotation, hmark, side, horder, hδ1', Nrecord, eOriginal,
    hQpos, hG, hL, hBoundary, hprefix, hhor, hcount, hlasttime, hlaststage, hlastmetric,
    hi, hsrc, hsrcTime, hout, houtTime, hEvent, happend, hpδ, hpR, hpρ, hpFixed, hpC,
    hpM, hpDnew, hpAcc, hprotectedNew, hretained, hNscale, hsource, hNrecord, hTube,
    hrecord, hvol, hcap⟩ :=
    hmake p₀ hpD hpm hpε H initial htime ρold hInv s G L hsing
      (stepParameters.withNeckRadius ρ hρ) hinit hderiv hfinal P
      ((min_le_left _ _).trans (min_le_left _ _)) hεcut
      (min_le_left _ _) (min_le_right _ _) (hfine ρ hρ P hfineP) le_rfl hfloor
  obtain ⟨Record, hRecordDelta, hRecordOrder, hRecordNeck, hRecordScale, hRecordWindows⟩ :=
    hrecord
  have hcanE : E.incoming.SpatiallyCanonicalBefore εbar C1 C2 qcan D.endTime := by
    rw [hG]
    exact hcanonical
  have hderivE : E.incoming.DerivativeBoundBefore Ctime qcan D.endTime := by
    rw [hG]
    exact hfinal
  obtain ⟨hstdE, hstdK⟩ := htopology εbar hεbarTop E
    hsrc hout hsrcTime houtTime hOld hEvent hBoundary parameters Record C1 C2 qcan
    (P.coreRadius ^ 2)⁻¹ Q hC2 hqcan hqcore hQtop
    (by rw [hpR]) (by intro j; rw [hRecordDelta]; exact hδbar) hRecordScale hcanE Ctime hderivE
  refine ⟨Qout, E, hOld, K, initialK, i, parameters, n, δOriginal, kOriginal, NOriginal,
    hδOriginal, rotation, hmark, side, horder, hδ1', Nrecord, eOriginal,
    hQpos, hG, hL, hBoundary, hprefix, hhor, hcount, hlasttime, hlaststage, hlastmetric,
    hi, hsrc, hsrcTime, hout, houtTime, hEvent, happend, hpδ, hpR, hpρ, hpFixed, hpC,
    hpM, hpDnew, hpAcc, hprotectedNew, hretained, hNscale, hsource, hNrecord, hTube,
    ⟨Record, hRecordDelta, hRecordOrder, hRecordNeck, hRecordScale, hRecordWindows,
      hstdE, hstdK, ?_⟩, hvol, hcap⟩
  intro hfixed hrecenter hmodelOrder hmodelAccuracy hηold hρold
  obtain ⟨Eappend, hOldAppend, hInitial, _, hK⟩ := happend
  apply RetainedCoreHistory.hasCanonicalCutoffRecords_of_appendEvent_eq H K Eappend hOldAppend
    hInitial hK i hi hInv Record (hpFixed.trans hfixed.symm) (hpDnew.trans hpD.symm)
    (hpM.trans hmodelOrder.symm) (hpAcc.trans hmodelAccuracy.symm)
    (hpC.trans hrecenter.symm) hRecordWindows
  · rw [hpδ]
    exact hδrecord.trans hηold
  · rw [hpρ]
    exact (hρle D.endTime (D.startTime_nonneg.trans D.startTime_lt_endTime.le)).trans hρold

private theorem fineCutNecks_of_le {D : OneStepIncoming.{u}} {ε Λ : ℝ}
    {P : TerminalCorePresentation D ε Λ} {εc εc' Qc : ℝ} (hεc : 0 < εc) (hle : εc ≤ εc')
    (hP : P.FineCutNecks εc Qc) : P.FineCutNecks εc' Qc := by
  intro c e x hx hQ
  obtain ⟨δ, k, N, hN, hδ, hk⟩ := hP c e x hx hQ
  exact ⟨δ, k, N, hN, hδ.trans hle,
    (Nat.add_le_add_right (Nat.floor_le_floor (inv_anti₀ hεc hle)) 1).trans hk⟩

private theorem hasCanonicalCutoffRecords_of_le
    {H : RetainedCoreHistory.{u}} {p₀ : CutoffParameters} {δ δ' ρ ρ' : ℝ} (hδ : δ ≤ δ')
    (hρ : ρ ≤ ρ') (hH : H.hasCanonicalCutoffRecords p₀ δ ρ) :
    H.hasCanonicalCutoffRecords p₀ δ' ρ' := by
  obtain ⟨p, h1, h2, h3, h4, h5, records, hw, hd, hn⟩ := hH
  exact ⟨p, h1, h2, h3, h4, h5, records, hw, fun i => (hd i).trans hδ, fun i => (hn i).trans hρ⟩

private theorem exists_compact_volume_debit_of_incoming_eq {P Q : OrientedThreeStage.{u}}
    {a s : ℝ} (E : MetricCutCapEvent P Q a s) (G : P.IncomingSlab a s)
    (L : G.TerminalLimitMetric) (hG : E.incoming = G) (hL : HEq E.terminal L) (X : ℝ≥0∞)
    (h : ∃ F : Set G.terminalRegularOpen, IsCompact F ∧
      X ≤ riemannianVolumeMeasure ThreeModel G.terminalRegularOpen L.metric F) :
    ∃ F : Set E.incoming.terminalRegularOpen, IsCompact F ∧
      X ≤ riemannianVolumeMeasure ThreeModel E.incoming.terminalRegularOpen
        E.terminal.metric F := by
  subst hG
  cases eq_of_heq hL
  exact h

theorem uniformDebitSurgeryStepStrong_of_long_slabs
    (P₀ : OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (hlong : ∀ B θ : ℝ, 0 < B → 0 < θ → ∃ Qθ : ℝ,
      ∀ H : RetainedCoreHistory.{u}, InitialIdentification P₀ g₀ H.toHistory → H.horizon < B →
      ∀ (s : ℝ)
        (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s),
        s ≤ B → G.flow.base.metric (H.time (Fin.last H.eventCount)) =
          H.initialMetric (Fin.last H.eventCount) → G.SingularEndpoint →
        ∀ Qc : ℝ, Qθ ≤ Qc → 2 * θ ≤ Qc * (s - H.time (Fin.last H.eventCount))) :
    UniformDebitSurgeryStepStrong P₀ g₀ := by
  obtain ⟨eta, εcone, heta, hεcone, hB12⟩ :=
    TerminalCorePresentation.exists_fineCutNecks_of_long_terminal_slab.{u}
  obtain ⟨fixed, c, hc, εP, εF, hεP, hεPη, hεF, hεF11, hF⟩ :=
    exists_horn_cutoff_record_of_fineCutNecks_of_le P₀ g₀ eta heta
  obtain ⟨Φ, hΦ, hpinch⟩ :=
    Perelman.exists_admissiblePinchingFunction_for_identified_incomingSlabs P₀ g₀
  intro B εbar hB hεbar
  refine ⟨c, by linarith, ?_⟩
  intro Ctime
  have hε : 0 < min εbar (min εF εcone) := lt_min hεbar (lt_min hεF hεcone)
  have hεεF : min εbar (min εF εcone) ≤ εF := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨min εbar (min εF εcone), hε, hεεF.trans_lt hεF11, min_le_left _ _, ?_⟩
  intro C1 C2 C1s C2s qcan τmin δmax ρmax εcap Dcap mcap Cgrad κ a₀ _ _ _ hC2s hqcan _
    hδmax hρmax hεcap hDcap hκ _
  obtain ⟨r, hr⟩ : ∃ r : ℝ, StandardCap.transitionEnd + (1 / 1000 : ℝ)⁻¹ + 1 < r :=
    ⟨_, lt_add_one _⟩
  obtain ⟨Dtrace, hDtrace⟩ : ∃ Dtrace : ℝ, 64 * (r + (1 / 1000 : ℝ)⁻¹) < Dtrace :=
    ⟨_, lt_add_one _⟩
  obtain ⟨εold, δold, hεold, hδold, hF⟩ := hF Dtrace (max Dcap (Dtrace + 1)) r (1 / 1000)
    Ctime (le_max_right _ _) (by norm_num) le_rfl hr hDtrace
  obtain ⟨δ, εcut, -, -, hδη, hεcut, -, hF⟩ :=
    hF (max mcap (⌈(1 / 1000 : ℝ)⁻¹⌉₊ + 2)) (min εold εcap) (lt_min hεold hεcap)
      (min δold δmax) (lt_min hδold hδmax)
  have hεc : 0 < min εcut (1 / 4) := lt_min hεcut (by norm_num)
  obtain ⟨K, θ, hK, hθ, hfineK⟩ := hB12 hκ hε C1s C2s Ctime Cgrad hΦ (min εbar (min εF εcone))
    ((min_le_right _ _).trans (min_le_right _ _)) hεc
    ((min_le_right _ _).trans_lt (by norm_num))
  obtain ⟨Qθ, hQθ⟩ := hlong B θ hB hθ
  obtain ⟨C, Λ, -, -, hF⟩ := hF C1s C2s hC2s
  have hρb : 0 < min ρmax 1 := lt_min hρmax one_pos
  have hKfine : 0 ≤ max K Qθ := le_max_of_le_left (zero_le_one.trans hK)
  obtain ⟨Q, v, -, hv, -, hF⟩ := hF qcan (1 / 2 * min ρmax 1) 1 (max K Qθ) hqcan
    (by positivity) one_pos hKfine
  obtain ⟨p₀, hpf, hpD, hpm, hpa, hpc, hpδ, hpρ, hpp⟩ : ∃ p₀ : CutoffParameters,
      p₀.fixed = fixed ∧ p₀.modelRadius = max Dcap (Dtrace + 1) ∧
      p₀.modelOrder = max mcap (⌈(1 / 1000 : ℝ)⁻¹⌉₊ + 2) ∧
      p₀.modelAccuracy = min εold εcap ∧ p₀.recenterConstant = c ∧
      p₀.delta = (fun _ => 1 / 2) ∧ p₀.neckRadius = (fun _ => min ρmax 1) ∧
      p₀.protectedRadius = (fun _ => 1) :=
    ⟨{ delta := fun _ => 1 / 2
       neckRadius := fun _ => min ρmax 1
       protectedRadius := fun _ => 1
       delta_pos := fun _ _ => by norm_num
       delta_lt_one := fun _ _ => by norm_num
       neckRadius_pos := fun _ _ => hρb
       protectedRadius_pos := fun _ _ => one_pos
       fixed := fixed
       modelRadius := max Dcap (Dtrace + 1)
       modelRadius_pos := lt_max_of_lt_left hDcap
       modelOrder := max mcap (⌈(1 / 1000 : ℝ)⁻¹⌉₊ + 2)
       modelAccuracy := min εold εcap
       modelAccuracy_pos := lt_min hεold hεcap
       recenterConstant := c
       recenterConstant_ge_four := hc }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨p₀, min δold δmax, min ρmax 1, v, hpa ▸ min_le_right _ _, hpD ▸ le_max_left _ _,
    hpm ▸ le_max_left _ _, lt_min hδold hδmax, min_le_right _ _, hρb, min_le_left _ _,
    hpc.le, hv, ?_⟩
  intro H initial hend hhor hclass hderH _ _ _ _ _ s G hs hG hsing hderG hgradG _ hspatG hncG
  obtain ⟨L⟩ := G.nonempty_terminalLimitMetric
  have hclassF : H.hasCanonicalCutoffRecords p₀ δold (min ρmax 1) :=
    hasCanonicalCutoffRecords_of_le (min_le_left _ _) le_rfl hclass
  have hspatF : G.SpatiallyCanonicalBefore εF C1s C2s qcan s :=
    G.spatiallyCanonicalBefore_mono_eps hεεF hεF11 hspatG
  have hpin : Perelman.PhiAlmostNonnegative G.flow
      (Ico (H.time (Fin.last H.eventCount)) s) Φ ∧ H.EventSlabsPinched Φ := by
    obtain ⟨p', -, -, -, -, -, records, -⟩ := hclass
    exact ⟨hpinch H.toHistory initial p' records (Fin.last H.eventCount) s G hG,
      fun j => hpinch H.toHistory initial p' records j.castSucc (H.time j.succ) _
        (H.event_initial j)⟩
  have hderEv : H.EventSlabsDerivative Ctime qcan (Fin.last H.eventCount) :=
    fun j _ y t ht hy => hderH j y t ht hy
  have hs0 : 0 ≤ s := (H.toHistory.time_nonneg _).trans G.lt.le
  obtain ⟨ρ, hρ, hρle, -, -, -, -, P, -, -, -, -, -, Qout, E, hOld, K', initialK, i, parameters,
      n, δO, kO, NO, hδO, rot, hmark, side, hord, hδ1, Nrec, eO, -, hEG, hEL, hbfr, -, -, -, -,
      -, -, hi, -, -, -, -, -, happend, hpδ', -, hpρ', hpf', hpc', hpm', hpD', hpa', -, -, -,
      -, -, -, hrecord, hvol, -⟩ :=
    hF p₀ hpD (by rw [hpm]; exact le_max_right _ _) (by rw [hpa]; exact min_le_left _ _) H
      initial hend (min ρmax 1) hclassF s G L hsing p₀ hG hderH hderG
      (by change _ ≤ p₀.delta s * p₀.neckRadius s; rw [hpδ, hpρ])
      (by change _ ≤ p₀.protectedRadius s; rw [hpp]) hspatF
      (fun ρ' hρ' P' hKQ => by
        have hM : 1 ≤ max (Λ * (P'.coreRadius ^ 2)⁻¹) (max qcan 1) :=
          (le_max_right _ _).trans (le_max_right _ _)
        have hKQ' : K * max (Λ * (P'.coreRadius ^ 2)⁻¹) (max qcan 1) ≤ Q :=
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hM)).trans hKQ
        have hQθQ : Qθ ≤ Q :=
          (le_max_right K Qθ).trans ((le_mul_of_one_le_right hKfine hM).trans hKQ)
        exact fineCutNecks_of_le hεc (min_le_left _ _)
          (hfineK H hend G L hsing (p₀.withNeckRadius ρ' hρ') hG qcan hderEv
            (fun y t ht hy => hderG y t ht hy) hgradG hpin.2 hpin.1 hspatG hncG P' hεPη Q hKQ'
            (hQθ H initial hhor s G hs hG hsing Q hQθQ)))
  obtain ⟨Record, -, -, -, -, hwin, hstdE, -, -⟩ := hrecord
  obtain ⟨Eappend, hOldAppend, hInitial, hHEq, hK⟩ := happend
  have hEE := eq_of_heq hHEq
  subst hEE
  subst hK
  have hi' : i = Fin.last H.eventCount := Fin.ext hi
  subst hi'
  refine ⟨Qout, Eappend.toRetainedCoreEvent hOldAppend, hInitial, parameters, hEG, ?_,
    hpf'.trans hpf.symm, hpD'.trans hpD.symm, hpm'.trans hpm.symm, hpa'.trans hpa.symm,
    hpc'.trans hpc.symm, ⟨Record⟩, hbfr, hstdE, ?_⟩
  · exact H.hasCanonicalCutoffRecords_appendEvent _ (Eappend.toRetainedCoreEvent hOldAppend)
      hInitial hclass Record (hpf'.trans hpf.symm) (hpD'.trans hpD.symm) (hpm'.trans hpm.symm)
      (hpa'.trans hpa.symm) (hpc'.trans hpc.symm) hwin ((congrFun hpδ' s).le.trans hδη)
      ((congrFun hpρ' s).le.trans ((hρle s hs0).trans (congrFun hpρ s).le))
  · exact exists_compact_volume_debit_of_incoming_eq Eappend G L hEG hEL _ hvol

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/UniformDebitSurgeryStepOfFactory.lean ======
