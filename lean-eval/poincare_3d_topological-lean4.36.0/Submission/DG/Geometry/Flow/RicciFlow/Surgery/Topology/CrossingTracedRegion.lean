-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/TracedRegionOrCapWindow.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CrossingTracedRegion.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegion
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionBackwardStep
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceDistortion
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.CapWindowDerivativeBounds
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapScalar
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreHistoryExtendAt
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.CrossingPersistenceInputs

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/TracedRegionOrCapWindow.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open private ObservedHistory.activeStage_eq_of_time_mem
  ObservedHistory.time_lt_succ_of_activeStage_eq_castSucc
  ObservedHistory.backwardSurvivorInitialMetric_inner_le_exp
  BackwardPointTrace.apply_point_eq_of_stage_eq
  RetainedCoreHistory.exists_window_point_of_edist_le from
  Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceDistortion

namespace RetainedCoreHistory

universe u

private local instance : Fact (Module.finrank ℝ ThreeSpace = 3) := ⟨by simp⟩

theorem exists_scalar_lower_bound_of_cap_window_trace :
    ∃ c : ℝ, 0 < c ∧ ∀ Θ : ℝ, 0 < Θ → Θ < 1 → ∀ C : ℝ≥0, ∃ Cbirth : ℝ, 0 < Cbirth ∧
    ∀ D : ℝ, 0 < D →
    ∃ R : ℝ, D + 1 < R ∧ ∃ m₀ : ℕ, 4 ≤ m₀ ∧
    ∃ ζ₀ δ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
    ∀ (H : RetainedCoreHistory.{u}) (p₀ : CutoffParameters)
      (δbound ρbound : ℝ) {p : CutoffParameters}
      (records : ∀ i, GeometricCutoffRecord H.toHistory i p),
      H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
      δbound ≤ δ₀ → R ≤ p₀.modelRadius → m₀ ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ζ₀ →
    ∀ (qcan a₀ θcap : ℝ), 0 < qcan → θcap ≤ Θ →
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
    ∀ (k : Fin (H.eventCount + 1)) (s : ℝ) (Gk : (H.stage k).IncomingSlab (H.time k) s),
      Gk.flow.base.metric (H.time k) = H.initialMetric k →
      H.EventSlabsDerivative C qcan k →
    ∀ t : ℝ, H.time k < t → t < s → Gk.DerivativeBoundBefore C qcan t →
    ∀ (j : Fin H.eventCount) (hl : j.succ ≤ k) (y : (H.stage k).Carrier)
      (A : BackwardPointTrace H.toHistory j.succ k hl y)
      (b : (H.toHistory.event j).RetainedBoundaryIndex) (x : standardCapWindow p.modelRadius),
      A.point j.succ le_rfl hl = ((records j).static b).window x →
      t - H.time j.succ ≤ θcap * (((records j).static b).neck.scale)⁻¹ →
      ‖x.val‖ < D + 1 →
      qcan ≤ Cbirth * ((records j).static b).neck.scale →
      1 ≤ a₀ * ((records j).static b).neck.scale →
    c * ((records j).static b).neck.scale ≤
      (1 - ((records j).static b).neck.scale * (t - H.time j.succ)) * Gk.flow.scalar t y := by
  obtain ⟨c₀, hc₀, hscalar₀⟩ := exists_standard_scalar_lower_bound
  refine ⟨c₀ / 2, by positivity, fun Θ hΘ hΘ1 C => ?_⟩
  obtain ⟨eta, heta, hlower⟩ := exists_uniform_standard_metric_scalar_lower_comparison Θ hΘ.le hΘ1
  obtain ⟨P, Creset, Cbirth, -, -, hCbirth, hbridge⟩ :=
    exists_standard_comparison_of_cap_window_trace.{u} Θ C hΘ hΘ1
  refine ⟨Cbirth, hCbirth, fun D hD => ?_⟩
  obtain ⟨R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζhalf, hδ₀, hwindow⟩ := hbridge D eta eta hD heta heta 2
  refine ⟨R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζhalf, hδ₀, ?_⟩
  intro H p₀ δbound ρbound p records hfam hδb hRp hmp hζp qcan a₀ θcap hqcan hθ hHI hlow
    k s Gk hGk hderiv t hkt hts hcur j hl y A b x hanchor hage hxD hbirth haq
  obtain ⟨G, L, -, -, hL, -, -, -, -, -, -, -, z, -, hy, Ξ, -, -, hΞmark, hΞ, gflow, S, -, hS2,
      -, -, hS5, -, -, Q, -, hclose⟩ :=
    hwindow H p₀ δbound ρbound records hfam hδb hRp hmp hζp qcan a₀ θcap hqcan hθ hHI hlow
      k s Gk hGk hderiv t hkt hts hcur j hl y A b x hanchor hage hxD hbirth haq
  set q := ((records j).static b).neck.scale with hqdef
  have hq : 0 < q := ((records j).static b).neck.scale_pos
  have hjt : H.time j.succ < t := (H.time_strictMono.monotone hl).trans_lt hkt
  set T := q * (t - H.time j.succ) with hTdef
  have hT0 : 0 ≤ T := mul_nonneg hq.le (sub_nonneg.mpr hjt.le)
  have hTΘ : T ≤ Θ := by
    have h1 : q * (t - H.time j.succ) ≤ q * (θcap * q⁻¹) := mul_le_mul_of_nonneg_left hage hq.le
    have h2 : q * (θcap * q⁻¹) = θcap := by field_simp
    linarith only [h1, h2, hTdef, hθ]
  have hTmem : T ∈ Icc 0 Θ := ⟨hT0, hTΘ⟩
  have hclT := (hclose T ⟨hT0, le_rfl⟩).2
  have hRS : c₀ / (1 - T) / 2 ≤ metricScalarAt (S.base.metric T) z := by
    have h := (hlower Q (standardCapWindow D) (S.base.metric T) T hTmem z
      (fun i hi => (hclT i hi z).le)).2
    rw [metricScalarAt_restrictOpen] at h
    have hQ := hscalar₀ Q z.val T ⟨hT0, hTΘ.trans_lt hΘ1⟩
    linarith only [h, hQ]
  have htimeT : H.time j.succ + T / q = t := by
    rw [hTdef, mul_div_cancel_left₀ _ hq.ne']
    ring
  have hST : S.base.metric T = localPullMetric (scaleMetric q hq (gflow t)) Ξ hΞ := by
    have h := hS5 T
    rwa [htimeT] at h
  have hgt : gflow t = H.toHistory.backwardSurvivorIncomingMetric j.succ k hl G L t :=
    hS2 t ⟨hkt.le, le_rfl⟩
  have hpoint : (Ξ z).val.val = y := congrArg Subtype.val hΞmark
  have hscalarT : metricScalarAt (S.base.metric T) z = q⁻¹ * Gk.flow.scalar t y := by
    rw [hST, metricScalarAt_localPullMetric_scaleMetric, hgt,
      ObservedHistory.metricScalarAt_backwardSurvivorIncomingMetric_terminal _ _ _ _ _ _
        (Gk.flow.base.metric t) hL, hpoint]
    rfl
  have h1T : 0 < 1 - T := by linarith only [hTΘ, hΘ1]
  have hG : Gk.flow.scalar t y = q * metricScalarAt (S.base.metric T) z := by
    rw [hscalarT, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
  have hdiv : c₀ / (1 - T) / 2 * (1 - T) = c₀ / 2 := by field_simp
  rw [hG]
  have h3 := mul_le_mul_of_nonneg_left hRS (mul_nonneg hq.le h1T.le)
  nlinarith only [h3, hdiv, hq]

theorem exists_capWindow_age_bound_of_scalar_le_along_trace :
    ∃ c : ℝ, 0 < c ∧ ∀ Θ : ℝ, 0 < Θ → Θ < 1 → ∀ C : ℝ≥0, ∃ Cbirth : ℝ, 0 < Cbirth ∧
    ∀ D : ℝ, 0 < D →
    ∃ R : ℝ, D + 1 < R ∧ ∃ m₀ : ℕ, 4 ≤ m₀ ∧
    ∃ ζ₀ δ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
    ∀ (H : RetainedCoreHistory.{u}) (p₀ : CutoffParameters)
      (δbound ρbound : ℝ) {p : CutoffParameters}
      (records : ∀ i, GeometricCutoffRecord H.toHistory i p),
      H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
      δbound ≤ δ₀ → R ≤ p₀.modelRadius → m₀ ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ζ₀ →
    ∀ (qcan a₀ : ℝ), 0 < qcan →
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
    ∀ (u t : Icc (0 : ℝ) H.toHistory.horizon), u ≤ t →
      H.EventSlabsDerivative C qcan (H.toHistory.activeStage t) →
      (∀ i : Fin H.eventCount, i.castSucc = H.toHistory.activeStage t →
        (H.toHistory.event i).incoming.DerivativeBoundBefore C qcan t) →
      (∀ h : H.time (Fin.last H.eventCount) < H.horizon,
        H.toHistory.activeStage t = Fin.last H.eventCount →
        ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore C qcan t) →
    ∀ (j : Fin H.eventCount) (hl : j.succ ≤ H.toHistory.activeStage t)
      (y : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
      (A : BackwardPointTrace H.toHistory j.succ (H.toHistory.activeStage t) hl y)
      (b : (H.toHistory.event j).RetainedBoundaryIndex) (x : standardCapWindow p.modelRadius),
      A.point j.succ le_rfl hl = ((records j).static b).window x → ‖x.val‖ < D + 1 →
      qcan ≤ Cbirth * ((records j).static b).neck.scale →
      1 ≤ a₀ * ((records j).static b).neck.scale →
      (u : ℝ) ≤ H.time j.succ →
    ∀ M θcap : ℝ, 0 < θcap → θcap < Θ →
      (∀ (v : Icc (0 : ℝ) H.toHistory.horizon) (hjv : j.succ ≤ H.toHistory.activeStage v)
          (hvt : v ≤ t),
        metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
          (A.point (H.toHistory.activeStage v) hjv (H.toHistory.activeStage_mono hvt)) ≤ M) →
      M * ((t : ℝ) - u) * (1 - θcap) ≤ c * θcap →
      (t : ℝ) - H.time j.succ ≤ θcap * (((records j).static b).neck.scale)⁻¹ := by
  obtain ⟨c, hc, hB⟩ := exists_scalar_lower_bound_of_cap_window_trace.{u}
  refine ⟨c, hc, fun Θ hΘ hΘ1 C => ?_⟩
  obtain ⟨Cbirth, hCb, hB⟩ := hB Θ hΘ hΘ1 C
  refine ⟨Cbirth, hCb, fun D hD => ?_⟩
  obtain ⟨R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζh, hδ₀, hB⟩ := hB D hD
  refine ⟨R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζh, hδ₀, ?_⟩
  intro H p₀ δbound ρbound p records hfam hδb hRp hmp hζp qcan a₀ hqcan hHI hlow u t hut
    hslabs hcurrent hfinal j hl y A b x hmark hxD hbirth haq huj M θcap hθ0 hθΘ hscal hMθ
  set q := ((records j).static b).neck.scale with hqdef
  have hq : 0 < q := ((records j).static b).neck.scale_pos
  set Tj := H.time j.succ with hTj
  by_contra hcon
  have hage : θcap < q * ((t : ℝ) - Tj) := by
    have h1 := mul_lt_mul_of_pos_left (lt_of_not_ge hcon) hq
    rwa [show q * (θcap * q⁻¹) = θcap by field_simp] at h1
  have hinf : (Ioo θcap (min (q * ((t : ℝ) - Tj)) Θ)).Infinite :=
    Set.Ioo_infinite (lt_min hage hθΘ)
  obtain ⟨τ, hτ, hτE⟩ :=
    hinf.exists_notMem_finset (Finset.univ.image fun k => q * (H.time k - Tj))
  have hτ0 : 0 < τ := hθ0.trans hτ.1
  have hτage : τ < q * ((t : ℝ) - Tj) := hτ.2.trans_le (min_le_left _ _)
  have hτΘ : τ < Θ := hτ.2.trans_le (min_le_right _ _)
  set t' := Tj + τ / q with ht'
  have hτq : 0 < τ / q := div_pos hτ0 hq
  have hTjt' : Tj < t' := by linarith
  have ht't : t' < t := by
    have h1 : τ / q < (t : ℝ) - Tj := by rw [div_lt_iff₀ hq]; linarith
    linarith
  have hτeq : q * (t' - Tj) = τ := by rw [ht']; field_simp; ring
  have ht'ne : ∀ k, H.time k ≠ t' := by
    intro k hk
    apply hτE
    refine Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩
    rw [hk, hτeq]
  let v : Icc (0 : ℝ) H.toHistory.horizon :=
    ⟨t', (H.toHistory.time_nonneg _).trans hTjt'.le, ht't.le.trans t.2.2⟩
  have hjv : j.succ ≤ H.toHistory.activeStage v := H.toHistory.le_activeStage v j.succ hTjt'.le
  have hvt : v ≤ t := ht't.le
  have hkt := H.toHistory.activeStage_mono hvt
  have hkv : H.time (H.toHistory.activeStage v) < t' :=
    lt_of_le_of_ne (H.toHistory.activeStage_time_le v) (ht'ne _)
  have hage' : t' - Tj ≤ τ * q⁻¹ := le_of_eq (by rw [ht']; ring)
  have hkey : c * q ≤ (1 - τ) *
      metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
        (A.point (H.toHistory.activeStage v) hjv hkt) := by
    by_cases hk : H.toHistory.activeStage v = Fin.last H.eventCount
    · have hlt : H.time (Fin.last H.eventCount) < H.horizon := by
        have h1 := hkv
        rw [hk] at h1
        exact h1.trans (ht't.trans_le t.2.2)
      have htl : H.toHistory.activeStage t = Fin.last H.eventCount :=
        le_antisymm (Fin.le_last _) (hk ▸ hkt)
      have hji : j.succ ≤ Fin.last H.eventCount := hk ▸ hjv
      have hit : Fin.last H.eventCount ≤ H.toHistory.activeStage t := htl.ge
      have hder : H.EventSlabsDerivative C qcan (Fin.last H.eventCount) := htl ▸ hslabs
      have hdbb : ((H.finalSlab hlt).restrictIncoming le_rfl hlt le_rfl).DerivativeBoundBefore
          C qcan t' :=
        ((H.finalSlab hlt).restrictIncoming le_rfl hlt le_rfl).derivativeBoundBefore_mono
          ht't.le (hfinal hlt htl)
      have hk' : H.time (Fin.last H.eventCount) < t' := hk ▸ hkv
      have hb := hB H p₀ δbound ρbound records hfam hδb hRp hmp hζp qcan a₀ τ hqcan hτΘ.le hHI
        hlow (Fin.last H.eventCount) H.horizon
        ((H.finalSlab hlt).restrictIncoming le_rfl hlt le_rfl) (H.final_initial hlt) hder t' hk'
        (ht't.trans_le t.2.2) hdbb j hji (A.point (Fin.last H.eventCount) hji hit)
        (A.restrictLast hji hit) b x hmark hage' hxD hbirth haq
      rw [hτeq] at hb
      have heq := BackwardPointTrace.apply_point_eq_of_stage_eq A
        (fun m p => metricScalarAt (H.toHistory.stageMetric m t') p) hk.symm hji hit hjv hkt
      have hsl : metricScalarAt (H.toHistory.stageMetric (Fin.last H.eventCount) t')
          (A.point (Fin.last H.eventCount) hji hit) =
          ((H.finalSlab hlt).restrictIncoming le_rfl hlt le_rfl).flow.scalar t'
            (A.point (Fin.last H.eventCount) hji hit) := by
        rw [ObservedHistory.stageMetric_last_of_lt (h := hlt)]
        rfl
      change c * q ≤ (1 - τ) * metricScalarAt (H.toHistory.stageMetric _ t') _
      rw [← heq, hsl]
      exact hb
    · obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hk
      have hti : t' < H.time i.succ :=
        ObservedHistory.time_lt_succ_of_activeStage_eq_castSucc H.toHistory v i hi.symm
      have hji : j.succ ≤ i.castSucc := hi ▸ hjv
      have hit : i.castSucc ≤ H.toHistory.activeStage t := hi ▸ hkt
      have hder : H.EventSlabsDerivative C qcan i.castSucc :=
        fun j' hj' => hslabs j' (hj'.trans_le hit)
      have hdbb : (H.toHistory.event i).incoming.DerivativeBoundBefore C qcan t' := by
        rcases eq_or_lt_of_le hit with heq | hlt
        · exact (H.toHistory.event i).incoming.derivativeBoundBefore_mono ht't.le
            (hcurrent i heq)
        · exact (H.toHistory.event i).incoming.derivativeBoundBefore_mono hti.le (hslabs i hlt)
      have hk' : H.time i.castSucc < t' := hi ▸ hkv
      have hb := hB H p₀ δbound ρbound records hfam hδb hRp hmp hζp qcan a₀ τ hqcan hτΘ.le hHI
        hlow i.castSucc (H.time i.succ) (H.toHistory.event i).incoming (H.event_initial i) hder
        t' hk' hti hdbb j hji (A.point i.castSucc hji hit) (A.restrictLast hji hit) b x hmark
        hage' hxD hbirth haq
      rw [hτeq] at hb
      have heq := BackwardPointTrace.apply_point_eq_of_stage_eq A
        (fun m p => metricScalarAt (H.toHistory.stageMetric m t') p) hi hji hit hjv hkt
      have hsl : metricScalarAt (H.toHistory.stageMetric i.castSucc t')
          (A.point i.castSucc hji hit) =
          (H.toHistory.event i).incoming.flow.scalar t' (A.point i.castSucc hji hit) := by
        rw [ObservedHistory.stageMetric_castSucc_apply]
        rfl
      change c * q ≤ (1 - τ) * metricScalarAt (H.toHistory.stageMetric _ t') _
      rw [← heq, hsl]
      exact hb
  have hMs := hscal v hjv hvt
  have h1τ : 0 < 1 - τ := by linarith
  have hM0 : 0 < M := by
    by_contra hM
    have h2 := mul_le_mul_of_nonneg_left (hMs.trans (not_lt.mp hM)) h1τ.le
    nlinarith
  have htu : (0 : ℝ) ≤ (t : ℝ) - u := sub_nonneg.mpr hut
  have hqtu : τ ≤ q * ((t : ℝ) - u) := by nlinarith
  have hcq : c * q ≤ (1 - τ) * M := hkey.trans (mul_le_mul_of_nonneg_left hMs h1τ.le)
  have h3 : c * τ ≤ (1 - τ) * M * ((t : ℝ) - u) := by
    calc c * τ ≤ c * (q * ((t : ℝ) - u)) := mul_le_mul_of_nonneg_left hqtu hc.le
      _ = c * q * ((t : ℝ) - u) := by ring
      _ ≤ (1 - τ) * M * ((t : ℝ) - u) := mul_le_mul_of_nonneg_right hcq htu
  have h4 : (1 - τ) * M * ((t : ℝ) - u) ≤ (1 - θcap) * M * ((t : ℝ) - u) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [hτ.1]) hM0.le) htu
  have h5 : c * θcap < c * τ := mul_lt_mul_of_pos_left hτ.1 hc
  nlinarith

variable (H : RetainedCoreHistory.{u})

private theorem initialMetric_inner_le_exp_of_normSq_le_at (K : ObservedHistory.{u})
    (t : Icc (0 : ℝ) K.horizon) (x : (K.stage (K.activeStage t)).Carrier) {C : ℝ}
    (hbound : ∀ r ∈ Icc (K.time (K.activeStage t)) (t : ℝ),
      normSq0S (K.stageMetric (K.activeStage t) r) x 4
        (metricRm04At (K.stageMetric (K.activeStage t) r) x) ≤ C)
    (w : TangentSpace ThreeModel x) :
    (K.initialMetric (K.activeStage t)).inner x w w ≤
      Real.exp (18 * Real.sqrt C * ((t : ℝ) - K.time (K.activeStage t))) *
        (K.stageMetric (K.activeStage t) t).inner x w w := by
  have hta := K.activeStage_time_le t
  have h := K.stageMetric_inner_le_exp_of_normSq_le (K.activeStage t) x le_rfl
    (fun i hi => ObservedHistory.time_lt_succ_of_activeStage_eq_castSucc K t i hi) t.2.2 hbound
    ⟨le_rfl, hta⟩ ⟨hta, le_rfl⟩ w
  rwa [K.stageMetric_initial, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hta)] at h

theorem exists_cap_capture_of_ball_point_without_trace_of_scalar_le {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (hcan : ∀ i b, ((records i).static b).hasCanonicalWindow)
    (hscale : ∀ i b z, ((records i).static b).neck.scale / 2 ≤
      metricScalarAt ((records i).static b).witness.metric (((records i).static b).witness.cap z))
    (hacc : p.modelAccuracy ≤ 1 / 2)
    {M r Dcap Dstar : ℝ} {phi : ℝ → ℝ}
    (hphi : Perelman.AdmissiblePinchingFunction phi) (hpinch : H.EventSlabsPinched phi)
    {u t : Icc (0 : ℝ) H.toHistory.horizon} (hut : u ≤ t)
    (hlast : H.toHistory.activeStage t = Fin.last H.eventCount →
      ∃ h : H.time (Fin.last H.eventCount) < H.horizon,
        Perelman.PhiAlmostNonnegative (H.finalSlab h).flow
          (Icc (H.time (Fin.last H.eventCount)) H.horizon) phi)
    (y z : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
    (hz : z ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r)
    (hzt : IsEmpty (BackwardPointTrace H.toHistory (H.toHistory.activeStage u)
      (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hut) z))
    (hM : 1 ≤ M)
    (hscal : ∀ x ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r,
      ∀ (w : Icc (0 : ℝ) H.toHistory.horizon) (_ : u ≤ w) (hwt : w ≤ t)
        (B : BackwardPointTrace H.toHistory (H.toHistory.activeStage w)
          (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hwt) x)
        (v : Icc (0 : ℝ) H.toHistory.horizon) (hwv : w ≤ v) (hvt : v ≤ t),
        metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
          (B.point (H.toHistory.activeStage v) (H.toHistory.activeStage_mono hwv)
            (H.toHistory.activeStage_mono hvt)) ≤ 2 * M)
    (hDstar : Dcap ≤ Dstar) (hDmodel : Dstar ≤ p.modelRadius)
    (hwin : 2 * StandardCap.transitionEnd + Real.sqrt (8 * M) *
      Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * ((t : ℝ) - u)) * r < Dcap) :
    ∃ (j : Fin H.eventCount) (hl : j.succ ≤ H.toHistory.activeStage t)
      (A : BackwardPointTrace H.toHistory j.succ (H.toHistory.activeStage t) hl y)
      (b : (H.toHistory.event j).RetainedBoundaryIndex)
      (zs : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
      (Az : BackwardPointTrace H.toHistory j.succ (H.toHistory.activeStage t) hl zs)
      (x xc : standardCapWindow p.modelRadius),
      zs ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r ∧
      (∀ p' : (H.toHistory.stage j.castSucc).Carrier,
        ¬ (H.toHistory.event j).RegularCrossing p' (Az.point j.succ le_rfl hl)) ∧
      Az.point j.succ le_rfl hl = ((records j).static b).window xc ∧
      ‖xc.val‖ ≤ StandardCap.transitionEnd ∧
      A.point j.succ le_rfl hl = ((records j).static b).window x ∧ ‖x.val‖ < Dcap ∧
      riemannianEDistOf (H.toHistory.initialMetric j.succ) (((records j).static b).window xc)
          (A.point j.succ le_rfl hl) ≤
        ENNReal.ofReal
          (Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * ((t : ℝ) - u)) * r) ∧
      ((records j).static b).neck.scale ≤ 4 * M ∧ (u : ℝ) ≤ H.time j.succ := by
  classical
  let good : Fin H.eventCount → Prop := fun j =>
    H.toHistory.activeStage u ≤ j.castSucc ∧ ∃ (hl : j.succ ≤ H.toHistory.activeStage t)
      (w : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier),
      w ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r ∧
      ∃ A : BackwardPointTrace H.toHistory j.succ (H.toHistory.activeStage t) hl w,
        ∀ p' : (H.toHistory.stage j.castSucc).Carrier,
          ¬ (H.toHistory.event j).RegularCrossing p' (A.point j.succ le_rfl hl)
  obtain ⟨j₀, hf₀, hl₀, A₀, hno₀⟩ :=
    H.toHistory.exists_latest_event_without_regularCrossing _ z hzt
  let S := Finset.univ.filter good
  have hSne : S.Nonempty :=
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₀, hl₀, z, hz, A₀, hno₀⟩⟩
  obtain ⟨j, hjS, hjmax⟩ : ∃ j ∈ S, ∀ j' ∈ S, j' ≤ j :=
    ⟨S.max' hSne, S.max'_mem hSne, fun j' h => S.le_max' j' h⟩
  obtain ⟨-, hfj, hlj, zs, hzs, As, hnos⟩ := Finset.mem_filter.mp hjS
  have htr : ∀ w ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r,
      Nonempty (BackwardPointTrace H.toHistory j.succ (H.toHistory.activeStage t) hlj w) := by
    intro w hw
    by_contra hn
    obtain ⟨j', hf', hl', A', hno'⟩ :=
      H.toHistory.exists_latest_event_without_regularCrossing hlj w (not_nonempty_iff.mp hn)
    have hmem : j' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hfj.trans ((Fin.castSucc_lt_succ (i := j)).le.trans hf'), hl', w, hw, A', hno'⟩
    have h1 : j'.val ≤ j.val := hjmax j' hmem
    have h2 : j.val + 1 ≤ j'.val := hf'
    omega
  have hr : 0 < r := by
    have h : riemannianEDistOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y z <
        ENNReal.ofReal r := hz
    exact ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le h)
  have hyB :
      y ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r := by
    change riemannianEDistOf _ y y < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  let u' : Icc (0 : ℝ) H.toHistory.horizon :=
    ⟨H.toHistory.time j.succ, H.toHistory.time_nonneg _, H.toHistory.time_le_horizon_at _⟩
  have hau' : H.toHistory.activeStage u' = j.succ := H.toHistory.activeStage_at_time j.succ
  have hu'u : u ≤ u' := by
    change (u : ℝ) ≤ H.toHistory.time j.succ
    by_contra hle
    have h := H.toHistory.le_activeStage u j.succ (not_le.mp hle).le
    exact absurd (h.trans hfj) (not_le_of_gt (Fin.castSucc_lt_succ (i := j)))
  have hu't : u' ≤ t := by
    change H.toHistory.time j.succ ≤ (t : ℝ)
    exact (H.toHistory.time_strictMono.monotone hlj).trans (H.toHistory.activeStage_time_le t)
  have hRm : ∀ q ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r,
      ∀ Aq : BackwardPointTrace H.toHistory j.succ (H.toHistory.activeStage t) hlj q,
      ∀ (v : Icc (0 : ℝ) H.toHistory.horizon) (huv : u' ≤ v) (hvt : v ≤ t),
        normSq0S (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
            ((Aq.restrictFirst (le_of_eq hau'.symm) (H.toHistory.activeStage_mono hu't)).point
              (H.toHistory.activeStage v) (H.toHistory.activeStage_mono huv)
              (H.toHistory.activeStage_mono hvt)) 4
          (metricRm04At (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
            ((Aq.restrictFirst (le_of_eq hau'.symm) (H.toHistory.activeStage_mono hu't)).point
              (H.toHistory.activeStage v) (H.toHistory.activeStage_mono huv)
              (H.toHistory.activeStage_mono hvt))) ≤
          (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) ^ 2 := fun q hq Aq v huv hvt =>
    (H.normSq_rm_le_of_backwardPointTrace_of_scalar_le_two_mul hphi hpinch hu't hlast
      (Aq.restrictFirst (le_of_eq hau'.symm) (H.toHistory.activeStage_mono hu't)) hM
      (hscal q hq u' hu'u hu't _)).1 v huv hvt
  obtain ⟨b, zc, hzc⟩ := (records j).exists_cap_of_not_regularCrossing_target hnos
  obtain ⟨-, -, -, -, -, -, -, hcap⟩ := hcan j b
  obtain ⟨xz, hxzn, hxz⟩ := hcap zc
  have hspos : 0 < ((records j).static b).neck.scale := ((records j).static b).neck.scale_pos
  have hsM : ((records j).static b).neck.scale ≤ 4 * M := by
    have hb := hscal zs hzs u' hu'u hu't
      (As.restrictFirst (le_of_eq hau'.symm) (H.toHistory.activeStage_mono hu't)) u' le_rfl hu't
    have heq := BackwardPointTrace.apply_point_eq_of_stage_eq As
      (fun m q => metricScalarAt (H.toHistory.stageMetric m (H.toHistory.time j.succ)) q)
      hau' ((le_of_eq hau'.symm).trans (H.toHistory.activeStage_mono (le_refl u')))
      (H.toHistory.activeStage_mono hu't) le_rfl hlj
    have h2 : metricScalarAt ((records j).static b).witness.metric
        (((records j).static b).witness.cap zc) ≤ 2 * M := by
      rw [((records j).static b).scalar_eq, ← hzc, H.toHistory.event_output j,
        ← H.toHistory.stageMetric_initial]
      exact heq.symm.le.trans hb
    linarith [hscale j b zc]
  have hΛ0 : 0 ≤ 8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M := by
    have := hphi.pos 0
    have := hphi.pos 1
    have : 0 ≤ M := by linarith
    positivity
  have hlocal : ∀ q : H.toHistory.backwardSurvivorDomain j.succ (H.toHistory.activeStage t) hlj,
      q.val ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r →
      ∀ v : TangentSpace ThreeModel q,
        (H.toHistory.backwardSurvivorInitialMetric j.succ (H.toHistory.activeStage t) hlj j.succ
          le_rfl hlj).inner q v v ≤
        Real.exp (18 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) *
          ((t : ℝ) - H.toHistory.time j.succ)) *
          ((H.toHistory.stageMetric (H.toHistory.activeStage t) t).restrictOpen
            (H.toHistory.backwardSurvivorDomain j.succ (H.toHistory.activeStage t) hlj)).inner
            q v v := by
    intro q hq v
    have hb1 : ∀ v : Icc (0 : ℝ) H.toHistory.horizon, H.toHistory.time j.succ ≤ v →
        (v : ℝ) ≤ H.toHistory.time (H.toHistory.activeStage t) →
        ∀ (hf : j.succ ≤ H.toHistory.activeStage v)
          (hl : H.toHistory.activeStage v ≤ H.toHistory.activeStage t),
          normSq0S (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
              ((Classical.choice q.property).point (H.toHistory.activeStage v) hf hl) 4
            (metricRm04At (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
              ((Classical.choice q.property).point (H.toHistory.activeStage v) hf hl)) ≤
            (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) ^ 2 := fun v hv1 hv2 _ _ =>
      hRm q.val hq (Classical.choice q.property) v hv1
        (hv2.trans (H.toHistory.activeStage_time_le t))
    have hb2 : ∀ s ∈ Icc (H.toHistory.time (H.toHistory.activeStage t)) (t : ℝ),
        normSq0S (H.toHistory.stageMetric (H.toHistory.activeStage t) s) q.val 4
          (metricRm04At (H.toHistory.stageMetric (H.toHistory.activeStage t) s) q.val) ≤
          (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) ^ 2 := by
      intro s hs
      let v : Icc (0 : ℝ) H.toHistory.horizon :=
        ⟨s, (H.toHistory.time_nonneg _).trans hs.1, hs.2.trans t.2.2⟩
      have hav : H.toHistory.activeStage v = H.toHistory.activeStage t :=
        ObservedHistory.activeStage_eq_of_time_mem H.toHistory v _ hs.1 (fun i' h =>
          hs.2.trans_lt
            (ObservedHistory.time_lt_succ_of_activeStage_eq_castSucc H.toHistory t i' h))
      have huv : u' ≤ v := by
        change H.toHistory.time j.succ ≤ s
        exact (H.toHistory.time_strictMono.monotone hlj).trans hs.1
      have hb := hRm q.val hq (Classical.choice q.property) v huv hs.2
      have heq := BackwardPointTrace.apply_point_eq_of_stage_eq
        ((Classical.choice q.property).restrictFirst (le_of_eq hau'.symm)
          (H.toHistory.activeStage_mono hu't))
        (fun m x => normSq0S (H.toHistory.stageMetric m s) x 4
          (metricRm04At (H.toHistory.stageMetric m s) x))
        hav (H.toHistory.activeStage_mono huv) (H.toHistory.activeStage_mono hs.2)
        (H.toHistory.activeStage_mono hu't) le_rfl
      rw [BackwardPointTrace.endpoint_eq] at heq
      exact heq.symm.le.trans hb
    have h1 := ObservedHistory.backwardSurvivorInitialMetric_inner_le_exp H.toHistory hlj q hb1 v
    have h2 := initialMetric_inner_le_exp_of_normSq_le_at H.toHistory t q.val hb2 v
    rw [Real.sqrt_sq hΛ0] at h1 h2
    rw [SmoothRiemannianMetric.restrictOpen_inner]
    calc _ ≤ _ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = _ := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
  have hyz : riemannianEDistOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y zs <
      ENNReal.ofReal r := hzs
  let y' : H.toHistory.backwardSurvivorDomain j.succ (H.toHistory.activeStage t) hlj :=
    ⟨y, htr y hyB⟩
  let z' : H.toHistory.backwardSurvivorDomain j.succ (H.toHistory.activeStage t) hlj :=
    ⟨zs, htr zs hzs⟩
  have hyzU := Geometry.Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset
    (H.toHistory.stageMetric (H.toHistory.activeStage t) t)
    (H.toHistory.backwardSurvivorDomain j.succ (H.toHistory.activeStage t) hlj) y' z'
    (fun w hw => htr w hw) hyz
  have hsub := riemannianBallOf_subset_of_inner_le_mul
    ((H.toHistory.stageMetric (H.toHistory.activeStage t) t).restrictOpen
      (H.toHistory.backwardSurvivorDomain j.succ (H.toHistory.activeStage t) hlj))
    (H.toHistory.backwardSurvivorInitialMetric j.succ (H.toHistory.activeStage t) hlj j.succ
      le_rfl hlj) y' (r := r) (Real.exp_pos _) (fun q hq v => hlocal q (by
        have h1 : riemannianEDistOf
            ((H.toHistory.stageMetric (H.toHistory.activeStage t) t).restrictOpen
              (H.toHistory.backwardSurvivorDomain j.succ (H.toHistory.activeStage t) hlj)) y' q <
            ENNReal.ofReal r := hq
        exact lt_of_le_of_lt (riemannianEDistOf_le_restrictOpen _ _ y' q) h1) v)
  have hz'' := hsub hyzU
  have hmap := Geometry.Metric.edistOf_le_of_quad_of_localDiffeomorph
    (H.toHistory.backwardSurvivorInitialMetric j.succ (H.toHistory.activeStage t) hlj j.succ
      le_rfl hlj)
    (H.toHistory.initialMetric j.succ)
    (H.toHistory.backwardSurvivorMap j.succ (H.toHistory.activeStage t) hlj j.succ le_rfl hlj)
    (H.toHistory.backwardSurvivorMap_isLocalDiffeomorph _ _ hlj j.succ le_rfl hlj) one_pos
    (fun x v => by
      rw [one_mul, ObservedHistory.backwardSurvivorInitialMetric, localPullMetric_inner])
    y' z'
  have hΦz : H.toHistory.backwardSurvivorMap j.succ (H.toHistory.activeStage t) hlj j.succ le_rfl
      hlj z' = As.point j.succ le_rfl hlj :=
    H.toHistory.backwardSurvivorMap_eq_point _ _ hlj j.succ le_rfl hlj z' As
  have hexp : Real.sqrt (Real.exp (18 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) *
      ((t : ℝ) - H.toHistory.time j.succ))) =
      Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) *
        ((t : ℝ) - H.toHistory.time j.succ)) := by
    rw [show 18 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) *
        ((t : ℝ) - H.toHistory.time j.succ) =
        9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * ((t : ℝ) - H.toHistory.time j.succ) +
        9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * ((t : ℝ) - H.toHistory.time j.succ)
        by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  set dd := Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) *
      ((t : ℝ) - H.toHistory.time j.succ)) * r with hdd
  have hnear : riemannianEDistOf (H.toHistory.initialMetric j.succ)
      (((records j).static b).window xz)
      ((Classical.choice (htr y hyB)).point j.succ le_rfl hlj) ≤ ENNReal.ofReal dd := by
    rw [hxz, ← hzc, ← hΦz, riemannianEDistOf_comm]
    have h3 : riemannianEDistOf (H.toHistory.backwardSurvivorInitialMetric j.succ
        (H.toHistory.activeStage t) hlj j.succ le_rfl hlj) y' z' <
        ENNReal.ofReal (Real.sqrt (Real.exp (18 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) *
          ((t : ℝ) - H.toHistory.time j.succ))) * r) := hz''
    rw [hexp] at h3
    refine hmap.trans ?_
    rw [Real.sqrt_one, ENNReal.ofReal_one, one_mul]
    exact h3.le
  have hwin' : 2 * StandardCap.transitionEnd + Real.sqrt (8 * M) *
      (Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * ((t : ℝ) - u)) * r) <
        Dcap := by
    rw [← mul_assoc]
    exact hwin
  have hdd' : dd ≤ Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) *
      ((t : ℝ) - u)) * r := by
    have hu : (u : ℝ) ≤ H.toHistory.time j.succ := hu'u
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hr.le
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨x, hxn', hxeq⟩ :=
    RetainedCoreHistory.exists_window_point_of_edist_le H records hcan hacc j b hsM hDstar
      hDmodel xz hxzn _ (hnear.trans (ENNReal.ofReal_le_ofReal hdd'))
      (mul_nonneg (Real.exp_pos _).le hr.le) hwin'
  have hzxc : As.point j.succ le_rfl hlj = ((records j).static b).window xz := hzc.trans hxz.symm
  exact ⟨j, hlj, Classical.choice (htr y hyB), b, zs, As, x, xz, hzs, hnos, hzxc, hxzn,
    hxeq.symm, hxn', hnear.trans (ENNReal.ofReal_le_ofReal hdd'), hsM, hu'u⟩

theorem exists_isTracedRegion_or_capWindowPoint_of_scalar_le_along_traces :
    ∃ c : ℝ, 0 < c ∧ ∀ Θ : ℝ, 0 < Θ → Θ < 1 → ∀ C : ℝ≥0, ∃ Cbirth : ℝ, 0 < Cbirth ∧
    ∀ Dstar : ℝ, StandardCap.transitionEnd < Dstar →
    ∃ Rrad : ℝ, Dstar + 1 < Rrad ∧ ∃ m₀ : ℕ, 4 ≤ m₀ ∧
    ∃ ζ₀ δ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
    ∀ (H : RetainedCoreHistory.{u}) (p₀ : CutoffParameters)
      (δbound ρbound : ℝ) {p : CutoffParameters}
      (records : ∀ i, GeometricCutoffRecord H.toHistory i p),
      H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
      δbound ≤ δ₀ → Rrad ≤ p₀.modelRadius → m₀ ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ζ₀ →
    ∀ (qcan a₀ : ℝ), 0 < qcan →
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ i b, qcan ≤ Cbirth * ((records i).static b).neck.scale) →
      (∀ i b, 1 ≤ a₀ * ((records i).static b).neck.scale) →
    ∀ phi : ℝ → ℝ, Perelman.AdmissiblePinchingFunction phi → H.EventSlabsPinched phi →
    ∀ u t : Icc (0 : ℝ) H.toHistory.horizon, u ≤ t →
      (H.toHistory.activeStage t = Fin.last H.eventCount →
        ∃ h : H.time (Fin.last H.eventCount) < H.horizon,
          Perelman.PhiAlmostNonnegative (H.finalSlab h).flow
            (Icc (H.time (Fin.last H.eventCount)) H.horizon) phi) →
      H.EventSlabsDerivative C qcan (H.toHistory.activeStage t) →
      (∀ i : Fin H.eventCount, i.castSucc = H.toHistory.activeStage t →
        (H.toHistory.event i).incoming.DerivativeBoundBefore C qcan t) →
      (∀ h : H.time (Fin.last H.eventCount) < H.horizon,
        H.toHistory.activeStage t = Fin.last H.eventCount →
        ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore C qcan t) →
    ∀ (y : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier) (M ρ Dcap θcap : ℝ),
      0 < ρ → (u : ℝ) < t → 1 ≤ M → 0 < θcap → θcap < Θ → Dcap ≤ Dstar →
      (∀ x ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y ρ,
        ∀ (w : Icc (0 : ℝ) H.toHistory.horizon) (_ : u ≤ w) (hwt : w ≤ t)
          (B : BackwardPointTrace H.toHistory (H.toHistory.activeStage w)
            (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hwt) x)
          (v : Icc (0 : ℝ) H.toHistory.horizon) (hwv : w ≤ v) (hvt : v ≤ t),
          metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
            (B.point (H.toHistory.activeStage v) (H.toHistory.activeStage_mono hwv)
              (H.toHistory.activeStage_mono hvt)) ≤ 2 * M) →
      2 * StandardCap.transitionEnd + Real.sqrt (8 * M) *
        Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * ((t : ℝ) - u)) * ρ < Dcap →
      2 * M * ((t : ℝ) - u) * (1 - θcap) ≤ c * θcap →
      H.toHistory.isTracedRegion t y ρ ((t : ℝ) - u) (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) ∨
        H.CapWindowPoint records (H.toHistory.activeStage t) y t Dcap θcap := by
  obtain ⟨c, hc, hC⟩ := exists_capWindow_age_bound_of_scalar_le_along_trace.{u}
  refine ⟨c, hc, fun Θ hΘ hΘ1 C => ?_⟩
  obtain ⟨Cbirth, hCb, hC⟩ := hC Θ hΘ hΘ1 C
  refine ⟨Cbirth, hCb, fun Dstar hDs => ?_⟩
  obtain ⟨ε₀, hε₀, hsc⟩ := exists_presented_cap_scalar_lower_bound_of_canonical_window_core.{u}
    Dstar hDs
  obtain ⟨R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζh, hδ₀, hC⟩ :=
    hC Dstar (StandardCap.transitionEnd_pos.trans hDs)
  refine ⟨R, hDR, m₀, hm₀, min ζ₀ ε₀, δ₀, lt_min hζ₀ hε₀, (min_le_left _ _).trans hζh, hδ₀, ?_⟩
  intro H p₀ δbound ρbound p records hfam hδb hRp hmp hζp qcan a₀ hqcan hHI hlow hbirth haq
    phi hphi hpinch u t hut hlast hslabs hcurrent hfinal y M ρ Dcap θcap hρ hut' hM hθ0 hθΘ hDc
    hscal hwin hθM
  have hradius : Dstar ≤ p.modelRadius := by rw [hfam.2.1]; linarith
  have hacc : p.modelAccuracy ≤ 1 / 2 := by
    rw [hfam.2.2.2.1]
    exact hζp.trans ((min_le_left _ _).trans hζh)
  have hcan := hfam.2.2.2.2.2.1
  have hscale : ∀ i b z, ((records i).static b).neck.scale / 2 ≤
      metricScalarAt ((records i).static b).witness.metric
        (((records i).static b).witness.cap z) := fun i b z =>
    hsc (H.toHistory.event i) hradius
      (by rw [hfam.2.2.2.1]; exact hζp.trans (min_le_right _ _))
      (by rw [hfam.2.2.1]; omega) ((records i).static b) (hcan i b) z
  by_cases htr : ∀ x ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t)
      y ρ, Nonempty (BackwardPointTrace H.toHistory (H.toHistory.activeStage u)
        (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hut) x)
  · refine Or.inl ⟨hρ, by linarith, u, hut, by ring, fun x hx => ?_⟩
    obtain ⟨A⟩ := htr x hx
    exact ⟨A, H.normSq_rm_le_of_backwardPointTrace_of_scalar_le_two_mul hphi hpinch hut hlast A
      hM (hscal x hx u le_rfl hut A)⟩
  · refine Or.inr ?_
    push Not at htr
    obtain ⟨z, hz, hzt⟩ := htr
    obtain ⟨j, hl, A, b, -, -, x, -, -, -, -, -, hx, hxn, -, -, huj⟩ :=
      H.exists_cap_capture_of_ball_point_without_trace_of_scalar_le records hcan hscale hacc hphi
        hpinch hut hlast y z hz hzt hM hscal hDc hradius hwin
    refine ⟨j, hl, A, b, x, hx, by linarith, ?_⟩
    have hyB :
        y ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y ρ := by
      change riemannianEDistOf _ y y < ENNReal.ofReal ρ
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr hρ
    let u' : Icc (0 : ℝ) H.toHistory.horizon :=
      ⟨H.toHistory.time j.succ, H.toHistory.time_nonneg _, H.toHistory.time_le_horizon_at _⟩
    have hau' : H.toHistory.activeStage u' = j.succ := H.toHistory.activeStage_at_time j.succ
    have hu't : u' ≤ t :=
      (H.toHistory.time_strictMono.monotone hl).trans (H.toHistory.activeStage_time_le t)
    refine hC H p₀ δbound ρbound records hfam hδb hRp hmp (hζp.trans (min_le_left _ _)) qcan a₀
      hqcan hHI hlow u t hut hslabs hcurrent hfinal j hl y A b x hx (by linarith) (hbirth j b)
      (haq j b) huj (2 * M) θcap hθ0 hθΘ (fun v hjv hvt => ?_) hθM
    have hu'v : u' ≤ v :=
      (H.toHistory.time_strictMono.monotone hjv).trans (H.toHistory.activeStage_time_le v)
    exact hscal y hyB u' huj hu't (A.restrictFirst (le_of_eq hau'.symm)
      (H.toHistory.activeStage_mono hu't)) v hu'v hvt

private theorem sqrt_mul_exp_mul_div_sqrt_eq {K Q R T A : ℝ} (hQ : 0 ≤ Q) (hR : 0 < R) :
    Real.sqrt (8 * (Q * R)) * Real.exp (9 * (K * (Q * R)) * (T / R)) * (A / Real.sqrt R) =
      Real.sqrt (8 * Q) * Real.exp (9 * K * Q * T) * A := by
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have h1 : Real.sqrt (8 * (Q * R)) = Real.sqrt (8 * Q) * Real.sqrt R := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity)]
  have h2 : 9 * (K * (Q * R)) * (T / R) = 9 * K * Q * T := by field_simp
  rw [h1, h2]
  field_simp

private theorem two_mul_mul_one_sub_le_of_le {c T Q R θcap : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hQ : 0 < Q) (hR : 0 < R) (hθ4 : 1 / 4 ≤ θcap) (hθ : 1 - c / (8 * T * Q) ≤ θcap) :
    2 * (Q * R) * (T / R) * (1 - θcap) ≤ c * θcap := by
  have h1 : 2 * (Q * R) * (T / R) = 2 * Q * T := by field_simp
  have h2 : 1 - θcap ≤ c / (8 * T * Q) := by linarith
  have h3 : 2 * Q * T * (c / (8 * T * Q)) = c / 4 := by field_simp; ring
  rw [h1]
  calc 2 * Q * T * (1 - θcap) ≤ 2 * Q * T * (c / (8 * T * Q)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = c / 4 := h3
    _ ≤ c * θcap := by nlinarith

theorem exists_isTracedRegion_or_capWindowPoint_at_scale :
    ∃ c : ℝ, 0 < c ∧ ∀ Θ : ℝ, 0 < Θ → Θ < 1 → ∀ C : ℝ≥0, ∃ Cbirth : ℝ, 0 < Cbirth ∧
    ∀ Dstar : ℝ, StandardCap.transitionEnd < Dstar →
    ∃ Rrad : ℝ, Dstar + 1 < Rrad ∧ ∃ m₀ : ℕ, 4 ≤ m₀ ∧
    ∃ ζ₀ δ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
    ∀ (H : RetainedCoreHistory.{u}) (p₀ : CutoffParameters)
      (δbound ρbound : ℝ) {p : CutoffParameters}
      (records : ∀ i, GeometricCutoffRecord H.toHistory i p),
      H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
      δbound ≤ δ₀ → Rrad ≤ p₀.modelRadius → m₀ ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ζ₀ →
    ∀ (qcan a₀ : ℝ), 0 < qcan →
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ i b, qcan ≤ Cbirth * ((records i).static b).neck.scale) →
      (∀ i b, 1 ≤ a₀ * ((records i).static b).neck.scale) →
    ∀ phi : ℝ → ℝ, Perelman.AdmissiblePinchingFunction phi → H.EventSlabsPinched phi →
    ∀ u t : Icc (0 : ℝ) H.toHistory.horizon, u ≤ t →
      (H.toHistory.activeStage t = Fin.last H.eventCount →
        ∃ h : H.time (Fin.last H.eventCount) < H.horizon,
          Perelman.PhiAlmostNonnegative (H.finalSlab h).flow
            (Icc (H.time (Fin.last H.eventCount)) H.horizon) phi) →
      H.EventSlabsDerivative C qcan (H.toHistory.activeStage t) →
      (∀ i : Fin H.eventCount, i.castSucc = H.toHistory.activeStage t →
        (H.toHistory.event i).incoming.DerivativeBoundBefore C qcan t) →
      (∀ h : H.time (Fin.last H.eventCount) < H.horizon,
        H.toHistory.activeStage t = Fin.last H.eventCount →
        ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore C qcan t) →
    ∀ (y : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier) (R A T Q Dcap θcap : ℝ),
      0 < R → 0 < A → 0 < T → 1 ≤ Q * R → (u : ℝ) = t - T / R →
      1 / 4 ≤ θcap → 1 - c / (8 * T * Q) ≤ θcap → θcap < Θ → Dcap ≤ Dstar →
      (∀ x ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y
          (A / Real.sqrt R),
        ∀ (w : Icc (0 : ℝ) H.toHistory.horizon) (_ : u ≤ w) (hwt : w ≤ t)
          (B : BackwardPointTrace H.toHistory (H.toHistory.activeStage w)
            (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hwt) x)
          (v : Icc (0 : ℝ) H.toHistory.horizon) (hwv : w ≤ v) (hvt : v ≤ t),
          metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
            (B.point (H.toHistory.activeStage v) (H.toHistory.activeStage_mono hwv)
              (H.toHistory.activeStage_mono hvt)) ≤ 2 * (Q * R)) →
      2 * StandardCap.transitionEnd + Real.sqrt (8 * Q) *
        Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0)) * Q * T) * A < Dcap →
      H.toHistory.isTracedRegion t y (A / Real.sqrt R) (T / R)
          (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * (Q * R)) ∨
        H.CapWindowPoint records (H.toHistory.activeStage t) y t Dcap θcap := by
  obtain ⟨c, hc, hD⟩ := exists_isTracedRegion_or_capWindowPoint_of_scalar_le_along_traces.{u}
  refine ⟨c, hc, fun Θ hΘ hΘ1 C => ?_⟩
  obtain ⟨Cbirth, hCb, hD⟩ := hD Θ hΘ hΘ1 C
  refine ⟨Cbirth, hCb, fun Dstar hDs => ?_⟩
  obtain ⟨Rrad, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζh, hδ₀, hD⟩ := hD Dstar hDs
  refine ⟨Rrad, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζh, hδ₀, ?_⟩
  intro H p₀ δbound ρbound p records hfam hδb hRp hmp hζp qcan a₀ hqcan hHI hlow hbirth haq
    phi hphi hpinch u t hut hlast hslabs hcurrent hfinal y R A T Q Dcap θcap hR hA hT hQR hu hθ4
    hθ hθΘ hDc hscal hwin
  have hQ : 0 < Q := by
    by_contra h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hR.le]
  have htu : (t : ℝ) - u = T / R := by rw [hu]; ring
  have hTR : 0 < T / R := div_pos hT hR
  have hwin' : 2 * StandardCap.transitionEnd + Real.sqrt (8 * (Q * R)) *
      Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * (Q * R)) * ((t : ℝ) - u)) *
        (A / Real.sqrt R) < Dcap := by
    rw [htu, sqrt_mul_exp_mul_div_sqrt_eq hQ.le hR]
    exact hwin
  have h := hD H p₀ δbound ρbound records hfam hδb hRp hmp hζp qcan a₀ hqcan hHI hlow hbirth haq
    phi hphi hpinch u t hut hlast hslabs hcurrent hfinal y (Q * R) (A / Real.sqrt R) Dcap θcap
    (div_pos hA (Real.sqrt_pos.mpr hR)) (by linarith) hQR (by linarith) hθΘ hDc hscal hwin'
    (by rw [htu]; exact two_mul_mul_one_sub_le_of_le hc hT hQ hR hθ4 hθ)
  rwa [htu] at h

end RetainedCoreHistory

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/TracedRegionOrCapWindow.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CrossingTracedRegion.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreHistory

private theorem capWindowPoint_of_stage_eq
    {H : RetainedCoreHistory.{u}} {p : CutoffParameters}
    {records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p}
    {k k' : Fin (H.eventCount + 1)} (hk : k = k') {y : (H.stage k).Carrier}
    {y' : (H.stage k').Carrier} (hy : HEq y y') {t D θ : ℝ}
    (h : H.CapWindowPoint records k y t D θ) : H.CapWindowPoint records k' y' t D θ := by
  subst hk
  cases hy
  exact h

private theorem derivativeBoundBefore_double {P : OrientedThreeStage.{u}} {a s : ℝ}
    {G : P.IncomingSlab a s} {Ctime : ℝ≥0} {q t₀ : ℝ} (hq : 0 ≤ q)
    (h : G.DerivativeBoundBefore Ctime q t₀) :
    G.DerivativeBoundBefore (2 * Ctime) (2 * q) t₀ := by
  intro y t ht hqy
  refine (h y t ht (by linarith)).trans ?_
  push_cast
  nlinarith [Ctime.coe_nonneg, sq_nonneg (G.flow.scalar t y)]

theorem derivativeBound_inputs_extendAt (H : RetainedCoreHistory.{u})
    (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) {t : ℝ}
    (hat : H.time (Fin.last H.eventCount) < t) (hts : t < s) {Ctime : ℝ≥0} {q : ℝ}
    (hq : 0 ≤ q) (hslab : H.EventSlabsDerivative Ctime q (Fin.last H.eventCount))
    (hder : G.DerivativeBoundBefore (2 * Ctime) (2 * q) t) :
    (H.extendAt hend G hG hat hts).EventSlabsDerivative (2 * Ctime) (2 * q)
        ((H.extendAt hend G hG hat hts).toHistory.activeStage (H.extendAtTime hend G hG hat hts)) ∧
      (∀ j : Fin (H.extendAt hend G hG hat hts).eventCount,
        j.castSucc = (H.extendAt hend G hG hat hts).toHistory.activeStage
          (H.extendAtTime hend G hG hat hts) →
        ((H.extendAt hend G hG hat hts).toHistory.event j).incoming.DerivativeBoundBefore
          (2 * Ctime) (2 * q) (H.extendAtTime hend G hG hat hts)) ∧
      ∀ h : (H.extendAt hend G hG hat hts).time
          (Fin.last (H.extendAt hend G hG hat hts).eventCount) <
          (H.extendAt hend G hG hat hts).horizon,
        (H.extendAt hend G hG hat hts).toHistory.activeStage (H.extendAtTime hend G hG hat hts) =
          Fin.last (H.extendAt hend G hG hat hts).eventCount →
        (((H.extendAt hend G hG hat hts).finalSlab h).restrictIncoming le_rfl h
          le_rfl).DerivativeBoundBefore (2 * Ctime) (2 * q) (H.extendAtTime hend G hG hat hts) := by
  have hlast : (H.extendAt hend G hG hat hts).toHistory.activeStage
      (H.extendAtTime hend G hG hat hts) = Fin.last H.eventCount :=
    H.activeStage_extendHorizon_eq_last (hend ▸ hat.le) (G.closedPrefix t hat hts) hG
      (H.extendAtTime hend G hG hat hts) hat.le
  refine ⟨?_, fun j hj => absurd (hj.trans hlast) (Fin.castSucc_lt_last j).ne,
    fun h _ => extendHorizon_finalSlab_derivativeBoundBefore (H := H) (hHT := hend ▸ hat.le)
      hder le_rfl h⟩
  rw [hlast]
  exact fun j hj => derivativeBoundBefore_double hq (hslab j hj)

theorem exists_eventually_isTracedRegion_extendAt_of_scalar_le_along_traces
    {P₀ : OrientedThreeStage.{u}} {g₀ : P₀.Metric} {Ctime : ℝ≥0} {phi : ℝ → ℝ}
    (hphi : Perelman.AdmissiblePinchingFunction phi)
    {D θcap qcan s t : ℕ → ℝ} {p₀ p : ℕ → CutoffParameters} {δb ρb : ℕ → ℝ}
    {H : ℕ → RetainedCoreHistory.{u}}
    {records : ∀ n i, GeometricCutoffRecord (H n).toHistory i (p n)}
    {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n)}
    {y : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier}
    (hinit : ∀ n, Nonempty (InitialIdentification P₀ g₀ (H n).toHistory))
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon)
    (hGi : ∀ n, (G n).flow.base.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (hrec : ∀ n, (H n).IsCanonicalCutoffRecordFamily (p₀ n) (δb n) (ρb n) (records n))
    (hqcan : ∀ n : ℕ, (n : ℝ) + 1 ≤ qcan n)
    (hpar : ∀ n : ℕ, (p₀ n).modelAccuracy ≤ 1 / ((n : ℝ) + 1) ∧ (n : ℝ) + 1 ≤ D n ∧
      D n ≤ (p₀ n).modelRadius ∧ n + 2 ≤ (p₀ n).modelOrder ∧ δb n ≤ 1 / ((n : ℝ) + 1))
    (hscale : ∀ (n : ℕ) i b, ((n : ℝ) + 1) * qcan n ≤ ((records n i).static b).neck.scale)
    (hθcap : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ≤ θcap n)
    (hpinch : ∀ n, (H n).EventSlabsPinched phi ∧
      Perelman.PhiAlmostNonnegative (G n).flow
        (Ico ((H n).time (Fin.last (H n).eventCount)) (s n)) phi)
    (hslab : ∀ n, (H n).EventSlabsDerivative Ctime (qcan n) (Fin.last (H n).eventCount))
    (hat : ∀ n, (H n).time (Fin.last (H n).eventCount) < t n) (hts : ∀ n, t n < s n)
    (hderG : ∀ n, (G n).DerivativeBoundBefore (2 * Ctime) (2 * qcan n) (t n))
    (hqR : ∀ n, qcan n < (G n).flow.scalar (t n) (y n))
    (hnot : ∀ n, ¬ (H n).CapWindowPoint (records n) (Fin.last (H n).eventCount) (y n) (t n)
      (D n) (θcap n))
    {A T Q : ℝ} (hA : 0 < A) (hT : 0 < T) (hQ : 1 ≤ Q) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ᶠ n in atTop,
      ∀ ŷ : (((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory.stageAt
          ((H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n))).Carrier,
      HEq ŷ (y n) →
      ∀ uu : Icc (0 : ℝ) ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory.horizon,
        (uu : ℝ) = t n - T / (G n).flow.scalar (t n) (y n) →
      (∀ x ∈ riemannianBallOf
          (((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory.stageMetric
            (((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory.activeStage
              ((H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n)))
            ((H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n))) ŷ
          (A / Real.sqrt ((G n).flow.scalar (t n) (y n))),
        ∀ (w : Icc (0 : ℝ)
            ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory.horizon)
          (_ : uu ≤ w) (hwt : w ≤ (H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n))
          (B : BackwardPointTrace ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory
            (((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory.activeStage w)
            (((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory.activeStage
              ((H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n)))
            (((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory.activeStage_mono
              hwt) x)
          (v : Icc (0 : ℝ)
            ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory.horizon)
          (hwv : w ≤ v) (hvt : v ≤ (H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n)),
          metricScalarAt
              (((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory.stageMetric
                (((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory.activeStage v)
                v)
            (B.point
              (((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory.activeStage v)
              (((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory.activeStage_mono
                hwv)
              (((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory.activeStage_mono
                hvt)) ≤
            2 * (Q * (G n).flow.scalar (t n) (y n))) →
      ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory.isTracedRegion
        ((H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n)) ŷ
        (A / Real.sqrt ((G n).flow.scalar (t n) (y n)))
        (T / (G n).flow.scalar (t n) (y n)) (K₀ * (G n).flow.scalar (t n) (y n)) := by
  obtain ⟨c, hc, hB5⟩ := exists_isTracedRegion_or_capWindowPoint_at_scale.{u}
  have hφ0 := hphi.pos 0
  have hφ1 := hphi.pos 1
  have hTQ : 0 < 8 * T * Q := by positivity
  set θ₁ : ℝ := max (1 / 4) (1 - c / (8 * T * Q)) with hθ₁def
  have hθ₁ : θ₁ < 1 := max_lt (by norm_num) (by have := div_pos hc hTQ; linarith)
  have hΘ0 : 0 < (θ₁ + 1) / 2 := by
    have := le_max_left (1 / 4 : ℝ) (1 - c / (8 * T * Q))
    linarith
  obtain ⟨Cbirth, hCb, hB5⟩ := hB5 ((θ₁ + 1) / 2) hΘ0 (by linarith) (2 * Ctime)
  set Dcap : ℝ := 2 * StandardCap.transitionEnd + Real.sqrt (8 * Q) *
    Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0)) * Q * T) * A + 1 with hDcap
  have hDs : StandardCap.transitionEnd < Dcap := by
    have := StandardCap.transitionEnd_pos
    have : 0 ≤ Real.sqrt (8 * Q) *
        Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0)) * Q * T) * A := by positivity
    linarith
  obtain ⟨Rrad, -, m₀, -, ζ₀, δ₀, hζ₀, -, hδ₀, hB5⟩ := hB5 Dcap hDs
  obtain ⟨a₀, -, hHI, hev⟩ := exists_capWindow_persistence_inputs_eventually
    (t₀ := fun n => (H n).time (Fin.last (H n).eventCount)) hinit hrec hGi hslab
    (fun n => ⟨⟨le_rfl, (hat n).trans (hts n)⟩,
      fun _ _ hv _ => absurd (hv.1.trans hv.2) (lt_irrefl _)⟩) hqcan hpar hscale
  have hDev : ∀ᶠ n : ℕ in atTop, Dcap ≤ D n := by
    obtain ⟨N, hN⟩ := exists_nat_ge Dcap
    filter_upwards [eventually_ge_atTop N] with n hn
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith [(hpar n).2.1]
  have hθev : ∀ᶠ n : ℕ in atTop, θ₁ ≤ θcap n := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - θ₁))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : 0 < 1 - θ₁ := by linarith
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 - θ₁ := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ h1] at hN
      nlinarith
    linarith [hθcap n]
  refine ⟨8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * Q, by positivity, ?_⟩
  filter_upwards [hev Rrad ζ₀ δ₀ (Cbirth / 2) m₀ hζ₀ hδ₀ (half_pos hCb), hDev, hθev]
    with n hn hDn hθn
  obtain ⟨hδn, hRn, hmn, hζn, hbirth, hq0, -, -, -, -⟩ := hn
  intro ŷ hŷ uu huu hscal
  obtain ⟨records', hfam', hsc', hiff⟩ := (H n).capWindowPoint_extendHorizon_iff (records n)
    ((hend n) ▸ (hat n).le) ((G n).closedPrefix (t n) (hat n) (hts n)) (hGi n)
  have hR0 : 0 < (G n).flow.scalar (t n) (y n) := hq0.trans (hqR n)
  have hq1 : 1 ≤ qcan n := le_trans (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (hqcan n)
  have hlast : ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory.activeStage
      ((H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n)) =
        Fin.last (H n).eventCount :=
    (H n).activeStage_extendHorizon_eq_last ((hend n) ▸ (hat n).le)
      ((G n).closedPrefix (t n) (hat n) (hts n)) (hGi n)
      ((H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n)) (hat n).le
  have hut : uu ≤ (H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n) := by
    change (uu : ℝ) ≤ t n
    rw [huu]
    linarith [div_pos hT hR0]
  have hdin := (H n).derivativeBound_inputs_extendAt (hend n) (G n) (hGi n) (hat n) (hts n)
    (by linarith) (hslab n) (hderG n)
  rcases hB5 ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)) (p₀ n) (δb n) (ρb n)
      records' (hfam' _ _ _ (hrec n)) hδn hRn hmn hζn (2 * qcan n) a₀ (by linarith)
      (fun x => (hHI n x).1) (fun x => (hHI n x).2)
      (fun i b => le_of_le_of_eq (by linarith [(hbirth i b).1])
        (congrArg (Cbirth * ·) (hsc' i b).symm))
      (fun i b => le_of_le_of_eq (hbirth i b).2 (congrArg (a₀ * ·) (hsc' i b).symm)) phi hphi
      (hpinch n).1 uu
      ((H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n)) hut
      (fun _ => extendHorizon_finalSlab_phiAlmostNonnegative (H := H n)
        (hHT := (hend n) ▸ (hat n).le) (hpinch n).2)
      hdin.1 hdin.2.1 hdin.2.2 ŷ
      ((G n).flow.scalar (t n) (y n)) A T Q Dcap θ₁ hR0 hA hT
      (by nlinarith [hqR n]) huu
      (le_max_left _ _) (le_max_right _ _) (by linarith) le_rfl hscal
      (by rw [hDcap]; linarith) with htr | hcw
  · rw [mul_assoc]
    exact htr
  · obtain ⟨j, hl, B, b, x, hx, hxn, hage⟩ :=
      (hiff (y n) (t n) Dcap θ₁).mp (capWindowPoint_of_stage_eq hlast hŷ hcw)
    exact absurd ⟨j, hl, B, b, x, hx, by linarith, hage.trans (mul_le_mul_of_nonneg_right hθn
      (inv_nonneg.mpr ((records n j).static b).neck.scale_pos.le))⟩ (hnot n)

end RetainedCoreHistory

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CrossingTracedRegion.lean ======
