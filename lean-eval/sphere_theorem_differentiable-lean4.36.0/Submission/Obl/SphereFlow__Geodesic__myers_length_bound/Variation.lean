import Submission.Obl.SphereFlow__Geodesic__myers_length_bound.Pieces

open Bundle Set Filter CovariantDerivative LeanEval.Geometry.SphereTheorem
open Submission.Obl.constant_curvature_sphere
open Submission.Obl.constant_curvature_sphere.ChartConnection
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__myers_length_bound

set_option synthInstance.maxHeartbeats 400000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [I.Boundaryless]

/-- Coordinates of a curve in the chart at `p`. -/
noncomputable def xcoord (I : ModelWithCorners ℝ E H) (p : M) (γ : ℝ → M) (τ : ℝ) : E :=
  extChartAt I p (γ τ)

/-- Coordinate velocity of a curve in the chart at `p`. -/
noncomputable def xvel (I : ModelWithCorners ℝ E H) (p : M) (γ : ℝ → M) (τ : ℝ) : E :=
  deriv (xcoord I p γ) τ

theorem isOpen_chartPreimage {p : M} {γ : ℝ → M} (hγ : Continuous γ) :
    IsOpen (γ ⁻¹' (chartAt H p).source) :=
  (chartAt H p).open_source.preimage hγ

theorem contDiffOn_xcoord {p : M} {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) :
    ContDiffOn ℝ ∞ (xcoord I p γ) (γ ⁻¹' (chartAt H p).source) := by
  have h1 : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I p) (chartAt H p).source :=
    contMDiffOn_extChartAt
  exact (h1.comp hγ.contMDiffOn (fun τ hτ ↦ hτ)).contDiffOn

theorem hasDerivAt_xcoord {p : M} {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) {τ : ℝ}
    (hτ : γ τ ∈ (chartAt H p).source) : HasDerivAt (xcoord I p γ) (xvel I p γ τ) τ :=
  (((contDiffOn_xcoord hγ).contDiffAt ((isOpen_chartPreimage hγ.continuous).mem_nhds hτ)
    ).differentiableAt (by simp)).hasDerivAt

theorem contDiffOn_xvel {p : M} {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) :
    ContDiffOn ℝ ∞ (xvel I p γ) (γ ⁻¹' (chartAt H p).source) :=
  ((contDiffOn_xcoord hγ).deriv_of_isOpen (isOpen_chartPreimage hγ.continuous) (by simp))

theorem xcoord_mem_target {p : M} {γ : ℝ → M} {τ : ℝ} (hτ : γ τ ∈ (chartAt H p).source) :
    xcoord I p γ τ ∈ (extChartAt I p).target :=
  (extChartAt I p).map_source (by simpa only [extChartAt_source] using hτ)

section Variation

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (A : CovariantDerivative I E (TangentSpace I : M → Type _)) [ContMDiffCovariantDerivative A ∞]

/-- First variation integrand of a field `V` along `γ`, in the chart at `p`. -/
noncomputable def firstVar (p : M) (γ : ℝ → M) (V V' : ℝ → E) (τ : ℝ) : ℝ :=
  2 * metricInChart (I := I) p (xcoord I p γ τ)
    (V' τ + gammaInChart A p (xcoord I p γ τ) (V τ) (xvel I p γ τ)) (xvel I p γ τ)

/-- Second variation integrand of a field `V` along `γ`, in the chart at `p`. -/
noncomputable def secondVar (p : M) (γ : ℝ → M) (V V' : ℝ → E) (τ : ℝ) : ℝ :=
  2 * metricInChart (I := I) p (xcoord I p γ τ)
      (V' τ + gammaInChart A p (xcoord I p γ τ) (V τ) (xvel I p γ τ))
      (V' τ + gammaInChart A p (xcoord I p γ τ) (V τ) (xvel I p γ τ)) -
    2 * metricInChart (I := I) p (xcoord I p γ τ)
      (curvC (gammaInChart A p) (xcoord I p γ τ) (xvel I p γ τ) (V τ) (V τ)) (xvel I p γ τ)

/-- The velocity coefficient of the second order term of the variation. -/
noncomputable def varW' (p : M) (γ : ℝ → M) (V V' : ℝ → E) (τ : ℝ) : E :=
  -(1 / 2 : ℝ) • (fderiv ℝ (gammaInChart A p) (xcoord I p γ τ) (xvel I p γ τ) (V τ) (V τ) +
    (2 : ℝ) • gammaInChart A p (xcoord I p γ τ) (V' τ) (V τ))

/-- The varied piece in the chart at `p`. -/
noncomputable def mainCurve (p : M) (γ : ℝ → M) (V : ℝ → E) (s : ℝ) : ℝ → M :=
  (extChartAt I p).symm ∘ fun τ ↦ varCurve (gammaInChart A p) (xcoord I p γ τ) (V τ) s

variable {A}

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 20000000 in
/-- The estimate for one chart piece of the variation. -/
theorem main_piece (htor : A.torsion = 0) (hmet : IsMetricCompatible A)
    {p : M} {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) {a b η : ℝ} (hab : a ≤ b) (hη : 0 < η)
    (hchart : ∀ τ ∈ Icc (a - η) (b + η), γ τ ∈ (chartAt H p).source)
    {V V' : ℝ → E} (hV : ∀ τ ∈ Ioo (a - η) (b + η), HasDerivAt V (V' τ) τ)
    (hV' : ContinuousOn V' (Ioo (a - η) (b + η)))
    (hunit : ∀ τ ∈ Icc a b,
      metricInChart (I := I) p (xcoord I p γ τ) (xvel I p γ τ) (xvel I p γ τ) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s : ℝ, |s| ≤ δ →
      (∀ τ ∈ Icc a b,
        varCurve (gammaInChart A p) (xcoord I p γ τ) (V τ) s ∈ (extChartAt I p).target) ∧
      (∀ τ ∈ Icc a b, ContMDiffAt 𝓘(ℝ) I 1 (mainCurve A p γ V s) τ) ∧
      ContinuousOn (speed (RiemannianBundle.g : Bundle.RiemannianMetric
        (TangentSpace I : M → Type _)) (mainCurve A p γ V s)) (Icc a b) ∧
      ∫ τ in a..b, speed (RiemannianBundle.g : Bundle.RiemannianMetric
        (TangentSpace I : M → Type _)) (mainCurve A p γ V s) τ ≤
        (b - a) * (1 + ε * s ^ 2 / 2) + s / 2 * (∫ τ in a..b, firstVar A p γ V V' τ) +
          s ^ 2 / 4 * ∫ τ in a..b, secondVar A p γ V V' τ := by
  set g := (RiemannianBundle.g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
  have hd : CoordData (extChartAt I p).target (metricInChart (I := I) p) (gammaInChart A p) := coordData_chart A htor hmet p
  set O := Ioo (a - η) (b + η) with hO
  set K := Icc (a - η / 2) (b + η / 2) with hK
  set J := Ioo (a - η / 2) (b + η / 2) with hJ
  have hJK : J ⊆ K := Ioo_subset_Icc_self
  have hKO : K ⊆ O := Icc_subset_Ioo (by linarith) (by linarith)
  have hOc : ∀ τ ∈ O, γ τ ∈ (chartAt H p).source := fun τ hτ ↦ hchart τ (Ioo_subset_Icc_self hτ)
  have hOpre : O ⊆ γ ⁻¹' (chartAt H p).source := fun τ hτ ↦ hOc τ hτ
  have hxc : ContinuousOn (xcoord I p γ) O := (contDiffOn_xcoord hγ).continuousOn.mono hOpre
  have hxv : ContinuousOn (xvel I p γ) O := (contDiffOn_xvel hγ).continuousOn.mono hOpre
  have hVc : ContinuousOn V O := fun τ hτ ↦ (hV τ hτ).continuousAt.continuousWithinAt
  have hxU : ∀ τ ∈ O, xcoord I p γ τ ∈ (extChartAt I p).target :=
    fun τ hτ ↦ xcoord_mem_target (hOc τ hτ)
  have hΓx : ContinuousOn (fun τ ↦ (gammaInChart A p) (xcoord I p γ τ)) O :=
    hd.contDiffΓ.continuousOn.comp hxc hxU
  have hDΓx : ContinuousOn (fun τ ↦ fderiv ℝ (gammaInChart A p) (xcoord I p γ τ)) O :=
    hd.contFderivΓ.comp hxc hxU
  have hGx : ContinuousOn (fun τ ↦ (metricInChart (I := I) p) (xcoord I p γ τ)) O :=
    hd.contDiffG.continuousOn.comp hxc hxU
  have hW'c : ContinuousOn (varW' A p γ V V') O :=
    ((((hDΓx.clm_apply hxv).clm_apply hVc).clm_apply hVc).add
      (((hΓx.clm_apply hV').clm_apply hVc).const_smul _)).const_smul _
  -- the derivative of the second order coefficient
  have hWd : ∀ τ ∈ O, HasDerivAt (fun τ ↦ -(1 / 2 : ℝ) • (gammaInChart A p) (xcoord I p γ τ) (V τ) (V τ))
      (varW' A p γ V V' τ) τ := by
    intro τ hτ
    have h1 := hasDerivAt_gamma_along (hd.diffΓ (hxU τ hτ)) (hasDerivAt_xcoord hγ (hOc τ hτ))
      (hV τ hτ) (hV τ hτ)
    have h2 := h1.const_smul (-(1 / 2 : ℝ))
    apply h2.congr_deriv
    simp only [varW']
    rw [hd.symmΓ _ (hxU τ hτ) (V τ) (V' τ), two_smul, add_assoc]
  obtain ⟨δ, hδ, hexp⟩ := energy_expansion hd isCompact_Icc (hxc.mono hKO) (hVc.mono hKO)
    (hxv.mono hKO) (hV'.mono hKO) (hW'c.mono hKO) (fun τ hτ ↦ hxU τ (hKO hτ)) hε
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  set y : ℝ → E := fun τ ↦ varCurve (gammaInChart A p) (xcoord I p γ τ) (V τ) s with hy
  set T : ℝ → E := fun τ ↦ xvel I p γ τ + s • V' τ + s ^ 2 • varW' A p γ V V' τ with hT
  have hyK : ∀ τ ∈ K, y τ ∈ (extChartAt I p).target := fun τ hτ ↦ (hexp s hs τ hτ).1
  have hyd : ∀ τ ∈ J, HasDerivAt y (T τ) τ := by
    intro τ hτ
    have hτO := hKO (hJK hτ)
    have := ((hasDerivAt_xcoord hγ (hOc τ hτO)).add ((hV τ hτO).const_smul s)).add
      ((hWd τ hτO).const_smul (s ^ 2))
    exact this
  have hTc : ContinuousOn T J :=
    ((hxv.mono (hJK.trans hKO)).add ((hV'.mono (hJK.trans hKO)).const_smul s)).add
      ((hW'c.mono (hJK.trans hKO)).const_smul _)
  obtain ⟨hCM, hsp, hspc⟩ := chart_piece (I := I) (p := p) isOpen_Ioo
    (fun τ hτ ↦ hyK τ (hJK hτ)) hyd hTc
  have habJ : Icc a b ⊆ J := Icc_subset_Ioo (by linarith) (by linarith)
  refine ⟨fun τ hτ ↦ hyK τ (hJK (habJ hτ)), fun τ hτ ↦ hCM τ (habJ hτ), hspc.mono habJ, ?_⟩
  -- the pointwise bound
  have hpt : ∀ τ ∈ Icc a b, speed g (mainCurve A p γ V s) τ ≤
      1 + ε * s ^ 2 / 2 + s / 2 * firstVar A p γ V V' τ + s ^ 2 / 4 * secondVar A p γ V V' τ := by
    intro τ hτ
    have hτK := hJK (habJ hτ)
    have hτO := hKO hτK
    set d := varPt (xcoord I p γ) V (xvel I p γ) V' (varW' A p γ V V') τ with hdd
    have hbound := (hexp s hs τ hτK).2
    have hF0 : d.F0 (metricInChart (I := I) p) (gammaInChart A p) s = (metricInChart (I := I) p) (y τ) (T τ) (T τ) := rfl
    have hF00 : d.F0 (metricInChart (I := I) p) (gammaInChart A p) 0 = 1 := by rw [VarPt.F0_zero]; exact hunit τ hτ
    have hF10 : d.F1 (metricInChart (I := I) p) (gammaInChart A p) 0 = firstVar A p γ V V' τ := by rw [VarPt.F1_zero]; rfl
    have hF20 : d.F2 (metricInChart (I := I) p) (gammaInChart A p) 0 = secondVar A p γ V V' τ := by
      rw [d.F2_zero hd (hxU τ hτO) rfl]; rfl
    rw [hF0, hF00, hF10, hF20] at hbound
    have hsp' : speed g (mainCurve A p γ V s) τ = Real.sqrt ((metricInChart (I := I) p) (y τ) (T τ) (T τ)) :=
      hsp τ (habJ hτ)
    have hnn : 0 ≤ (metricInChart (I := I) p) (y τ) (T τ) (T τ) := by
      have hx : (extChartAt I p).symm (y τ) ∈ domain (I := I) p := by
        simpa only [domain_eq, extChartAt_source] using (extChartAt I p).map_target (hyK τ hτK)
      have := inner_lift_eq p hx (T τ) (T τ)
      rw [(extChartAt I p).right_inv (hyK τ hτK)] at this
      rw [← this]
      exact real_inner_self_nonneg
    rw [hsp']
    calc Real.sqrt ((metricInChart (I := I) p) (y τ) (T τ) (T τ)) ≤ (1 + (metricInChart (I := I) p) (y τ) (T τ) (T τ)) / 2 :=
          sqrt_le_half_one_add hnn
      _ ≤ _ := by
          have := (abs_le.mp hbound).2
          nlinarith
  have hfirst : ContinuousOn (firstVar A p γ V V') O :=
    continuousOn_const.mul (((hGx.clm_apply (hV'.add ((hΓx.clm_apply hVc).clm_apply hxv))).clm_apply
      hxv))
  have hcurv : ContinuousOn (fun τ ↦ curvC (gammaInChart A p) (xcoord I p γ τ) (xvel I p γ τ) (V τ) (V τ)) O := by
    unfold curvC
    exact (((((hDΓx.clm_apply hxv).clm_apply hVc).clm_apply hVc).sub
      (((hDΓx.clm_apply hVc).clm_apply hxv).clm_apply hVc)).add
      ((hΓx.clm_apply hxv).clm_apply ((hΓx.clm_apply hVc).clm_apply hVc))).sub
      ((hΓx.clm_apply hVc).clm_apply ((hΓx.clm_apply hxv).clm_apply hVc))
  have hsecond : ContinuousOn (secondVar A p γ V V') O := by
    have hD := hV'.add ((hΓx.clm_apply hVc).clm_apply hxv)
    exact (continuousOn_const.mul ((hGx.clm_apply hD).clm_apply hD)).sub
      (continuousOn_const.mul ((hGx.clm_apply hcurv).clm_apply hxv))
  have habO : Icc a b ⊆ O := habJ.trans (hJK.trans hKO)
  have hi1 : IntervalIntegrable (firstVar A p γ V V') MeasureTheory.volume a b :=
    (hfirst.mono habO).intervalIntegrable_of_Icc hab
  have hi2 : IntervalIntegrable (secondVar A p γ V V') MeasureTheory.volume a b :=
    (hsecond.mono habO).intervalIntegrable_of_Icc hab
  have hmono := intervalIntegral.integral_mono_on hab
    ((hspc.mono habJ).intervalIntegrable_of_Icc hab)
    ((intervalIntegrable_const.add (hi1.const_mul _)).add (hi2.const_mul _)) hpt
  refine hmono.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add (hi1.const_mul _))
    (hi2.const_mul _), intervalIntegral.integral_add intervalIntegrable_const (hi1.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, smul_eq_mul]

omit [CompleteSpace E] in
set_option synthInstance.maxHeartbeats 400000 in
/-- A straight connector in the chart at `q` between two points close to `c`. -/
theorem connector_piece (q : M) {c : E} (hc : c ∈ (extChartAt I q).target) :
    ∃ r > 0, ∃ C ≥ 0, ∀ a b : E, ‖a - c‖ < r / 4 → ‖b - c‖ < r / 4 →
      (∀ u ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ) I 1
        ((extChartAt I q).symm ∘ fun u : ℝ ↦ a + u • (b - a)) u) ∧
      ContinuousOn (speed (RiemannianBundle.g : Bundle.RiemannianMetric
        (TangentSpace I : M → Type _)) ((extChartAt I q).symm ∘ fun u : ℝ ↦ a + u • (b - a)))
        (Icc 0 1) ∧
      ∫ u in (0 : ℝ)..1, speed (RiemannianBundle.g : Bundle.RiemannianMetric
        (TangentSpace I : M → Type _)) ((extChartAt I q).symm ∘ fun u : ℝ ↦ a + u • (b - a)) u
        ≤ C * ‖b - a‖ := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target (I := I) q) c hc
  set r := r₀ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hcb : Metric.closedBall c r ⊆ (extChartAt I q).target :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hGc : ContinuousOn (metricInChart (I := I) q) (Metric.closedBall c r) :=
    (contDiffOn_metricInChart (I := I) q).continuousOn.mono hcb
  obtain ⟨C₀, hC₀⟩ := IsCompact.exists_bound_of_continuousOn (E := E →L[ℝ] E →L[ℝ] ℝ)
    (isCompact_closedBall c r) hGc
  set C₁ := max C₀ 0 with hC₁
  refine ⟨r, hr0, Real.sqrt C₁, Real.sqrt_nonneg _, fun a b ha hb ↦ ?_⟩
  set y : ℝ → E := fun u ↦ a + u • (b - a) with hy
  have hba : ‖b - a‖ < r / 2 := by
    calc ‖b - a‖ = ‖(b - c) - (a - c)‖ := by congr 1; abel
      _ ≤ ‖b - c‖ + ‖a - c‖ := norm_sub_le _ _
      _ < r / 2 := by linarith
  set J := Ioo (-(1 / 2) : ℝ) (3 / 2) with hJ
  have hyJ : ∀ u ∈ J, y u ∈ Metric.closedBall c r := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hu' : |u| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hu.1], hu.2.le⟩
    calc ‖a + u • (b - a) - c‖ = ‖(a - c) + u • (b - a)‖ := by congr 1; abel
      _ ≤ ‖a - c‖ + |u| * ‖b - a‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ r / 4 + 3 / 2 * (r / 2) := by
          have := mul_le_mul hu' hba.le (norm_nonneg _) (by norm_num)
          linarith
      _ ≤ r := by linarith
  have hyd : ∀ u ∈ J, HasDerivAt y (b - a) u := by
    intro u _
    have := ((hasDerivAt_id u).smul_const (b - a)).const_add a
    simpa only [id_eq, one_smul] using this
  obtain ⟨hCM, hsp, hspc⟩ := chart_piece (I := I) (p := q) isOpen_Ioo
    (fun u hu ↦ hcb (hyJ u hu)) hyd continuousOn_const
  have h01 : Icc (0 : ℝ) 1 ⊆ J := Icc_subset_Ioo (by norm_num) (by norm_num)
  refine ⟨fun u hu ↦ hCM u (h01 hu), hspc.mono h01, ?_⟩
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1, speed (RiemannianBundle.g : Bundle.RiemannianMetric
      (TangentSpace I : M → Type _)) ((extChartAt I q).symm ∘ y) u ≤ Real.sqrt C₁ * ‖b - a‖ := by
    intro u hu
    rw [hsp u (h01 hu)]
    have hG := hC₀ (y u) (hyJ u (h01 hu))
    have hle : metricInChart (I := I) q (y u) (b - a) (b - a) ≤ C₁ * ‖b - a‖ ^ 2 := by
      calc metricInChart (I := I) q (y u) (b - a) (b - a)
          ≤ |metricInChart (I := I) q (y u) (b - a) (b - a)| := le_abs_self _
        _ = ‖metricInChart (I := I) q (y u) (b - a) (b - a)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖metricInChart (I := I) q (y u)‖ * ‖b - a‖ * ‖b - a‖ :=
            ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ C₁ * ‖b - a‖ * ‖b - a‖ := by
            have := hG.trans (le_max_left C₀ 0)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (norm_nonneg _))
              (norm_nonneg _)
        _ = C₁ * ‖b - a‖ ^ 2 := by ring
    calc Real.sqrt (metricInChart (I := I) q (y u) (b - a) (b - a))
        ≤ Real.sqrt (C₁ * ‖b - a‖ ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt C₁ * ‖b - a‖ := by
          rw [Real.sqrt_mul (le_max_right _ _), Real.sqrt_sq (norm_nonneg _)]
  have := intervalIntegral.integral_mono_on (zero_le_one' ℝ)
    ((hspc.mono h01).intervalIntegrable_of_Icc (zero_le_one' ℝ))
    (intervalIntegrable_const (μ := MeasureTheory.volume)) hpt
  simpa using this

end Variation

end Submission.Obl.SphereFlow__Geodesic__myers_length_bound
