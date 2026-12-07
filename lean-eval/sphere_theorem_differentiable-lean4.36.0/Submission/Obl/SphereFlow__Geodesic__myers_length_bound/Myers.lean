import Submission.Obl.SphereFlow__Geodesic__myers_length_bound.Parallel
import Submission.Obl.SphereFlow__metric_regularity
import Submission.Obl.SphereFlow__connection_regularity

open Bundle Set Filter CovariantDerivative LeanEval.Geometry.SphereTheorem
open Submission.Obl.constant_curvature_sphere
open Submission.Obl.constant_curvature_sphere.ChartConnection
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__myers_length_bound

set_option synthInstance.maxHeartbeats 400000

section Sine

theorem integral_sin_sq_scaled {L : ℝ} (hL : 0 < L) :
    ∫ τ in (0 : ℝ)..L, Real.sin (Real.pi / L * τ) ^ 2 = L / 2 := by
  have hc : Real.pi / L ≠ 0 := div_ne_zero Real.pi_ne_zero hL.ne'
  rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.sin x ^ 2) hc]
  simp only [mul_zero, div_mul_cancel₀ _ hL.ne', integral_sin_sq, Real.sin_zero, Real.sin_pi,
    zero_mul, sub_zero, smul_eq_mul]
  field_simp
  ring

theorem integral_cos_sq_scaled {L : ℝ} (hL : 0 < L) :
    ∫ τ in (0 : ℝ)..L, Real.cos (Real.pi / L * τ) ^ 2 = L / 2 := by
  have hc : Real.pi / L ≠ 0 := div_ne_zero Real.pi_ne_zero hL.ne'
  rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x ^ 2) hc]
  simp only [mul_zero, div_mul_cancel₀ _ hL.ne', integral_cos_sq, Real.sin_zero, Real.sin_pi,
    zero_mul, sub_zero, add_zero, smul_eq_mul]
  field_simp
  ring

/-- The sine comparison integral. -/
theorem integral_sine_index {L k : ℝ} (hL : 0 < L) :
    ∫ τ in (0 : ℝ)..L, (2 * (Real.pi / L * Real.cos (Real.pi / L * τ)) ^ 2 -
      2 * k * Real.sin (Real.pi / L * τ) ^ 2) = Real.pi ^ 2 / L - k * L := by
  have h1 : Continuous fun τ : ℝ ↦ 2 * (Real.pi / L * Real.cos (Real.pi / L * τ)) ^ 2 := by
    fun_prop
  have h2 : Continuous fun τ : ℝ ↦ 2 * k * Real.sin (Real.pi / L * τ) ^ 2 := by fun_prop
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq_scaled hL, integral_sin_sq_scaled hL]
  field_simp

end Sine

section Chain

variable {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A chain of charts along a curve, from a Lebesgue number of the chart cover. -/
theorem exists_chart_chain {γ : ℝ → M} (hγ : Continuous γ) {L : ℝ} (hL : 0 < L) :
    ∃ N : ℕ, 0 < N ∧ ∃ (pp : ℕ → M) (η : ℝ), 0 < η ∧ ∀ i < N,
      ∀ τ ∈ Icc ((i : ℝ) * L / N - η) (((i + 1 : ℕ) : ℝ) * L / N + η),
        γ τ ∈ (chartAt H (pp i)).source := by
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := L))
    (c := fun t : ℝ ↦ γ ⁻¹' (chartAt H (γ t)).source)
    (fun t ↦ (chartAt H (γ t)).open_source.preimage hγ)
    (fun t _ ↦ mem_iUnion.mpr ⟨t, mem_chart_source H (γ t)⟩)
  set N : ℕ := ⌈2 * L / δ⌉₊ + 1 with hNdef
  have hN : 0 < N := Nat.succ_pos _
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNbig : 2 * L / δ < N := by
    have := Nat.le_ceil (2 * L / δ)
    rw [hNdef]; push_cast; linarith
  have hstep : L / N < δ / 2 := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hδ] at hNbig
    linarith
  have hmem : ∀ i < N, (i : ℝ) * L / N ∈ Icc 0 L := by
    intro i hi
    have hi' : (i : ℝ) ≤ N := by exact_mod_cast hi.le
    constructor
    · positivity
    · rw [div_le_iff₀ hNpos]; nlinarith
  have hc : ∀ i < N, ∃ t : ℝ, Metric.ball ((i : ℝ) * L / N) δ ⊆
      γ ⁻¹' (chartAt H (γ t)).source := fun i hi ↦ hleb _ (hmem i hi)
  choose! jj hjj using hc
  refine ⟨N, hN, fun i ↦ γ (jj i), δ / 4, by positivity, fun i hi τ hτ ↦ ?_⟩
  apply hjj i hi
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have he : ((i + 1 : ℕ) : ℝ) * L / N = (i : ℝ) * L / N + L / N := by push_cast; ring
  rw [he] at hτ
  constructor <;> linarith [hτ.1, hτ.2]

end Chain

section Core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [I.Boundaryless] [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {A : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative A ∞]

set_option maxHeartbeats 20000000 in
theorem continuousOn_secondVar (htor : A.torsion = 0) (hmet : IsMetricCompatible A) {p : M}
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) {V V' : ℝ → E} {O : Set ℝ}
    (hO : O ⊆ γ ⁻¹' (chartAt H p).source) (hVc : ContinuousOn V O)
    (hV'c : ContinuousOn V' O) : ContinuousOn (secondVar A p γ V V') O := by
  have hd := coordData_chart A htor hmet p
  have hxc : ContinuousOn (xcoord I p γ) O := (contDiffOn_xcoord hγ).continuousOn.mono hO
  have hxv : ContinuousOn (xvel I p γ) O := (contDiffOn_xvel hγ).continuousOn.mono hO
  have hxU : ∀ τ ∈ O, xcoord I p γ τ ∈ (extChartAt I p).target :=
    fun τ hτ ↦ xcoord_mem_target (hO hτ)
  have hΓx : ContinuousOn (fun τ ↦ gammaInChart A p (xcoord I p γ τ)) O :=
    hd.contDiffΓ.continuousOn.comp hxc hxU
  have hDΓx : ContinuousOn (fun τ ↦ fderiv ℝ (gammaInChart A p) (xcoord I p γ τ)) O :=
    hd.contFderivΓ.comp hxc hxU
  have hGx : ContinuousOn (fun τ ↦ metricInChart (I := I) p (xcoord I p γ τ)) O :=
    hd.contDiffG.continuousOn.comp hxc hxU
  have hcurv : ContinuousOn (fun τ ↦ curvC (gammaInChart A p) (xcoord I p γ τ) (xvel I p γ τ)
      (V τ) (V τ)) O := by
    unfold curvC
    exact (((((hDΓx.clm_apply hxv).clm_apply hVc).clm_apply hVc).sub
      (((hDΓx.clm_apply hVc).clm_apply hxv).clm_apply hVc)).add
      ((hΓx.clm_apply hxv).clm_apply ((hΓx.clm_apply hVc).clm_apply hVc))).sub
      ((hΓx.clm_apply hVc).clm_apply ((hΓx.clm_apply hxv).clm_apply hVc))
  have hD := hV'c.add ((hΓx.clm_apply hVc).clm_apply hxv)
  exact (continuousOn_const.mul ((hGx.clm_apply hD).clm_apply hD)).sub
    (continuousOn_const.mul ((hGx.clm_apply hcurv).clm_apply hxv))

theorem curvC_smul (Γ : E → E →L[ℝ] E →L[ℝ] E) (z h v : E) (c : ℝ) :
    curvC Γ z h (c • v) (c • v) = (c ^ 2) • curvC Γ z h v v := by
  simp only [curvC, map_smul, smul_apply]
  module

/-- The second variation integrand of `f • P` for a parallel unit field `P`. -/
theorem secondVar_smul_le (htor : A.torsion = 0) (hmet : IsMetricCompatible A) {p : M}
    {γ : ℝ → M} {τ k : ℝ} (hτ : γ τ ∈ (chartAt H p).source) {P Pd : ℝ → E} {f f' : ℝ → ℝ}
    (hPd : Pd τ = -gammaInChart A p (xcoord I p γ τ) (xvel I p γ τ) (P τ))
    (hPP : metricInChart (I := I) p (xcoord I p γ τ) (P τ) (P τ) = 1)
    (hk : k ≤ metricInChart (I := I) p (xcoord I p γ τ)
      (curvC (gammaInChart A p) (xcoord I p γ τ) (xvel I p γ τ) (P τ) (P τ)) (xvel I p γ τ)) :
    secondVar A p γ (fun τ ↦ f τ • P τ) (fun τ ↦ f' τ • P τ + f τ • Pd τ) τ ≤
      2 * f' τ ^ 2 - 2 * k * f τ ^ 2 := by
  have hd := coordData_chart A htor hmet p
  have hx := xcoord_mem_target (I := I) hτ
  have hD : f' τ • P τ + f τ • Pd τ +
      gammaInChart A p (xcoord I p γ τ) (f τ • P τ) (xvel I p γ τ) = f' τ • P τ := by
    rw [hPd, map_smul, smul_apply, hd.symmΓ _ hx (P τ) (xvel I p γ τ)]
    simp only [smul_neg]
    abel
  simp only [secondVar]
  rw [hD, curvC_smul]
  simp only [map_smul, smul_apply, smul_eq_mul, hPP]
  nlinarith [sq_nonneg (f τ)]

/-- The curvature hypothesis, read in a chart. -/
theorem curv_lower_bound_chart {k : ℝ} {p : M} {x : M} (hx : x ∈ domain (I := I) p)
    (hK : ∀ X Y : ∀ y : M, TangentSpace I y,
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      inner ℝ (X x) (X x) = (1 : ℝ) → inner ℝ (Y x) (Y x) = (1 : ℝ) →
      inner ℝ (X x) (Y x) = (0 : ℝ) → k ≤ inner ℝ (curv A X Y Y x) (X x))
    {u w : E} (hu : metricInChart (I := I) p (extChartAt I p x) u u = 1)
    (hw : metricInChart (I := I) p (extChartAt I p x) w w = 1)
    (huw : metricInChart (I := I) p (extChartAt I p x) w u = 0) :
    k ≤ metricInChart (I := I) p (extChartAt I p x)
      (curvC (gammaInChart A p) (extChartAt I p x) u w w) u := by
  obtain ⟨X, hX, hXe⟩ := exists_contMDiff_section_eventuallyEq (open_domain (I := I) p) hx
    (contMDiffOn_lift_const (I := I) p u)
  obtain ⟨Y, hY, hYe⟩ := exists_contMDiff_section_eventuallyEq (open_domain (I := I) p) hx
    (contMDiffOn_lift_const (I := I) p w)
  have hXx : X x = lift (I := I) p (fun _ ↦ u) x := hXe.self_of_nhds
  have hYx : Y x = lift (I := I) p (fun _ ↦ w) x := hYe.self_of_nhds
  have h := hK X Y hX hY
    (by rw [hXx, inner_lift_eq p hx]; exact hu)
    (by rw [hYx, inner_lift_eq p hx]; exact hw)
    (by
      rw [hXx, hYx, inner_lift_eq p hx]
      exact (metric_symm (I := I) p _ u w).trans huw)
  rwa [inner_curv_eq A p hx hX hY hXe hYe] at h

set_option maxHeartbeats 1000000 in
/-- **Bonnet–Myers along one minimizing segment.** -/
theorem myers_core (hdim : 2 ≤ Module.finrank ℝ E) (htor : A.torsion = 0)
    (hmet : IsMetricCompatible A) {k L : ℝ} {γ : ℝ → M} (hL : 0 < L)
    (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    (hunit : ∀ t ∈ Icc 0 L, inner ℝ (mfderiv 𝓘(ℝ) I γ t 1) (mfderiv 𝓘(ℝ) I γ t 1) = (1 : ℝ))
    (hmin : ∀ (σ : ℝ → M) (a b : ℝ), a ≤ b → ContMDiffOn 𝓘(ℝ) I 1 σ (Icc a b) →
      σ a = γ 0 → σ b = γ L → L ≤ ∫ u in a..b, speed (RiemannianBundle.g :
        Bundle.RiemannianMetric (TangentSpace I : M → Type _)) σ u)
    (hK : ∀ t ∈ Icc 0 L, ∀ X Y : ∀ y : M, TangentSpace I y,
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      inner ℝ (X (γ t)) (X (γ t)) = (1 : ℝ) → inner ℝ (Y (γ t)) (Y (γ t)) = (1 : ℝ) →
      inner ℝ (X (γ t)) (Y (γ t)) = (0 : ℝ) → k ≤ inner ℝ (curv A X Y Y (γ t)) (X (γ t))) :
    k * L ^ 2 ≤ Real.pi ^ 2 := by
  obtain ⟨N, hN, pp, η, hη, hchart⟩ := exists_chart_chain (H := H) hγ.continuous hL
  set tt : ℕ → ℝ := fun i ↦ (i : ℝ) * L / N with htt
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have ht0 : tt 0 = 0 := by simp [htt]
  have htN : tt N = L := by simp only [htt]; field_simp
  have htmono : ∀ i < N, tt i < tt (i + 1) := by
    intro i _
    simp only [htt]
    apply div_lt_div_of_pos_right _ hNpos
    push_cast
    nlinarith
  have htI : ∀ i < N, Icc (tt i) (tt (i + 1)) ⊆ Icc 0 L := by
    intro i hi τ hτ
    have hi1 : ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
    refine ⟨le_trans (by simp only [htt]; positivity) hτ.1, le_trans hτ.2 ?_⟩
    simp only [htt]
    rw [div_le_iff₀ hNpos]
    nlinarith
  have hchart' : ∀ i < N, ∀ τ ∈ Icc (tt i - η) (tt (i + 1) + η),
      γ τ ∈ (chartAt H (pp i)).source := hchart
  have hIcc : ∀ i < N, ∀ τ ∈ Icc (tt i) (tt (i + 1)), γ τ ∈ (chartAt H (pp i)).source :=
    fun i hi τ hτ ↦ hchart' i hi τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  -- unit speed in coordinates
  have hunit' : ∀ i < N, ∀ τ ∈ Icc (tt i) (tt (i + 1)), metricInChart (I := I) (pp i)
      (xcoord I (pp i) γ τ) (xvel I (pp i) γ τ) (xvel I (pp i) γ τ) = 1 := by
    intro i hi τ hτ
    have hc := hIcc i hi τ hτ
    have hv := mfderiv_curve_eq_lift (I := I) (pp i) hγ.continuous.continuousAt hc
      (hasDerivAt_xcoord hγ hc)
    have hu := hunit τ (htI i hi hτ)
    rw [hv, inner_lift_eq (pp i) (by rwa [domain_eq])] at hu
    exact hu
  -- the minimizing curve is a geodesic, and carries a parallel unit normal
  have hacc := accel_eq_zero htor hmet hγ hmin hN ht0 htN htmono hη hchart' hunit'
  obtain ⟨P, Pd, hPd, hPdc, hPode, hPm, hPn⟩ :=
    exists_parallel_normal htor hmet hdim hγ hN htmono hη hchart' hunit' hacc
  -- the sine variation field
  set f : ℝ → ℝ := fun τ ↦ Real.sin (Real.pi / L * τ) with hf
  set f' : ℝ → ℝ := fun τ ↦ Real.pi / L * Real.cos (Real.pi / L * τ) with hf'
  have hfd : ∀ τ, HasDerivAt f (f' τ) τ := by
    intro τ
    have := ((hasDerivAt_id τ).const_mul (Real.pi / L)).sin
    simpa [hf, hf', mul_comm] using this
  have hfc : Continuous f := by simp only [hf]; fun_prop
  have hf'c : Continuous f' := by simp only [hf']; fun_prop
  set V : ℕ → ℝ → E := fun i τ ↦ f τ • P i τ with hV
  set V' : ℕ → ℝ → E := fun i τ ↦ f' τ • P i τ + f τ • Pd i τ with hV'
  have hPc : ∀ i < N, Continuous (P i) := fun i hi ↦
    continuous_iff_continuousAt.mpr (fun τ ↦ (hPd i hi τ).continuousAt)
  have hsecond := (variation_ineq htor hmet hγ hmin hN ht0 htN htmono hη hchart' hunit'
    (V := V) (V' := V')
    (fun i hi τ _ ↦ ((hfd τ).smul (hPd i hi τ)).congr_deriv (add_comm _ _))
    (fun i hi ↦ ((hf'c.smul (hPc i hi)).add (hfc.smul (hPdc i hi))).continuousOn)
    (by simp [hV, hf])
    (by simp only [hV, hf]; rw [div_mul_cancel₀ _ hL.ne', Real.sin_pi, zero_smul])
    (fun i hi ↦ by simp only [hV]; rw [hPm i hi, map_smul])).2
  -- the pointwise comparison
  have hpt : ∀ i < N, ∀ τ ∈ Icc (tt i) (tt (i + 1)),
      secondVar A (pp i) γ (V i) (V' i) τ ≤ 2 * f' τ ^ 2 - 2 * k * f τ ^ 2 := by
    intro i hi τ hτ
    have hc := hIcc i hi τ hτ
    obtain ⟨h1, h2⟩ := hPn i hi τ hτ
    have hk := curv_lower_bound_chart (A := A) (I := I) (p := pp i) (x := γ τ)
      (by rwa [domain_eq]) (hK τ (htI i hi hτ)) (hunit' i hi τ hτ) h1 h2
    exact secondVar_smul_le htor hmet hc (hPode i hi τ hτ) h1 hk
  have hcmp : ∀ i < N, (∫ τ in tt i..tt (i + 1), secondVar A (pp i) γ (V i) (V' i) τ) ≤
      ∫ τ in tt i..tt (i + 1), (2 * f' τ ^ 2 - 2 * k * f τ ^ 2) := by
    intro i hi
    have hab := (htmono i hi).le
    refine intervalIntegral.integral_mono_on hab ?_ ?_ (hpt i hi)
    · exact (continuousOn_secondVar htor hmet hγ (fun τ hτ ↦ hIcc i hi τ hτ)
        ((hfc.smul (hPc i hi)).continuousOn)
        (((hf'c.smul (hPc i hi)).add (hfc.smul (hPdc i hi))).continuousOn)).intervalIntegrable_of_Icc
        hab
    · exact (Continuous.intervalIntegrable (by simp only [hf, hf']; fun_prop) _ _)
  have hsum : ∑ i ∈ Finset.range N, (∫ τ in tt i..tt (i + 1), (2 * f' τ ^ 2 - 2 * k * f τ ^ 2)) =
      Real.pi ^ 2 / L - k * L := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun i _ ↦ Continuous.intervalIntegrable (by simp only [hf, hf']; fun_prop) _ _), ht0, htN]
    exact integral_sine_index hL
  have h0 : 0 ≤ Real.pi ^ 2 / L - k * L := by
    rw [← hsum]
    exact hsecond.trans (Finset.sum_le_sum (fun i hi ↦ hcmp i (Finset.mem_range.mp hi)))
  have h1 : k * L ≤ Real.pi ^ 2 / L := by linarith
  rw [le_div_iff₀ hL] at h1
  nlinarith

end Core

section Final

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- The obligation, with the hypotheses of the frozen statement. -/
theorem myers_length_bound_aux (hdim : 2 ≤ Module.finrank ℝ E)
    (h : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (A : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hW : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) →
      ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun x : M => h.inner x (X x) (Y x)))
    (htor : A.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk h) A)
    (k L : ℝ) (γ : ℝ → M) (hL : 0 ≤ L)
    (hγ : ContMDiff (modelWithCornersSelf ℝ ℝ) I (⊤ : ℕ∞) γ)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) L, h.inner (γ t) (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1)
      (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1) = 1)
    (hmin : ∀ (σ : ℝ → M) (a b : ℝ), a ≤ b →
      ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 σ (Set.Icc a b) → σ a = γ 0 → σ b = γ L →
      L ≤ ∫ u in a..b, Real.sqrt (h.inner (σ u) (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1)
        (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1)))
    (hK : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) →
      h.inner (γ t) (X (γ t)) (X (γ t)) = 1 → h.inner (γ t) (Y (γ t)) (Y (γ t)) = 1 →
      h.inner (γ t) (X (γ t)) (Y (γ t)) = 0 →
      k ≤ h.inner (γ t) (LeanEval.Geometry.SphereTheorem.curv A X Y Y (γ t)) (X (γ t))) :
    k * L ^ 2 ≤ Real.pi ^ 2 := by
  letI : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨h⟩
  haveI : IsContMDiffRiemannianBundle I ((⊤ : ℕ∞) : WithTop ℕ∞) E
      (TangentSpace I : M → Type _) :=
    Submission.Obl.constant_curvature_sphere.smooth_tangentMetric_of_weak h hW
  haveI : CovariantDerivative.ContMDiffCovariantDerivative A ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    Submission.SphereFlow.connection_regularity h (Submission.SphereFlow.metric_regularity h hW)
      A htor hmet
  rcases hL.lt_or_eq with hLpos | hL0
  · exact myers_core hdim htor hmet hLpos hγ hunit hmin hK
  · rw [← hL0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity

end Final

end Submission.Obl.SphereFlow__Geodesic__myers_length_bound
