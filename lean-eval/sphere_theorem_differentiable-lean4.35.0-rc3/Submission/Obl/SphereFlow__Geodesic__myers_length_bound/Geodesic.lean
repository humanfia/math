import Submission.Obl.SphereFlow__Geodesic__myers_length_bound.VariationIneq

open Bundle Set Filter CovariantDerivative LeanEval.Geometry.SphereTheorem
open Submission.Obl.constant_curvature_sphere
open Submission.Obl.constant_curvature_sphere.ChartConnection
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__myers_length_bound

set_option synthInstance.maxHeartbeats 400000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [I.Boundaryless] [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- The coordinate metric is positive definite. -/
theorem metricInChart_eq_zero {p : M} {z : E} (hz : z ∈ (extChartAt I p).target) {v : E}
    (hv : metricInChart (I := I) p z v v = 0) : v = 0 := by
  have hx : (extChartAt I p).symm z ∈ domain (I := I) p := by
    simpa only [domain_eq, extChartAt_source] using (extChartAt I p).map_target hz
  have h := inner_lift_eq p hx v v
  rw [(extChartAt I p).right_inv hz, hv] at h
  have h0 : lift (I := I) p (fun _ ↦ v) ((extChartAt I p).symm z) = 0 := inner_self_eq_zero.mp h
  have := coord_lift (I := I) p (fun _ ↦ v) hx
  rw [← this]
  simp only [coord, h0, map_zero]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
theorem metricInChart_self_nonneg {p : M} {z : E} (hz : z ∈ (extChartAt I p).target) (v : E) :
    0 ≤ metricInChart (I := I) p z v v := by
  have hx : (extChartAt I p).symm z ∈ domain (I := I) p := by
    simpa only [domain_eq, extChartAt_source] using (extChartAt I p).map_target hz
  have h := inner_lift_eq p hx v v
  rw [(extChartAt I p).right_inv hz] at h
  rw [← h]
  exact real_inner_self_nonneg

/-- A continuous nonnegative function with zero integral vanishes. -/
theorem eq_zero_of_integral_eq_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (h0 : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hI : ∫ x in a..b, f x = 0) : ∀ x ∈ Icc a b, f x = 0 := by
  intro x hx
  by_contra hne
  have hpos := intervalIntegral.integral_pos hab hc (fun y hy ↦ h0 y ⟨hy.1.le, hy.2⟩)
    ⟨x, hx, lt_of_le_of_ne (h0 x hx) (Ne.symm hne)⟩
  linarith

variable {A : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative A ∞]

/-- The coordinate covariant acceleration of `γ` in the chart at `p`. -/
noncomputable def accel (A : CovariantDerivative I E (TangentSpace I : M → Type _)) (p : M)
    (γ : ℝ → M) (τ : ℝ) : E :=
  deriv (xvel I p γ) τ + gammaInChart A p (xcoord I p γ τ) (xvel I p γ τ) (xvel I p γ τ)

theorem contDiffOn_accel {p : M} {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) :
    ContDiffOn ℝ ∞ (accel A p γ) (γ ⁻¹' (chartAt H p).source) := by
  have hO := isOpen_chartPreimage (H := H) (p := p) hγ.continuous
  have h1 : ContDiffOn ℝ ∞ (deriv (xvel I p γ)) (γ ⁻¹' (chartAt H p).source) :=
    (contDiffOn_xvel hγ).deriv_of_isOpen hO (by simp)
  have h2 : ContDiffOn ℝ ∞ (fun τ ↦ gammaInChart A p (xcoord I p γ τ))
      (γ ⁻¹' (chartAt H p).source) :=
    (contDiffOn_gammaInChart A p).comp (contDiffOn_xcoord hγ) (fun τ hτ ↦ xcoord_mem_target hτ)
  exact h1.add ((h2.clm_apply (contDiffOn_xvel hγ)).clm_apply (contDiffOn_xvel hγ))

set_option maxHeartbeats 1000000 in
/-- **A minimizing curve is a geodesic**: its coordinate covariant acceleration vanishes on
every piece of a chart chain. -/
theorem accel_eq_zero (htor : A.torsion = 0) (hmet : IsMetricCompatible A)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) {L : ℝ}
    (hmin : ∀ (σ : ℝ → M) (a b : ℝ), a ≤ b → ContMDiffOn 𝓘(ℝ) I 1 σ (Icc a b) →
      σ a = γ 0 → σ b = γ L → L ≤ ∫ u in a..b, speed (RiemannianBundle.g :
        Bundle.RiemannianMetric (TangentSpace I : M → Type _)) σ u)
    {N : ℕ} (hN : 0 < N) {tt : ℕ → ℝ} (ht0 : tt 0 = 0) (htN : tt N = L)
    (htmono : ∀ i < N, tt i < tt (i + 1)) {pp : ℕ → M} {η : ℝ} (hη : 0 < η)
    (hchart : ∀ i < N, ∀ τ ∈ Icc (tt i - η) (tt (i + 1) + η), γ τ ∈ (chartAt H (pp i)).source)
    (hunit : ∀ i < N, ∀ τ ∈ Icc (tt i) (tt (i + 1)), metricInChart (I := I) (pp i)
      (xcoord I (pp i) γ τ) (xvel I (pp i) γ τ) (xvel I (pp i) γ τ) = 1) :
    ∀ i < N, ∀ τ ∈ Icc (tt i) (tt (i + 1)), accel A (pp i) γ τ = 0 := by
  set φ : ℕ → ℝ → ℝ := fun i τ ↦ (τ - tt i) * (tt (i + 1) - τ) with hφ
  set V : ℕ → ℝ → E := fun i τ ↦ φ i τ • accel A (pp i) γ τ with hVdef
  set O : ℕ → Set ℝ := fun i ↦ γ ⁻¹' (chartAt H (pp i)).source with hO
  have hOo : ∀ i, IsOpen (O i) := fun i ↦ isOpen_chartPreimage (H := H) hγ.continuous
  have hφs : ∀ i, ContDiff ℝ ∞ (φ i) := fun i ↦ by
    simp only [hφ]; fun_prop
  have hVs : ∀ i, ContDiffOn ℝ ∞ (V i) (O i) := fun i ↦
    (hφs i).contDiffOn.smul (contDiffOn_accel hγ)
  have hIooO : ∀ i < N, Ioo (tt i - η) (tt (i + 1) + η) ⊆ O i :=
    fun i hi τ hτ ↦ hchart i hi τ (Ioo_subset_Icc_self hτ)
  have hIccO : ∀ i < N, Icc (tt i) (tt (i + 1)) ⊆ O i :=
    fun i hi τ hτ ↦ hchart i hi τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hVd : ∀ i < N, ∀ τ ∈ O i, HasDerivAt (V i) (deriv (V i) τ) τ := fun i _ τ hτ ↦
    (((hVs i).contDiffAt ((hOo i).mem_nhds hτ)).differentiableAt (by simp)).hasDerivAt
  have hV'c : ∀ i, ContinuousOn (deriv (V i)) (O i) := fun i ↦
    (hVs i).continuousOn_deriv_of_isOpen (hOo i) (by simp)
  have hφa : ∀ i, φ i (tt i) = 0 := fun i ↦ by simp [hφ]
  have hφb : ∀ i, φ i (tt (i + 1)) = 0 := fun i ↦ by simp [hφ]
  have hfirst := (variation_ineq htor hmet hγ hmin hN ht0 htN htmono hη hchart hunit
    (V := V) (V' := fun i ↦ deriv (V i))
    (fun i hi τ hτ ↦ hVd i hi τ (hIooO i hi hτ))
    (fun i hi ↦ (hV'c i).mono (hIooO i hi))
    (by simp [hVdef, hφ, ht0])
    (by simp only [hVdef, hφ, ← htN, show N - 1 + 1 = N by omega]; simp)
    (fun i hi ↦ by simp [hVdef, hφa, hφb])).1
  -- integration by parts on each piece
  have hpiece : ∀ i < N, (∫ τ in tt i..tt (i + 1), firstVar A (pp i) γ (V i) (deriv (V i)) τ) =
      -2 * ∫ τ in tt i..tt (i + 1), φ i τ * metricInChart (I := I) (pp i) (xcoord I (pp i) γ τ)
        (accel A (pp i) γ τ) (accel A (pp i) γ τ) := by
    intro i hi
    have hd := coordData_chart A htor hmet (pp i)
    set G := metricInChart (I := I) (pp i) with hG
    set Γ := gammaInChart A (pp i) with hΓ
    set xc := xcoord I (pp i) γ with hxc
    set xd := xvel I (pp i) γ with hxd
    have hxcd : ∀ τ ∈ O i, HasDerivAt xc (xd τ) τ := fun τ hτ ↦ hasDerivAt_xcoord hγ hτ
    have hxdd : ∀ τ ∈ O i, HasDerivAt xd (deriv xd τ) τ := fun τ hτ ↦
      ((((contDiffOn_xvel hγ).contDiffAt ((hOo i).mem_nhds hτ))).differentiableAt
        (by simp)).hasDerivAt
    have hxU : ∀ τ ∈ O i, xc τ ∈ (extChartAt I (pp i)).target := fun τ hτ ↦ xcoord_mem_target hτ
    set F' : ℝ → ℝ := fun τ ↦ G (xc τ) (deriv (V i) τ + Γ (xc τ) (xd τ) (V i τ)) (xd τ) +
      G (xc τ) (V i τ) (deriv xd τ + Γ (xc τ) (xd τ) (xd τ)) with hF'
    have hFd : ∀ τ ∈ O i, HasDerivAt (fun τ ↦ G (xc τ) (V i τ) (xd τ)) (F' τ) τ := fun τ hτ ↦
      hasDerivAt_metric_along (hd.diffG (hxU τ hτ)) (hd.compat _ (hxU τ hτ)) (hxcd τ hτ)
        (hVd i hi τ hτ) (hxdd τ hτ)
    have hid : ∀ τ ∈ O i, firstVar A (pp i) γ (V i) (deriv (V i)) τ =
        2 * F' τ - 2 * (φ i τ * G (xc τ) (accel A (pp i) γ τ) (accel A (pp i) γ τ)) := by
      intro τ hτ
      simp only [firstVar, hF', hVdef, accel]
      rw [hd.symmΓ _ (hxU τ hτ) (xd τ) (φ i τ • (deriv xd τ + Γ (xc τ) (xd τ) (xd τ)))]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    have hIcc := hIccO i hi
    have hab := (htmono i hi).le
    -- continuity on the closed piece
    have hcG : ContinuousOn (fun τ ↦ G (xc τ)) (O i) :=
      hd.contDiffG.continuousOn.comp ((contDiffOn_xcoord hγ).continuousOn) hxU
    have hcΓ : ContinuousOn (fun τ ↦ Γ (xc τ)) (O i) :=
      hd.contDiffΓ.continuousOn.comp ((contDiffOn_xcoord hγ).continuousOn) hxU
    have hcxd : ContinuousOn xd (O i) := (contDiffOn_xvel hγ).continuousOn
    have hcxdd : ContinuousOn (deriv xd) (O i) :=
      (contDiffOn_xvel hγ).continuousOn_deriv_of_isOpen (hOo i) (by simp)
    have hcV : ContinuousOn (V i) (O i) := (hVs i).continuousOn
    have hcacc : ContinuousOn (accel A (pp i) γ) (O i) := (contDiffOn_accel hγ).continuousOn
    have hcF' : ContinuousOn F' (O i) :=
      ((hcG.clm_apply ((hV'c i).add ((hcΓ.clm_apply hcxd).clm_apply hcV))).clm_apply hcxd).add
        ((hcG.clm_apply hcV).clm_apply (hcxdd.add ((hcΓ.clm_apply hcxd).clm_apply hcxd)))
    have hcq : ContinuousOn (fun τ ↦ φ i τ * G (xc τ) (accel A (pp i) γ τ)
        (accel A (pp i) γ τ)) (O i) :=
      (hφs i).continuous.continuousOn.mul ((hcG.clm_apply hcacc).clm_apply hcacc)
    have hiF' : IntervalIntegrable F' MeasureTheory.volume (tt i) (tt (i + 1)) :=
      (hcF'.mono hIcc).intervalIntegrable_of_Icc hab
    have hiq : IntervalIntegrable (fun τ ↦ φ i τ * G (xc τ) (accel A (pp i) γ τ)
        (accel A (pp i) γ τ)) MeasureTheory.volume (tt i) (tt (i + 1)) :=
      (hcq.mono hIcc).intervalIntegrable_of_Icc hab
    rw [intervalIntegral.integral_congr (g := fun τ ↦ 2 * F' τ -
        2 * (φ i τ * G (xc τ) (accel A (pp i) γ τ) (accel A (pp i) γ τ)))
      (fun τ hτ ↦ hid τ (hIcc (by rwa [uIcc_of_le hab] at hτ))),
      intervalIntegral.integral_sub (hiF'.const_mul 2) (hiq.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ ↦ hFd τ (hIcc (by rwa [uIcc_of_le hab] at hτ))) hiF']
    simp only [hVdef, hφa, hφb, zero_smul, map_zero, zero_apply, sub_zero]
    ring
  have hnonneg : ∀ i < N, ∀ τ ∈ Icc (tt i) (tt (i + 1)), 0 ≤ φ i τ * metricInChart (I := I)
      (pp i) (xcoord I (pp i) γ τ) (accel A (pp i) γ τ) (accel A (pp i) γ τ) := by
    intro i hi τ hτ
    refine mul_nonneg (mul_nonneg (by linarith [hτ.1]) (by linarith [hτ.2])) ?_
    exact metricInChart_self_nonneg (xcoord_mem_target (hIccO i hi hτ)) _
  have hsum0 : ∑ i ∈ Finset.range N, ∫ τ in tt i..tt (i + 1), φ i τ * metricInChart (I := I)
      (pp i) (xcoord I (pp i) γ τ) (accel A (pp i) γ τ) (accel A (pp i) γ τ) = 0 := by
    rw [Finset.sum_congr rfl (fun i hi ↦ hpiece i (Finset.mem_range.mp hi)),
      ← Finset.mul_sum] at hfirst
    linarith
  have hint0 : ∀ i < N, ∫ τ in tt i..tt (i + 1), φ i τ * metricInChart (I := I)
      (pp i) (xcoord I (pp i) γ τ) (accel A (pp i) γ τ) (accel A (pp i) γ τ) = 0 := by
    intro i hi
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j hj ↦ intervalIntegral.integral_nonneg
      (htmono j (Finset.mem_range.mp hj)).le (hnonneg j (Finset.mem_range.mp hj)))).mp hsum0 i
      (Finset.mem_range.mpr hi)
  intro i hi
  have hd := coordData_chart A htor hmet (pp i)
  have hcacc : ContinuousOn (accel A (pp i) γ) (O i) := (contDiffOn_accel hγ).continuousOn
  have hcG : ContinuousOn (fun τ ↦ metricInChart (I := I) (pp i) (xcoord I (pp i) γ τ)) (O i) :=
    hd.contDiffG.continuousOn.comp ((contDiffOn_xcoord hγ).continuousOn)
      (fun τ hτ ↦ xcoord_mem_target hτ)
  have hcq : ContinuousOn (fun τ ↦ φ i τ * metricInChart (I := I) (pp i) (xcoord I (pp i) γ τ)
      (accel A (pp i) γ τ) (accel A (pp i) γ τ)) (Icc (tt i) (tt (i + 1))) :=
    ((hφs i).continuous.continuousOn.mul ((hcG.clm_apply hcacc).clm_apply hcacc)).mono
      (hIccO i hi)
  have hz := eq_zero_of_integral_eq_zero (htmono i hi) hcq (hnonneg i hi) (hint0 i hi)
  have hinner : EqOn (accel A (pp i) γ) (fun _ ↦ (0 : E)) (Ioo (tt i) (tt (i + 1))) := by
    intro τ hτ
    have h1 := hz τ (Ioo_subset_Icc_self hτ)
    have hφpos : 0 < φ i τ := mul_pos (by linarith [hτ.1]) (by linarith [hτ.2])
    have h2 : metricInChart (I := I) (pp i) (xcoord I (pp i) γ τ) (accel A (pp i) γ τ)
        (accel A (pp i) γ τ) = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · linarith
      · exact h
    exact metricInChart_eq_zero (xcoord_mem_target (hIccO i hi (Ioo_subset_Icc_self hτ))) h2
  have hclosure := hinner.of_subset_closure (hcacc.mono (hIccO i hi)) continuousOn_const
    Ioo_subset_Icc_self (by rw [closure_Ioo (htmono i hi).ne])
  exact fun τ hτ ↦ hclosure hτ

end Submission.Obl.SphereFlow__Geodesic__myers_length_bound
