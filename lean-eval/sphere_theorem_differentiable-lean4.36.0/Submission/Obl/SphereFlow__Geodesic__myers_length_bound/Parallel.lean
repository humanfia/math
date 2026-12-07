import Submission.Obl.SphereFlow__Geodesic__myers_length_bound.Geodesic
import Submission.Vendor.LeanPool.NavierStokesAndEuler.NavierStokes.ParametricODE

open Bundle Set Filter CovariantDerivative LeanEval.Geometry.SphereTheorem
open Submission.Obl.constant_curvature_sphere
open Submission.Obl.constant_curvature_sphere.ChartConnection
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__myers_length_bound

set_option synthInstance.maxHeartbeats 400000

section ODE

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Linear ODEs with continuous coefficients have `C¹` solutions on a compact interval
(the pinned LeanPool `ParametricODE` solution, extended to a `C¹` curve on `ℝ`). -/
theorem exists_linear_ode {a b : ℝ} (hab : a ≤ b) {C : ℝ → F →L[ℝ] F}
    (hC : ContinuousOn C (Icc a b)) (w : F) :
    ∃ P Pd : ℝ → F, P a = w ∧ (∀ τ, HasDerivAt P (Pd τ) τ) ∧ Continuous Pd ∧
      ∀ τ ∈ Icc a b, Pd τ = C τ (P τ) := by
  let Cc : C(Icc a b, F →L[ℝ] F) :=
    ⟨fun t ↦ C t, hC.comp_continuous continuous_subtype_val (fun t ↦ t.2)⟩
  let g := NavierStokes.ParametricODE.applyCoefficient Cc
    (NavierStokes.ParametricODE.solution hab Cc w 0) + 0
  have hgc := NavierStokes.ParametricODE.continuous_extend hab g
  have hD : ∀ τ, HasDerivAt (NavierStokes.ParametricODE.solutionExtension hab Cc w 0)
      (NavierStokes.ParametricODE.extend hab g τ) τ := by
    intro τ
    unfold NavierStokes.ParametricODE.solutionExtension
    exact (intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable a τ)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt).const_add w
  refine ⟨NavierStokes.ParametricODE.solutionExtension hab Cc w 0,
    NavierStokes.ParametricODE.extend hab g, ?_, hD, hgc, ?_⟩
  · have he := NavierStokes.ParametricODE.solutionExtension_coe hab Cc w 0 ⟨a, le_rfl, hab⟩
    exact he.trans (NavierStokes.ParametricODE.solution_initial hab Cc w 0)
  · intro τ hτ
    have h1 := NavierStokes.ParametricODE.solutionExtension_hasDerivAt hab Cc w 0 ⟨τ, hτ⟩
    have := (hD τ).unique h1
    rw [this]
    simp [Cc]

end ODE

/-- A function with zero derivative on a closed interval is constant there. -/
theorem const_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ τ ∈ Icc a b, HasDerivAt f 0 τ) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    f t = f s := by
  have hd : ∀ τ ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) τ :=
    fun τ hτ ↦ (hf τ hτ).hasDerivWithinAt
  have hb := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun _ _ ↦ le_refl ‖(0 : ℝ)‖) hs ht
  simpa only [norm_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] using hb

section Normal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In dimension at least two, a positive definite symmetric form has a unit vector
orthogonal to a given unit vector. -/
theorem exists_unit_normal (hdim : 2 ≤ Module.finrank ℝ E) {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) {u : E} (hu : B u u = 1) :
    ∃ w : E, B w w = 1 ∧ B w u = 0 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  obtain ⟨e, he⟩ : ∃ e : E, e ∉ (ℝ ∙ u) := by
    by_contra h
    push Not at h
    have htop : (ℝ ∙ u) = ⊤ := eq_top_iff.mpr (fun x _ ↦ h x)
    have h1 := finrank_span_singleton (K := ℝ) hu0
    rw [htop, finrank_top] at h1
    omega
  set w' := e - B e u • u with hw'
  have hw'u : B w' u = 0 := by
    simp only [hw', map_sub, map_smul, sub_apply,
      smul_apply, hu, smul_eq_mul, mul_one, sub_self]
  have hw'0 : w' ≠ 0 := by
    intro h0
    apply he
    have : e = B e u • u := by rw [← sub_eq_zero]; exact h0
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  have hp := hpos w' hw'0
  refine ⟨(Real.sqrt (B w' w'))⁻¹ • w', ?_, ?_⟩
  · simp only [map_smul, smul_apply, smul_eq_mul]
    have hs := Real.sq_sqrt hp.le
    have hs0 : Real.sqrt (B w' w') ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    field_simp
    nlinarith
  · simp only [map_smul, smul_apply, smul_eq_mul, hw'u, mul_zero]

end Normal

section Chain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [I.Boundaryless] [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {A : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative A ∞]

theorem mem_transDom_of_curve {p q : M} {γ : ℝ → M} {τ : ℝ}
    (hp : γ τ ∈ (chartAt H p).source) (hq : γ τ ∈ (chartAt H q).source) :
    xcoord I p γ τ ∈ transDom I p q := by
  refine ⟨xcoord_mem_target hp, ?_⟩
  show (extChartAt I p).symm (extChartAt I p (γ τ)) ∈ (chartAt H q).source
  rw [(extChartAt I p).left_inv (by simpa only [extChartAt_source] using hp)]
  exact hq

/-- Coordinate velocities in two charts differ by the derivative of the chart transition. -/
theorem xvel_trans {p q : M} {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) {τ : ℝ}
    (hp : γ τ ∈ (chartAt H p).source) (hq : γ τ ∈ (chartAt H q).source) :
    xvel I q γ τ = fderiv ℝ (chartTrans I p q) (xcoord I p γ τ) (xvel I p γ τ) := by
  have hz := mem_transDom_of_curve (I := I) hp hq
  have h1 : HasDerivAt (chartTrans I p q ∘ xcoord I p γ)
      (fderiv ℝ (chartTrans I p q) (xcoord I p γ τ) (xvel I p γ τ)) τ :=
    ((contDiffAt_chartTrans hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ
      (hasDerivAt_xcoord hγ hp)
  have he : xcoord I q γ =ᶠ[𝓝 τ] chartTrans I p q ∘ xcoord I p γ := by
    filter_upwards [(isOpen_chartPreimage (H := H) (p := p) hγ.continuous).mem_nhds hp]
      with τ' hτ'
    exact (chartTrans_apply (I := I) (q := q) (show γ τ' ∈ (chartAt H p).source from hτ')).symm
  exact (h1.congr_of_eventuallyEq he).deriv

set_option maxHeartbeats 1000000 in
/-- **Parallel unit normal** along a geodesic chart chain. -/
theorem exists_parallel_normal (htor : A.torsion = 0) (hmet : IsMetricCompatible A)
    (hdim : 2 ≤ Module.finrank ℝ E) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    {N : ℕ} (hN : 0 < N) {tt : ℕ → ℝ} (htmono : ∀ i < N, tt i < tt (i + 1)) {pp : ℕ → M}
    {η : ℝ} (hη : 0 < η)
    (hchart : ∀ i < N, ∀ τ ∈ Icc (tt i - η) (tt (i + 1) + η), γ τ ∈ (chartAt H (pp i)).source)
    (hunit : ∀ i < N, ∀ τ ∈ Icc (tt i) (tt (i + 1)), metricInChart (I := I) (pp i)
      (xcoord I (pp i) γ τ) (xvel I (pp i) γ τ) (xvel I (pp i) γ τ) = 1)
    (hacc : ∀ i < N, ∀ τ ∈ Icc (tt i) (tt (i + 1)), accel A (pp i) γ τ = 0) :
    ∃ P Pd : ℕ → ℝ → E,
      (∀ i < N, ∀ τ, HasDerivAt (P i) (Pd i τ) τ) ∧ (∀ i < N, Continuous (Pd i)) ∧
      (∀ i < N, ∀ τ ∈ Icc (tt i) (tt (i + 1)), Pd i τ =
        -gammaInChart A (pp i) (xcoord I (pp i) γ τ) (xvel I (pp i) γ τ) (P i τ)) ∧
      (∀ i, i + 1 < N → P (i + 1) (tt (i + 1)) = fderiv ℝ (chartTrans I (pp i) (pp (i + 1)))
        (xcoord I (pp i) γ (tt (i + 1))) (P i (tt (i + 1)))) ∧
      (∀ i < N, ∀ τ ∈ Icc (tt i) (tt (i + 1)),
        metricInChart (I := I) (pp i) (xcoord I (pp i) γ τ) (P i τ) (P i τ) = 1 ∧
        metricInChart (I := I) (pp i) (xcoord I (pp i) γ τ) (P i τ) (xvel I (pp i) γ τ) = 0) := by
  have hIccO : ∀ i < N, ∀ τ ∈ Icc (tt i) (tt (i + 1)), γ τ ∈ (chartAt H (pp i)).source :=
    fun i hi τ hτ ↦ hchart i hi τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  -- solutions of the parallel transport equation on each piece
  have hsol : ∀ i, i < N → ∀ w : E, ∃ P Pd : ℝ → E, P (tt i) = w ∧
      (∀ τ, HasDerivAt P (Pd τ) τ) ∧ Continuous Pd ∧ ∀ τ ∈ Icc (tt i) (tt (i + 1)),
        Pd τ = -gammaInChart A (pp i) (xcoord I (pp i) γ τ) (xvel I (pp i) γ τ) (P τ) := by
    intro i hi w
    have hO : Icc (tt i) (tt (i + 1)) ⊆ γ ⁻¹' (chartAt H (pp i)).source :=
      fun τ hτ ↦ hIccO i hi τ hτ
    have hC : ContinuousOn (fun τ ↦ -(gammaInChart A (pp i) (xcoord I (pp i) γ τ)
        (xvel I (pp i) γ τ))) (Icc (tt i) (tt (i + 1))) :=
      ((((contDiffOn_gammaInChart A (pp i)).continuousOn.comp
        (contDiffOn_xcoord hγ).continuousOn (fun τ hτ ↦ xcoord_mem_target hτ)).clm_apply
        (contDiffOn_xvel hγ).continuousOn).neg).mono hO
    obtain ⟨P, Pd, h0, hD, hc, hE⟩ := exists_linear_ode (htmono i hi).le hC w
    exact ⟨P, Pd, h0, hD, hc, fun τ hτ ↦ by rw [hE τ hτ]; rfl⟩
  choose! solP solPd hsol0 hsolD hsolc hsolE using hsol
  -- the initial unit normal
  have hγ0 : γ (tt 0) ∈ (chartAt H (pp 0)).source :=
    hIccO 0 hN (tt 0) ⟨le_rfl, (htmono 0 hN).le⟩
  obtain ⟨w₀, hw₀1, hw₀2⟩ := exists_unit_normal hdim
    (B := metricInChart (I := I) (pp 0) (xcoord I (pp 0) γ (tt 0)))
    (fun v hv ↦ lt_of_le_of_ne (metricInChart_self_nonneg (xcoord_mem_target hγ0) v)
      (fun h ↦ hv (metricInChart_eq_zero (xcoord_mem_target hγ0) h.symm)))
    (hunit 0 hN (tt 0) ⟨le_rfl, (htmono 0 hN).le⟩)
  -- the initial vectors of the pieces
  let ws : ℕ → E := fun i ↦ Nat.rec (motive := fun _ ↦ E) w₀ (fun j wj ↦
    fderiv ℝ (chartTrans I (pp j) (pp (j + 1))) (xcoord I (pp j) γ (tt (j + 1)))
      (solP j wj (tt (j + 1)))) i
  have hws0 : ws 0 = w₀ := rfl
  have hwsS : ∀ j, ws (j + 1) = fderiv ℝ (chartTrans I (pp j) (pp (j + 1)))
      (xcoord I (pp j) γ (tt (j + 1))) (solP j (ws j) (tt (j + 1))) := fun j ↦ rfl
  refine ⟨fun i ↦ solP i (ws i), fun i ↦ solPd i (ws i), fun i hi ↦ hsolD i hi (ws i),
    fun i hi ↦ hsolc i hi (ws i), fun i hi ↦ hsolE i hi (ws i), ?_, ?_⟩
  · intro i hi
    show solP (i + 1) (ws (i + 1)) (tt (i + 1)) = _
    rw [hsol0 (i + 1) hi (ws (i + 1)), hwsS i]
  · -- constancy along each piece, then induction over the pieces
    have hconst : ∀ i < N, ∀ τ ∈ Icc (tt i) (tt (i + 1)),
        metricInChart (I := I) (pp i) (xcoord I (pp i) γ τ) (solP i (ws i) τ) (solP i (ws i) τ) =
          metricInChart (I := I) (pp i) (xcoord I (pp i) γ (tt i)) (ws i) (ws i) ∧
        metricInChart (I := I) (pp i) (xcoord I (pp i) γ τ) (solP i (ws i) τ)
            (xvel I (pp i) γ τ) =
          metricInChart (I := I) (pp i) (xcoord I (pp i) γ (tt i)) (ws i)
            (xvel I (pp i) γ (tt i)) := by
      intro i hi τ hτ
      have hd := coordData_chart A htor hmet (pp i)
      have hxU : ∀ τ ∈ Icc (tt i) (tt (i + 1)), xcoord I (pp i) γ τ ∈
          (extChartAt I (pp i)).target := fun τ hτ ↦ xcoord_mem_target (hIccO i hi τ hτ)
      have hxdd : ∀ τ ∈ Icc (tt i) (tt (i + 1)), HasDerivAt (xvel I (pp i) γ)
          (deriv (xvel I (pp i) γ) τ) τ := fun τ hτ ↦
        ((((contDiffOn_xvel hγ).contDiffAt ((isOpen_chartPreimage (H := H) hγ.continuous).mem_nhds
          (hIccO i hi τ hτ)))).differentiableAt (by simp)).hasDerivAt
      have hstart : tt i ∈ Icc (tt i) (tt (i + 1)) := ⟨le_rfl, (htmono i hi).le⟩
      constructor
      · have h := const_of_hasDerivAt_zero (f := fun τ ↦ metricInChart (I := I) (pp i)
          (xcoord I (pp i) γ τ) (solP i (ws i) τ) (solP i (ws i) τ)) (a := tt i) (b := tt (i + 1))
          (fun τ hτ ↦ by
            have h1 := hasDerivAt_metric_along (hd.diffG (hxU τ hτ)) (hd.compat _ (hxU τ hτ))
              (hasDerivAt_xcoord hγ (hIccO i hi τ hτ)) (hsolD i hi (ws i) τ) (hsolD i hi (ws i) τ)
            rw [hsolE i hi (ws i) τ hτ] at h1
            simpa using h1) hstart hτ
        rw [h, hsol0 i hi (ws i)]
      · have h := const_of_hasDerivAt_zero (f := fun τ ↦ metricInChart (I := I) (pp i)
          (xcoord I (pp i) γ τ) (solP i (ws i) τ) (xvel I (pp i) γ τ)) (a := tt i)
          (b := tt (i + 1))
          (fun τ hτ ↦ by
            have h1 := hasDerivAt_metric_along (hd.diffG (hxU τ hτ)) (hd.compat _ (hxU τ hτ))
              (hasDerivAt_xcoord hγ (hIccO i hi τ hτ)) (hsolD i hi (ws i) τ) (hxdd τ hτ)
            rw [hsolE i hi (ws i) τ hτ] at h1
            have ha := hacc i hi τ hτ
            simp only [accel] at ha
            rw [ha] at h1
            simpa using h1) hstart hτ
        rw [h, hsol0 i hi (ws i)]
    have hinit : ∀ i < N,
        metricInChart (I := I) (pp i) (xcoord I (pp i) γ (tt i)) (ws i) (ws i) = 1 ∧
        metricInChart (I := I) (pp i) (xcoord I (pp i) γ (tt i)) (ws i)
          (xvel I (pp i) γ (tt i)) = 0 := by
      intro i hi
      induction i with
      | zero => exact ⟨hw₀1, hw₀2⟩
      | succ j ih =>
        have hj : j < N := by omega
        have hend : tt (j + 1) ∈ Icc (tt j) (tt (j + 1)) := ⟨(htmono j hj).le, le_rfl⟩
        obtain ⟨c1, c2⟩ := hconst j hj (tt (j + 1)) hend
        obtain ⟨i1, i2⟩ := ih hj
        have hpj := hIccO j hj (tt (j + 1)) hend
        have hpj1 := hIccO (j + 1) hi (tt (j + 1)) ⟨le_rfl, (htmono (j + 1) hi).le⟩
        have hz := mem_transDom_of_curve (I := I) hpj hpj1
        have hxc : xcoord I (pp (j + 1)) γ (tt (j + 1)) =
            chartTrans I (pp j) (pp (j + 1)) (xcoord I (pp j) γ (tt (j + 1))) :=
          (chartTrans_apply hpj).symm
        rw [hwsS j, hxc, xvel_trans hγ hpj hpj1, metricInChart_trans hz,
          metricInChart_trans hz, c1, c2]
        exact ⟨i1, i2⟩
    intro i hi τ hτ
    obtain ⟨c1, c2⟩ := hconst i hi τ hτ
    obtain ⟨i1, i2⟩ := hinit i hi
    exact ⟨c1.trans i1, c2.trans i2⟩

end Chain

end Submission.Obl.SphereFlow__Geodesic__myers_length_bound
