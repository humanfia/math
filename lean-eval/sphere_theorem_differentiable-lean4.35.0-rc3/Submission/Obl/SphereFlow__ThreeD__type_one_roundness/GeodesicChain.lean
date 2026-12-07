import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.SegmentRegularity
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.GeodesicChristoffel
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ChartTransition

/-!
# The geodesic equation of a smooth unit-speed metric segment in any chart

For a smooth curve `γ` which is a unit-speed metric segment on `[0, L]` (e.g. o122's minimizing
curve), the chart curve `y = chartCurve p γ` in any extended chart solves
`y'' = -Γ_p(y)(y', y')` at every parameter of `[0, L]` whose point lies in the chart source
(`geodesic_in_chart_Icc`). Near an interior parameter this is x0270's local regularity
(`SegmentRegularity.local_regular`, Euler–Lagrange ⇒ geodesic field = `-Γ(v,v)`) in the chart at
the curve point, transported to the chart at `p` by the transformation law of `Γ`; at the ends of
`[0, L]` it follows by continuity. Myers backup inside o083.
-/

set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

namespace ParallelTransport

open Set Filter Bundle Manifold ChartMetric
open scoped Topology ContDiff Manifold ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Near an interior parameter, the geodesic equation in the chart at the curve point. -/
theorem geodesic_near (h : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (h.inner x)))
    {γ : ℝ → M} {L : ℝ} (hL : 0 < L)
    (hseg : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h⟩
      ∀ s ∈ Icc (0:ℝ) L, ∀ t ∈ Icc (0:ℝ) L,
        riemannianEDist I (γ s) (γ t) = ENNReal.ofReal |s - t|)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 L) :
    ∃ J : Set ℝ, IsOpen J ∧ s₀ ∈ J ∧
      ContDiffOn ℝ ∞ (chartCurve (I := I) (γ s₀) γ) J ∧
      ∀ s ∈ J, HasDerivAt (deriv (chartCurve (I := I) (γ s₀) γ))
        (-christoffel (chartMetric h (γ s₀)) (chartCurve (I := I) (γ s₀) γ s)
          (deriv (chartCurve (I := I) (γ s₀) γ) s) (deriv (chartCurve (I := I) (γ s₀) γ) s)) s := by
  obtain ⟨ε, hε, U, hU, hUt, Ky, hsrc, hyU, hlip, hsmooth, hEL⟩ :=
    SegmentRegularity.local_regular h hh hL hseg (Ioo_subset_Icc_self hs₀)
  have hs₀J := SegmentRegularity.mem_Ioo_of_mem_Ioo hs₀ hε
  have hGs : ContDiffOn ℝ (⊤ : ℕ∞) (chartMetric h (γ s₀)) U :=
    (chartMetric_contDiffOn h hh (γ s₀)).mono hUt
  have hpos : ∀ y ∈ U, ∀ v, v ≠ 0 → 0 < chartMetric h (γ s₀) y v v :=
    fun y hy v hv => chartMetric_pos h (γ s₀) (hUt hy) hv
  have hgeod := CoordRegularityE.hasDerivAt_deriv_of_euler_lagrange hU (chartMetric h (γ s₀)) hGs
    (fun y _ v w => chartMetric_symm h (γ s₀) y v w) hpos isOpen_Ioo hsmooth
    (fun s hs => hyU s (Ioo_subset_Icc_self hs)) hEL
  refine ⟨_, isOpen_Ioo, hs₀J, hsmooth, fun s hs => ?_⟩
  have := hgeod s hs
  rw [geodesicField_eq_neg_christoffel (hpos _ (hyU s (Ioo_subset_Icc_self hs)))] at this
  exact this

/-- The geodesic equation at an interior parameter, in any chart containing the curve point. -/
theorem geodesic_in_chart (h : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (h.inner x)))
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {L : ℝ} (hL : 0 < L)
    (hseg : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h⟩
      ∀ s ∈ Icc (0:ℝ) L, ∀ t ∈ Icc (0:ℝ) L,
        riemannianEDist I (γ s) (γ t) = ENNReal.ofReal |s - t|)
    {p : M} {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 L) (hsrc : γ s₀ ∈ (extChartAt I p).source) :
    HasDerivAt (deriv (chartCurve (I := I) p γ))
      (-christoffel (chartMetric h p) (chartCurve (I := I) p γ s₀)
        (deriv (chartCurve (I := I) p γ) s₀) (deriv (chartCurve (I := I) p γ) s₀)) s₀ := by
  set q := γ s₀ with hqdef
  obtain ⟨J, hJ, hs₀J, hsmooth, hgeo⟩ := geodesic_near h hh hL hseg hs₀
  set c := chartCurve (I := I) q γ with hcdef
  -- both charts contain the curve near `s₀`
  have hO : IsOpen (γ ⁻¹' ((extChartAt I q).source ∩ (extChartAt I p).source)) :=
    ((isOpen_extChartAt_source q).inter (isOpen_extChartAt_source p)).preimage hγ.continuous
  have hs₀O : s₀ ∈ γ ⁻¹' ((extChartAt I q).source ∩ (extChartAt I p).source) :=
    ⟨mem_extChartAt_source q, hsrc⟩
  have hnear : ∀ᶠ r in 𝓝 s₀, r ∈ J ∧ γ r ∈ (extChartAt I q).source ∧
      γ r ∈ (extChartAt I p).source := by
    filter_upwards [hJ.mem_nhds hs₀J, hO.mem_nhds hs₀O] with r hr1 hr2
    exact ⟨hr1, hr2.1, hr2.2⟩
  have hc : ∀ᶠ r in 𝓝 s₀, HasDerivAt c (deriv c r) r := by
    filter_upwards [hJ.mem_nhds hs₀J] with r hr
    exact ((hsmooth.contDiffAt (hJ.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
  have hc' : HasDerivAt (deriv c) (deriv (deriv c) s₀) s₀ := by
    have := hgeo s₀ hs₀J
    rw [this.deriv]
    exact this
  have hc''val : deriv (deriv c) s₀ =
      -christoffel (chartMetric h q) (c s₀) (deriv c s₀) (deriv c s₀) := (hgeo s₀ hs₀J).deriv
  obtain ⟨hcV, hψc, -⟩ := deriv_chartCurve_transition hγ (mem_extChartAt_source q) hsrc
  have hV := isOpen_overlap (I := I) q p
  have hpull : ∀ x ∈ overlap (I := I) q p, ∀ v w, chartMetric h q x v w =
      chartMetric h p (chartTransition (I := I) q p x)
        (fderiv ℝ (chartTransition (I := I) q p) x v)
        (fderiv ℝ (chartTransition (I := I) q p) x w) :=
    fun x hx v w => chartMetric_pullback h hx v w
  have hψ : ContDiffAt ℝ 2 (chartTransition (I := I) q p) (c s₀) :=
    (chartTransition_contDiffAt hcV).of_le (by simp)
  have htp : chartTransition (I := I) q p (c s₀) ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hcV.2
  have hGt : DifferentiableAt ℝ (chartMetric h p) (chartTransition (I := I) q p (c s₀)) :=
    ((chartMetric_contDiffOn h hh p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds htp)).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ (chartMetric h q) (c s₀) :=
    ((chartMetric_contDiffOn h hh q).contDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hcV.1)).differentiableAt (by simp)
  obtain ⟨hd, hacc⟩ := covariant_accel_change hV hcV hpull hψ
    (surjective_fderiv_chartTransition hcV) hGt hG (fun x a b => chartMetric_symm h p x a b)
    (fun v hv => chartMetric_pos h q hcV.1 hv) (fun v hv => chartMetric_pos h p htp hv) hc hc'
  -- the chart velocity at `p` is the transported chart velocity at `q`, near `s₀`
  have hEq : deriv (chartCurve (I := I) p γ) =ᶠ[𝓝 s₀]
      (fun r => fderiv ℝ (chartTransition (I := I) q p) (c r) (deriv c r)) := by
    filter_upwards [hnear] with r hr
    exact (deriv_chartCurve_transition hγ hr.2.1 hr.2.2).2.2
  have hval : deriv (chartCurve (I := I) p γ) s₀ =
      fderiv ℝ (chartTransition (I := I) q p) (c s₀) (deriv c s₀) := hEq.eq_of_nhds
  have hsum : fderiv ℝ (fderiv ℝ (chartTransition (I := I) q p)) (c s₀) (deriv c s₀) (deriv c s₀) +
      fderiv ℝ (chartTransition (I := I) q p) (c s₀) (deriv (deriv c) s₀) =
      -christoffel (chartMetric h p) (chartTransition (I := I) q p (c s₀))
        (fderiv ℝ (chartTransition (I := I) q p) (c s₀) (deriv c s₀))
        (fderiv ℝ (chartTransition (I := I) q p) (c s₀) (deriv c s₀)) := by
    have h0 := hacc
    rw [hc''val, neg_add_cancel, map_zero] at h0
    rw [hc''val]
    exact eq_neg_of_add_eq_zero_left h0
  have hres := hd.congr_of_eventuallyEq hEq
  rw [hsum, hψc, ← hval] at hres
  exact hres

/-- The geodesic equation on all of `[0, L]`, in any chart containing the curve point. -/
theorem geodesic_in_chart_Icc (h : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (h.inner x)))
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {L : ℝ} (hL : 0 < L)
    (hseg : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h⟩
      ∀ s ∈ Icc (0:ℝ) L, ∀ t ∈ Icc (0:ℝ) L,
        riemannianEDist I (γ s) (γ t) = ENNReal.ofReal |s - t|)
    {p : M} {s₀ : ℝ} (hs₀ : s₀ ∈ Icc 0 L) (hsrc : γ s₀ ∈ (extChartAt I p).source) :
    HasDerivAt (deriv (chartCurve (I := I) p γ))
      (-christoffel (chartMetric h p) (chartCurve (I := I) p γ s₀)
        (deriv (chartCurve (I := I) p γ) s₀) (deriv (chartCurve (I := I) p γ) s₀)) s₀ := by
  set y := chartCurve (I := I) p γ with hydef
  set O := γ ⁻¹' (extChartAt I p).source with hOdef
  have hO : IsOpen O := (isOpen_extChartAt_source p).preimage hγ.continuous
  have hs₀O : s₀ ∈ O := hsrc
  have hy : ContDiffOn ℝ ∞ y O := fun r hr => (chartCurve_contDiffAt hγ p hr).contDiffWithinAt
  have hy' : ContDiffOn ℝ ∞ (deriv y) O := hy.deriv_of_isOpen hO (by simp)
  have hy'' : ContDiffOn ℝ ∞ (deriv (deriv y)) O := hy'.deriv_of_isOpen hO (by simp)
  have hd : HasDerivAt (deriv y) (deriv (deriv y) s₀) s₀ :=
    ((hy'.contDiffAt (hO.mem_nhds hs₀O)).differentiableAt (by simp)).hasDerivAt
  -- the right-hand side is continuous on `O`
  have hΓ : ContinuousOn (fun r => -christoffel (chartMetric h p) (y r) (deriv y r) (deriv y r)) O := by
    have h1 : ContinuousOn (fun r => christoffel (chartMetric h p) (y r)) O :=
      (christoffel_contDiffOn (isOpen_extChartAt_target p) (chartMetric_contDiffOn h hh p)
        (fun u hu v hv => chartMetric_pos h p hu hv)).continuousOn.comp hy.continuousOn
        (fun r hr => (extChartAt I p).map_source hr)
    exact ((h1.clm_apply hy'.continuousOn).clm_apply hy'.continuousOn).neg
  -- equality on the interior, then by continuity
  have hint : ∀ r ∈ O ∩ Ioo 0 L,
      deriv (deriv y) r = -christoffel (chartMetric h p) (y r) (deriv y r) (deriv y r) :=
    fun r hr => (geodesic_in_chart h hh hγ hL hseg hr.2 hr.1).deriv
  have hcl : s₀ ∈ closure (O ∩ Ioo 0 L) := by
    apply hO.inter_closure
    exact ⟨hs₀O, by rw [closure_Ioo hL.ne]; exact hs₀⟩
  have hsub : insert s₀ (O ∩ Ioo 0 L) ⊆ O := by
    intro r hr
    rcases hr with rfl | hr
    · exact hs₀O
    · exact hr.1
  have hEqOn : EqOn (deriv (deriv y))
      (fun r => -christoffel (chartMetric h p) (y r) (deriv y r) (deriv y r))
      (insert s₀ (O ∩ Ioo 0 L)) := by
    refine Set.EqOn.of_subset_closure hint (hy''.continuousOn.mono hsub) (hΓ.mono hsub)
      (subset_insert _ _) ?_
    intro r hr
    rcases hr with rfl | hr
    · exact hcl
    · exact subset_closure hr
  have heq := hEqOn (mem_insert _ _)
  simp only at heq
  rw [heq] at hd
  exact hd

end ParallelTransport

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
