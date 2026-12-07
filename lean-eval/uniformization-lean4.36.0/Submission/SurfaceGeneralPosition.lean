import Submission.SardSelection
import Submission.SurfaceCore
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Topology.DiscreteSubset

open LeanEval.Geometry
open scoped Manifold ContDiff Topology

namespace Submission

open Set
open Filter

/-- A compact set contained in a regular level of a real `C¹` function is finite.  This is the
compact/discrete step used below after Sard selection: the inverse function theorem makes the
level locally a singleton at every one of its points. -/
theorem finite_compact_regular_level
    {f : ℝ → ℝ} {s K : Set ℝ} {q : ℝ}
    (hs : IsOpen s) (hK : IsCompact K) (hKs : K ⊆ s)
    (hf : ContDiffOn ℝ 1 f s)
    (hlevel : ∀ x ∈ K, f x = q)
    (hregular : ∀ x ∈ K, (fderivWithin ℝ f s x).det ≠ 0) :
    K.Finite := by
  apply hK.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  have hxs : x ∈ s := hKs hx
  have hfat : ContDiffAt ℝ 1 f x := hf.contDiffAt (hs.mem_nhds hxs)
  have hdet : (fderiv ℝ f x).det ≠ 0 := by
    rw [← fderivWithin_of_isOpen hs hxs]
    exact hregular x hx
  have hderiv : deriv f x ≠ 0 := by
    intro hzero
    apply hdet
    have hfderiv : fderiv ℝ f x = 0 := by
      apply ContinuousLinearMap.ext
      intro y
      simp only [fderiv_eq_smul_deriv, hzero, smul_zero, zero_apply]
    rw [hfderiv]
    simp
  have hstrict : HasStrictDerivAt f (deriv f x) x :=
    hfat.hasStrictDerivAt (hfat.differentiableAt one_ne_zero).hasDerivAt one_ne_zero
  let g : ℝ → ℝ :=
    HasStrictDerivAt.localInverse f (deriv f x) x hstrict hderiv
  have hleft : ∀ᶠ y in nhds x, g (f y) = y := by
    exact hstrict.eventually_left_inverse hderiv
  obtain ⟨u, hu, huOpen, hxu⟩ := mem_nhds_iff.mp hleft
  refine ⟨u, huOpen, ?_⟩
  apply Set.Subset.antisymm
  · intro y hy
    have hfx : f x = q := hlevel x hx
    have hfy : f y = q := hlevel y hy.2
    have heq := congrArg g (hfy.trans hfx.symm)
    rw [hu hy.1, hu hxu] at heq
    exact heq
  · intro y hy
    have hyx : y = x := by simpa using hy
    subst y
    exact ⟨hxu, hx⟩

namespace ComplexCoordinateDisk

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- An angle parameterization of a coordinate disk's boundary. -/
noncomputable def circleMap (D : ComplexCoordinateDisk X) (t : ℝ) : X :=
  D.chart.symm (_root_.circleMap (D.chart D.center) D.radius t)

theorem circleMap_mem_boundaryCarrier (D : ComplexCoordinateDisk X) (t : ℝ) :
    D.circleMap t ∈ D.boundaryCarrier :=
  ⟨_root_.circleMap (D.chart D.center) D.radius t,
    _root_.circleMap_mem_sphere _ D.radius_pos.le t, rfl⟩

theorem contMDiff_circleMap [IsManifold mℂ 1 X] (D : ComplexCoordinateDisk X) :
    ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℂ) 1 D.circleMap := by
  let _ : IsManifold (modelWithCornersSelf ℝ ℂ) 1 X :=
    complex_c1_manifold_is_real_c1
  have hcircle : ContMDiff (modelWithCornersSelf ℝ ℝ)
      (modelWithCornersSelf ℝ ℂ) 1
      (_root_.circleMap (D.chart D.center) D.radius) :=
    (_root_.contDiff_circleMap (D.chart D.center) D.radius).contMDiff
  have hinverse : ContMDiff (modelWithCornersSelf ℝ ℝ)
      (modelWithCornersSelf ℝ ℂ) 1
      (D.chart.symm ∘ _root_.circleMap (D.chart D.center) D.radius) :=
    (contMDiffOn_chart_symm.comp_contMDiff hcircle fun t =>
      D.sphere_subset_target
        (_root_.circleMap_mem_sphere _ D.radius_pos.le t))
  change ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℂ) 1
    (fun t => D.chart.symm (_root_.circleMap (D.chart D.center) D.radius t))
  simpa only [Function.comp_def] using hinverse

theorem boundaryCarrier_subset_openCarrier_of_center_eq
    (E T : ComplexCoordinateDisk X) (hc : E.center = T.center)
    (hr : E.radius < T.radius) :
    E.boundaryCarrier ⊆ T.openCarrier := by
  rintro p ⟨z, hz, rfl⟩
  refine ⟨z, ?_, ?_⟩
  · change z ∈ Metric.sphere ((chartAt ℂ E.center) E.center) E.radius at hz
    change z ∈ Metric.ball ((chartAt ℂ T.center) T.center) T.radius
    rw [← hc]
    rw [Metric.mem_sphere] at hz
    rw [Metric.mem_ball]
    exact hz.trans_lt hr
  · change (chartAt ℂ T.center).symm z = (chartAt ℂ E.center).symm z
    rw [hc]

/-- The plane-domain on which the transition from `D`'s chart to `E`'s chart is valid. -/
noncomputable def chartTransitionDomain (D E : ComplexCoordinateDisk X) : Set ℂ :=
  D.chart.target ∩ D.chart.symm ⁻¹' E.chart.source

noncomputable def chartTransition (D E : ComplexCoordinateDisk X) (z : ℂ) : ℂ :=
  E.chart (D.chart.symm z)

theorem isOpen_chartTransitionDomain (D E : ComplexCoordinateDisk X) :
    IsOpen (D.chartTransitionDomain E) :=
  D.chart.isOpen_inter_preimage_symm E.chart.open_source

theorem contDiffOn_chartTransition_real [IsManifold mℂ 1 X]
    (D E : ComplexCoordinateDisk X) :
    ContDiffOn ℝ 1 (D.chartTransition E) (D.chartTransitionDomain E) := by
  have htransition : ContMDiffOn mℂ mℂ 1
      (E.chart ∘ D.chart.symm) (D.chartTransitionDomain E) := by
    apply contMDiffOn_chart.comp
      (contMDiffOn_chart_symm.mono inter_subset_left)
    exact inter_subset_right
  have hcomplex : DifferentiableOn ℂ (D.chartTransition E)
      (D.chartTransitionDomain E) := by
    have h := (contMDiffOn_iff_contDiffOn.mp htransition).differentiableOn one_ne_zero
    unfold chartTransition
    convert h using 1 <;> rfl
  exact (complex_differentiable_on_is_real_smooth
    (D.isOpen_chartTransitionDomain E) hcomplex).of_le le_top

/-- Angles for which `D`'s boundary parameterization lies in `E`'s chart. -/
noncomputable def transitionDomain (D E : ComplexCoordinateDisk X) : Set ℝ :=
  _root_.circleMap (D.chart D.center) D.radius ⁻¹' D.chartTransitionDomain E

theorem isOpen_transitionDomain (D E : ComplexCoordinateDisk X) :
    IsOpen (D.transitionDomain E) := by
  unfold transitionDomain
  exact (D.isOpen_chartTransitionDomain E).preimage
    (_root_.continuous_circleMap _ _)

/-- Squared target-chart radius along the source coordinate circle. -/
noncomputable def squaredRadialTransition (D E : ComplexCoordinateDisk X) (t : ℝ) : ℝ :=
  Complex.normSq
    (D.chartTransition E (_root_.circleMap (D.chart D.center) D.radius t) -
      E.chart E.center)

theorem contDiffOn_squaredRadialTransition [IsManifold mℂ 1 X]
    (D E : ComplexCoordinateDisk X) :
    ContDiffOn ℝ 1 (D.squaredRadialTransition E) (D.transitionDomain E) := by
  have hcircle : ContDiff ℝ 1
      (_root_.circleMap (D.chart D.center) D.radius) :=
    _root_.contDiff_circleMap _ _
  have hcircleOn : ContDiffOn ℝ 1
      (_root_.circleMap (D.chart D.center) D.radius) (D.transitionDomain E) :=
    hcircle.contDiffOn
  have htransition : ContDiffOn ℝ 1
      (D.chartTransition E ∘ _root_.circleMap (D.chart D.center) D.radius)
      (D.transitionDomain E) := by
    apply (D.contDiffOn_chartTransition_real E).comp (s := D.transitionDomain E)
      hcircleOn
    intro t ht
    exact ht
  have hshift : ContDiffOn ℝ 1
      (fun t => D.chartTransition E
        (_root_.circleMap (D.chart D.center) D.radius t) - E.chart E.center)
      (D.transitionDomain E) := by
    simpa only [Function.comp_apply] using htransition.sub contDiffOn_const
  have hnormSq : ContDiff ℝ 1 (fun z : ℂ => Complex.normSq z) := by
    simp only [Complex.normSq_apply]
    have hre : ContDiff ℝ 1 (fun z : ℂ => z.re) := by
      change ContDiff ℝ 1 (Complex.reCLM : ℂ → ℝ)
      exact Complex.reCLM.contDiff
    have him : ContDiff ℝ 1 (fun z : ℂ => z.im) := by
      change ContDiff ℝ 1 (Complex.imCLM : ℂ → ℝ)
      exact Complex.imCLM.contDiff
    exact (hre.mul hre).add (him.mul him)
  have hcomp := hnormSq.comp_contDiffOn hshift
  unfold squaredRadialTransition
  convert hcomp using 1
  rfl

theorem differentiableOn_squaredRadialTransition [IsManifold mℂ 1 X]
    (D E : ComplexCoordinateDisk X) :
    DifferentiableOn ℝ (D.squaredRadialTransition E) (D.transitionDomain E) :=
  (D.contDiffOn_squaredRadialTransition E).differentiableOn one_ne_zero

/-- A squared radius can be selected in any positive buffer interval so that it is a regular
value for every earlier boundary transition and avoids finitely many marked values. -/
theorem exists_common_regular_squaredRadius_avoiding
    {ι : Type*} [Fintype ι] [IsManifold mℂ 1 X]
    (previous : ι → ComplexCoordinateDisk X) (template : ComplexCoordinateDisk X)
    (forbidden : Finset ℝ) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ q ∈ Set.Ioo (r ^ 2) (R ^ 2), q ∉ forbidden ∧
      ∀ i t, t ∈ (previous i).transitionDomain template →
        (previous i).squaredRadialTransition template t = q →
        (fderivWithin ℝ ((previous i).squaredRadialTransition template)
          ((previous i).transitionDomain template) t).det ≠ 0 := by
  apply exists_common_regularValue_avoiding
    (f := fun i => (previous i).squaredRadialTransition template)
    (s := fun i => (previous i).transitionDomain template)
    (fun i => (previous i).differentiableOn_squaredRadialTransition template)
    forbidden
  nlinarith

/-- Package a selected regular squared radius as a genuine coordinate disk between a nested
inner disk and its buffer disk. -/
theorem exists_regular_perturbation
    {ι : Type*} [Fintype ι] [IsManifold mℂ 1 X]
    (previous : ι → ComplexCoordinateDisk X)
    (D Dplus : ComplexCoordinateDisk X)
    (hcenter : D.center = Dplus.center) (hradius : D.radius < Dplus.radius)
    (forbidden : Finset ℝ) :
    ∃ E : ComplexCoordinateDisk X,
      E.center = D.center ∧ D.radius < E.radius ∧ E.radius < Dplus.radius ∧
      E.radius ^ 2 ∉ forbidden ∧
      ∀ i t, t ∈ (previous i).transitionDomain Dplus →
        (previous i).squaredRadialTransition Dplus t = E.radius ^ 2 →
        (fderivWithin ℝ ((previous i).squaredRadialTransition Dplus)
          ((previous i).transitionDomain Dplus) t).det ≠ 0 := by
  obtain ⟨q, hq, hqForbidden, hqRegular⟩ :=
    exists_common_regular_squaredRadius_avoiding previous Dplus forbidden
      D.radius_pos hradius
  have hqpos : 0 < q := by
    exact (sq_pos_of_pos D.radius_pos).trans hq.1
  let rho : ℝ := √q
  have hrhoPos : 0 < rho := Real.sqrt_pos.2 hqpos
  have hinner : D.radius < rho := by
    exact (Real.lt_sqrt D.radius_pos.le).2 hq.1
  have houter : rho < Dplus.radius := by
    exact (Real.sqrt_lt' Dplus.radius_pos).2 hq.2
  have hrhoSq : rho ^ 2 = q := by
    exact Real.sq_sqrt hqpos.le
  let E : ComplexCoordinateDisk X :=
    { center := Dplus.center
      radius := rho
      radius_pos := hrhoPos
      closedBall_subset_target :=
        (Metric.closedBall_subset_closedBall houter.le).trans
          Dplus.closedBall_subset_target }
  refine ⟨E, hcenter.symm, hinner, houter, ?_, ?_⟩
  · simpa only [E, hrhoSq] using hqForbidden
  · intro i t ht hvalue
    apply hqRegular i t ht
    simpa only [E, hrhoSq] using hvalue

/-- Angles in one closed period at which two coordinate circles meet. -/
noncomputable def crossingParameters (D E : ComplexCoordinateDisk X) : Set ℝ :=
  Set.Icc 0 (2 * Real.pi) ∩ D.circleMap ⁻¹' E.boundaryCarrier

theorem isCompact_crossingParameters [T2Space X] [IsManifold mℂ 1 X]
    (D E : ComplexCoordinateDisk X) :
    IsCompact (D.crossingParameters E) := by
  apply isCompact_Icc.inter_right
  apply E.isCompact_boundaryCarrier.isClosed.preimage
  exact D.contMDiff_circleMap.continuous

theorem crossingParameters_subset_transitionDomain [IsManifold mℂ 1 X]
    (D T E : ComplexCoordinateDisk X) (hc : E.center = T.center)
    (hr : E.radius < T.radius) :
    D.crossingParameters E ⊆ D.transitionDomain T := by
  intro t ht
  have hp : D.circleMap t ∈ E.boundaryCarrier := ht.2
  have hpT : D.circleMap t ∈ T.openCarrier :=
    E.boundaryCarrier_subset_openCarrier_of_center_eq T hc hr hp
  have hpSource : D.circleMap t ∈ T.chart.source :=
    T.openCarrier_subset_carrier.trans T.carrier_subset_source hpT
  change _root_.circleMap (D.chart D.center) D.radius t ∈
    D.chart.target ∩ D.chart.symm ⁻¹' T.chart.source
  refine ⟨D.sphere_subset_target
    (_root_.circleMap_mem_sphere _ D.radius_pos.le t), ?_⟩
  exact hpSource

theorem squaredRadialTransition_eq_radius_sq_of_circleMap_mem_boundaryCarrier
    [IsManifold mℂ 1 X]
    (D T E : ComplexCoordinateDisk X) (hc : E.center = T.center)
    {t : ℝ} (ht : D.circleMap t ∈ E.boundaryCarrier) :
    D.squaredRadialTransition T t = E.radius ^ 2 := by
  rcases ht with ⟨w, hw, hwp⟩
  have hwTarget : w ∈ E.chart.target := E.sphere_subset_target hw
  have hpEq : D.chart.symm
      (_root_.circleMap (D.chart D.center) D.radius t) = E.chart.symm w := by
    exact hwp.symm
  unfold squaredRadialTransition chartTransition
  rw [hpEq]
  change Complex.normSq
      ((chartAt ℂ T.center) ((chartAt ℂ E.center).symm w) -
        (chartAt ℂ T.center) T.center) = E.radius ^ 2
  rw [← hc]
  rw [(chartAt ℂ E.center).right_inv hwTarget]
  rw [Complex.normSq_eq_norm_sq]
  rw [Metric.mem_sphere, dist_eq_norm] at hw
  exact congrArg (fun r : ℝ => r ^ 2) hw

/-- A Sard-regular perturbation meets an earlier coordinate circle at only finitely many angle
parameters in one period. -/
theorem crossingParameters_finite_of_regular
    [T2Space X] [IsManifold mℂ 1 X]
    (D T E : ComplexCoordinateDisk X) (hc : E.center = T.center)
    (hr : E.radius < T.radius)
    (hregular : ∀ t, t ∈ D.transitionDomain T →
      D.squaredRadialTransition T t = E.radius ^ 2 →
      (fderivWithin ℝ (D.squaredRadialTransition T)
        (D.transitionDomain T) t).det ≠ 0) :
    (D.crossingParameters E).Finite := by
  apply finite_compact_regular_level
    (D.isOpen_transitionDomain T)
    (D.isCompact_crossingParameters E)
    (D.crossingParameters_subset_transitionDomain T E hc hr)
    (D.contDiffOn_squaredRadialTransition T)
  · intro t ht
    exact D.squaredRadialTransition_eq_radius_sq_of_circleMap_mem_boundaryCarrier
      T E hc ht.2
  · intro t ht
    exact hregular t
      (D.crossingParameters_subset_transitionDomain T E hc hr ht)
      (D.squaredRadialTransition_eq_radius_sq_of_circleMap_mem_boundaryCarrier
        T E hc ht.2)

theorem boundaryCarrier_subset_circleMap_image_Icc (D : ComplexCoordinateDisk X) :
    D.boundaryCarrier ⊆ D.circleMap '' Set.Icc 0 (2 * Real.pi) := by
  rintro p ⟨z, hz, rfl⟩
  have hz' : z ∈ Metric.sphere (D.chart D.center) |D.radius| := by
    simpa only [abs_of_pos D.radius_pos] using hz
  rw [← _root_.image_circleMap_Ioc] at hz'
  rcases hz' with ⟨t, ht, htz⟩
  refine ⟨t, ⟨ht.1.le, ht.2⟩, ?_⟩
  unfold circleMap
  rw [htz]

/-- The point set at which two transported coordinate circles meet. -/
noncomputable def boundaryIntersection (D E : ComplexCoordinateDisk X) : Set X :=
  D.boundaryCarrier ∩ E.boundaryCarrier

theorem boundaryIntersection_finite_of_regular
    [T2Space X] [IsManifold mℂ 1 X]
    (D T E : ComplexCoordinateDisk X) (hc : E.center = T.center)
    (hr : E.radius < T.radius)
    (hregular : ∀ t, t ∈ D.transitionDomain T →
      D.squaredRadialTransition T t = E.radius ^ 2 →
      (fderivWithin ℝ (D.squaredRadialTransition T)
        (D.transitionDomain T) t).det ≠ 0) :
    (D.boundaryIntersection E).Finite := by
  apply ((D.crossingParameters_finite_of_regular T E hc hr hregular).image
    D.circleMap).subset
  intro p hp
  obtain ⟨t, ht, htp⟩ := D.boundaryCarrier_subset_circleMap_image_Icc hp.1
  refine ⟨t, ⟨ht, ?_⟩, htp⟩
  change D.circleMap t ∈ E.boundaryCarrier
  rw [htp]
  exact hp.2

end ComplexCoordinateDisk

end Submission
