import Submission.SurfaceC1Atlas
import Submission.BorderedDiskUniformization.Dirichlet
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Barriers at real-C¹ boundary points

The real part of the principal square root is a continuous harmonic barrier off the
nonpositive real axis.  A transverse exterior ray supplied by an ambient real-C¹ half-plane
chart provides the branch cut needed to use that barrier in a holomorphic surface chart.
-/

open LeanEval.Geometry Set Topology Metric Filter InnerProductSpace
open scoped Manifold ContDiff Topology ComplexOrder

namespace Submission.BorderedDiskUniformization

open Submission ComplexCoordinateDisk

noncomputable section

attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
  UniformSpace.toTopologicalSpace
attribute [local instance 1002] PseudoMetricSpace.toUniformSpace

set_option backward.isDefEq.respectTransparency false in
/-- In a holomorphic coordinate, an ambient real-C¹ half-plane model supplies a short straight
ray based at the boundary point and disjoint from the modeled closed set. -/
theorem exists_exterior_coordinate_ray
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold mℂ 1 X] {K : Set X} {q : X}
    (e : AmbientRealC1OpenPartialHomeomorph X)
    (hq : q ∈ e.toOpenPartialHomeomorph.source)
    (himage : e.toOpenPartialHomeomorph.IsImage K coordinateHalfPlane)
    (hqfrontier : q ∈ frontier K) :
    ∃ v : ℂ, v ≠ 0 ∧ ∃ r > 0, ∀ t : ℝ, 0 < t → t < r →
      let z := chartAt ℂ q q + (t : ℂ) * v
      z ∈ (chartAt ℂ q).target ∧ (chartAt ℂ q).symm z ∉ K := by
  let _ : IsManifold (modelWithCornersSelf ℝ ℂ) 1 X :=
    complex_c1_manifold_is_real_c1
  let I := modelWithCornersSelf ℝ ℂ
  let J := modelWithCornersSelf ℝ (ℝ × ℝ)
  let c := chartAt ℂ q
  let E := e.toOpenPartialHomeomorph
  let L : ℂ →L[ℝ] ℝ × ℝ := mfderiv I J E q
  have hLsurj : Function.Surjective L := by
    have h := e.mdifferentiable.mfderiv_surjective hq
    change Function.Surjective (mfderiv I J E q : ℂ → ℝ × ℝ) at h
    exact h
  obtain ⟨v, hLv⟩ := hLsurj (-HalfPlaneConormal.inwardVector)
  have hv : v ≠ 0 := by
    intro hv0
    rw [hv0, map_zero] at hLv
    have : HalfPlaneConormal.inwardVector ≠ (0 : ℝ × ℝ) := by
      intro h
      have := congrArg Prod.fst h
      simp [HalfPlaneConormal.inwardVector] at this
    exact this (neg_eq_zero.mp hLv.symm)
  refine ⟨v, hv, ?_⟩
  let F : ℂ → ℝ × ℝ := writtenInExtChartAt I J q E
  let z0 : ℂ := c q
  have heMD : MDifferentiableAt I J E q := e.mdifferentiable.mdifferentiableAt hq
  have hFdiff : DifferentiableAt ℝ F z0 := by
    simpa [I, J, F, z0, c, modelWithCornersSelf_coe, Set.range_id,
      differentiableWithinAt_univ] using
      heMD.differentiableWithinAt_writtenInExtChartAt
  have hFL : fderiv ℝ F z0 = L := by
    simpa [I, J, F, z0, L, c, modelWithCornersSelf_coe, Set.range_id,
      fderivWithin_univ] using heMD.mfderiv_abuse.symm
  have hF : HasFDerivAt F L z0 := by
    rw [← hFL]
    exact hFdiff.hasFDerivAt
  let line : ℝ → ℂ := fun t ↦ z0 + (t : ℂ) * v
  have hline0 : line 0 = z0 := by simp [line]
  have hline : HasDerivAt line v 0 := by
    simpa [line] using ((Complex.ofRealCLM.hasDerivAt.mul_const v).const_add z0)
  have hFline : HasDerivAt (fun t ↦ F (line t)) (L v) 0 := by
    have hF' : HasFDerivAt F L (line 0) := hline0.symm ▸ hF
    exact hF'.comp_hasDerivAt 0 hline
  let phi : ℝ → ℝ := fun t ↦ (F (line t)).1
  have hphi : HasDerivAt phi (-1) 0 := by
    have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hFline
    change HasDerivAt (fun t ↦ (F (line t)).1) ((L v).1) 0 at h
    simpa [phi, hLv, HalfPlaneConormal.inwardVector] using h
  have hphi0 : phi 0 = 0 := by
    have heq : F z0 = E q := by simp [F, z0, c, I, J, E]
    change (F (line 0)).1 = 0
    rw [hline0, heq]
    have heqfrontier : E q ∈ frontier coordinateHalfPlane :=
      (himage.frontier.apply_mem_iff hq).mpr hqfrontier
    rw [frontier_coordinateHalfPlane] at heqfrontier
    exact heqfrontier
  have hsign : ∀ᶠ t in 𝓝 0, 0 < t → phi t < 0 := by
    have hs := eventually_nhdsWithin_sign_eq_of_deriv_neg (f := phi)
      (by simp [hphi.deriv]) hphi0
    filter_upwards [hs] with t ht htpos
    have hsignNeg : SignType.sign (phi t) = -1 := by
      rw [ht]
      exact sign_neg (by linarith)
    exact sign_eq_neg_one_iff.mp hsignNeg
  have hz0target : z0 ∈ c.target := c.map_source (by simp [c])
  have hlineTarget : ∀ᶠ t in 𝓝 0, line t ∈ c.target :=
    hline.continuousAt.eventually (c.open_target.mem_nhds (hline0.symm ▸ hz0target))
  have hpreSource : ∀ᶠ t in 𝓝 0, c.symm (line t) ∈ E.source := by
    have hcont : ContinuousAt (fun t ↦ c.symm (line t)) 0 := by
      have hc : ContinuousAt c.symm (line 0) := hline0.symm ▸ c.symm.continuousAt hz0target
      exact hc.comp hline.continuousAt
    have hzero : c.symm (line 0) = q := by
      rw [hline0]
      exact c.left_inv (by simp [c])
    have htend : Tendsto (fun t ↦ c.symm (line t)) (𝓝 0) (𝓝 q) := by
      rw [ContinuousAt, hzero] at hcont
      exact hcont
    exact htend (E.open_source.mem_nhds hq)
  have hall : ∀ᶠ t in 𝓝 0, (0 < t → phi t < 0) ∧
      line t ∈ c.target ∧ c.symm (line t) ∈ E.source :=
    hsign.and (hlineTarget.and hpreSource)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨r, hr, ?_⟩
  intro t ht htr
  have htball : t ∈ ball (0 : ℝ) r := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact htr
  have htall := hball htball
  change chartAt ℂ q q + (t : ℂ) * v ∈ c.target ∧
    c.symm (chartAt ℂ q q + (t : ℂ) * v) ∉ K
  change line t ∈ c.target ∧ c.symm (line t) ∉ K
  refine ⟨htall.2.1, ?_⟩
  intro htK
  have hhalf : E (c.symm (line t)) ∈ coordinateHalfPlane :=
    (himage.apply_mem_iff htall.2.2).mpr htK
  have hFEq : F (line t) = E (c.symm (line t)) := by
    simp [F, I, J, E, c, writtenInExtChartAt]
  have : 0 ≤ phi t := by
    change 0 ≤ (F (line t)).1
    rw [hFEq]
    exact hhalf
  linarith [htall.1 ht]

/-- The globally continuous scalar representative of the real part of the principal square
root.  Writing it by its explicit real formula avoids the jump in the imaginary part across the
branch cut. -/
def slitRootBarrier (z : ℂ) : ℝ := Real.sqrt ((‖z‖ + z.re) / 2)

theorem continuous_slitRootBarrier : Continuous slitRootBarrier := by
  exact Real.continuous_sqrt.comp
    ((continuous_norm.add Complex.continuous_re).div_const 2)

theorem slitRootBarrier_nonnegative (z : ℂ) : 0 ≤ slitRootBarrier z :=
  Real.sqrt_nonneg _

theorem slitRootBarrier_eq_re_sqrt (z : ℂ) :
    slitRootBarrier z = (Complex.sqrt z).re := by
  simp [slitRootBarrier, Complex.sqrt, Complex.cpow_inv_two_re]

theorem slitRootBarrier_eq_zero_iff {z : ℂ} : slitRootBarrier z = 0 ↔ z ≤ 0 := by
  rw [slitRootBarrier, Real.sqrt_eq_zero']
  have hnonneg : 0 ≤ (‖z‖ + z.re) / 2 := by
    have := neg_le_of_abs_le (Complex.abs_re_le_norm z)
    linarith
  constructor
  · intro h
    have hsum : ‖z‖ + z.re = 0 := by linarith
    rw [← Complex.re_eq_neg_norm]
    linarith
  · intro hz
    rw [Complex.re_eq_neg_norm.mpr hz]
    simp

theorem slitRootBarrier_pos_iff {z : ℂ} :
    0 < slitRootBarrier z ↔ z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_not_le_zero]
  constructor
  · intro hpos hz
    rw [slitRootBarrier_eq_zero_iff.mpr hz] at hpos
    exact lt_irrefl 0 hpos
  · intro hz
    exact lt_of_le_of_ne (slitRootBarrier_nonnegative z)
      (Ne.symm fun hzero ↦ hz (slitRootBarrier_eq_zero_iff.mp hzero))

/-- The slit-root barrier is harmonic wherever its argument avoids the nonpositive real axis. -/
theorem harmonicAt_slitRootBarrier {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    InnerProductSpace.HarmonicAt slitRootBarrier z := by
  rw [show slitRootBarrier = fun w ↦ (Complex.sqrt w).re by
    funext w
    exact slitRootBarrier_eq_re_sqrt w]
  exact (Complex.differentiableOn_sqrt.analyticAt
    (Complex.isOpen_slitPlane.mem_nhds hz)).harmonicAt_re

/-- Affine coordinate which sends the chosen exterior ray to the nonpositive real axis. -/
def exteriorSlitCoordinate (z0 v z : ℂ) : ℂ := -(z - z0) / v

theorem continuous_exteriorSlitCoordinate (z0 v : ℂ) :
    Continuous (exteriorSlitCoordinate z0 v) := by
  unfold exteriorSlitCoordinate
  fun_prop

theorem analyticAt_exteriorSlitCoordinate (z0 v z : ℂ) :
    AnalyticAt ℂ (exteriorSlitCoordinate z0 v) z := by
  unfold exteriorSlitCoordinate
  exact (analyticAt_id.fun_sub analyticAt_const).neg.div_const

theorem exteriorSlitCoordinate_eq_neg_real_iff {z0 v z : ℂ} (hv : v ≠ 0) :
    exteriorSlitCoordinate z0 v z ≤ 0 ↔
      ∃ t : ℝ, 0 ≤ t ∧ z = z0 + (t : ℂ) * v := by
  constructor
  · intro h
    obtain ⟨u, hu, hueq⟩ := RCLike.nonpos_iff_exists_ofReal.mp h
    refine ⟨-u, neg_nonneg.mpr hu, ?_⟩
    have hmul : -(z - z0) = (u : ℂ) * v := by
      apply (div_eq_iff hv).mp
      simpa [exteriorSlitCoordinate] using hueq.symm
    push_cast
    linear_combination -hmul
  · rintro ⟨t, ht, rfl⟩
    have heq : exteriorSlitCoordinate z0 v (z0 + (t : ℂ) * v) = -(t : ℂ) := by
      rw [exteriorSlitCoordinate]
      field_simp
      ring
    rw [heq]
    exact neg_nonpos.mpr (by exact_mod_cast ht)

/-- A positive continuous function on a compact set has a uniform positive lower bound. -/
theorem exists_pos_lowerBound_of_compact
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {C : Set Y} {f : Y → ℝ} (hC : IsCompact C)
    (hf : ContinuousOn f C) (hpos : ∀ x ∈ C, 0 < f x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ C, c ≤ f x := by
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · exact ⟨1, zero_lt_one, fun x hx ↦ False.elim (notMem_empty x hx)⟩
  · obtain ⟨x, hxC, hxmin⟩ := hC.exists_isMinOn hCne hf
    refine ⟨f x / 2, half_pos (hpos x hxC), ?_⟩
    intro y hyC
    exact (half_le_self (hpos x hxC).le).trans (hxmin hyC)

/-- The local scalar barrier obtained by applying the slit-root function in a surface chart. -/
def localExteriorBarrier
    {X : Type*} [TopologicalSpace X]
    (c : OpenPartialHomeomorph X ℂ) (z0 v : ℂ) (x : X) : ℝ :=
  slitRootBarrier (exteriorSlitCoordinate z0 v (c x))

theorem localExteriorBarrier_nonnegative
    {X : Type*} [TopologicalSpace X]
    (c : OpenPartialHomeomorph X ℂ) (z0 v : ℂ) (x : X) :
    0 ≤ localExteriorBarrier c z0 v x :=
  slitRootBarrier_nonnegative _

theorem continuousOn_localExteriorBarrier
    {X : Type*} [TopologicalSpace X]
    (c : OpenPartialHomeomorph X ℂ) (z0 v : ℂ) :
    ContinuousOn (localExteriorBarrier c z0 v) c.source := by
  exact continuous_slitRootBarrier.comp_continuousOn
    ((continuous_exteriorSlitCoordinate z0 v).comp_continuousOn c.continuousOn)

/-- Harmonicity of the local barrier on any region which avoids its branch cut. -/
theorem surfaceHarmonicOn_localExteriorBarrier
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold mℂ 1 X]
    {c : OpenPartialHomeomorph X ℂ} (hc : c ∈ Rado.riemannAtlas X)
    {z0 v : ℂ} {s : Set X} (hsource : s ⊆ c.source)
    (hslit : ∀ x ∈ s,
      exteriorSlitCoordinate z0 v (c x) ∈ Complex.slitPlane) :
    Rado.SurfaceHarmonicOn (localExteriorBarrier c z0 v) s := by
  apply Rado.SurfaceHarmonicOn.of_chartwise
  intro x hx
  have hxc : x ∈ c.source := hsource hx
  refine ⟨c, hc, hxc, ?_⟩
  have hA : AnalyticAt ℂ (exteriorSlitCoordinate z0 v) (c x) :=
    analyticAt_exteriorSlitCoordinate z0 v (c x)
  have hsqrt : AnalyticAt ℂ
      (fun z ↦ Complex.sqrt (exteriorSlitCoordinate z0 v z)) (c x) :=
    (Complex.differentiableOn_sqrt.analyticAt
      (Complex.isOpen_slitPlane.mem_nhds (hslit x hx))).comp hA
  have hharm : InnerProductSpace.HarmonicAt
      (fun z ↦ (Complex.sqrt (exteriorSlitCoordinate z0 v z)).re) (c x) :=
    hsqrt.harmonicAt_re
  apply (harmonicAt_congr_nhds _).mpr hharm
  filter_upwards [c.open_target.mem_nhds (c.map_source hxc)] with z hz
  simp only [Function.comp_apply, localExteriorBarrier, c.right_inv hz,
    slitRootBarrier_eq_re_sqrt]

/-- The compact chart disk used to cap a local barrier by a positive constant. -/
def chartClosedDisk
    {X : Type*} [TopologicalSpace X]
    (c : OpenPartialHomeomorph X ℂ) (z0 : ℂ) (R : ℝ) : Set X :=
  c.symm '' closedBall z0 R

theorem chartClosedDisk_mem_iff
    {X : Type*} [TopologicalSpace X]
    {c : OpenPartialHomeomorph X ℂ} {z0 : ℂ} {R : ℝ}
    (hball : closedBall z0 R ⊆ c.target) {x : X} :
    x ∈ chartClosedDisk c z0 R ↔ x ∈ c.source ∧ c x ∈ closedBall z0 R := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzt := hball hz
    exact ⟨c.map_target hzt, by rw [c.right_inv hzt]; exact hz⟩
  · rintro ⟨hxs, hxball⟩
    exact ⟨c x, hxball, c.left_inv hxs⟩

theorem isCompact_chartClosedDisk
    {X : Type*} [TopologicalSpace X]
    {c : OpenPartialHomeomorph X ℂ} {z0 : ℂ} {R : ℝ}
    (hball : closedBall z0 R ⊆ c.target) :
    IsCompact (chartClosedDisk c z0 R) :=
  (isCompact_closedBall z0 R).image_of_continuousOn
    (c.symm.continuousOn.mono hball)

theorem chartClosedDisk_subset_source
    {X : Type*} [TopologicalSpace X]
    {c : OpenPartialHomeomorph X ℂ} {z0 : ℂ} {R : ℝ}
    (hball : closedBall z0 R ⊆ c.target) :
    chartClosedDisk c z0 R ⊆ c.source := by
  intro x hx
  exact (chartClosedDisk_mem_iff hball).mp hx |>.1

theorem chartClosedDisk_frontier_coordinate_mem_sphere
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {c : OpenPartialHomeomorph X ℂ} {z0 : ℂ} {R : ℝ}
    (hball : closedBall z0 R ⊆ c.target)
    {x : X} (hx : x ∈ frontier (chartClosedDisk c z0 R)) :
    c x ∈ sphere z0 R := by
  have hclosed : IsClosed (chartClosedDisk c z0 R) :=
    (isCompact_chartClosedDisk hball).isClosed
  have hxD : x ∈ chartClosedDisk c z0 R := by
    rw [← hclosed.closure_eq]
    exact frontier_subset_closure hx
  have hdata := (chartClosedDisk_mem_iff hball).mp hxD
  rw [mem_sphere]
  apply le_antisymm (mem_closedBall.mp hdata.2)
  by_contra hlt
  push Not at hlt
  have hcxball : c x ∈ ball z0 R := mem_ball.mpr hlt
  have hopen : IsOpen (c.symm '' ball z0 R) :=
    c.symm.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans hball)
  have hxopen : x ∈ c.symm '' ball z0 R :=
    ⟨c x, hcxball, c.left_inv hdata.1⟩
  have hsub : c.symm '' ball z0 R ⊆ chartClosedDisk c z0 R :=
    image_mono ball_subset_closedBall
  exact ((mem_frontier_iff_notMem_interior hxD).mp hx)
    (interior_maximal hsub hopen hxopen)

/-- Cap the local barrier on a chart disk and continue it by the cap outside. -/
def cappedExteriorBarrier
    {X : Type*} [TopologicalSpace X]
    (c : OpenPartialHomeomorph X ℂ) (z0 v : ℂ) (R cap : ℝ) : X → ℝ := by
  classical
  exact (chartClosedDisk c z0 R).piecewise
    (fun x ↦ min (localExteriorBarrier c z0 v x) cap)
    (fun _ ↦ cap)

theorem exteriorSlitCoordinate_mem_slitPlane_of_mem_chartClosedDisk
    {X : Type*} [TopologicalSpace X]
    {c : OpenPartialHomeomorph X ℂ} {K s : Set X} {q : X} {v : ℂ} {r R : ℝ}
    (hv : v ≠ 0) (hr : 0 < r) (hR : 0 < R) (hRlt : R < r * ‖v‖)
    (hball : closedBall (c q) R ⊆ c.target)
    (hqsource : q ∈ c.source)
    (hclosureK : closure s ⊆ K)
    (hray : ∀ t : ℝ, 0 < t → t < r →
      let z := c q + (t : ℂ) * v
      z ∈ c.target ∧ c.symm z ∉ K)
    {x : X} (hxcl : x ∈ closure s)
    (hxD : x ∈ chartClosedDisk c (c q) R)
    (hxq : x ≠ q) :
    exteriorSlitCoordinate (c q) v (c x) ∈
      Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_not_le_zero]
  intro hcut
  obtain ⟨t, ht, hcoord⟩ :=
    (exteriorSlitCoordinate_eq_neg_real_iff hv).mp hcut
  have hxc : x ∈ c.source :=
    (chartClosedDisk_mem_iff hball).mp hxD |>.1
  by_cases ht0 : t = 0
  · apply hxq
    apply c.injOn hxc hqsource
    simpa [ht0] using hcoord
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hdist : dist (c x) (c q) = t * ‖v‖ := by
    rw [hcoord, dist_eq_norm]
    simp [abs_of_pos htpos]
  have htle : t * ‖v‖ ≤ R := by
    rw [← hdist]
    exact mem_closedBall.mp ((chartClosedDisk_mem_iff hball).mp hxD |>.2)
  have htr : t < r := by nlinarith
  have hout := (hray t htpos htr).2
  apply hout
  have hback : c.symm (c q + (t : ℂ) * v) = x := by
    rw [← hcoord, c.left_inv hxc]
  rw [hback]
  exact hclosureK hxcl

/-- A short exterior ray in a chosen holomorphic coordinate gives a global positive
superharmonic barrier after capping on a smaller chart disk. -/
theorem exists_surfaceBarrier_of_chart_exterior_coordinate_ray
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold mℂ 1 X]
    {K s : Set X} {q : X}
    (c : OpenPartialHomeomorph X ℂ) (hc : c ∈ Rado.riemannAtlas X)
    (hqsource : q ∈ c.source)
    (hs : IsOpen s) (hcompact : IsCompact (closure s))
    (hclosureK : closure s ⊆ K) (hqnot : q ∉ s)
    {v : ℂ} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r)
    (hray : ∀ t : ℝ, 0 < t → t < r →
      let z := c q + (t : ℂ) * v
      z ∈ c.target ∧ c.symm z ∉ K) :
    Nonempty (SurfaceBarrier s q) := by
  classical
  let z0 := c q
  have hz0target : z0 ∈ c.target := c.map_source hqsource
  obtain ⟨R0, hR0, hR0ball⟩ := nhds_basis_closedBall.mem_iff.mp
    (c.open_target.mem_nhds hz0target)
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let R := min R0 (r * ‖v‖) / 2
  have hR : 0 < R := by
    dsimp [R]
    exact half_pos (lt_min hR0 (mul_pos hr hvnorm))
  have hRleR0 : R ≤ R0 := by
    dsimp [R]
    nlinarith [min_le_left R0 (r * ‖v‖)]
  have hRlt : R < r * ‖v‖ := by
    dsimp [R]
    nlinarith [min_le_right R0 (r * ‖v‖), mul_pos hr hvnorm]
  have hball : closedBall z0 R ⊆ c.target :=
    (closedBall_subset_closedBall hRleR0).trans hR0ball
  have hballThird : closedBall z0 (R / 3) ⊆ c.target :=
    (closedBall_subset_closedBall (by linarith : R / 3 ≤ R)).trans hball
  have hballHalf : closedBall z0 (R / 2) ⊆ c.target :=
    (closedBall_subset_closedBall (by linarith : R / 2 ≤ R)).trans hball
  let D := chartClosedDisk c z0 R
  let Dthird := chartClosedDisk c z0 (R / 3)
  let Dhalf := chartClosedDisk c z0 (R / 2)
  let annulus := closedBall z0 R \ ball z0 (R / 3)
  let shell := closure s ∩ (c.symm '' annulus)
  have hannulusCompact : IsCompact annulus :=
    (isCompact_closedBall z0 R).diff isOpen_ball
  have hannulusTarget : annulus ⊆ c.target :=
    sdiff_subset.trans hball
  have himageCompact : IsCompact (c.symm '' annulus) :=
    hannulusCompact.image_of_continuousOn
      (c.symm.continuousOn.mono hannulusTarget)
  have hshellCompact : IsCompact shell :=
    hcompact.inter_right himageCompact.isClosed
  have hshellSource : shell ⊆ c.source := by
    rintro x ⟨_, z, hz, rfl⟩
    exact c.map_target (hannulusTarget hz)
  have hshellPos : ∀ x ∈ shell, 0 < localExteriorBarrier c z0 v x := by
    intro x hx
    have hxcl : x ∈ closure s := hx.1
    obtain ⟨z, hzann, rfl⟩ := hx.2
    have hztarget : z ∈ c.target := hannulusTarget hzann
    have hxD : c.symm z ∈ D := ⟨z, hzann.1, rfl⟩
    have hxq : c.symm z ≠ q := by
      intro heq
      have hz0 : z = z0 := by
        have := congrArg c heq
        simpa [c.right_inv hztarget, z0] using this
      have : dist z z0 < R / 3 := by simp [hz0, hR]
      exact hzann.2 (mem_ball.mpr this)
    change 0 < slitRootBarrier (exteriorSlitCoordinate z0 v (c (c.symm z)))
    rw [slitRootBarrier_pos_iff]
    exact exteriorSlitCoordinate_mem_slitPlane_of_mem_chartClosedDisk
      (c := c) hv hr hR hRlt hball hqsource hclosureK hray hxcl hxD hxq
  have hshellCont : ContinuousOn (localExteriorBarrier c z0 v) shell :=
    (continuousOn_localExteriorBarrier c z0 v).mono hshellSource
  obtain ⟨cap, hcap, hcapShell⟩ :=
    exists_pos_lowerBound_of_compact hshellCompact hshellCont hshellPos
  let B := cappedExteriorBarrier c z0 v R cap
  have hDcompact : IsCompact D := isCompact_chartClosedDisk hball
  have hDclosed : IsClosed D := hDcompact.isClosed
  have hDthirdClosed : IsClosed Dthird :=
    (isCompact_chartClosedDisk hballThird).isClosed
  have hcap_of_mem_shell {x : X} (hxcl : x ∈ closure s) (hxD : x ∈ D)
      (hxthird : x ∉ Dthird) : cap ≤ localExteriorBarrier c z0 v x := by
    apply hcapShell x
    refine ⟨hxcl, ?_⟩
    have hxdata := (chartClosedDisk_mem_iff hball).mp hxD
    refine ⟨c x, ⟨hxdata.2, ?_⟩, c.left_inv hxdata.1⟩
    intro hxball
    apply hxthird
    exact (chartClosedDisk_mem_iff hballThird).mpr
      ⟨hxdata.1, ball_subset_closedBall hxball⟩
  have hBcontinuous : ContinuousOn B (closure s) := by
    apply ContinuousOn.piecewise
    · rintro x ⟨hxcl, hxfrontier⟩
      have hxD : x ∈ D := by
        rw [← hDclosed.closure_eq]
        exact frontier_subset_closure hxfrontier
      have hxsphere : c x ∈ sphere z0 R :=
        chartClosedDisk_frontier_coordinate_mem_sphere hball hxfrontier
      have hxthird : x ∉ Dthird := by
        intro hxsmall
        have hsmall := mem_closedBall.mp
          ((chartClosedDisk_mem_iff hballThird).mp hxsmall |>.2)
        rw [mem_sphere] at hxsphere
        linarith
      rw [min_eq_right (hcap_of_mem_shell hxcl hxD hxthird)]
    · exact ((continuousOn_localExteriorBarrier c z0 v).inf continuousOn_const).mono
        (fun x hx ↦ (chartClosedDisk_mem_iff hball).mp
          (by rw [hDclosed.closure_eq] at hx; exact hx.2) |>.1)
    · exact continuousOn_const
  have hBnonnegative : ∀ x ∈ closure s, 0 ≤ B x := by
    intro x _
    by_cases hxD : x ∈ D
    · have hxDraw : x ∈ chartClosedDisk c z0 R := hxD
      change 0 ≤ cappedExteriorBarrier c z0 v R cap x
      rw [cappedExteriorBarrier, piecewise_eq_of_mem _ _ _ hxDraw]
      exact le_min (localExteriorBarrier_nonnegative c z0 v x) hcap.le
    · have hxDraw : x ∉ chartClosedDisk c z0 R := hxD
      change 0 ≤ cappedExteriorBarrier c z0 v R cap x
      rw [cappedExteriorBarrier, piecewise_eq_of_notMem _ _ _ hxDraw]
      exact hcap.le
  have hqD : q ∈ D := by
    apply (chartClosedDisk_mem_iff hball).mpr
    exact ⟨hqsource, mem_closedBall_self hR.le⟩
  have hBzero : B q = 0 := by
    have hqDraw : q ∈ chartClosedDisk c z0 R := hqD
    change cappedExteriorBarrier c z0 v R cap q = 0
    rw [cappedExteriorBarrier, piecewise_eq_of_mem _ _ _ hqDraw]
    have hlocal : localExteriorBarrier c z0 v q = 0 := by
      simp [localExteriorBarrier, exteriorSlitCoordinate, slitRootBarrier, z0]
    rw [hlocal, min_eq_left hcap.le]
  have hBpositive : ∀ x ∈ closure s, x ≠ q → 0 < B x := by
    intro x hxcl hxq
    by_cases hxD : x ∈ D
    · have hxDraw : x ∈ chartClosedDisk c z0 R := hxD
      change 0 < cappedExteriorBarrier c z0 v R cap x
      rw [cappedExteriorBarrier, piecewise_eq_of_mem _ _ _ hxDraw, lt_min_iff]
      refine ⟨?_, hcap⟩
      change 0 < slitRootBarrier (exteriorSlitCoordinate z0 v (c x))
      rw [slitRootBarrier_pos_iff]
      exact exteriorSlitCoordinate_mem_slitPlane_of_mem_chartClosedDisk
        (c := c) hv hr hR hRlt hball hqsource hclosureK hray hxcl hxD hxq
    · have hxDraw : x ∉ chartClosedDisk c z0 R := hxD
      change 0 < cappedExteriorBarrier c z0 v R cap x
      rw [cappedExteriorBarrier, piecewise_eq_of_notMem _ _ _ hxDraw]
      exact hcap
  have hBsuper : Rado.SurfaceSubharmonicOn (fun x ↦ -B x) s := by
    apply Rado.SurfaceSubharmonicOn.of_locally
    intro x hxs
    by_cases hxhalf : x ∈ Dhalf
    · let V := s ∩ (c.symm '' ball z0 R)
      have hVopen : IsOpen V := hs.inter
        (c.symm.isOpen_image_of_subset_source isOpen_ball
          (ball_subset_closedBall.trans hball))
      have hxdata := (chartClosedDisk_mem_iff hballHalf).mp hxhalf
      have hxball : c x ∈ ball z0 R := by
        apply mem_ball.mpr
        exact (mem_closedBall.mp hxdata.2).trans_lt (by linarith)
      have hxV : x ∈ V :=
        ⟨hxs, c x, hxball, c.left_inv hxdata.1⟩
      have hVD : V ⊆ D := by
        rintro y ⟨_, z, hz, rfl⟩
        exact ⟨z, ball_subset_closedBall hz, rfl⟩
      have hVsource : V ⊆ c.source := hVD.trans (chartClosedDisk_subset_source hball)
      have hVslit : ∀ y ∈ V,
          exteriorSlitCoordinate z0 v (c y) ∈ Complex.slitPlane := by
        intro y hy
        exact exteriorSlitCoordinate_mem_slitPlane_of_mem_chartClosedDisk
          (c := c) hv hr hR hRlt hball hqsource hclosureK hray
            (subset_closure hy.1) (hVD hy) (by
            intro hyq
            exact hqnot (hyq ▸ hy.1))
      have hlocalHarm := surfaceHarmonicOn_localExteriorBarrier
        (c := c) (z0 := z0) (v := v) (s := V)
        hc hVsource hVslit
      have hraw : Rado.SurfaceSubharmonicOn
          (fun y ↦ max (-localExteriorBarrier c z0 v y) (-cap)) V :=
        hlocalHarm.neg.surfaceSubharmonicOn.max
          (SurfaceSubharmonicOn.const (-cap) V)
      refine ⟨V, hVopen, hxV, inter_subset_left, ?_⟩
      apply Rado.surfaceSubharmonicOn_congr hraw
      intro y hyV
      have hyDraw : y ∈ chartClosedDisk c z0 R := hVD hyV
      change -cappedExteriorBarrier c z0 v R cap y =
        max (-localExteriorBarrier c z0 v y) (-cap)
      rw [cappedExteriorBarrier, piecewise_eq_of_mem _ _ _ hyDraw]
      by_cases hle : localExteriorBarrier c z0 v y ≤ cap
      · rw [min_eq_left hle, max_eq_left (neg_le_neg hle)]
      · have hge : cap ≤ localExteriorBarrier c z0 v y := le_of_not_ge hle
        rw [min_eq_right hge, max_eq_right (neg_le_neg hge)]
    · let V := s ∩ Dthirdᶜ
      have hVopen : IsOpen V := hs.inter hDthirdClosed.isOpen_compl
      have hxthird : x ∉ Dthird := by
        intro hxt
        apply hxhalf
        have hxtdata := (chartClosedDisk_mem_iff hballThird).mp hxt
        apply (chartClosedDisk_mem_iff hballHalf).mpr
        exact ⟨hxtdata.1, closedBall_subset_closedBall (by linarith : R / 3 ≤ R / 2)
          hxtdata.2⟩
      have hxV : x ∈ V := ⟨hxs, hxthird⟩
      have hBeq : EqOn (fun y ↦ -B y) (fun _ ↦ -cap) V := by
        intro y hyV
        by_cases hyD : y ∈ D
        · have hyDraw : y ∈ chartClosedDisk c z0 R := hyD
          change -cappedExteriorBarrier c z0 v R cap y = -cap
          rw [cappedExteriorBarrier, piecewise_eq_of_mem _ _ _ hyDraw,
            min_eq_right (hcap_of_mem_shell (subset_closure hyV.1) hyD hyV.2)]
        · have hyDraw : y ∉ chartClosedDisk c z0 R := hyD
          change -cappedExteriorBarrier c z0 v R cap y = -cap
          rw [cappedExteriorBarrier, piecewise_eq_of_notMem _ _ _ hyDraw]
      refine ⟨V, hVopen, hxV, inter_subset_left, ?_⟩
      exact Rado.surfaceSubharmonicOn_congr
        (SurfaceSubharmonicOn.const (-cap) V) hBeq
  exact ⟨{
    value := B
    continuousOn := hBcontinuous
    nonnegative := hBnonnegative
    zero := hBzero
    positive_off := hBpositive
    neg_subharmonic := hBsuper
  }⟩

/-- A short exterior ray in the canonical holomorphic chart gives a global positive
superharmonic barrier. -/
theorem exists_surfaceBarrier_of_exterior_coordinate_ray
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold mℂ 1 X]
    {K s : Set X} {q : X}
    (hs : IsOpen s) (hcompact : IsCompact (closure s))
    (hclosureK : closure s ⊆ K) (hqnot : q ∉ s)
    {v : ℂ} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r)
    (hray : ∀ t : ℝ, 0 < t → t < r →
      let z := chartAt ℂ q q + (t : ℂ) * v
      z ∈ (chartAt ℂ q).target ∧ (chartAt ℂ q).symm z ∉ K) :
    Nonempty (SurfaceBarrier s q) := by
  exact exists_surfaceBarrier_of_chart_exterior_coordinate_ray
    (chartAt ℂ q) (Rado.chartAt_mem_riemannAtlas q) (mem_chart_source ℂ q)
    hs hcompact hclosureK hqnot hv hr hray

/-- Every frontier point of an ambient real-C¹ compact surface supplies a barrier for any open
subdomain whose closure stays in the carrier and does not contain that point. -/
theorem exists_surfaceBarrier_of_mem_frontier_carrier
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold mℂ 1 X]
    (K : AmbientC1CompactSurface X) {s : Set X} {q : X}
    (hs : IsOpen s) (hcompact : IsCompact (closure s))
    (hclosure : closure s ⊆ K.carrier) (hq : q ∈ frontier K.carrier)
    (hqnot : q ∉ s) : Nonempty (SurfaceBarrier s q) := by
  obtain ⟨e, hqe, himage⟩ := K.exists_ambient_halfPlane_model hq
  obtain ⟨v, hv, r, hr, hray⟩ :=
    exists_exterior_coordinate_ray e hqe himage hq
  exact exists_surfaceBarrier_of_exterior_coordinate_ray hs hcompact hclosure hqnot
    hv hr hray



end

end Submission.BorderedDiskUniformization
