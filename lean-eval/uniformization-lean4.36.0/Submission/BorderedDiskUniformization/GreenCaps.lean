import Submission.BorderedDiskUniformization.Domains

/-!
# Overlapping Green-function caps

The logarithmic pole and the normalized harmonic measure live on overlapping
coordinate regions.  Taking their minimum on that overlap produces a
superharmonic majorant without a boundary-derivative gluing theorem.
-/

open LeanEval.Geometry Set Topology Metric Filter
open scoped Manifold Topology

namespace Submission.BorderedDiskUniformization

open Submission ComplexCoordinateDisk Rado

noncomputable section

/-- The logarithmic pole normalized to have value `C` on the boundary of the
concentric half-disk. -/
def poleLog
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (Dplus : ComplexCoordinateDisk X) (C : ℝ) (x : X) : ℝ :=
  C + Real.log (Dplus.radius / 2) -
    Real.log ‖Dplus.chart x - Dplus.chart Dplus.center‖

/-- The logarithmic pole is harmonic wherever its coordinate is nonzero. -/
theorem surfaceHarmonicOn_poleLog
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold mℂ 1 X]
    (Dplus : ComplexCoordinateDisk X) (C : ℝ) :
    SurfaceHarmonicOn (poleLog Dplus C)
      (Dplus.chart.source \ {Dplus.center}) := by
  apply SurfaceHarmonicOn.of_chartwise
  intro x hx
  let e := Dplus.chart
  have he : e ∈ riemannAtlas X := chartAt_mem_riemannAtlas Dplus.center
  have hxe : x ∈ e.source := hx.1
  refine ⟨e, he, hxe, ?_⟩
  have hecenter : Dplus.center ∈ e.source := mem_chart_source ℂ Dplus.center
  have hcoord_ne : e x - e Dplus.center ≠ 0 := by
    rw [sub_ne_zero]
    intro heq
    exact hx.2 (e.injOn hxe hecenter heq)
  have hlog : InnerProductSpace.HarmonicAt
      (fun z : ℂ ↦ Real.log ‖z - e Dplus.center‖) (e x) :=
    (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm hcoord_ne
  have hplanar : InnerProductSpace.HarmonicAt
      (fun z : ℂ ↦ C + Real.log (Dplus.radius / 2) -
        Real.log ‖z - e Dplus.center‖) (e x) := by
    rw [show (fun z : ℂ ↦ C + Real.log (Dplus.radius / 2) -
        Real.log ‖z - e Dplus.center‖) =
      (fun _ : ℂ ↦ C + Real.log (Dplus.radius / 2)) -
        (fun z : ℂ ↦ Real.log ‖z - e Dplus.center‖) by rfl]
    exact (InnerProductSpace.harmonicAt_const
      (C + Real.log (Dplus.radius / 2))).sub hlog
  have hcongr : poleLog Dplus C ∘ e.symm =ᶠ[𝓝 (e x)]
      fun z : ℂ ↦ C + Real.log (Dplus.radius / 2) -
        Real.log ‖z - e Dplus.center‖ := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hxe)] with z hz
    change C + Real.log (Dplus.radius / 2) -
        Real.log ‖e (e.symm z) - e Dplus.center‖ = _
    rw [e.right_inv hz]
  exact (InnerProductSpace.harmonicAt_congr_nhds hcongr).mpr hplanar

namespace SurfaceHarmonicOn

theorem add {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {u v : X → ℝ} {s : Set X} (hu : SurfaceHarmonicOn u s)
    (hv : SurfaceHarmonicOn v s) :
    SurfaceHarmonicOn (fun x ↦ u x + v x) s := by
  intro e he z hz
  have h := (hu e he z hz).add (hv e he z hz)
  exact InnerProductSpace.harmonicAt_congr_nhds
    (Filter.Eventually.of_forall fun _ ↦ rfl) |>.mpr h

theorem nonneg_smul {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {u : X → ℝ} {s : Set X} (hu : SurfaceHarmonicOn u s)
    {c : ℝ} (_hc : 0 ≤ c) : SurfaceHarmonicOn (fun x ↦ c * u x) s := by
  intro e he z hz
  have h : InnerProductSpace.HarmonicAt (c • (u ∘ e.symm)) z :=
    (hu e he z hz).const_smul
  exact InnerProductSpace.harmonicAt_congr_nhds
    (Filter.Eventually.of_forall fun _ ↦ rfl) |>.mpr h

end SurfaceHarmonicOn

/-- A real function is superharmonic when its negative is subharmonic. -/
def SurfaceSuperharmonicOn
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (u : X → ℝ) (s : Set X) : Prop :=
  Rado.SurfaceSubharmonicOn (fun x ↦ -u x) s

/-- The pointwise minimum of two harmonic functions is superharmonic. -/
theorem surfaceSuperharmonicOn_min
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold mℂ 1 X]
    {u v : X → ℝ} {s : Set X} (hu : SurfaceHarmonicOn u s)
    (hv : SurfaceHarmonicOn v s) :
    SurfaceSuperharmonicOn (fun x ↦ min (u x) (v x)) s := by
  have hmax := hu.neg.surfaceSubharmonicOn.max hv.neg.surfaceSubharmonicOn
  exact Rado.surfaceSubharmonicOn_congr hmax fun x _ ↦ by
    simp only [Pi.neg_apply]
    exact (max_neg_neg (u x) (v x)).symm

theorem SurfaceHarmonicOn.surfaceSuperharmonicOn
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold mℂ 1 X]
    {u : X → ℝ} {s : Set X} (hu : SurfaceHarmonicOn u s) :
    SurfaceSuperharmonicOn u s :=
  hu.neg.surfaceSubharmonicOn

/-- The boundary of the buffered disk lies in the annulus cut out by its
concentric half-disk. -/
theorem boundaryCarrier_subset_coordinateAnnulus_half
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    (K : AmbientC1CompactSurface X) (Dplus : ComplexCoordinateDisk X)
    (hDplusK : Dplus.carrier ⊆ interior K.carrier) :
    Dplus.boundaryCarrier ⊆ coordinateAnnulus K (halfCoordinateDisk Dplus) := by
  intro x hx
  refine ⟨hDplusK (by
    rw [Dplus.carrier_eq_openCarrier_union_boundaryCarrier]
    exact Or.inr hx), ?_⟩
  rintro hxhalf
  obtain ⟨z, hz, rfl⟩ := hx
  have hzt : z ∈ Dplus.chart.target := Dplus.sphere_subset_target hz
  have hxsource : Dplus.chart.symm z ∈ (halfCoordinateDisk Dplus).chart.source :=
    Dplus.chart.map_target hzt
  have hzhalf := Metric.mem_closedBall.mp
    (((halfCoordinateDisk Dplus).isImage_carrier.apply_mem_iff hxsource).mpr hxhalf)
  have hzhalf' : dist (Dplus.chart (Dplus.chart.symm z))
      (Dplus.chart Dplus.center) ≤ Dplus.radius / 2 := by
    simpa [halfCoordinateDisk] using hzhalf
  rw [Dplus.chart.right_inv hzt] at hzhalf'
  rw [mem_sphere] at hz
  linarith [Dplus.radius_pos, hzhalf']

/-- On the inner half-radius circle the normalized logarithmic pole has value
exactly `C`. -/
theorem poleLog_eq_on_half_boundary
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (Dplus : ComplexCoordinateDisk X) (C : ℝ) {x : X}
    (hx : x ∈ (halfCoordinateDisk Dplus).boundaryCarrier) :
    poleLog Dplus C x = C := by
  obtain ⟨z, hz, rfl⟩ := hx
  change z ∈ sphere (Dplus.chart Dplus.center) (Dplus.radius / 2) at hz
  have hzt : z ∈ Dplus.chart.target := by
    apply Dplus.closedBall_subset_target
    exact ball_subset_closedBall (by
      rw [mem_ball]
      have := mem_sphere.mp hz
      linarith [Dplus.radius_pos])
  have hnorm : ‖z - Dplus.chart Dplus.center‖ = Dplus.radius / 2 := by
    simpa [dist_eq_norm] using (mem_sphere.mp hz)
  change poleLog Dplus C (Dplus.chart.symm z) = C
  rw [poleLog, Dplus.chart.right_inv hzt, hnorm]
  ring

/-- On the outer buffered circle the normalized logarithmic pole has the
constant value `C - log 2`. -/
theorem poleLog_eq_on_outer_boundary
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (Dplus : ComplexCoordinateDisk X) (C : ℝ) {x : X}
    (hx : x ∈ Dplus.boundaryCarrier) :
    poleLog Dplus C x = C - Real.log 2 := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hzt : z ∈ Dplus.chart.target := Dplus.sphere_subset_target hz
  have hnorm : ‖z - Dplus.chart Dplus.center‖ = Dplus.radius := by
    simpa [dist_eq_norm] using (mem_sphere.mp hz)
  rw [poleLog, Dplus.chart.right_inv hzt, hnorm,
    Real.log_div Dplus.radius_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- Changing the normalization constant translates the logarithmic pole. -/
theorem poleLog_eq_poleLog_zero_add
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (Dplus : ComplexCoordinateDisk X) (C : ℝ) (x : X) :
    poleLog Dplus C x = poleLog Dplus 0 x + C := by
  simp only [poleLog]
  ring

/-- A normalization larger than `log 2` makes the logarithmic pole positive
throughout the punctured buffered disk. -/
theorem poleLog_pos_of_mem_openCarrier
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (Dplus : ComplexCoordinateDisk X) {C : ℝ}
    (hC : Real.log 2 < C) {x : X} (hx : x ∈ Dplus.openCarrier)
    (hxne : x ≠ Dplus.center) : 0 < poleLog Dplus C x := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hzt : z ∈ Dplus.chart.target := Dplus.openBall_subset_target hz
  have hzcenter : z ≠ Dplus.chart Dplus.center := by
    intro heq
    apply hxne
    rw [heq]
    exact Dplus.chart.left_inv (mem_chart_source ℂ Dplus.center)
  have hnormpos : 0 < ‖z - Dplus.chart Dplus.center‖ := by
    simpa only [norm_pos_iff, sub_ne_zero] using hzcenter
  have hnormlt : ‖z - Dplus.chart Dplus.center‖ < Dplus.radius := by
    simpa only [mem_ball, dist_eq_norm] using hz
  have hloglt := Real.log_lt_log hnormpos hnormlt
  rw [poleLog, Dplus.chart.right_inv hzt,
    Real.log_div Dplus.radius_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  linarith

/-- The zero-normalized logarithmic pole is positive on the punctured
concentric half-disk. -/
theorem poleLog_zero_pos_of_mem_half_openCarrier
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (Dplus : ComplexCoordinateDisk X) {x : X}
    (hx : x ∈ (halfCoordinateDisk Dplus).openCarrier)
    (hxne : x ≠ Dplus.center) : 0 < poleLog Dplus 0 x := by
  have hchart : (halfCoordinateDisk Dplus).chart = Dplus.chart := rfl
  obtain ⟨z, hz, rfl⟩ := hx
  rw [hchart] at hz hxne ⊢
  have hzt : z ∈ Dplus.chart.target := by
    apply Dplus.openBall_subset_target
    exact ball_subset_ball (show Dplus.radius / 2 ≤ Dplus.radius by
      linarith [Dplus.radius_pos]) (by
        simpa only [halfCoordinateDisk_center, halfCoordinateDisk_radius] using hz)
  have hzcenter : z ≠ Dplus.chart Dplus.center := by
    intro heq
    apply hxne
    rw [heq]
    exact Dplus.chart.left_inv (mem_chart_source ℂ Dplus.center)
  have hnormpos : 0 < ‖z - Dplus.chart Dplus.center‖ := by
    simpa only [norm_pos_iff, sub_ne_zero] using hzcenter
  have hnormlt : ‖z - Dplus.chart Dplus.center‖ < Dplus.radius / 2 := by
    simpa only [halfCoordinateDisk_center, halfCoordinateDisk_radius,
      mem_ball, dist_eq_norm] using hz
  have hloglt := Real.log_lt_log hnormpos hnormlt
  rw [poleLog, Dplus.chart.right_inv hzt]
  linarith

/-- Positivity of the zero-normalized logarithmic pole detects the smaller
concentric open half-disk. -/
theorem mem_halfCoordinateDisk_openCarrier_of_poleLog_pos
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (Dplus : ComplexCoordinateDisk X) {x : X}
    (hx : x ∈ Dplus.openCarrier) (hxne : x ≠ Dplus.center)
    (hpos : 0 < poleLog Dplus 0 x) :
    x ∈ (halfCoordinateDisk Dplus).openCarrier := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hzt : z ∈ Dplus.chart.target := Dplus.openBall_subset_target hz
  have hzcenter : z ≠ Dplus.chart Dplus.center := by
    intro heq
    apply hxne
    rw [heq]
    exact Dplus.chart.left_inv (mem_chart_source ℂ Dplus.center)
  have hnormpos : 0 < ‖z - Dplus.chart Dplus.center‖ := by
    simpa only [norm_pos_iff, sub_ne_zero] using hzcenter
  have hloglt : Real.log ‖z - Dplus.chart Dplus.center‖ <
      Real.log (Dplus.radius / 2) := by
    rw [poleLog, Dplus.chart.right_inv hzt] at hpos
    linarith
  have hnormlt : ‖z - Dplus.chart Dplus.center‖ < Dplus.radius / 2 :=
    (Real.log_lt_log_iff hnormpos (half_pos Dplus.radius_pos)).mp hloglt
  refine ⟨z, ?_, rfl⟩
  change dist z (Dplus.chart Dplus.center) < Dplus.radius / 2
  simpa only [dist_eq_norm] using hnormlt

open Classical in
/-- A subharmonic logarithmic lower cap, truncated to zero before leaving the
buffered coordinate disk. -/
def greenLowerCap
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (Dplus : ComplexCoordinateDisk X) (x : X) : ℝ :=
  if x ∈ Dplus.openCarrier then max (poleLog Dplus 0 x) 0 else 0

/-- The truncated logarithmic lower cap is subharmonic off its pole. -/
theorem greenLowerCap_surfaceSubharmonicOn
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold mℂ 1 X]
    (Dplus : ComplexCoordinateDisk X) (U : Set X) (hU : IsOpen U)
    (hDplusU : Dplus.carrier ⊆ U) :
    SurfaceSubharmonicOn (greenLowerCap Dplus) (U \ {Dplus.center}) := by
  classical
  apply SurfaceSubharmonicOn.of_locally
  intro x hx
  by_cases hxopen : x ∈ Dplus.openCarrier
  · let V := Dplus.openCarrier \ {Dplus.center}
    have hVopen : IsOpen V := Dplus.isOpen_openCarrier.sdiff isClosed_singleton
    have hxV : x ∈ V := ⟨hxopen, hx.2⟩
    have hVs : V ⊆ U \ {Dplus.center} := by
      intro y hy
      exact ⟨hDplusU (Dplus.openCarrier_subset_carrier hy.1), hy.2⟩
    have hpole := (surfaceHarmonicOn_poleLog Dplus 0).mono
      (show V ⊆ Dplus.chart.source \ {Dplus.center} by
        intro y hy
        exact ⟨Dplus.carrier_subset_source
          (Dplus.openCarrier_subset_carrier hy.1), hy.2⟩)
    have hmax := hpole.surfaceSubharmonicOn.max
      (SurfaceSubharmonicOn.const 0 V)
    refine ⟨V, hVopen, hxV, hVs, ?_⟩
    exact Rado.surfaceSubharmonicOn_congr hmax fun y hy ↦ by
      rw [greenLowerCap, if_pos hy.1]
  · by_cases hxcarrier : x ∈ Dplus.carrier
    · have hxboundary : x ∈ Dplus.boundaryCarrier := by
        rw [Dplus.carrier_eq_openCarrier_union_boundaryCarrier] at hxcarrier
        exact hxcarrier.resolve_left hxopen
      have hxsource : x ∈ Dplus.chart.source := Dplus.boundaryCarrier_subset_source hxboundary
      have hxne : x ≠ Dplus.center := hx.2
      have hdomain : x ∈ Dplus.chart.source \ {Dplus.center} := ⟨hxsource, hxne⟩
      have hpoleCont : ContinuousAt (poleLog Dplus 0) x :=
        ((surfaceHarmonicOn_poleLog Dplus 0).continuousOn x hdomain).continuousAt
          ((Dplus.chart.open_source.sdiff isClosed_singleton).mem_nhds hdomain)
      have hpoleNeg : poleLog Dplus 0 x < 0 := by
        rw [poleLog_eq_on_outer_boundary Dplus 0 hxboundary]
        simpa using neg_neg_of_pos (Real.log_pos one_lt_two)
      have hnegN : {y | poleLog Dplus 0 y < 0} ∈ 𝓝 x :=
        hpoleCont (isOpen_Iio.mem_nhds hpoleNeg)
      have hsN : U \ {Dplus.center} ∈ 𝓝 x :=
        (hU.sdiff isClosed_singleton).mem_nhds hx
      obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_nhds_iff.mp (inter_mem hnegN hsN)
      refine ⟨V, hVopen, hxV, fun y hy ↦ (hVsub hy).2, ?_⟩
      apply Rado.surfaceSubharmonicOn_congr (SurfaceSubharmonicOn.const 0 V)
      intro y hy
      simp only [greenLowerCap]
      split_ifs with hyopen
      · rw [max_eq_right (le_of_lt (hVsub hy).1)]
      · rfl
    · let V := Dplus.carrierᶜ ∩ (U \ {Dplus.center})
      have hVopen : IsOpen V :=
        Dplus.isCompact_carrier.isClosed.isOpen_compl.inter
          (hU.sdiff isClosed_singleton)
      have hxV : x ∈ V := ⟨hxcarrier, hx⟩
      refine ⟨V, hVopen, hxV, inter_subset_right, ?_⟩
      apply Rado.surfaceSubharmonicOn_congr (SurfaceSubharmonicOn.const 0 V)
      intro y hy
      rw [greenLowerCap, if_neg]
      exact fun hyopen ↦ hy.1 (Dplus.openCarrier_subset_carrier hyopen)

open Classical in
/-- The upper cap uses the pole inside the half-disk, the minimum of the pole
and a scaled harmonic measure on the overlap, and the harmonic measure outside
the buffered disk. -/
def greenUpperCap
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (Dplus : ComplexCoordinateDisk X) (C T : ℝ) (v : X → ℝ) (x : X) : ℝ :=
  if x ∈ (halfCoordinateDisk Dplus).openCarrier then poleLog Dplus C x
  else if x ∈ Dplus.openCarrier then min (poleLog Dplus C x) (T * v x)
  else T * v x

/-- Local gluing of the two overlapping harmonic majorants.  Strict ordering
on the two coordinate circles makes the three-piece cap superharmonic. -/
theorem greenUpperCap_surfaceSuperharmonicOn
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold mℂ 1 X]
    (K : AmbientC1CompactSurface X) (Dplus : ComplexCoordinateDisk X)
    (hDplusK : Dplus.carrier ⊆ interior K.carrier)
    (C T : ℝ) (hT : 0 ≤ T) (v : X → ℝ)
    (hv : SurfaceHarmonicOn v
      (coordinateAnnulus K (halfCoordinateDisk Dplus)))
    (hvcont : ContinuousOn v
      (closure (coordinateAnnulus K (halfCoordinateDisk Dplus))))
    (hinner : ∀ x ∈ (halfCoordinateDisk Dplus).boundaryCarrier,
      poleLog Dplus C x < T * v x)
    (houter : ∀ x ∈ Dplus.boundaryCarrier,
      T * v x < poleLog Dplus C x) :
    SurfaceSuperharmonicOn (greenUpperCap Dplus C T v)
      (interior K.carrier \ {Dplus.center}) := by
  classical
  let D := halfCoordinateDisk Dplus
  let U := interior K.carrier
  let s := coordinateAnnulus K D
  let A : X → ℝ := poleLog Dplus C
  let B : X → ℝ := fun x ↦ T * v x
  have hDK : D.carrier ⊆ U :=
    (halfCoordinateDisk_carrier_subset_interior Dplus).trans
      (interior_subset.trans hDplusK)
  have hDcarrierPlus : D.carrier ⊆ Dplus.carrier := by
    intro y hy
    exact interior_subset (halfCoordinateDisk_carrier_subset_interior Dplus hy)
  have hvD : SurfaceHarmonicOn v s := by
    simpa [s, D] using hv
  have hvcontD : ContinuousOn v (closure s) := by
    simpa [s, D] using hvcont
  have hAharm : SurfaceHarmonicOn A (Dplus.chart.source \ {Dplus.center}) :=
    surfaceHarmonicOn_poleLog Dplus C
  have hBharm : SurfaceHarmonicOn B s := by
    simpa [B] using SurfaceHarmonicOn.nonneg_smul hvD hT
  change SurfaceSubharmonicOn (fun x ↦ -greenUpperCap Dplus C T v x)
    (U \ {Dplus.center})
  apply SurfaceSubharmonicOn.of_locally
  intro x hx
  by_cases hxDopen : x ∈ D.openCarrier
  · let V := D.openCarrier \ {Dplus.center}
    have hVopen : IsOpen V := D.isOpen_openCarrier.sdiff isClosed_singleton
    have hxV : x ∈ V := ⟨hxDopen, hx.2⟩
    have hVs : V ⊆ U \ {Dplus.center} := fun y hy ↦
      ⟨hDK (D.openCarrier_subset_carrier hy.1), hy.2⟩
    have hAV := hAharm.mono (fun y (hy : y ∈ V) ↦
      ⟨Dplus.carrier_subset_source
        (hDcarrierPlus (D.openCarrier_subset_carrier hy.1)), hy.2⟩)
    refine ⟨V, hVopen, hxV, hVs, ?_⟩
    apply Rado.surfaceSubharmonicOn_congr hAV.neg.surfaceSubharmonicOn
    intro y hy
    simp [greenUpperCap, D, A, hy.1]
  · by_cases hxDcarrier : x ∈ D.carrier
    · have hxDboundary : x ∈ D.boundaryCarrier := by
        rw [D.carrier_eq_openCarrier_union_boundaryCarrier] at hxDcarrier
        exact hxDcarrier.resolve_left hxDopen
      have hxPlusOpen : x ∈ Dplus.openCarrier := by
        rw [← Dplus.interior_carrier_eq]
        exact halfCoordinateDisk_carrier_subset_interior Dplus hxDcarrier
      have hxcl : x ∈ closure s := by
        rw [closure_coordinateAnnulus_eq K D hDK]
        exact ⟨interior_subset (hDK hxDcarrier), hxDopen⟩
      have hxAdomain : x ∈ Dplus.chart.source \ {Dplus.center} :=
        ⟨Dplus.carrier_subset_source
          (Dplus.openCarrier_subset_carrier hxPlusOpen), hx.2⟩
      have hAcont : ContinuousAt A x :=
        (hAharm.continuousOn x hxAdomain).continuousAt
          ((Dplus.chart.open_source.sdiff isClosed_singleton).mem_nhds hxAdomain)
      have hBcont : ContinuousWithinAt B (closure s) x := by
        change ContinuousWithinAt ((fun _ : X ↦ T) * v) (closure s) x
        exact continuousWithinAt_const.mul (hvcontD x hxcl)
      have hlt : A x < B x := by simpa [A, B, D] using hinner x hxDboundary
      have hevent : {y | A y < B y} ∈ 𝓝[closure s] x :=
        hAcont.continuousWithinAt.eventually_lt hBcont hlt
      obtain ⟨N, hNopen, hxN, hNsub⟩ := mem_nhdsWithin.mp hevent
      let V := N ∩ Dplus.openCarrier ∩ (U \ {Dplus.center})
      have hVopen : IsOpen V :=
        (hNopen.inter Dplus.isOpen_openCarrier).inter
          (isOpen_interior.sdiff isClosed_singleton)
      have hxV : x ∈ V := ⟨⟨hxN, hxPlusOpen⟩, hx⟩
      refine ⟨V, hVopen, hxV, inter_subset_right, ?_⟩
      have hAV := hAharm.mono (fun y (hy : y ∈ V) ↦
        ⟨Dplus.carrier_subset_source
          (Dplus.openCarrier_subset_carrier hy.1.2), hy.2.2⟩)
      apply Rado.surfaceSubharmonicOn_congr hAV.neg.surfaceSubharmonicOn
      intro y hy
      by_cases hyDopen : y ∈ (halfCoordinateDisk Dplus).openCarrier
      · simp only [greenUpperCap, if_pos hyDopen, Pi.neg_apply, A]
      · have hycl : y ∈ closure s := by
          rw [closure_coordinateAnnulus_eq K D hDK]
          exact ⟨interior_subset (hDplusK
            (Dplus.openCarrier_subset_carrier hy.1.2)), hyDopen⟩
        have hylt : A y < B y := hNsub ⟨hy.1.1, hycl⟩
        have hylt' : poleLog Dplus C y < T * v y := by
          simpa [A, B] using hylt
        simp only [greenUpperCap, if_neg hyDopen, if_pos hy.1.2,
          min_eq_left hylt'.le, Pi.neg_apply, A]
    · by_cases hxPlusOpen : x ∈ Dplus.openCarrier
      · let V := (Dplus.openCarrier ∩ D.carrierᶜ) ∩ U
        have hVopen : IsOpen V :=
          (Dplus.isOpen_openCarrier.inter D.isCompact_carrier.isClosed.isOpen_compl).inter
            isOpen_interior
        have hxV : x ∈ V := ⟨⟨hxPlusOpen, hxDcarrier⟩, hx.1⟩
        have hVs : V ⊆ U \ {Dplus.center} := by
          intro y hy
          refine ⟨hy.2, ?_⟩
          intro hyc
          apply hy.1.2
          subst y
          exact interior_subset D.center_mem_interior
        have hVann : V ⊆ s := fun y hy ↦ ⟨hy.2, hy.1.2⟩
        have hAV := hAharm.mono (fun y (hy : y ∈ V) ↦
          ⟨Dplus.carrier_subset_source
            (Dplus.openCarrier_subset_carrier hy.1.1), hVs hy |>.2⟩)
        have hBV := hBharm.mono hVann
        refine ⟨V, hVopen, hxV, hVs, ?_⟩
        have hmin := surfaceSuperharmonicOn_min hAV hBV
        apply Rado.surfaceSubharmonicOn_congr hmin
        intro y hy
        have hyDopen : y ∉ (halfCoordinateDisk Dplus).openCarrier := by
          intro hyopen
          exact hy.1.2 (D.openCarrier_subset_carrier hyopen)
        simp only [greenUpperCap, if_neg hyDopen, if_pos hy.1.1, A, B]
      · by_cases hxPlusCarrier : x ∈ Dplus.carrier
        · have hxPlusBoundary : x ∈ Dplus.boundaryCarrier := by
            rw [Dplus.carrier_eq_openCarrier_union_boundaryCarrier] at hxPlusCarrier
            exact hxPlusCarrier.resolve_left hxPlusOpen
          have hxann : x ∈ s := by
            simpa [s, D] using
              boundaryCarrier_subset_coordinateAnnulus_half K Dplus hDplusK hxPlusBoundary
          have hxAdomain : x ∈ Dplus.chart.source \ {Dplus.center} :=
            ⟨Dplus.boundaryCarrier_subset_source hxPlusBoundary, hx.2⟩
          have hAcont : ContinuousAt A x :=
            (hAharm.continuousOn x hxAdomain).continuousAt
              ((Dplus.chart.open_source.sdiff isClosed_singleton).mem_nhds hxAdomain)
          have hBcont : ContinuousAt B x :=
            (hBharm.continuousOn x hxann).continuousAt
              ((isOpen_coordinateAnnulus K D).mem_nhds hxann)
          have hlt : B x < A x := by
            simpa [A, B] using houter x hxPlusBoundary
          have hevent : {y | B y < A y} ∈ 𝓝 x := hBcont.eventually_lt hAcont hlt
          have hsN : s ∈ 𝓝 x := (isOpen_coordinateAnnulus K D).mem_nhds hxann
          obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_nhds_iff.mp (inter_mem hevent hsN)
          have hVs : V ⊆ U \ {Dplus.center} := by
            intro y hy
            refine ⟨(hVsub hy).2.1, ?_⟩
            intro hyc
            apply (hVsub hy).2.2
            subst y
            exact interior_subset D.center_mem_interior
          refine ⟨V, hVopen, hxV, hVs, ?_⟩
          have hBV := hBharm.mono (fun y hy ↦ (hVsub hy).2)
          apply Rado.surfaceSubharmonicOn_congr hBV.neg.surfaceSubharmonicOn
          intro y hy
          simp only [Pi.neg_apply]
          have hyDopen : y ∉ (halfCoordinateDisk Dplus).openCarrier :=
            fun hyopen ↦ (hVsub hy).2.2 (D.openCarrier_subset_carrier hyopen)
          by_cases hyPlusOpen : y ∈ Dplus.openCarrier
          · have hylt : B y < A y := (hVsub hy).1
            rw [greenUpperCap, if_neg hyDopen, if_pos hyPlusOpen,
              min_eq_right hylt.le]
          · rw [greenUpperCap, if_neg hyDopen, if_neg hyPlusOpen]
        · let V := Dplus.carrierᶜ ∩ (U \ {Dplus.center})
          have hVopen : IsOpen V :=
            Dplus.isCompact_carrier.isClosed.isOpen_compl.inter
              (isOpen_interior.sdiff isClosed_singleton)
          have hxV : x ∈ V := ⟨hxPlusCarrier, hx⟩
          have hVs : V ⊆ U \ {Dplus.center} := inter_subset_right
          have hVann : V ⊆ s := by
            intro y hy
            exact ⟨hy.2.1, fun hyD ↦ hy.1 (hDcarrierPlus hyD)⟩
          refine ⟨V, hVopen, hxV, hVs, ?_⟩
          have hBV := hBharm.mono hVann
          apply Rado.surfaceSubharmonicOn_congr hBV.neg.surfaceSubharmonicOn
          intro y hy
          simp only [Pi.neg_apply]
          have hyPlusOpen : y ∉ Dplus.openCarrier := fun hyPlus ↦
            hy.1 (Dplus.openCarrier_subset_carrier hyPlus)
          have hyDopen : y ∉ (halfCoordinateDisk Dplus).openCarrier := fun hyD ↦
            hy.1 (hDcarrierPlus (D.openCarrier_subset_carrier hyD))
          rw [greenUpperCap, if_neg hyDopen, if_neg hyPlusOpen]

end

end Submission.BorderedDiskUniformization
