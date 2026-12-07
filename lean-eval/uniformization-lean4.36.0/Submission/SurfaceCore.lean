import Submission.RiemannSurface
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

open LeanEval.Geometry
open scoped Manifold

namespace Submission

open Set

/-- Polar coordinates restricted to a positive radial band in the complex plane. -/
noncomputable def complexRadialBandHomeomorph (r a b : ℝ) (hr : 0 < r) (ha : 0 < a) :
    Metric.sphere (0 : ℂ) r × Set.Ioo a b ≃ₜ
      {z : ℂ // a < ‖z‖ / r ∧ ‖z‖ / r < b} := by
  let H := homeomorphSphereProd ℂ r hr
  let includeBand : Metric.sphere (0 : ℂ) r × Set.Ioo a b →
      Metric.sphere (0 : ℂ) r × Set.Ioi (0 : ℝ) :=
    fun p => ⟨p.1, ⟨p.2, ha.trans p.2.2.1⟩⟩
  let forgetBand : {z : ℂ // a < ‖z‖ / r ∧ ‖z‖ / r < b} →
      ({0}ᶜ : Set ℂ) :=
    fun z => ⟨z, by
      intro hz
      have hz0 : (z : ℂ) = 0 := by simpa only [mem_singleton_iff] using hz
      have hnorm : ‖(z : ℂ)‖ = 0 := by rw [hz0, norm_zero]
      have : 0 < ‖(z : ℂ)‖ / r := ha.trans z.property.1
      rw [hnorm, zero_div] at this
      exact lt_irrefl 0 this⟩
  have hband (p : Metric.sphere (0 : ℂ) r × Set.Ioo a b) :
      a < ‖((H.symm (includeBand p) : ({0}ᶜ : Set ℂ)) : ℂ)‖ / r ∧
        ‖((H.symm (includeBand p) : ({0}ᶜ : Set ℂ)) : ℂ)‖ / r < b := by
    have hnorm :
        ‖((H.symm (includeBand p) : ({0}ᶜ : Set ℂ)) : ℂ)‖ / r =
          (p.2 : ℝ) := by
      dsimp [H, includeBand]
      rw [homeomorphSphereProd_symm_apply_coe, norm_smul]
      simp [norm_eq_of_mem_sphere p.1,
        abs_of_pos (ha.trans p.2.property.1), hr.ne']
    rw [hnorm]
    exact p.2.property
  have hback (z : {z : ℂ // a < ‖z‖ / r ∧ ‖z‖ / r < b}) :
      (H (forgetBand z)).2.1 ∈ Set.Ioo a b := by
    simpa [H, forgetBand] using z.property
  let toBand : Metric.sphere (0 : ℂ) r × Set.Ioo a b →
      {z : ℂ // a < ‖z‖ / r ∧ ‖z‖ / r < b} :=
    fun p => ⟨H.symm (includeBand p), hband p⟩
  let fromBand : {z : ℂ // a < ‖z‖ / r ∧ ‖z‖ / r < b} →
      Metric.sphere (0 : ℂ) r × Set.Ioo a b :=
    fun z => ⟨(H (forgetBand z)).1, ⟨(H (forgetBand z)).2, hback z⟩⟩
  refine
    { toFun := toBand
      invFun := fromBand
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro p
    have hforget : forgetBand (toBand p) =
        H.symm (includeBand p) := by
      apply Subtype.ext
      rfl
    apply Prod.ext
    · change (H (forgetBand (toBand p))).1 = p.1
      rw [hforget, H.apply_symm_apply]
    · apply Subtype.ext
      change (H (forgetBand (toBand p))).2.1 = p.2.1
      rw [hforget, H.apply_symm_apply]
  · intro z
    have hinclude : includeBand (fromBand z) = H (forgetBand z) := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        rfl
    apply Subtype.ext
    change ((H.symm (includeBand (fromBand z))) : ({0}ᶜ : Set ℂ)).1 = (z : ℂ)
    rw [hinclude, H.symm_apply_apply]
  · apply Continuous.subtype_mk
    have hinclude : Continuous includeBand := by
      dsimp [includeBand]
      fun_prop
    exact continuous_subtype_val.comp (H.symm.continuous.comp hinclude)
  · let hforget : Continuous forgetBand :=
      Continuous.subtype_mk continuous_subtype_val _
    let hH : Continuous (H ∘ forgetBand) := H.continuous.comp hforget
    exact (continuous_fst.comp hH).prodMk
      (Continuous.subtype_mk
        (continuous_subtype_val.comp (continuous_snd.comp hH)) _)

@[simp]
theorem complexRadialBandHomeomorph_apply_coe (r a b : ℝ)
    (hr : 0 < r) (ha : 0 < a)
    (p : Metric.sphere (0 : ℂ) r × Set.Ioo a b) :
    ((complexRadialBandHomeomorph r a b hr ha p :
      {z : ℂ // a < ‖z‖ / r ∧ ‖z‖ / r < b}) : ℂ) =
      (p.2 : ℝ) • (p.1 : ℂ) := by
  simp [complexRadialBandHomeomorph, homeomorphSphereProd_symm_apply_coe]

/-- Translate a radial band so that it is centered at an arbitrary complex point. -/
noncomputable def translateComplexRadialBandHomeomorph
    (c : ℂ) (r a b : ℝ) (hr : 0 < r) (ha : 0 < a) :
    Metric.sphere (0 : ℂ) r × Set.Ioo a b ≃ₜ
      {z : ℂ // a < ‖z - c‖ / r ∧ ‖z - c‖ / r < b} :=
  (complexRadialBandHomeomorph r a b hr ha).trans <|
    (Homeomorph.addRight c).subtype fun z => by
      simp only [Homeomorph.coe_addRight, add_sub_cancel_right]

@[simp]
theorem translateComplexRadialBandHomeomorph_apply_coe (c : ℂ) (r a b : ℝ)
    (hr : 0 < r) (ha : 0 < a)
    (p : Metric.sphere (0 : ℂ) r × Set.Ioo a b) :
    ((translateComplexRadialBandHomeomorph c r a b hr ha p :
      {z : ℂ // a < ‖z - c‖ / r ∧ ‖z - c‖ / r < b}) : ℂ) =
      (p.2 : ℝ) • (p.1 : ℂ) + c := by
  rw [translateComplexRadialBandHomeomorph, Homeomorph.trans_apply]
  simp

/-- The ordinary complex chart at `x`, postcomposed with the canonical real-linear
homeomorphism `ℂ ≃ₜ ℝ × ℝ`.  This makes the real two-dimensional local model explicit without
changing the chart source. -/
noncomputable def complexRealProdChartAt {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] (x : X) : OpenPartialHomeomorph X (ℝ × ℝ) :=
  (chartAt ℂ x).transHomeomorph Complex.equivRealProdCLM.toHomeomorph

@[simp]
theorem complexRealProdChartAt_source {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] (x : X) :
    (complexRealProdChartAt x).source = (chartAt ℂ x).source :=
  OpenPartialHomeomorph.transHomeomorph_source _ _

/-- A closed coordinate disk whose Euclidean closed disk stays inside one complex chart.
The carrier, interior, and boundary are defined below by transporting the corresponding
subsets of `ℂ` through the inverse chart. -/
structure ComplexCoordinateDisk (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] where
  center : X
  radius : ℝ
  radius_pos : 0 < radius
  closedBall_subset_target :
    Metric.closedBall (chartAt ℂ center center) radius ⊆ (chartAt ℂ center).target

namespace ComplexCoordinateDisk

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The complex chart used by a coordinate disk. -/
noncomputable abbrev chart (D : ComplexCoordinateDisk X) : OpenPartialHomeomorph X ℂ :=
  chartAt ℂ D.center

/-- The closed carrier of a coordinate disk. -/
noncomputable def carrier (D : ComplexCoordinateDisk X) : Set X :=
  D.chart.symm '' Metric.closedBall (D.chart D.center) D.radius

/-- The transported open disk. -/
noncomputable def openCarrier (D : ComplexCoordinateDisk X) : Set X :=
  D.chart.symm '' Metric.ball (D.chart D.center) D.radius

/-- The transported coordinate circle. -/
noncomputable def boundaryCarrier (D : ComplexCoordinateDisk X) : Set X :=
  D.chart.symm '' Metric.sphere (D.chart D.center) D.radius

theorem carrier_subset_source (D : ComplexCoordinateDisk X) :
    D.carrier ⊆ D.chart.source := by
  rw [carrier, D.chart.symm_image_eq_source_inter_preimage D.closedBall_subset_target]
  exact inter_subset_left

theorem openBall_subset_target (D : ComplexCoordinateDisk X) :
    Metric.ball (D.chart D.center) D.radius ⊆ D.chart.target :=
  Metric.ball_subset_closedBall.trans D.closedBall_subset_target

theorem sphere_subset_target (D : ComplexCoordinateDisk X) :
    Metric.sphere (D.chart D.center) D.radius ⊆ D.chart.target :=
  Metric.sphere_subset_closedBall.trans D.closedBall_subset_target

theorem boundaryCarrier_subset_source (D : ComplexCoordinateDisk X) :
    D.boundaryCarrier ⊆ D.chart.source := by
  rw [boundaryCarrier,
    D.chart.symm_image_eq_source_inter_preimage D.sphere_subset_target]
  exact inter_subset_left

/-- The chart identifies the coordinate sphere with the transported boundary circle. -/
noncomputable def sphereHomeomorphBoundary (D : ComplexCoordinateDisk X) :
    Metric.sphere (D.chart D.center) D.radius ≃ₜ D.boundaryCarrier :=
  D.chart.symm.homeomorphOfImageSubsetSource D.sphere_subset_target rfl

theorem isCompact_carrier (D : ComplexCoordinateDisk X) : IsCompact D.carrier :=
  (isCompact_closedBall _ _).image_of_continuousOn
    (D.chart.symm.continuousOn.mono D.closedBall_subset_target)

theorem isConnected_carrier (D : ComplexCoordinateDisk X) : IsConnected D.carrier :=
  (Metric.isConnected_closedBall D.radius_pos.le).image D.chart.symm
    (D.chart.symm.continuousOn.mono D.closedBall_subset_target)

theorem isCompact_boundaryCarrier (D : ComplexCoordinateDisk X) :
    IsCompact D.boundaryCarrier :=
  (isCompact_sphere _ _).image_of_continuousOn
    (D.chart.symm.continuousOn.mono D.sphere_subset_target)

theorem isConnected_boundaryCarrier (D : ComplexCoordinateDisk X) :
    IsConnected D.boundaryCarrier :=
  (isConnected_sphere (by simp [Complex.rank_real_complex])
      (D.chart D.center) D.radius_pos.le).image D.chart.symm
    (D.chart.symm.continuousOn.mono D.sphere_subset_target)

theorem isOpen_openCarrier (D : ComplexCoordinateDisk X) : IsOpen D.openCarrier :=
  D.chart.isOpen_image_symm_of_subset_target Metric.isOpen_ball D.openBall_subset_target

theorem openCarrier_subset_carrier (D : ComplexCoordinateDisk X) :
    D.openCarrier ⊆ D.carrier :=
  image_mono Metric.ball_subset_closedBall

theorem carrier_subset_openCarrier_of_center_eq
    (D E : ComplexCoordinateDisk X) (hc : D.center = E.center)
    (hr : D.radius < E.radius) :
    D.carrier ⊆ E.openCarrier := by
  rintro p ⟨z, hz, rfl⟩
  refine ⟨z, ?_, ?_⟩
  · change z ∈ Metric.closedBall ((chartAt ℂ D.center) D.center) D.radius at hz
    change z ∈ Metric.ball ((chartAt ℂ E.center) E.center) E.radius
    rw [← hc]
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    exact hz.trans_lt hr
  · change (chartAt ℂ E.center).symm z = (chartAt ℂ D.center).symm z
    rw [hc]

theorem isImage_carrier (D : ComplexCoordinateDisk X) :
    D.chart.IsImage D.carrier
      (Metric.closedBall (D.chart D.center) D.radius) := by
  intro y hy
  constructor
  · intro hey
    exact ⟨D.chart y, hey, D.chart.left_inv hy⟩
  · rintro ⟨z, hz, hzy⟩
    have hyz : D.chart y = z :=
      (congrArg D.chart hzy.symm).trans
        (D.chart.right_inv (D.closedBall_subset_target hz))
    rw [hyz]
    exact hz

theorem interior_carrier_eq (D : ComplexCoordinateDisk X) :
    interior D.carrier = D.openCarrier := by
  have h := D.isImage_carrier.interior.symm_image_eq
  have hinteriorTarget :
      interior (Metric.closedBall (D.chart D.center) D.radius) ⊆ D.chart.target :=
    interior_subset.trans D.closedBall_subset_target
  have hinteriorSource : interior D.carrier ⊆ D.chart.source :=
    interior_subset.trans D.carrier_subset_source
  rw [inter_eq_right.mpr hinteriorTarget, inter_eq_right.mpr hinteriorSource] at h
  simpa [openCarrier, interior_closedBall _ D.radius_pos.ne'] using h.symm

theorem center_mem_openCarrier (D : ComplexCoordinateDisk X) : D.center ∈ D.openCarrier := by
  refine ⟨D.chart D.center, Metric.mem_ball_self D.radius_pos, ?_⟩
  exact D.chart.left_inv (mem_chart_source ℂ D.center)

theorem center_mem_interior (D : ComplexCoordinateDisk X) :
    D.center ∈ interior D.carrier := by
  rw [D.interior_carrier_eq]
  exact D.center_mem_openCarrier

theorem frontier_carrier_eq [T2Space X] (D : ComplexCoordinateDisk X) :
    frontier D.carrier = D.boundaryCarrier := by
  have h := D.isImage_carrier.frontier.symm_image_eq
  have hfrontierTarget :
      frontier (Metric.closedBall (D.chart D.center) D.radius) ⊆ D.chart.target :=
    Metric.frontier_closedBall_subset_sphere.trans D.sphere_subset_target
  have hfrontierSource : frontier D.carrier ⊆ D.chart.source :=
    (D.isCompact_carrier.isClosed.frontier_subset.trans D.carrier_subset_source)
  rw [inter_eq_right.mpr hfrontierTarget, inter_eq_right.mpr hfrontierSource] at h
  simpa [boundaryCarrier, frontier_closedBall _ D.radius_pos.ne'] using h.symm

theorem carrier_eq_openCarrier_union_boundaryCarrier [T2Space X]
    (D : ComplexCoordinateDisk X) :
    D.carrier = D.openCarrier ∪ D.boundaryCarrier := by
  rw [← D.interior_carrier_eq, ← D.frontier_carrier_eq,
    ← closure_eq_interior_union_frontier]
  exact D.isCompact_carrier.isClosed.closure_eq.symm

end ComplexCoordinateDisk

/-- Explicit two-sided radial room around the boundary of a coordinate disk. -/
structure ComplexCoordinateCollar {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] (D : ComplexCoordinateDisk X) where
  innerScale : ℝ
  outerScale : ℝ
  innerScale_pos : 0 < innerScale
  innerScale_lt_one : innerScale < 1
  one_lt_outerScale : 1 < outerScale
  outer_closedBall_subset_target :
    Metric.closedBall (D.chart D.center) (outerScale * D.radius) ⊆ D.chart.target

namespace ComplexCoordinateCollar

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {D : ComplexCoordinateDisk X} (C : ComplexCoordinateCollar D)

/-- The open Euclidean annulus underlying a coordinate collar. -/
noncomputable def chartBand : Set ℂ :=
  {z | C.innerScale < ‖z - D.chart D.center‖ / D.radius ∧
    ‖z - D.chart D.center‖ / D.radius < C.outerScale}

/-- The annulus transported into the charted space. -/
noncomputable def carrier : Set X := D.chart.symm '' C.chartBand

theorem chartBand_subset_target : C.chartBand ⊆ D.chart.target := by
  intro z hz
  have hnorm : ‖z - D.chart D.center‖ < C.outerScale * D.radius :=
    (div_lt_iff₀ D.radius_pos).mp hz.2
  apply C.outer_closedBall_subset_target
  simpa only [Metric.mem_closedBall, dist_eq_norm] using hnorm.le

theorem isOpen_chartBand : IsOpen C.chartBand := by
  have hcontinuous : Continuous fun z : ℂ =>
      ‖z - D.chart D.center‖ / D.radius := by fun_prop
  exact (isOpen_lt continuous_const hcontinuous).inter
    (isOpen_lt hcontinuous continuous_const)

theorem isOpen_carrier : IsOpen C.carrier :=
  D.chart.isOpen_image_symm_of_subset_target C.isOpen_chartBand
    C.chartBand_subset_target

/-- The collar is explicitly a product of a circle and an open radial interval. -/
noncomputable def homeomorph :
    Metric.sphere (0 : ℂ) D.radius × Set.Ioo C.innerScale C.outerScale ≃ₜ
      C.carrier :=
  (translateComplexRadialBandHomeomorph (D.chart D.center) D.radius
      C.innerScale C.outerScale D.radius_pos C.innerScale_pos).trans
    (D.chart.symm.homeomorphOfImageSubsetSource C.chartBand_subset_target rfl)

/-- The distinguished central slice of the collar product. -/
noncomputable def middleParameter (z : Metric.sphere (0 : ℂ) D.radius) :
    Metric.sphere (0 : ℂ) D.radius × Set.Ioo C.innerScale C.outerScale :=
  ⟨z, ⟨1, C.innerScale_lt_one, C.one_lt_outerScale⟩⟩

@[simp]
theorem homeomorph_middle_val (z : Metric.sphere (0 : ℂ) D.radius) :
    ((C.homeomorph (C.middleParameter z) : C.carrier) : X) =
      D.chart.symm ((z : ℂ) + D.chart D.center) := by
  change D.chart.symm
      ((translateComplexRadialBandHomeomorph (D.chart D.center) D.radius
        C.innerScale C.outerScale D.radius_pos C.innerScale_pos
        (C.middleParameter z) : C.chartBand) : ℂ) = _
  rw [translateComplexRadialBandHomeomorph_apply_coe]
  simp only [middleParameter, one_smul]

/-- The central slice of the product collar is exactly the transported coordinate circle. -/
theorem range_middle_eq_boundaryCarrier :
    Set.range (fun z => ((C.homeomorph (C.middleParameter z) : C.carrier) : X)) =
      D.boundaryCarrier := by
  apply Set.Subset.antisymm
  · rintro y ⟨z, rfl⟩
    change ((C.homeomorph (C.middleParameter z) : C.carrier) : X) ∈
      D.boundaryCarrier
    rw [C.homeomorph_middle_val]
    refine ⟨(z : ℂ) + D.chart D.center, ?_, rfl⟩
    simpa only [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_right, sub_zero] using
      z.property
  · rintro y ⟨w, hw, rfl⟩
    let z : Metric.sphere (0 : ℂ) D.radius :=
      ⟨w - D.chart D.center, by
        simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using hw⟩
    refine ⟨z, ?_⟩
    change ((C.homeomorph (C.middleParameter z) : C.carrier) : X) =
      D.chart.symm w
    rw [C.homeomorph_middle_val]
    simp only [z, sub_add_cancel]

/-- A nested concentric disk supplies radial room on both sides of the inner boundary. -/
noncomputable def ofNested (D Dplus : ComplexCoordinateDisk X)
    (hcenter : D.center = Dplus.center) (hradius : D.radius < Dplus.radius) :
    ComplexCoordinateCollar D where
  innerScale := 1 / 2
  outerScale := Dplus.radius / D.radius
  innerScale_pos := by norm_num
  innerScale_lt_one := by norm_num
  one_lt_outerScale := by
    apply (lt_div_iff₀ D.radius_pos).mpr
    simpa only [one_mul] using hradius
  outer_closedBall_subset_target := by
    change Metric.closedBall ((chartAt ℂ D.center) D.center)
        ((Dplus.radius / D.radius) * D.radius) ⊆
      (chartAt ℂ D.center).target
    rw [hcenter]
    simpa only [div_mul_cancel₀ Dplus.radius D.radius_pos.ne'] using
      Dplus.closedBall_subset_target

end ComplexCoordinateCollar

/-- Every point of a complex-charted space has a genuine precompact coordinate disk inside any
prescribed open neighborhood. -/
theorem exists_complexCoordinateDisk_subset {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {x : X} {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ D : ComplexCoordinateDisk X,
      D.center = x ∧ D.carrier ⊆ U := by
  let e : OpenPartialHomeomorph X ℂ := chartAt ℂ x
  let V : Set ℂ := e.target ∩ e.symm ⁻¹' U
  have hVopen : IsOpen V := e.isOpen_inter_preimage_symm hU
  have hxsource : x ∈ e.source := mem_chart_source ℂ x
  have hexV : e x ∈ V := by
    refine ⟨e.map_source hxsource, ?_⟩
    simpa only [mem_preimage, e.left_inv hxsource] using hx
  obtain ⟨r, hr, hrV⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hVopen.mem_nhds hexV)
  let D : ComplexCoordinateDisk X :=
    { center := x
      radius := r
      radius_pos := hr
      closedBall_subset_target := hrV.trans inter_subset_left }
  refine ⟨D, rfl, ?_⟩
  rintro y ⟨z, hz, rfl⟩
  exact (hrV hz).2

/-- Coordinate disks can be chosen in a nested pair around a point, with the closed inner disk
lying in the ambient interior of the outer disk. -/
theorem exists_nested_complexCoordinateDisks {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {x : X} {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ D Dplus : ComplexCoordinateDisk X,
      D.center = x ∧ Dplus.center = x ∧
      D.radius < Dplus.radius ∧
      D.carrier ⊆ interior Dplus.carrier ∧ Dplus.carrier ⊆ U := by
  obtain ⟨Dplus, hDplusCenter, hDplusU⟩ :=
    exists_complexCoordinateDisk_subset hU hx
  let D : ComplexCoordinateDisk X :=
    { center := Dplus.center
      radius := Dplus.radius / 2
      radius_pos := half_pos Dplus.radius_pos
      closedBall_subset_target :=
        (Metric.closedBall_subset_closedBall (by linarith [Dplus.radius_pos])).trans
          Dplus.closedBall_subset_target }
  have hRadius : D.radius < Dplus.radius := by
    dsimp [D]
    linarith [Dplus.radius_pos]
  have hCarrier : D.carrier ⊆ interior Dplus.carrier := by
    rw [Dplus.interior_carrier_eq]
    exact image_mono (Metric.closedBall_subset_ball hRadius)
  exact ⟨D, Dplus, hDplusCenter, hDplusCenter, hRadius, hCarrier, hDplusU⟩

/-- A compact set containing the basepoint has a compact connected neighborhood.  This is the
purely topological connectivity stage; the subsequent theorem replaces the resulting witness by
a finite union of genuine buffered coordinate disks. -/
theorem exists_compact_connected_neighborhood {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [LocallyPathConnectedSpace X]
    [PathConnectedSpace X] {C : Set X} (hC : IsCompact C) {x : X} (hx : x ∈ C) :
    ∃ K : Set X, IsCompact K ∧ IsConnected K ∧ C ⊆ interior K := by
  choose L hLcompact hzL using fun z : C => exists_compact_mem_nhds (z : X)
  let U : C → Set X := fun z => pathComponentIn (interior (L z)) z
  have hzU (z : C) : (z : X) ∈ U z :=
    mem_pathComponentIn_self (mem_interior_iff_mem_nhds.mpr (hzL z))
  have hUopen (z : C) : IsOpen (U z) :=
    isOpen_interior.pathComponentIn (z : X)
  have hUconnected (z : C) : IsConnected (U z) :=
    (isPathConnected_pathComponentIn
      (mem_interior_iff_mem_nhds.mpr (hzL z))).isConnected
  have hUclosureCompact (z : C) : IsCompact (closure (U z)) := by
    apply (hLcompact z).of_isClosed_subset isClosed_closure
    apply closure_minimal
    · exact pathComponentIn_subset.trans interior_subset
    · exact (hLcompact z).isClosed
  have hcover : C ⊆ ⋃ z : C, U z := by
    intro y hy
    exact mem_iUnion_of_mem (⟨y, hy⟩ : C) (hzU ⟨y, hy⟩)
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover U hUopen hcover
  let S : C → Set X := fun z =>
    closure (U z) ∪ range (PathConnectedSpace.somePath x (z : X))
  have hScompact (z : C) : IsCompact (S z) :=
    (hUclosureCompact z).union
      (isCompact_range (PathConnectedSpace.somePath x (z : X)).continuous)
  have hSconnected (z : C) : IsConnected (S z) := by
    apply IsConnected.union
    · exact ⟨z, subset_closure (hzU z), ⟨1, by simp⟩⟩
    · exact (hUconnected z).closure
    · exact isConnected_range (PathConnectedSpace.somePath x (z : X)).continuous
  have hxS (z : C) : x ∈ S z :=
    Or.inr ⟨0, by simp⟩
  let K : Set X := ⋃ z ∈ t, S z
  have hKcompact : IsCompact K :=
    t.isCompact_biUnion fun z _ => hScompact z
  have hxK : x ∈ K := by
    obtain ⟨z, hzt, -⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion₂_of_mem hzt (hxS z)
  have hKpreconnected : IsPreconnected K := by
    apply isPreconnected_of_forall x
    intro y hy
    obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.mp hy
    exact ⟨S z, subset_iUnion₂_of_subset z hzt subset_rfl,
      hxS z, hyz, (hSconnected z).isPreconnected⟩
  refine ⟨K, hKcompact, ⟨⟨x, hxK⟩, hKpreconnected⟩, ?_⟩
  intro y hy
  obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.mp (ht hy)
  apply interior_maximal ?_ (hUopen z) hyz
  exact (subset_closure.trans subset_union_left).trans
    (subset_iUnion₂_of_subset z hzt subset_rfl)

/-- The closed carrier of a finite indexed family of coordinate disks. -/
noncomputable def coordinateDiskFamilyCarrier {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {n : ℕ} (D : Fin n → ComplexCoordinateDisk X) : Set X :=
  ⋃ i, (D i).carrier

/-- The union of the transported open disks in a finite indexed family. -/
noncomputable def coordinateDiskFamilyOpenCarrier {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {n : ℕ} (D : Fin n → ComplexCoordinateDisk X) : Set X :=
  ⋃ i, (D i).openCarrier

theorem coordinateDiskFamilyOpenCarrier_isOpen {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {n : ℕ} (D : Fin n → ComplexCoordinateDisk X) :
    IsOpen (coordinateDiskFamilyOpenCarrier D) :=
  isOpen_iUnion fun i => (D i).isOpen_openCarrier

theorem coordinateDiskFamilyOpenCarrier_subset {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {n : ℕ} (D : Fin n → ComplexCoordinateDisk X) :
    coordinateDiskFamilyOpenCarrier D ⊆ coordinateDiskFamilyCarrier D :=
  iUnion_mono fun i => (D i).openCarrier_subset_carrier

theorem coordinateDiskFamilyCarrier_isCompact {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {n : ℕ} (D : Fin n → ComplexCoordinateDisk X) :
    IsCompact (coordinateDiskFamilyCarrier D) :=
  isCompact_iUnion fun i => (D i).isCompact_carrier

/-- A compact set together with a fixed basepoint is contained in the interior of a compact
connected finite union of coordinate disks.  Each selected disk comes with a larger concentric
buffer disk, leaving room for the general-position perturbations in the next construction step. -/
theorem exists_finite_buffered_coordinateDisk_union {X : Type*} [TopologicalSpace X]
    [T2Space X] [ConnectedSpace X] [ChartedSpace ℂ X]
    {A : Set X} (hA : IsCompact A) (y : X) :
    ∃ (n : ℕ) (D Dplus : Fin n → ComplexCoordinateDisk X),
      0 < n ∧
      (∀ i, (D i).center = (Dplus i).center) ∧
      (∀ i, (D i).radius < (Dplus i).radius) ∧
      (∀ i, (D i).carrier ⊆ interior (Dplus i).carrier) ∧
      IsCompact (coordinateDiskFamilyCarrier D) ∧
      IsConnected (coordinateDiskFamilyCarrier D) ∧
      A ∪ {y} ⊆ interior (coordinateDiskFamilyCarrier D) := by
  let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  let _ : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  let _ : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  let C : Set X := A ∪ {y}
  have hC : IsCompact C := hA.union isCompact_singleton
  have hyC : y ∈ C := Or.inr (mem_singleton y)
  obtain ⟨K, hKcompact, hKconnected, hCK⟩ :=
    exists_compact_connected_neighborhood hC hyC
  choose D Dplus hDcenter hDplusCenter hRadius hBuffer _ using
    fun z : K => exists_nested_complexCoordinateDisks
      (x := (z : X)) isOpen_univ (mem_univ z)
  have hzOpen (z : K) : (z : X) ∈ (D z).openCarrier := by
    rw [← (D z).interior_carrier_eq, ← hDcenter z]
    exact (D z).center_mem_interior
  have hKcover : K ⊆ ⋃ z : K, (D z).openCarrier := by
    intro z hz
    exact mem_iUnion_of_mem (⟨z, hz⟩ : K) (hzOpen ⟨z, hz⟩)
  obtain ⟨t, ht⟩ := hKcompact.elim_finite_subcover
    (fun z : K => (D z).openCarrier)
    (fun z => (D z).isOpen_openCarrier) hKcover
  have htNonempty : t.Nonempty := by
    obtain ⟨z, hz⟩ := hKconnected.nonempty
    obtain ⟨w, hwt, -⟩ := mem_iUnion₂.mp (ht hz)
    exact ⟨w, hwt⟩
  let e : Fin t.card ≃ {z // z ∈ t} := t.equivFin.symm
  let Ds : Fin t.card → ComplexCoordinateDisk X := fun i => D (e i).1
  let Dpluss : Fin t.card → ComplexCoordinateDisk X := fun i => Dplus (e i).1
  have hKOpen : K ⊆ coordinateDiskFamilyOpenCarrier Ds := by
    intro z hz
    obtain ⟨w, hwt, hzw⟩ := mem_iUnion₂.mp (ht hz)
    let i : Fin t.card := e.symm ⟨w, hwt⟩
    apply mem_iUnion_of_mem i
    simpa [Ds, i] using hzw
  have hKCarrier : K ⊆ coordinateDiskFamilyCarrier Ds :=
    hKOpen.trans (coordinateDiskFamilyOpenCarrier_subset Ds)
  have hyCarrier : y ∈ coordinateDiskFamilyCarrier Ds :=
    hKCarrier (interior_subset (hCK hyC))
  have hCarrierPreconnected :
      IsPreconnected (coordinateDiskFamilyCarrier Ds) := by
    apply isPreconnected_of_forall y
    intro z hz
    obtain ⟨i, hzi⟩ := mem_iUnion.mp hz
    let center : X := (Ds i).center
    have hcenterDisk : center ∈ (Ds i).carrier :=
      interior_subset (Ds i).center_mem_interior
    have hcenterK : center ∈ K := by
      dsimp [center, Ds]
      rw [hDcenter (e i).1]
      exact (e i).1.property
    have hDiskUnionK : IsConnected ((Ds i).carrier ∪ K) := by
      apply IsConnected.union
      · exact ⟨center, hcenterDisk, hcenterK⟩
      · exact (Ds i).isConnected_carrier
      · exact hKconnected
    refine ⟨(Ds i).carrier ∪ K, ?_, Or.inr (interior_subset (hCK hyC)),
      Or.inl hzi, hDiskUnionK.isPreconnected⟩
    have hDiskSubset : (Ds i).carrier ⊆ coordinateDiskFamilyCarrier Ds := by
      unfold coordinateDiskFamilyCarrier
      exact subset_iUnion (fun j => (Ds j).carrier) i
    exact union_subset hDiskSubset hKCarrier
  refine ⟨t.card, Ds, Dpluss, Finset.card_pos.mpr htNonempty, ?_, ?_, ?_,
    coordinateDiskFamilyCarrier_isCompact Ds,
    ⟨⟨y, hyCarrier⟩, hCarrierPreconnected⟩, ?_⟩
  · intro i
    exact (hDcenter (e i).1).trans (hDplusCenter (e i).1).symm
  · intro i
    exact hRadius (e i).1
  · intro i
    exact hBuffer (e i).1
  · intro z hz
    exact (interior_maximal (coordinateDiskFamilyOpenCarrier_subset Ds)
      (coordinateDiskFamilyOpenCarrier_isOpen Ds))
        (hKOpen (interior_subset (hCK hz)))

end Submission
