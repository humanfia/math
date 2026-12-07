import Submission.RegularizedDiskFamily
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

noncomputable section


open scoped Topology
open TopologicalSpace

theorem test_inj
    (du dv : ℂ →L[ℝ] ℝ) (w u : ℂ)
    (hdu : du u ≠ 0) (hw : w ≠ 0) (huw : du w = 0) (hdv : dv w ≠ 0) :
    Function.Injective (du.prod dv) := by
  have hduMap : du.toLinearMap ≠ 0 := by
    intro hzero
    have := DFunLike.congr_fun hzero u
    change du u = (0 : ℂ →ₗ[ℝ] ℝ) u at this
    simp only [LinearMap.zero_apply] at this
    exact hdu this
  have hkerRank : Module.finrank ℝ (LinearMap.ker du.toLinearMap) = 1 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hduMap
    rw [Complex.finrank_real_complex] at h
    omega
  have hwKer : w ∈ LinearMap.ker du.toLinearMap := by
    exact huw
  have hker : LinearMap.ker du.toLinearMap = ℝ ∙ w :=
    eq_span_singleton_of_mem_of_finrank_eq_one hkerRank hwKer hw
  intro x y hxy
  have hzero : (du.prod dv) (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hduZero : du (x - y) = 0 := congrArg Prod.fst hzero
  have hdvZero : dv (x - y) = 0 := congrArg Prod.snd hzero
  have hmem : x - y ∈ ℝ ∙ w := by
    rw [← hker]
    exact hduZero
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨a, ha⟩ := hmem
  have haZero : a = 0 := by
    have : a • dv w = 0 := by
      rw [← map_smul, ha]
      exact hdvZero
    exact (smul_eq_zero.mp this).resolve_right hdv
  apply sub_eq_zero.mp
  rw [← ha, haZero, zero_smul]

noncomputable def complexToRealProdEquivOfInjective
    (f : ℂ →L[ℝ] ℝ × ℝ) (hf : Function.Injective f) : ℂ ≃L[ℝ] ℝ × ℝ :=
  (f.toLinearMap.linearEquivOfInjective hf (by
    simp only [Complex.finrank_real_complex, Module.finrank_prod,
      Module.finrank_self])).toContinuousLinearEquiv

@[simp]
theorem complexToRealProdEquivOfInjective_apply
    (f : ℂ →L[ℝ] ℝ × ℝ) (hf : Function.Injective f) (z : ℂ) :
    complexToRealProdEquivOfInjective f hf z = f z := by
  rfl

open scoped RealInnerProductSpace

noncomputable def radialDefining (c : ℂ) (r : ℝ) (z : ℂ) : ℝ :=
  ‖z - c‖ ^ 2 - r ^ 2

theorem contDiff_radialDefining (c : ℂ) (r : ℝ) :
    ContDiff ℝ 1 (radialDefining c r) := by
  have hnormSq : ContDiff ℝ 1 (fun z : ℂ => Complex.normSq z) := by
    simp only [Complex.normSq_apply]
    have hre : ContDiff ℝ 1 (fun z : ℂ => z.re) := by
      change ContDiff ℝ 1 (Complex.reCLM : ℂ → ℝ)
      exact Complex.reCLM.contDiff
    have him : ContDiff ℝ 1 (fun z : ℂ => z.im) := by
      change ContDiff ℝ 1 (Complex.imCLM : ℂ → ℝ)
      exact Complex.imCLM.contDiff
    exact (hre.mul hre).add (him.mul him)
  rw [show radialDefining c r =
      fun z => Complex.normSq (z - c) - r ^ 2 by
    funext z
    simp only [radialDefining, Complex.normSq_eq_norm_sq]]
  exact (hnormSq.comp (contDiff_id.sub contDiff_const)).sub contDiff_const

theorem hasFDerivAt_radialDefining (c : ℂ) (r : ℝ) (z : ℂ) :
    HasFDerivAt (radialDefining c r)
      (2 • (innerSL ℝ (z - c)).comp (1 : ℂ →L[ℝ] ℂ)) z := by
  have h := ((hasFDerivAt_id z).sub_const c).norm_sq.sub_const (r ^ 2)
  unfold radialDefining
  convert h using 1 <;> rfl

theorem fderiv_radialDefining_apply_self_sub (c : ℂ) (r : ℝ) (z : ℂ) :
    fderiv ℝ (radialDefining c r) z (z - c) = 2 * ‖z - c‖ ^ 2 := by
  rw [(hasFDerivAt_radialDefining c r z).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self,
    innerSL_apply_apply, real_inner_self_eq_norm_sq, nsmul_eq_mul]
  norm_num

theorem radialDefining_circleMap (c : ℂ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    radialDefining c r (_root_.circleMap c r t) = 0 := by
  unfold radialDefining
  rw [_root_.circleMap_sub_center]
  have hnorm : ‖_root_.circleMap 0 r t‖ = r := by
    simpa only [Metric.mem_sphere, dist_zero_right] using
      (_root_.circleMap_mem_sphere 0 hr t)
  rw [hnorm]
  ring

theorem fderiv_radialDefining_apply_circle_tangent
    (c : ℂ) (r t : ℝ) :
    fderiv ℝ (radialDefining c r) (_root_.circleMap c r t)
      (_root_.circleMap 0 r t * Complex.I) = 0 := by
  rw [(hasFDerivAt_radialDefining c r (_root_.circleMap c r t)).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    one_apply_eq_self, innerSL_apply_apply, _root_.circleMap_sub_center]
  rw [show _root_.circleMap 0 r t * Complex.I =
      (Complex.I : ℂ) • _root_.circleMap 0 r t by
    simp only [smul_eq_mul, mul_comm]]
  have hinner := real_inner_I_smul_self (𝕜 := ℂ) (_root_.circleMap 0 r t)
  have hI : (RCLike.I : ℂ) = Complex.I := by
    apply Complex.ext <;> norm_num
  rw [hI] at hinner
  rw [hinner]
  simp

theorem deriv_ne_zero_of_fderivWithin_det_ne_zero
    {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ} (hs : IsOpen s) (hx : x ∈ s)
    (hdet : (fderivWithin ℝ f s x).det ≠ 0) : deriv f x ≠ 0 := by
  have hdet' : (fderiv ℝ f x).det ≠ 0 := by
    rw [← fderivWithin_of_isOpen hs hx]
    exact hdet
  intro hzero
  apply hdet'
  have hfderiv : fderiv ℝ f x = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [fderiv_eq_smul_deriv, hzero, smul_zero, zero_apply]
  rw [hfderiv]
  simp

namespace Submission.ComplexCoordinateDisk

open Set
open LeanEval.Geometry
open scoped Manifold ContDiff

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

theorem mem_carrier_iff_radialDefining_chart_nonpos
    (D : ComplexCoordinateDisk X) {p : X} (hp : p ∈ D.chart.source) :
    p ∈ D.carrier ↔
      radialDefining (D.chart D.center) D.radius (D.chart p) ≤ 0 := by
  rw [← D.isImage_carrier.apply_mem_iff hp]
  simp only [Metric.mem_closedBall, dist_eq_norm, radialDefining, sub_nonpos]
  exact (sq_le_sq₀ (norm_nonneg _) D.radius_pos.le).symm

theorem mem_carrier_chart_symm_iff_radialDefining_nonpos
    (D : ComplexCoordinateDisk X) {z : ℂ} (hz : z ∈ D.chart.target) :
    D.chart.symm z ∈ D.carrier ↔
      radialDefining (D.chart D.center) D.radius z ≤ 0 := by
  rw [D.mem_carrier_iff_radialDefining_chart_nonpos (D.chart.map_target hz),
    D.chart.right_inv hz]

noncomputable def transitionRadialDefining
    (D T E : ComplexCoordinateDisk X) (z : ℂ) : ℝ :=
  Complex.normSq (D.chartTransition T z - T.chart T.center) - E.radius ^ 2

noncomputable def doubleDefiningMap
    (D T E : ComplexCoordinateDisk X) (z : ℂ) : ℝ × ℝ :=
  (radialDefining (D.chart D.center) D.radius z,
    D.transitionRadialDefining T E z)

noncomputable def singleBoundaryMap
    (D : ComplexCoordinateDisk X) (t : ℝ) (z : ℂ) : ℝ × ℝ :=
  (-radialDefining (D.chart D.center) D.radius z,
    innerSL ℝ (_root_.circleMap 0 D.radius t * Complex.I) z)

noncomputable def singleBoundaryDifferential
    (D : ComplexCoordinateDisk X) (t : ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ × ℝ :=
  (-(2 • (innerSL ℝ (z - D.chart D.center)).comp (1 : ℂ →L[ℝ] ℂ))).prod
    (innerSL ℝ (_root_.circleMap 0 D.radius t * Complex.I))

noncomputable def doubleDefiningDifferential
    (D T E : ComplexCoordinateDisk X) (z : ℂ) : ℂ →L[ℝ] ℝ × ℝ :=
  (2 • (innerSL ℝ (z - D.chart D.center)).comp (1 : ℂ →L[ℝ] ℂ)).prod
    (fderiv ℝ (D.transitionRadialDefining T E) z)

/-- The standard planar neighborhood model for a union of two transverse closed disks. -/
def coordinateWedge : Set (ℝ × ℝ) :=
  {q | q.1 ≤ 0 ∨ q.2 ≤ 0}

/-- The standard closed product half-plane. -/
def coordinateHalfPlane : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1}

/-- A global piecewise-linear straightening of the reentrant coordinate wedge. -/
noncomputable def coordinateWedgeStraightening : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun q := (-min q.1 q.2, q.1 - q.2)
  invFun q := (-q.1 + max q.2 0, -q.1 + max (-q.2) 0)
  left_inv := by
    intro q
    rcases le_total q.1 q.2 with h | h
    · have hd : q.1 - q.2 ≤ 0 := sub_nonpos.mpr h
      apply Prod.ext
      · dsimp
        rw [min_eq_left h, max_eq_right hd]
        ring
      · dsimp
        rw [min_eq_left h, max_eq_left (neg_nonneg.mpr hd)]
        ring
    · have hd : 0 ≤ q.1 - q.2 := sub_nonneg.mpr h
      apply Prod.ext
      · dsimp
        rw [min_eq_right h, max_eq_left hd]
        ring
      · dsimp
        rw [min_eq_right h, max_eq_right (neg_nonpos.mpr hd)]
        ring
  right_inv := by
    intro q
    rcases le_total 0 q.2 with h | h
    · have hn : -q.2 ≤ 0 := neg_nonpos.mpr h
      have hmin : -q.1 ≤ -q.1 + q.2 := by linarith
      apply Prod.ext
      · dsimp
        rw [max_eq_left h, max_eq_right hn]
        simp only [add_zero]
        rw [min_eq_right hmin]
        ring
      · dsimp
        rw [max_eq_left h, max_eq_right hn]
        ring
    · have hn : 0 ≤ -q.2 := neg_nonneg.mpr h
      have hmin : -q.1 ≤ -q.1 + -q.2 := by linarith
      apply Prod.ext
      · dsimp
        rw [max_eq_right h, max_eq_left hn]
        simp only [add_zero]
        rw [min_eq_left hmin]
        ring
      · dsimp
        rw [max_eq_right h, max_eq_left hn]
        ring
  continuous_toFun := by
    fun_prop
  continuous_invFun := by
    fun_prop

@[simp]
theorem coordinateWedgeStraightening_apply (q : ℝ × ℝ) :
    coordinateWedgeStraightening q = (-min q.1 q.2, q.1 - q.2) :=
  rfl

/-- The straightening restricts to a homeomorphism from the wedge to the standard product
half-plane. -/
noncomputable def coordinateWedgeHomeomorphHalfPlane :
    coordinateWedge ≃ₜ {q : ℝ × ℝ // 0 ≤ q.1} :=
  coordinateWedgeStraightening.subtype fun q => by
    simp only [coordinateWedge, Set.mem_ofPred_eq,
      coordinateWedgeStraightening_apply, neg_nonneg, min_le_iff]

@[simp]
theorem coordinateWedgeHomeomorphHalfPlane_apply_coe
    (q : coordinateWedge) :
    ((coordinateWedgeHomeomorphHalfPlane q :
      {q : ℝ × ℝ // 0 ≤ q.1}) : ℝ × ℝ) =
      (-min q.1.1 q.1.2, q.1.1 - q.1.2) := by
  rfl

/-- The product half-plane as the library's two-dimensional Euclidean half-space. -/
noncomputable def realProdHalfPlaneHomeomorphEuclideanHalfSpace :
    {q : ℝ × ℝ // 0 ≤ q.1} ≃ₜ EuclideanHalfSpace 2 where
  toFun q := ⟨WithLp.toLp 2 ![q.1.1, q.1.2], by
    simpa using q.2⟩
  invFun v := ⟨(v.1 0, v.1 1), v.2⟩
  left_inv := by
    intro q
    apply Subtype.ext
    apply Prod.ext <;> rfl
  right_inv := by
    intro v
    apply Subtype.ext
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    funext i
    fin_cases i <;> rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 2 => ℝ)).symm.continuous.comp
    fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    fun_prop

/-- The transverse two-disk wedge is a genuine topological half-plane. -/
noncomputable def coordinateWedgeHomeomorphEuclideanHalfSpace :
    coordinateWedge ≃ₜ EuclideanHalfSpace 2 :=
  coordinateWedgeHomeomorphHalfPlane.trans
    realProdHalfPlaneHomeomorphEuclideanHalfSpace

noncomputable def coordinateHalfPlaneHomeomorphEuclideanHalfSpace :
    coordinateHalfPlane ≃ₜ EuclideanHalfSpace 2 := by
  exact (Homeomorph.setCongr (show coordinateHalfPlane =
    {q : ℝ × ℝ | 0 ≤ q.1} by rfl)).trans
      realProdHalfPlaneHomeomorphEuclideanHalfSpace

section SubtypeLocalChart

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- The portion of an open partial homeomorphism's source lying in a subtype, as an open set
of that subtype. -/
noncomputable def sourceOpenInSubtype (e : OpenPartialHomeomorph A B) (s : Set A) :
    Opens s :=
  ⟨Subtype.val ⁻¹' e.source, e.open_source.preimage continuous_subtype_val⟩

/-- The corresponding open part of the target subtype. -/
noncomputable def targetOpenInSubtype (e : OpenPartialHomeomorph A B) (t : Set B) :
    Opens t :=
  ⟨Subtype.val ⁻¹' e.target, e.open_target.preimage continuous_subtype_val⟩

/-- An ambient partial homeomorphism carrying `s` to `t` induces a homeomorphism between the
corresponding open pieces of the two subtypes. -/
noncomputable def homeomorphSubtypeOpenOfIsImage
    (e : OpenPartialHomeomorph A B) {s : Set A} {t : Set B}
    (h : e.IsImage s t) :
    sourceOpenInSubtype e s ≃ₜ targetOpenInSubtype e t where
  toFun x :=
    ⟨⟨e x.1.1, (h x.2).mpr x.1.2⟩, e.map_source x.2⟩
  invFun y :=
    ⟨⟨e.symm y.1.1, (h.symm_apply_mem_iff y.2).mpr y.1.2⟩,
      e.mapsTo_symm y.2⟩
  left_inv := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    exact e.left_inv x.2
  right_inv := by
    intro y
    apply Subtype.ext
    apply Subtype.ext
    exact e.right_inv y.2
  continuous_toFun := by
    let liftSource : sourceOpenInSubtype e s → e.source :=
      fun x => ⟨x.1.1, x.2⟩
    have hlift : Continuous liftSource := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.comp continuous_subtype_val
    have he : Continuous (e.source.domRestrict e) :=
      e.continuousOn.domRestrict
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact he.comp hlift
  continuous_invFun := by
    let liftTarget : targetOpenInSubtype e t → e.target :=
      fun y => ⟨y.1.1, y.2⟩
    have hlift : Continuous liftTarget := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.comp continuous_subtype_val
    have he : Continuous (e.target.domRestrict e.symm) :=
      e.continuousOn_symm.domRestrict
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact he.comp hlift

/-- Localize an ambient partial homeomorphism to corresponding (not necessarily open) subtypes.
The selected point witnesses that the source and target open pieces are nonempty. -/
noncomputable def subtypeLocalChartOfIsImage
    (e : OpenPartialHomeomorph A B) {s : Set A} {t : Set B}
    (h : e.IsImage s t) (x : s) (hx : x.1 ∈ e.source) :
    OpenPartialHomeomorph s t := by
  let U := sourceOpenInSubtype e s
  let V := targetOpenInSubtype e t
  have hU : Nonempty U := ⟨⟨x, hx⟩⟩
  have hexTarget : e x.1 ∈ e.target := e.map_source hx
  have hV : Nonempty V :=
    ⟨⟨⟨e x.1, (h hx).mpr x.2⟩, hexTarget⟩⟩
  exact ((U.openPartialHomeomorphSubtypeCoe hU).symm.transHomeomorph
    (homeomorphSubtypeOpenOfIsImage e h)).trans
      (V.openPartialHomeomorphSubtypeCoe hV)

theorem mem_subtypeLocalChartOfIsImage_source
    (e : OpenPartialHomeomorph A B) {s : Set A} {t : Set B}
    (h : e.IsImage s t) (x : s) (hx : x.1 ∈ e.source) :
    x ∈ (subtypeLocalChartOfIsImage e h x hx).source := by
  unfold subtypeLocalChartOfIsImage
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨?_, ?_⟩
  · rw [OpenPartialHomeomorph.transHomeomorph_source,
      OpenPartialHomeomorph.symm_source,
      Opens.openPartialHomeomorphSubtypeCoe_target]
    exact hx
  · rw [Opens.openPartialHomeomorphSubtypeCoe_source]
    trivial

end SubtypeLocalChart

section HalfSpaceSubtypeChart

variable {A : Type*} [TopologicalSpace A]

noncomputable def halfPlaneSubtypeLocalChart
    (e : OpenPartialHomeomorph A (ℝ × ℝ)) {s : Set A}
    (h : e.IsImage s coordinateHalfPlane) (x : s) (hx : x.1 ∈ e.source) :
    OpenPartialHomeomorph s (EuclideanHalfSpace 2) :=
  (subtypeLocalChartOfIsImage e h x hx).transHomeomorph
    coordinateHalfPlaneHomeomorphEuclideanHalfSpace

theorem mem_halfPlaneSubtypeLocalChart_source
    (e : OpenPartialHomeomorph A (ℝ × ℝ)) {s : Set A}
    (h : e.IsImage s coordinateHalfPlane) (x : s) (hx : x.1 ∈ e.source) :
    x ∈ (halfPlaneSubtypeLocalChart e h x hx).source := by
  rw [halfPlaneSubtypeLocalChart,
    OpenPartialHomeomorph.transHomeomorph_source]
  exact mem_subtypeLocalChartOfIsImage_source e h x hx

noncomputable def wedgeSubtypeLocalChart
    (e : OpenPartialHomeomorph A (ℝ × ℝ)) {s : Set A}
    (h : e.IsImage s coordinateWedge) (x : s) (hx : x.1 ∈ e.source) :
    OpenPartialHomeomorph s (EuclideanHalfSpace 2) :=
  (subtypeLocalChartOfIsImage e h x hx).transHomeomorph
    coordinateWedgeHomeomorphEuclideanHalfSpace

theorem mem_wedgeSubtypeLocalChart_source
    (e : OpenPartialHomeomorph A (ℝ × ℝ)) {s : Set A}
    (h : e.IsImage s coordinateWedge) (x : s) (hx : x.1 ∈ e.source) :
    x ∈ (wedgeSubtypeLocalChart e h x hx).source := by
  rw [wedgeSubtypeLocalChart,
    OpenPartialHomeomorph.transHomeomorph_source]
  exact mem_subtypeLocalChartOfIsImage_source e h x hx

end HalfSpaceSubtypeChart

/-- The open half-plane used for interior charts inside the half-space model. -/
def positiveCoordinateHalfPlane : Set (ℝ × ℝ) :=
  {q | 0 < q.1}

theorem isOpen_positiveCoordinateHalfPlane : IsOpen positiveCoordinateHalfPlane := by
  exact isOpen_lt continuous_const continuous_fst

/-- Shift the standard real product chart so that `p` has first coordinate one. -/
noncomputable def centeredInteriorChart (p : X) :
    OpenPartialHomeomorph X (ℝ × ℝ) :=
  (complexRealProdChartAt p).transHomeomorph
    (Homeomorph.addRight
      (1 - (complexRealProdChartAt p p).1, 0))

@[simp]
theorem centeredInteriorChart_apply (p q : X) :
    centeredInteriorChart p q =
      complexRealProdChartAt p q +
        (1 - (complexRealProdChartAt p p).1, 0) := by
  rfl

theorem centeredInteriorChart_self_fst (p : X) :
    (centeredInteriorChart p p).1 = 1 := by
  rw [centeredInteriorChart_apply]
  dsimp
  ring

/-- An ambient chart restricted simultaneously to the interior of `K` and to positive first
coordinate. -/
noncomputable def interiorAmbientChart (K : Set X) (p : X) :
    OpenPartialHomeomorph X (ℝ × ℝ) :=
  let e := centeredInteriorChart p
  e.restrOpen
    (interior K ∩ (e.source ∩ e ⁻¹' positiveCoordinateHalfPlane))
    (isOpen_interior.inter
      (e.isOpen_inter_preimage isOpen_positiveCoordinateHalfPlane))

theorem mem_interiorAmbientChart_source (K : Set X) {p : X}
    (hp : p ∈ interior K) : p ∈ (interiorAmbientChart K p).source := by
  rw [interiorAmbientChart, OpenPartialHomeomorph.restrOpen_source]
  have hpSource : p ∈ (centeredInteriorChart p).source := by
    rw [centeredInteriorChart,
      OpenPartialHomeomorph.transHomeomorph_source,
      complexRealProdChartAt_source]
    exact mem_chart_source ℂ p
  refine ⟨hpSource, hp, hpSource, ?_⟩
  change 0 < (centeredInteriorChart p p).1
  rw [centeredInteriorChart_self_fst]
  norm_num

theorem interiorAmbientChart_isImage (K : Set X) {p : X}
    (_hp : p ∈ interior K) :
    (interiorAmbientChart K p).IsImage K coordinateHalfPlane := by
  intro q hqSource
  rw [interiorAmbientChart,
    OpenPartialHomeomorph.restrOpen_source] at hqSource
  have hqInterior : q ∈ interior K := hqSource.2.1
  have hqPositive : centeredInteriorChart p q ∈ positiveCoordinateHalfPlane :=
    hqSource.2.2.2
  change 0 ≤ (centeredInteriorChart p q).1 ↔ q ∈ K
  exact ⟨fun _ => interior_subset hqInterior,
    fun _ => hqPositive.le⟩

noncomputable def interiorHalfSpaceChart (K : Set X) (p : K)
    (hp : p.1 ∈ interior K) :
    OpenPartialHomeomorph K (EuclideanHalfSpace 2) :=
  halfPlaneSubtypeLocalChart (interiorAmbientChart K p.1)
    (interiorAmbientChart_isImage K hp) p
    (mem_interiorAmbientChart_source K hp)

theorem mem_interiorHalfSpaceChart_source (K : Set X) (p : K)
    (hp : p.1 ∈ interior K) :
    p ∈ (interiorHalfSpaceChart K p hp).source :=
  mem_halfPlaneSubtypeLocalChart_source _ _ _ _

theorem mem_carrier_chart_symm_iff_transitionRadialDefining_nonpos
    (D T E : ComplexCoordinateDisk X) (hc : E.center = T.center)
    {z : ℂ} (hz : z ∈ D.chartTransitionDomain T) :
    D.chart.symm z ∈ E.carrier ↔
      D.transitionRadialDefining T E z ≤ 0 := by
  have hpSourceT : D.chart.symm z ∈ T.chart.source := hz.2
  have hpSourceE : D.chart.symm z ∈ E.chart.source := by
    change D.chart.symm z ∈ (chartAt ℂ E.center).source
    rw [hc]
    exact hpSourceT
  rw [E.mem_carrier_iff_radialDefining_chart_nonpos hpSourceE]
  unfold transitionRadialDefining radialDefining chartTransition
  change ‖(chartAt ℂ E.center) (D.chart.symm z) -
      (chartAt ℂ E.center) E.center‖ ^ 2 - E.radius ^ 2 ≤ 0 ↔
    Complex.normSq ((chartAt ℂ T.center) (D.chart.symm z) -
      (chartAt ℂ T.center) T.center) - E.radius ^ 2 ≤ 0
  rw [hc, Complex.normSq_eq_norm_sq]

theorem contDiffOn_transitionRadialDefining [IsManifold mℂ 1 X]
    (D T E : ComplexCoordinateDisk X) :
    ContDiffOn ℝ 1 (D.transitionRadialDefining T E) (D.chartTransitionDomain T) := by
  have hshift : ContDiffOn ℝ 1
      (fun z => D.chartTransition T z - T.chart T.center)
      (D.chartTransitionDomain T) :=
    (D.contDiffOn_chartTransition_real T).sub contDiffOn_const
  have hnormSq : ContDiff ℝ 1 (fun z : ℂ => Complex.normSq z) := by
    simp only [Complex.normSq_apply]
    have hre : ContDiff ℝ 1 (fun z : ℂ => z.re) := by
      change ContDiff ℝ 1 (Complex.reCLM : ℂ → ℝ)
      exact Complex.reCLM.contDiff
    have him : ContDiff ℝ 1 (fun z : ℂ => z.im) := by
      change ContDiff ℝ 1 (Complex.imCLM : ℂ → ℝ)
      exact Complex.imCLM.contDiff
    exact (hre.mul hre).add (him.mul him)
  exact (hnormSq.comp_contDiffOn hshift).sub contDiffOn_const

theorem hasFDerivAt_singleBoundaryMap (D : ComplexCoordinateDisk X) (t : ℝ) (z : ℂ) :
    HasFDerivAt (D.singleBoundaryMap t)
      (D.singleBoundaryDifferential t z) z := by
  unfold singleBoundaryMap singleBoundaryDifferential
  exact (hasFDerivAt_radialDefining (D.chart D.center) D.radius z).neg.prodMk
    (innerSL ℝ (_root_.circleMap 0 D.radius t * Complex.I)).hasFDerivAt

theorem contDiff_singleBoundaryMap (D : ComplexCoordinateDisk X) (t : ℝ) :
    ContDiff ℝ 1 (D.singleBoundaryMap t) := by
  unfold singleBoundaryMap
  exact (contDiff_radialDefining (D.chart D.center) D.radius).neg.prodMk
    (innerSL ℝ (_root_.circleMap 0 D.radius t * Complex.I)).contDiff

theorem singleBoundaryDifferential_injective
    (D : ComplexCoordinateDisk X) (t : ℝ) :
    Function.Injective (D.singleBoundaryDifferential t
      (_root_.circleMap (D.chart D.center) D.radius t)) := by
  let z := _root_.circleMap (D.chart D.center) D.radius t
  let w := _root_.circleMap 0 D.radius t * Complex.I
  let u := z - D.chart D.center
  have hw : w ≠ 0 := by
    dsimp [w]
    simpa only [_root_.deriv_circleMap] using
      (_root_.deriv_circleMap_ne_zero D.radius_pos.ne' :
        deriv (_root_.circleMap (D.chart D.center) D.radius) t ≠ 0)
  unfold singleBoundaryDifferential
  apply test_inj (w := w) (u := u)
  · have hvalue := fderiv_radialDefining_apply_self_sub
      (D.chart D.center) D.radius z
    rw [(hasFDerivAt_radialDefining (D.chart D.center) D.radius z).fderiv] at hvalue
    change -(2 • (innerSL ℝ (z - D.chart D.center)).comp
      (1 : ℂ →L[ℝ] ℂ)) u ≠ 0
    have hbase : (2 • (innerSL ℝ (z - D.chart D.center)).comp
        (1 : ℂ →L[ℝ] ℂ)) u ≠ 0 := by
      rw [hvalue]
      dsimp [u, z]
      simp only [_root_.circleMap_sub_center, _root_.norm_circleMap_zero,
        abs_of_pos D.radius_pos]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 D.radius_pos.ne')
    exact neg_ne_zero.mpr hbase
  · exact hw
  · have htangent := fderiv_radialDefining_apply_circle_tangent
      (D.chart D.center) D.radius t
    rw [(hasFDerivAt_radialDefining (D.chart D.center) D.radius
      (_root_.circleMap (D.chart D.center) D.radius t)).fderiv] at htangent
    change -(2 • (innerSL ℝ
      (_root_.circleMap (D.chart D.center) D.radius t - D.chart D.center)).comp
      (1 : ℂ →L[ℝ] ℂ)) w = 0
    dsimp [w]
    rw [htangent, neg_zero]
  · change innerSL ℝ w w ≠ 0
    simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)

noncomputable def singleBoundaryEquiv
    (D : ComplexCoordinateDisk X) (t : ℝ) : ℂ ≃L[ℝ] ℝ × ℝ :=
  complexToRealProdEquivOfInjective
    (D.singleBoundaryDifferential t
      (_root_.circleMap (D.chart D.center) D.radius t))
    (D.singleBoundaryDifferential_injective t)

/-- An inverse-function chart at a point of one coordinate circle. -/
noncomputable def localSingleBoundaryChart
    (D : ComplexCoordinateDisk X) (t : ℝ) :
    OpenPartialHomeomorph ℂ (ℝ × ℝ) := by
  let z := _root_.circleMap (D.chart D.center) D.radius t
  have hcont : ContDiffAt ℝ 1 (D.singleBoundaryMap t) z :=
    (D.contDiff_singleBoundaryMap t).contDiffAt
  have hderiv : HasFDerivAt (D.singleBoundaryMap t)
      (D.singleBoundaryEquiv t : ℂ →L[ℝ] ℝ × ℝ) z := by
    change HasFDerivAt (D.singleBoundaryMap t)
      (D.singleBoundaryDifferential t z) z
    exact D.hasFDerivAt_singleBoundaryMap t z
  exact (hcont.toOpenPartialHomeomorph (D.singleBoundaryMap t) hderiv
    one_ne_zero).restrOpen D.chart.target D.chart.open_target

theorem mem_localSingleBoundaryChart_source
    (D : ComplexCoordinateDisk X) (t : ℝ) :
    _root_.circleMap (D.chart D.center) D.radius t ∈
      (D.localSingleBoundaryChart t).source := by
  unfold localSingleBoundaryChart
  rw [OpenPartialHomeomorph.restrOpen_source]
  refine ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, ?_⟩
  exact D.sphere_subset_target
    (_root_.circleMap_mem_sphere _ D.radius_pos.le t)

@[simp]
theorem localSingleBoundaryChart_apply
    (D : ComplexCoordinateDisk X) (t : ℝ) (z : ℂ) :
    D.localSingleBoundaryChart t z = D.singleBoundaryMap t z := by
  rfl

theorem localSingleBoundaryChart_isImage_carrier
    (D : ComplexCoordinateDisk X) (t : ℝ) :
    (D.localSingleBoundaryChart t).IsImage
      (D.chart.symm ⁻¹' D.carrier) coordinateHalfPlane := by
  intro z hzSource
  have hzTarget : z ∈ D.chart.target := by
    rw [localSingleBoundaryChart,
      OpenPartialHomeomorph.restrOpen_source] at hzSource
    exact hzSource.2
  simp only [localSingleBoundaryChart_apply, singleBoundaryMap,
    coordinateHalfPlane, Set.mem_ofPred_eq, Set.mem_preimage,
    neg_nonneg]
  exact (D.mem_carrier_chart_symm_iff_radialDefining_nonpos hzTarget).symm

/-- The single-circle chart transported to the surface. -/
noncomputable def surfaceSingleBoundaryChart
    (D : ComplexCoordinateDisk X) (t : ℝ) :
    OpenPartialHomeomorph X (ℝ × ℝ) :=
  D.chart.trans (D.localSingleBoundaryChart t)

theorem surfaceSingleBoundaryChart_isImage_carrier
    (D : ComplexCoordinateDisk X) (t : ℝ) :
    (D.surfaceSingleBoundaryChart t).IsImage D.carrier coordinateHalfPlane := by
  intro p hpSource
  rw [surfaceSingleBoundaryChart, OpenPartialHomeomorph.trans_source] at hpSource
  have himage := D.localSingleBoundaryChart_isImage_carrier t hpSource.2
  change D.localSingleBoundaryChart t (D.chart p) ∈ coordinateHalfPlane ↔
    D.chart.symm (D.chart p) ∈ D.carrier at himage
  rw [D.chart.left_inv hpSource.1] at himage
  simpa only [surfaceSingleBoundaryChart,
    OpenPartialHomeomorph.trans_apply] using himage

theorem circleMap_mem_surfaceSingleBoundaryChart_source
    (D : ComplexCoordinateDisk X) (t : ℝ) :
    D.circleMap t ∈ (D.surfaceSingleBoundaryChart t).source := by
  rw [surfaceSingleBoundaryChart, OpenPartialHomeomorph.trans_source]
  have hzTarget : _root_.circleMap (D.chart D.center) D.radius t ∈ D.chart.target :=
    D.sphere_subset_target
      (_root_.circleMap_mem_sphere _ D.radius_pos.le t)
  refine ⟨D.chart.map_target hzTarget, ?_⟩
  unfold circleMap
  change D.chart (D.chart.symm
    (_root_.circleMap (D.chart D.center) D.radius t)) ∈
      (D.localSingleBoundaryChart t).source
  rw [D.chart.right_inv hzTarget]
  exact D.mem_localSingleBoundaryChart_source t

theorem transitionRadialDefining_circleMap
    (D T E : ComplexCoordinateDisk X) (t : ℝ) :
    D.transitionRadialDefining T E
      (_root_.circleMap (D.chart D.center) D.radius t) =
      D.squaredRadialTransition T t - E.radius ^ 2 := by
  rfl

theorem fderiv_transitionRadialDefining_apply_circle_tangent_ne_zero
    [IsManifold mℂ 1 X]
    (D T E : ComplexCoordinateDisk X) {t : ℝ}
    (ht : t ∈ D.transitionDomain T)
    (hregular :
      (fderivWithin ℝ (D.squaredRadialTransition T)
        (D.transitionDomain T) t).det ≠ 0) :
    fderiv ℝ (D.transitionRadialDefining T E)
      (_root_.circleMap (D.chart D.center) D.radius t)
      (_root_.circleMap 0 D.radius t * Complex.I) ≠ 0 := by
  have hzDomain : _root_.circleMap (D.chart D.center) D.radius t ∈
      D.chartTransitionDomain T := ht
  have hsecondAt : ContDiffAt ℝ 1 (D.transitionRadialDefining T E)
      (_root_.circleMap (D.chart D.center) D.radius t) :=
    (D.contDiffOn_transitionRadialDefining T E).contDiffAt
      ((D.isOpen_chartTransitionDomain T).mem_nhds hzDomain)
  have hcircle := _root_.hasDerivAt_circleMap (D.chart D.center) D.radius t
  have hsecondDeriv :=
    (hsecondAt.differentiableAt one_ne_zero).hasFDerivAt
  have hcompRaw := (hsecondDeriv.comp t hcircle.hasFDerivAt).hasDerivAt
  have hcompIdentity :
      D.transitionRadialDefining T E ∘
          _root_.circleMap (D.chart D.center) D.radius =
        fun s => D.squaredRadialTransition T s - E.radius ^ 2 := by
    funext s
    rfl
  rw [hcompIdentity] at hcompRaw
  have hsqAt : DifferentiableAt ℝ (D.squaredRadialTransition T) t :=
    ((D.contDiffOn_squaredRadialTransition T).contDiffAt
      ((D.isOpen_transitionDomain T).mem_nhds ht)).differentiableAt one_ne_zero
  have hderivEq :
      fderiv ℝ (D.transitionRadialDefining T E)
        (_root_.circleMap (D.chart D.center) D.radius t)
        (_root_.circleMap 0 D.radius t * Complex.I) =
        deriv (D.squaredRadialTransition T) t := by
    simpa only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        hcompRaw.unique (hsqAt.hasDerivAt.sub_const (E.radius ^ 2))
  rw [hderivEq]
  exact deriv_ne_zero_of_fderivWithin_det_ne_zero
    (D.isOpen_transitionDomain T) ht hregular

theorem hasFDerivAt_doubleDefiningMap [IsManifold mℂ 1 X]
    (D T E : ComplexCoordinateDisk X) {z : ℂ}
    (hz : z ∈ D.chartTransitionDomain T) :
    HasFDerivAt (D.doubleDefiningMap T E)
      (D.doubleDefiningDifferential T E z) z := by
  have htransitionAt : ContDiffAt ℝ 1 (D.transitionRadialDefining T E) z :=
    (D.contDiffOn_transitionRadialDefining T E).contDiffAt
      ((D.isOpen_chartTransitionDomain T).mem_nhds hz)
  unfold doubleDefiningMap doubleDefiningDifferential
  exact (hasFDerivAt_radialDefining (D.chart D.center) D.radius z).prodMk
    (htransitionAt.differentiableAt one_ne_zero).hasFDerivAt

theorem contDiffAt_doubleDefiningMap [IsManifold mℂ 1 X]
    (D T E : ComplexCoordinateDisk X) {z : ℂ}
    (hz : z ∈ D.chartTransitionDomain T) :
    ContDiffAt ℝ 1 (D.doubleDefiningMap T E) z := by
  have htransitionAt : ContDiffAt ℝ 1 (D.transitionRadialDefining T E) z :=
    (D.contDiffOn_transitionRadialDefining T E).contDiffAt
      ((D.isOpen_chartTransitionDomain T).mem_nhds hz)
  unfold doubleDefiningMap
  exact (contDiff_radialDefining (D.chart D.center) D.radius).contDiffAt.prodMk
    htransitionAt

theorem doubleDefiningDifferential_injective_of_regular
    [IsManifold mℂ 1 X]
    (D T E : ComplexCoordinateDisk X) {t : ℝ}
    (ht : t ∈ D.transitionDomain T)
    (hregular :
      (fderivWithin ℝ (D.squaredRadialTransition T)
        (D.transitionDomain T) t).det ≠ 0) :
    Function.Injective (D.doubleDefiningDifferential T E
      (_root_.circleMap (D.chart D.center) D.radius t)) := by
  unfold doubleDefiningDifferential
  apply test_inj
      (w := _root_.circleMap 0 D.radius t * Complex.I)
      (u := _root_.circleMap (D.chart D.center) D.radius t -
        D.chart D.center)
  · have hvalue := fderiv_radialDefining_apply_self_sub
      (D.chart D.center) D.radius
      (_root_.circleMap (D.chart D.center) D.radius t)
    rw [(hasFDerivAt_radialDefining (D.chart D.center) D.radius
      (_root_.circleMap (D.chart D.center) D.radius t)).fderiv] at hvalue
    rw [hvalue]
    simp only [_root_.circleMap_sub_center, _root_.norm_circleMap_zero,
      abs_of_pos D.radius_pos]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 D.radius_pos.ne')
  · simpa only [_root_.deriv_circleMap] using
      (_root_.deriv_circleMap_ne_zero D.radius_pos.ne' :
        deriv (_root_.circleMap (D.chart D.center) D.radius) t ≠ 0)
  · have htangent := fderiv_radialDefining_apply_circle_tangent
      (D.chart D.center) D.radius t
    rw [(hasFDerivAt_radialDefining (D.chart D.center) D.radius
      (_root_.circleMap (D.chart D.center) D.radius t)).fderiv] at htangent
    exact htangent
  · exact D.fderiv_transitionRadialDefining_apply_circle_tangent_ne_zero
      T E ht hregular

noncomputable def doubleDefiningEquiv [IsManifold mℂ 1 X]
    (D T E : ComplexCoordinateDisk X) (t : ℝ)
    (ht : t ∈ D.transitionDomain T)
    (hregular :
      (fderivWithin ℝ (D.squaredRadialTransition T)
        (D.transitionDomain T) t).det ≠ 0) : ℂ ≃L[ℝ] ℝ × ℝ :=
  complexToRealProdEquivOfInjective
    (D.doubleDefiningDifferential T E
      (_root_.circleMap (D.chart D.center) D.radius t))
    (D.doubleDefiningDifferential_injective_of_regular T E ht hregular)

@[simp]
theorem doubleDefiningEquiv_apply [IsManifold mℂ 1 X]
    (D T E : ComplexCoordinateDisk X) (t : ℝ)
    (ht : t ∈ D.transitionDomain T)
    (hregular :
      (fderivWithin ℝ (D.squaredRadialTransition T)
        (D.transitionDomain T) t).det ≠ 0) (z : ℂ) :
    D.doubleDefiningEquiv T E t ht hregular z =
      D.doubleDefiningDifferential T E
        (_root_.circleMap (D.chart D.center) D.radius t) z := by
  rfl

/-- The inverse-function chart whose coordinates are the two signed radial functions at a
transverse crossing of coordinate circles. -/
noncomputable def localDoubleBoundaryChart [IsManifold mℂ 1 X]
    (D T E : ComplexCoordinateDisk X) (t : ℝ)
    (ht : t ∈ D.transitionDomain T)
    (hregular :
      (fderivWithin ℝ (D.squaredRadialTransition T)
        (D.transitionDomain T) t).det ≠ 0) :
    OpenPartialHomeomorph ℂ (ℝ × ℝ) := by
  let z := _root_.circleMap (D.chart D.center) D.radius t
  have hz : z ∈ D.chartTransitionDomain T := ht
  have hcont : ContDiffAt ℝ 1 (D.doubleDefiningMap T E) z :=
    D.contDiffAt_doubleDefiningMap T E hz
  have hderiv : HasFDerivAt (D.doubleDefiningMap T E)
      (D.doubleDefiningEquiv T E t ht hregular : ℂ →L[ℝ] ℝ × ℝ) z := by
    change HasFDerivAt (D.doubleDefiningMap T E)
      (D.doubleDefiningDifferential T E z) z
    exact D.hasFDerivAt_doubleDefiningMap T E hz
  exact (hcont.toOpenPartialHomeomorph (D.doubleDefiningMap T E) hderiv
    one_ne_zero).restrOpen (D.chartTransitionDomain T)
      (D.isOpen_chartTransitionDomain T)

theorem mem_localDoubleBoundaryChart_source [IsManifold mℂ 1 X]
    (D T E : ComplexCoordinateDisk X) (t : ℝ)
    (ht : t ∈ D.transitionDomain T)
    (hregular :
      (fderivWithin ℝ (D.squaredRadialTransition T)
        (D.transitionDomain T) t).det ≠ 0) :
    _root_.circleMap (D.chart D.center) D.radius t ∈
      (D.localDoubleBoundaryChart T E t ht hregular).source := by
  unfold localDoubleBoundaryChart
  rw [OpenPartialHomeomorph.restrOpen_source]
  exact ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, ht⟩

@[simp]
theorem localDoubleBoundaryChart_apply [IsManifold mℂ 1 X]
    (D T E : ComplexCoordinateDisk X) (t : ℝ)
    (ht : t ∈ D.transitionDomain T)
    (hregular :
      (fderivWithin ℝ (D.squaredRadialTransition T)
        (D.transitionDomain T) t).det ≠ 0) (z : ℂ) :
    D.localDoubleBoundaryChart T E t ht hregular z =
      D.doubleDefiningMap T E z := by
  rfl

theorem localDoubleBoundaryChart_isImage_union [IsManifold mℂ 1 X]
    (D T E : ComplexCoordinateDisk X) (hc : E.center = T.center) (t : ℝ)
    (ht : t ∈ D.transitionDomain T)
    (hregular :
      (fderivWithin ℝ (D.squaredRadialTransition T)
        (D.transitionDomain T) t).det ≠ 0) :
    (D.localDoubleBoundaryChart T E t ht hregular).IsImage
      (D.chart.symm ⁻¹' (D.carrier ∪ E.carrier)) coordinateWedge := by
  intro z hzSource
  have hzDomain : z ∈ D.chartTransitionDomain T := by
    rw [localDoubleBoundaryChart,
      OpenPartialHomeomorph.restrOpen_source] at hzSource
    exact hzSource.2
  have hzTarget : z ∈ D.chart.target := hzDomain.1
  simp only [localDoubleBoundaryChart_apply, doubleDefiningMap,
    coordinateWedge, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_union]
  rw [D.mem_carrier_chart_symm_iff_radialDefining_nonpos hzTarget,
    D.mem_carrier_chart_symm_iff_transitionRadialDefining_nonpos T E hc hzDomain]

/-- The transverse signed-radial chart, transported back from `D`'s complex chart to the
surface. -/
noncomputable def surfaceDoubleBoundaryChart [IsManifold mℂ 1 X]
    (D T E : ComplexCoordinateDisk X) (t : ℝ)
    (ht : t ∈ D.transitionDomain T)
    (hregular :
      (fderivWithin ℝ (D.squaredRadialTransition T)
        (D.transitionDomain T) t).det ≠ 0) :
    OpenPartialHomeomorph X (ℝ × ℝ) :=
  D.chart.trans (D.localDoubleBoundaryChart T E t ht hregular)

theorem surfaceDoubleBoundaryChart_isImage_union [IsManifold mℂ 1 X]
    (D T E : ComplexCoordinateDisk X) (hc : E.center = T.center) (t : ℝ)
    (ht : t ∈ D.transitionDomain T)
    (hregular :
      (fderivWithin ℝ (D.squaredRadialTransition T)
        (D.transitionDomain T) t).det ≠ 0) :
    (D.surfaceDoubleBoundaryChart T E t ht hregular).IsImage
      (D.carrier ∪ E.carrier) coordinateWedge := by
  intro p hpSource
  rw [surfaceDoubleBoundaryChart, OpenPartialHomeomorph.trans_source] at hpSource
  have himage := D.localDoubleBoundaryChart_isImage_union T E hc t ht hregular
    hpSource.2
  change D.localDoubleBoundaryChart T E t ht hregular (D.chart p) ∈
      coordinateWedge ↔ D.chart.symm (D.chart p) ∈ D.carrier ∪ E.carrier at himage
  rw [D.chart.left_inv hpSource.1] at himage
  simpa only [surfaceDoubleBoundaryChart,
    OpenPartialHomeomorph.trans_apply] using himage

theorem circleMap_mem_surfaceDoubleBoundaryChart_source [IsManifold mℂ 1 X]
    (D T E : ComplexCoordinateDisk X) (t : ℝ)
    (ht : t ∈ D.transitionDomain T)
    (hregular :
      (fderivWithin ℝ (D.squaredRadialTransition T)
        (D.transitionDomain T) t).det ≠ 0) :
    D.circleMap t ∈
      (D.surfaceDoubleBoundaryChart T E t ht hregular).source := by
  rw [surfaceDoubleBoundaryChart, OpenPartialHomeomorph.trans_source]
  have hzTarget : _root_.circleMap (D.chart D.center) D.radius t ∈ D.chart.target :=
    D.sphere_subset_target
      (_root_.circleMap_mem_sphere _ D.radius_pos.le t)
  refine ⟨D.chart.map_target hzTarget, ?_⟩
  unfold circleMap
  change D.chart (D.chart.symm
    (_root_.circleMap (D.chart D.center) D.radius t)) ∈
      (D.localDoubleBoundaryChart T E t ht hregular).source
  rw [D.chart.right_inv hzTarget]
  exact D.mem_localDoubleBoundaryChart_source T E t ht hregular

theorem isImage_restrOpen_of_local_iff
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : OpenPartialHomeomorph A B) {s t : Set A} {u : Set B}
    (h : e.IsImage s u) (o : Set A) (ho : IsOpen o)
    (hst : ∀ x ∈ o, x ∈ s ↔ x ∈ t) :
    (e.restrOpen o ho).IsImage t u := by
  intro x hxSource
  rw [OpenPartialHomeomorph.restrOpen_source] at hxSource
  exact (h hxSource.1).trans (hst x hxSource.2)

namespace RegularizedFamily

variable {n : ℕ} {D Dplus : Fin n → ComplexCoordinateDisk X}

theorem activeBoundaryIndices_eq_pair (R : RegularizedFamily D Dplus)
    {p : X} {i j : Fin n}
    (hi : i ∈ R.activeBoundaryIndices p)
    (hj : j ∈ R.activeBoundaryIndices p) (hij : i ≠ j) :
    R.activeBoundaryIndices p = {i, j} := by
  classical
  have hsubset : ({i, j} : Finset (Fin n)) ⊆ R.activeBoundaryIndices p := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hi
    · exact hj
  apply (Finset.eq_of_subset_of_card_le hsubset ?_).symm
  simpa only [Finset.card_pair hij] using R.card_activeBoundaryIndices_le_two p

theorem activeCarrier_eq_pair (R : RegularizedFamily D Dplus)
    {p : X} {i j : Fin n}
    (hi : i ∈ R.activeBoundaryIndices p)
    (hj : j ∈ R.activeBoundaryIndices p) (hij : i ≠ j) :
    R.activeCarrier p = (R.chosen i).carrier ∪ (R.chosen j).carrier := by
  rw [activeCarrier, R.activeBoundaryIndices_eq_pair hi hj hij]
  simp

theorem activeCarrier_eq_singleton (R : RegularizedFamily D Dplus)
    {p : X} {i : Fin n} (hactive : R.activeBoundaryIndices p = {i}) :
    R.activeCarrier p = (R.chosen i).carrier := by
  rw [activeCarrier, hactive]
  simp

theorem mem_familyCarrier_iff_mem_pair_of_mem_inactiveAvoidance
    (R : RegularizedFamily D Dplus) {p q : X} {i j : Fin n}
    (hi : i ∈ R.activeBoundaryIndices p)
    (hj : j ∈ R.activeBoundaryIndices p) (hij : i ≠ j)
    (hq : q ∈ R.inactiveAvoidanceNeighborhood p) :
    q ∈ coordinateDiskFamilyCarrier R.chosen ↔
      q ∈ (R.chosen i).carrier ∪ (R.chosen j).carrier := by
  have hlocal := R.inactiveAvoidance_inter_familyCarrier p
  rw [R.activeCarrier_eq_pair hi hj hij] at hlocal
  constructor
  · intro hfamily
    have hmem : q ∈ R.inactiveAvoidanceNeighborhood p ∩
        coordinateDiskFamilyCarrier R.chosen := ⟨hq, hfamily⟩
    rw [hlocal] at hmem
    exact hmem.2
  · intro hpair
    have hmem : q ∈ R.inactiveAvoidanceNeighborhood p ∩
        ((R.chosen i).carrier ∪ (R.chosen j).carrier) := ⟨hq, hpair⟩
    rw [← hlocal] at hmem
    exact hmem.2

theorem mem_familyCarrier_iff_mem_singleton_of_mem_inactiveAvoidance
    (R : RegularizedFamily D Dplus) {p q : X} {i : Fin n}
    (hactive : R.activeBoundaryIndices p = {i})
    (hq : q ∈ R.inactiveAvoidanceNeighborhood p) :
    q ∈ coordinateDiskFamilyCarrier R.chosen ↔ q ∈ (R.chosen i).carrier := by
  have hlocal := R.inactiveAvoidance_inter_familyCarrier p
  rw [R.activeCarrier_eq_singleton hactive] at hlocal
  constructor
  · intro hfamily
    have hmem : q ∈ R.inactiveAvoidanceNeighborhood p ∩
        coordinateDiskFamilyCarrier R.chosen := ⟨hq, hfamily⟩
    rw [hlocal] at hmem
    exact hmem.2
  · intro hi
    have hmem : q ∈ R.inactiveAvoidanceNeighborhood p ∩
        (R.chosen i).carrier := ⟨hq, hi⟩
    rw [← hlocal] at hmem
    exact hmem.2

theorem exists_halfSpaceChart_of_active_singleton
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    {p : X} (hp : p ∈ frontier (coordinateDiskFamilyCarrier R.chosen))
    {i : Fin n} (hactive : R.activeBoundaryIndices p = {i}) :
    ∃ e : OpenPartialHomeomorph
        (coordinateDiskFamilyCarrier R.chosen) (EuclideanHalfSpace 2),
      (⟨p, (coordinateDiskFamilyCarrier_isCompact R.chosen).isClosed.frontier_subset hp⟩ :
        coordinateDiskFamilyCarrier R.chosen) ∈ e.source := by
  have hi : i ∈ R.activeBoundaryIndices p := by
    rw [hactive]
    simp
  have hpBoundary : p ∈ (R.chosen i).boundaryCarrier :=
    (R.mem_activeBoundaryIndices p i).mp hi
  obtain ⟨t, _htPeriod, htp⟩ :=
    (R.chosen i).boundaryCarrier_subset_circleMap_image_Icc hpBoundary
  let e0 := (R.chosen i).surfaceSingleBoundaryChart t
  have hpE0 : p ∈ e0.source := by
    rw [← htp]
    exact (R.chosen i).circleMap_mem_surfaceSingleBoundaryChart_source t
  let o := R.inactiveAvoidanceNeighborhood p
  have ho : IsOpen o := R.isOpen_inactiveAvoidanceNeighborhood p
  have hpo : p ∈ o :=
    R.mem_inactiveAvoidanceNeighborhood_of_mem_frontier hp
  let e := e0.restrOpen o ho
  have himage0 : e0.IsImage (R.chosen i).carrier coordinateHalfPlane :=
    (R.chosen i).surfaceSingleBoundaryChart_isImage_carrier t
  have himage : e.IsImage
      (coordinateDiskFamilyCarrier R.chosen) coordinateHalfPlane := by
    apply isImage_restrOpen_of_local_iff e0 himage0 o ho
    intro q hqo
    exact (R.mem_familyCarrier_iff_mem_singleton_of_mem_inactiveAvoidance
      hactive hqo).symm
  have hpE : p ∈ e.source := by
    change p ∈ (e0.restrOpen o ho).source
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hpE0, hpo⟩
  let pK : coordinateDiskFamilyCarrier R.chosen :=
    ⟨p, (coordinateDiskFamilyCarrier_isCompact R.chosen).isClosed.frontier_subset hp⟩
  refine ⟨halfPlaneSubtypeLocalChart e himage pK hpE, ?_⟩
  exact mem_halfPlaneSubtypeLocalChart_source e himage pK hpE

theorem exists_halfSpaceChart_of_active_pair_of_lt
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    {p : X} (hp : p ∈ frontier (coordinateDiskFamilyCarrier R.chosen))
    {i j : Fin n} (hi : i ∈ R.activeBoundaryIndices p)
    (hj : j ∈ R.activeBoundaryIndices p) (hij : i < j) :
    ∃ e : OpenPartialHomeomorph
        (coordinateDiskFamilyCarrier R.chosen) (EuclideanHalfSpace 2),
      (⟨p, (coordinateDiskFamilyCarrier_isCompact R.chosen).isClosed.frontier_subset hp⟩ :
        coordinateDiskFamilyCarrier R.chosen) ∈ e.source := by
  have hpI : p ∈ (R.chosen i).boundaryCarrier :=
    (R.mem_activeBoundaryIndices p i).mp hi
  have hpJ : p ∈ (R.chosen j).boundaryCarrier :=
    (R.mem_activeBoundaryIndices p j).mp hj
  obtain ⟨t, htPeriod, htp⟩ :=
    (R.chosen i).boundaryCarrier_subset_circleMap_image_Icc hpI
  have htCross : t ∈ (R.chosen i).crossingParameters (R.chosen j) := by
    refine ⟨htPeriod, ?_⟩
    change (R.chosen i).circleMap t ∈ (R.chosen j).boundaryCarrier
    rw [htp]
    exact hpJ
  have hc : (R.chosen j).center = (Dplus j).center :=
    R.chosen_center_eq_buffer hcenter j
  have htDomain : t ∈ (R.chosen i).transitionDomain (Dplus j) :=
    (R.chosen i).crossingParameters_subset_transitionDomain
      (Dplus j) (R.chosen j) hc (R.outer_radius_lt j) htCross
  have hvalue : (R.chosen i).squaredRadialTransition (Dplus j) t =
      (R.chosen j).radius ^ 2 := by
    apply (R.chosen i).squaredRadialTransition_eq_radius_sq_of_circleMap_mem_boundaryCarrier
      (Dplus j) (R.chosen j) hc
    rw [htp]
    exact hpJ
  have hregular := R.regular i j hij t htDomain hvalue
  let e0 := (R.chosen i).surfaceDoubleBoundaryChart
    (Dplus j) (R.chosen j) t htDomain hregular
  have hpE0 : p ∈ e0.source := by
    rw [← htp]
    exact (R.chosen i).circleMap_mem_surfaceDoubleBoundaryChart_source
      (Dplus j) (R.chosen j) t htDomain hregular
  let o := R.inactiveAvoidanceNeighborhood p
  have ho : IsOpen o := R.isOpen_inactiveAvoidanceNeighborhood p
  have hpo : p ∈ o :=
    R.mem_inactiveAvoidanceNeighborhood_of_mem_frontier hp
  let e := e0.restrOpen o ho
  have himage0 : e0.IsImage
      ((R.chosen i).carrier ∪ (R.chosen j).carrier) coordinateWedge :=
    (R.chosen i).surfaceDoubleBoundaryChart_isImage_union
      (Dplus j) (R.chosen j) hc t htDomain hregular
  have himage : e.IsImage
      (coordinateDiskFamilyCarrier R.chosen) coordinateWedge := by
    apply isImage_restrOpen_of_local_iff e0 himage0 o ho
    intro q hqo
    exact (R.mem_familyCarrier_iff_mem_pair_of_mem_inactiveAvoidance
      hi hj hij.ne hqo).symm
  have hpE : p ∈ e.source := by
    change p ∈ (e0.restrOpen o ho).source
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hpE0, hpo⟩
  let pK : coordinateDiskFamilyCarrier R.chosen :=
    ⟨p, (coordinateDiskFamilyCarrier_isCompact R.chosen).isClosed.frontier_subset hp⟩
  refine ⟨wedgeSubtypeLocalChart e himage pK hpE, ?_⟩
  exact mem_wedgeSubtypeLocalChart_source e himage pK hpE

theorem exists_halfSpaceChart_of_active_pair
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    {p : X} (hp : p ∈ frontier (coordinateDiskFamilyCarrier R.chosen))
    {i j : Fin n} (hi : i ∈ R.activeBoundaryIndices p)
    (hj : j ∈ R.activeBoundaryIndices p) (hij : i ≠ j) :
    ∃ e : OpenPartialHomeomorph
        (coordinateDiskFamilyCarrier R.chosen) (EuclideanHalfSpace 2),
      (⟨p, (coordinateDiskFamilyCarrier_isCompact R.chosen).isClosed.frontier_subset hp⟩ :
        coordinateDiskFamilyCarrier R.chosen) ∈ e.source := by
  rcases lt_or_gt_of_ne hij with hijlt | hjilt
  · exact R.exists_halfSpaceChart_of_active_pair_of_lt hcenter hp hi hj hijlt
  · exact R.exists_halfSpaceChart_of_active_pair_of_lt hcenter hp hj hi hjilt

theorem exists_halfSpaceChart
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    (p : coordinateDiskFamilyCarrier R.chosen) :
    ∃ e : OpenPartialHomeomorph
        (coordinateDiskFamilyCarrier R.chosen) (EuclideanHalfSpace 2),
      p ∈ e.source := by
  by_cases hpInterior : p.1 ∈ interior (coordinateDiskFamilyCarrier R.chosen)
  · exact ⟨interiorHalfSpaceChart _ p hpInterior,
      mem_interiorHalfSpaceChart_source _ p hpInterior⟩
  · have hpFrontier : p.1 ∈ frontier (coordinateDiskFamilyCarrier R.chosen) :=
      (mem_frontier_iff_notMem_interior p.2).mpr hpInterior
    have hactive : (R.activeBoundaryIndices p.1).Nonempty :=
      R.activeBoundaryIndices_nonempty_of_mem_frontier hpFrontier
    have hcardPos : 0 < (R.activeBoundaryIndices p.1).card :=
      Finset.card_pos.mpr hactive
    have hcardLe : (R.activeBoundaryIndices p.1).card ≤ 2 :=
      R.card_activeBoundaryIndices_le_two p.1
    have hcard : (R.activeBoundaryIndices p.1).card = 1 ∨
        (R.activeBoundaryIndices p.1).card = 2 := by
      omega
    rcases hcard with hcard | hcard
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
      obtain ⟨e, he⟩ := R.exists_halfSpaceChart_of_active_singleton
        hpFrontier hi
      refine ⟨e, ?_⟩
      simpa only [Subtype.coe_eta] using he
    · obtain ⟨i, j, hij, hpair⟩ := Finset.card_eq_two.mp hcard
      have hi : i ∈ R.activeBoundaryIndices p.1 := by
        rw [hpair]
        simp
      have hj : j ∈ R.activeBoundaryIndices p.1 := by
        rw [hpair]
        simp
      obtain ⟨e, he⟩ := R.exists_halfSpaceChart_of_active_pair
        hcenter hpFrontier hi hj hij
      refine ⟨e, ?_⟩
      simpa only [Subtype.coe_eta] using he

/-- The topological manifold-with-boundary atlas carried by a finite regularized disk union. -/
@[instance_reducible]
noncomputable def chartedSpaceEuclideanHalfSpace
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center) :
    ChartedSpace (EuclideanHalfSpace 2)
      (coordinateDiskFamilyCarrier R.chosen) := by
  let chosenChart : coordinateDiskFamilyCarrier R.chosen →
      OpenPartialHomeomorph (coordinateDiskFamilyCarrier R.chosen)
        (EuclideanHalfSpace 2) :=
    fun p => Classical.choose (R.exists_halfSpaceChart hcenter p)
  exact
    { atlas := Set.range chosenChart
      chartAt := chosenChart
      mem_chart_source := fun p =>
        Classical.choose_spec (R.exists_halfSpaceChart hcenter p)
      chart_mem_atlas := fun p => Set.mem_range_self p }

theorem isManifold_zero_euclideanHalfSpace
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center) :
    letI := R.chartedSpaceEuclideanHalfSpace hcenter
    IsManifold (modelWithCornersEuclideanHalfSpace 2) 0
      (coordinateDiskFamilyCarrier R.chosen) := by
  infer_instance

end RegularizedFamily

end Submission.ComplexCoordinateDisk
