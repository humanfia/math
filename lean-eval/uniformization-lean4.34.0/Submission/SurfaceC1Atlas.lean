import Submission.RoundedLayerBoundaryComponents
import Submission.BoundaryTransverseField
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Geometry.Manifold.Diffeomorph

open LeanEval.Geometry
open scoped Manifold ContDiff Topology

namespace Submission

open Set
open ComplexCoordinateDisk

noncomputable section

/-- The standard Euclidean two-space written as a real product. -/
noncomputable def euclideanFinTwoEquivRealProd :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ where
  toFun v := (v 0, v 1)
  invFun q := WithLp.toLp 2 ![q.1, q.2]
  map_add' := by
    intro x y
    ext <;> rfl
  map_smul' := by
    intro a x
    ext <;> rfl
  left_inv := by
    intro v
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    funext i
    fin_cases i <;> rfl
  right_inv := by
    intro q
    apply Prod.ext <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (by fun_prop)

/-- The usual Euclidean half-space model with its ambient coordinates written as `ℝ × ℝ`.
This is linearly equivalent to `modelWithCornersEuclideanHalfSpace 2`, while matching the
ambient boundary-straightening charts definitionally. -/
noncomputable def realProdEuclideanHalfSpaceModel :
    ModelWithCorners ℝ (ℝ × ℝ) (EuclideanHalfSpace 2) :=
  (modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv
    euclideanFinTwoEquivRealProd

/-- A set together with one ambient C¹ half-plane chart at each of its points. -/
structure AmbientC1HalfPlaneAtlas
    (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] (s : Set X) where
  chart : s → AmbientRealC1OpenPartialHomeomorph X
  mem_source : ∀ p, p.1 ∈ (chart p).toOpenPartialHomeomorph.source
  isImage : ∀ p, (chart p).toOpenPartialHomeomorph.IsImage s coordinateHalfPlane

namespace AmbientC1HalfPlaneAtlas

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {s : Set X} (A : AmbientC1HalfPlaneAtlas X s)

/-- Restrict each ambient half-plane chart to the carrier subtype. -/
noncomputable def subtypeChart (p : s) :
    OpenPartialHomeomorph s (EuclideanHalfSpace 2) :=
  halfPlaneSubtypeLocalChart (A.chart p).toOpenPartialHomeomorph
    (A.isImage p) p (A.mem_source p)

theorem mem_subtypeChart_source (p : s) : p ∈ (A.subtypeChart p).source :=
  mem_halfPlaneSubtypeLocalChart_source _ _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem mem_subtypeChart_source_iff (p q : s) :
    q ∈ (A.subtypeChart p).source ↔
      q.1 ∈ (A.chart p).toOpenPartialHomeomorph.source := by
  simp [subtypeChart, halfPlaneSubtypeLocalChart, subtypeLocalChartOfIsImage,
    sourceOpenInSubtype]

set_option backward.isDefEq.respectTransparency false in
theorem mem_subtypeChart_target_iff (p : s) (y : EuclideanHalfSpace 2) :
    y ∈ (A.subtypeChart p).target ↔
      realProdEuclideanHalfSpaceModel y ∈
        (A.chart p).toOpenPartialHomeomorph.target := by
  simp [realProdEuclideanHalfSpaceModel, euclideanFinTwoEquivRealProd,
    subtypeChart, halfPlaneSubtypeLocalChart, subtypeLocalChartOfIsImage,
    targetOpenInSubtype, coordinateHalfPlaneHomeomorphEuclideanHalfSpace,
    realProdHalfPlaneHomeomorphEuclideanHalfSpace]
  change
    ((coordinateHalfPlaneHomeomorphEuclideanHalfSpace.symm y :
      coordinateHalfPlane) : ℝ × ℝ) ∈
        (A.chart p).toOpenPartialHomeomorph.target ↔
      realProdEuclideanHalfSpaceModel y ∈
        (A.chart p).toOpenPartialHomeomorph.target
  have hcoordinates :
      ((coordinateHalfPlaneHomeomorphEuclideanHalfSpace.symm y :
        coordinateHalfPlane) : ℝ × ℝ) =
        realProdEuclideanHalfSpaceModel y := by
    apply Prod.ext <;> rfl
  rw [hcoordinates]

theorem realProdModel_subtypeChart_apply (p q : s)
    (hq : q ∈ (A.subtypeChart p).source) :
    realProdEuclideanHalfSpaceModel (A.subtypeChart p q) =
      (A.chart p).toOpenPartialHomeomorph q.1 := by
  let e := (A.chart p).toOpenPartialHomeomorph
  let U := sourceOpenInSubtype e s
  have hU : Nonempty U := ⟨⟨p, A.mem_source p⟩⟩
  let u := U.openPartialHomeomorphSubtypeCoe hU
  have hqu : q ∈ u.target := by
    change q ∈ (U.openPartialHomeomorphSubtypeCoe hU).target
    rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    exact (A.mem_subtypeChart_source_iff p q).mp hq
  have hu : (u.symm q).1 = q := by
    simpa only [u, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe,
      id_eq] using u.right_inv hqu
  simp [realProdEuclideanHalfSpaceModel, euclideanFinTwoEquivRealProd,
    subtypeChart, halfPlaneSubtypeLocalChart, subtypeLocalChartOfIsImage,
    homeomorphSubtypeOpenOfIsImage, coordinateHalfPlaneHomeomorphEuclideanHalfSpace,
    realProdHalfPlaneHomeomorphEuclideanHalfSpace]
  change e (u.symm q).1.1 = e q.1
  exact congrArg (fun z : s => e z.1) hu

theorem subtypeChart_symm_apply_val (p : s) (y : EuclideanHalfSpace 2)
    (hy : y ∈ (A.subtypeChart p).target) :
    ((A.subtypeChart p).symm y).1 =
      (A.chart p).toOpenPartialHomeomorph.symm
        (realProdEuclideanHalfSpaceModel y) := by
  let e := (A.chart p).toOpenPartialHomeomorph
  let V := targetOpenInSubtype e coordinateHalfPlane
  have hpTarget : e p.1 ∈ e.target := e.map_source (A.mem_source p)
  have hpHalf : e p.1 ∈ coordinateHalfPlane :=
    (A.isImage p (A.mem_source p)).mpr p.2
  have hV : Nonempty V := ⟨⟨⟨e p.1, hpHalf⟩, hpTarget⟩⟩
  let v := V.openPartialHomeomorphSubtypeCoe hV
  let q : coordinateHalfPlane :=
    coordinateHalfPlaneHomeomorphEuclideanHalfSpace.symm y
  have hqval : q.1 = realProdEuclideanHalfSpaceModel y := by
    apply Prod.ext <;> rfl
  have hqv : q ∈ v.target := by
    change q ∈ (V.openPartialHomeomorphSubtypeCoe hV).target
    rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    change q.1 ∈ e.target
    rw [hqval]
    exact (A.mem_subtypeChart_target_iff p y).mp hy
  have hv : (v.symm q).1 = q := by
    simpa only [v, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe,
      id_eq] using v.right_inv hqv
  simp [realProdEuclideanHalfSpaceModel, euclideanFinTwoEquivRealProd,
    subtypeChart, halfPlaneSubtypeLocalChart, subtypeLocalChartOfIsImage,
    homeomorphSubtypeOpenOfIsImage, coordinateHalfPlaneHomeomorphEuclideanHalfSpace,
    realProdHalfPlaneHomeomorphEuclideanHalfSpace]
  change e.symm (v.symm q).1.1 = e.symm (realProdEuclideanHalfSpaceModel y)
  rw [congrArg Subtype.val hv, hqval]

@[instance_reducible]
noncomputable def chartedSpace : ChartedSpace (EuclideanHalfSpace 2) s where
  atlas := Set.range A.subtypeChart
  chartAt := A.subtypeChart
  mem_chart_source := A.mem_subtypeChart_source
  chart_mem_atlas := fun p => Set.mem_range_self p

theorem subtypeTransition_mapsTo_ambient (p q : s) :
    MapsTo realProdEuclideanHalfSpaceModel
      ((A.subtypeChart p).symm.trans (A.subtypeChart q)).source
      ((A.chart p).toOpenPartialHomeomorph.symm.trans
        (A.chart q).toOpenPartialHomeomorph).source := by
  intro y hy
  rw [OpenPartialHomeomorph.trans_source] at hy ⊢
  refine ⟨(A.mem_subtypeChart_target_iff p y).mp hy.1, ?_⟩
  have hsymm := A.subtypeChart_symm_apply_val p y hy.1
  have hsource :=
    (A.mem_subtypeChart_source_iff q ((A.subtypeChart p).symm y)).mp hy.2
  rwa [hsymm] at hsource

theorem realProdModel_subtypeTransition_apply (p q : s)
    (y : EuclideanHalfSpace 2)
    (hy : y ∈ ((A.subtypeChart p).symm.trans
      (A.subtypeChart q)).source) :
    realProdEuclideanHalfSpaceModel
        (((A.subtypeChart p).symm.trans (A.subtypeChart q)) y) =
      ((A.chart p).toOpenPartialHomeomorph.symm.trans
        (A.chart q).toOpenPartialHomeomorph)
          (realProdEuclideanHalfSpaceModel y) := by
  rw [OpenPartialHomeomorph.trans_source] at hy
  change realProdEuclideanHalfSpaceModel
      (A.subtypeChart q ((A.subtypeChart p).symm y)) =
    (A.chart q).toOpenPartialHomeomorph
      ((A.chart p).toOpenPartialHomeomorph.symm
        (realProdEuclideanHalfSpaceModel y))
  rw [A.realProdModel_subtypeChart_apply q _ hy.2,
    A.subtypeChart_symm_apply_val p y hy.1]

/-- Ambient C¹ half-plane charts induce a genuine order-one manifold-with-boundary
structure on the carrier subtype. -/
theorem isManifold (A : AmbientC1HalfPlaneAtlas X s) :
    let _ : ChartedSpace (EuclideanHalfSpace 2) s := A.chartedSpace
    IsManifold realProdEuclideanHalfSpaceModel 1 s := by
  let _ : ChartedSpace (EuclideanHalfSpace 2) s := A.chartedSpace
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
  let t := (A.subtypeChart p).symm.trans (A.subtypeChart q)
  let T := (A.chart p).toOpenPartialHomeomorph.symm.trans
    (A.chart q).toOpenPartialHomeomorph
  apply (AmbientC1CompactSurface.boundaryChartTransition_contDiffOn
    (A.chart p) (A.chart q)).congr_mono
  · intro z hz
    have hzModel : realProdEuclideanHalfSpaceModel.symm z ∈ t.source := hz.1
    have hzRange : z ∈ range realProdEuclideanHalfSpaceModel := hz.2
    change realProdEuclideanHalfSpaceModel
        (t (realProdEuclideanHalfSpaceModel.symm z)) = T z
    rw [A.realProdModel_subtypeTransition_apply p q _ hzModel,
      realProdEuclideanHalfSpaceModel.right_inv hzRange]
  · intro z hz
    have hzAmbient := A.subtypeTransition_mapsTo_ambient p q hz.1
    rwa [realProdEuclideanHalfSpaceModel.right_inv hz.2] at hzAmbient

/-- The same induced atlas, expressed using mathlib's standard Euclidean half-space model. -/
theorem isManifold_standard (A : AmbientC1HalfPlaneAtlas X s) :
    let _ : ChartedSpace (EuclideanHalfSpace 2) s := A.chartedSpace
    IsManifold (modelWithCornersEuclideanHalfSpace 2) 1 s := by
  let _ : ChartedSpace (EuclideanHalfSpace 2) s := A.chartedSpace
  let _ : IsManifold realProdEuclideanHalfSpaceModel 1 s := A.isManifold
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have htransition :=
    ((contDiffGroupoid 1 realProdEuclideanHalfSpaceModel).compatible he he').1
  have hmaps : MapsTo euclideanFinTwoEquivRealProd
      ((modelWithCornersEuclideanHalfSpace 2).symm ⁻¹'
        (e.symm.trans e').source ∩
        range (modelWithCornersEuclideanHalfSpace 2))
      (realProdEuclideanHalfSpaceModel.symm ⁻¹'
        (e.symm.trans e').source ∩
        range realProdEuclideanHalfSpaceModel) := by
    simp [realProdEuclideanHalfSpaceModel, preimage_comp, range_comp,
      mapsTo_iff_subset_preimage,
      ContinuousLinearEquiv.image_eq_preimage_symm]
  have hresult := euclideanFinTwoEquivRealProd.symm.contDiff.comp_contDiffOn
    (htransition.comp euclideanFinTwoEquivRealProd.contDiff.contDiffOn hmaps)
  simpa [realProdEuclideanHalfSpaceModel, Function.comp_def] using hresult

end AmbientC1HalfPlaneAtlas

namespace InteriorAmbientC1Chart

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold mℂ 1 X]

noncomputable def shift (p : X) : ℝ × ℝ :=
  (1 - (complexRealProdChartAt p p).1, 0)

noncomputable def planeHomeomorph (p : X) : ℂ ≃ₜ ℝ × ℝ :=
  Complex.equivRealProdCLM.toHomeomorph.trans (Homeomorph.addRight (shift p))

omit [IsManifold mℂ 1 X] in
theorem contDiff_planeHomeomorph (p : X) :
    ContDiff ℝ 1 (planeHomeomorph p) := by
  change ContDiff ℝ 1
    (fun z : ℂ => Complex.equivRealProdCLM z + shift p)
  fun_prop

omit [IsManifold mℂ 1 X] in
theorem contDiff_planeHomeomorph_symm (p : X) :
    ContDiff ℝ 1 (planeHomeomorph p).symm := by
  change ContDiff ℝ 1
    (fun q : ℝ × ℝ => Complex.equivRealProdCLM.symm (q - shift p))
  fun_prop

/-- The ordinary complex chart, realified and translated so its center has first coordinate
one, with both C¹ directions retained. -/
noncomputable def centered (p : X) : AmbientRealC1OpenPartialHomeomorph X := by
  let _ : IsManifold (modelWithCornersSelf ℝ ℂ) 1 X :=
    complex_c1_manifold_is_real_c1
  exact AmbientRealC1OpenPartialHomeomorph.ofChartTrans
    (chartAt ℂ p) contMDiffOn_chart contMDiffOn_chart_symm
    (planeHomeomorph p).toOpenPartialHomeomorph
    (contDiff_planeHomeomorph p).contDiffOn
    (contDiff_planeHomeomorph_symm p).contDiffOn

@[simp]
theorem centered_apply (p q : X) :
    (centered p).toOpenPartialHomeomorph q =
      complexRealProdChartAt p q + shift p := by
  rfl

theorem centered_self_fst (p : X) :
    ((centered p).toOpenPartialHomeomorph p).1 = 1 := by
  rw [centered_apply]
  change (complexRealProdChartAt p p).1 +
    (1 - (complexRealProdChartAt p p).1) = 1
  ring

/-- Restrict the centered ambient C¹ chart to a positive-coordinate neighborhood contained in
the ambient interior of the carrier. -/
noncomputable def restricted (K : Set X) (p : X) :
    AmbientRealC1OpenPartialHomeomorph X :=
  let e := centered p
  e.restrOpen
    (interior K ∩
      (e.toOpenPartialHomeomorph.source ∩
        e.toOpenPartialHomeomorph ⁻¹' positiveCoordinateHalfPlane))
    (isOpen_interior.inter
      (e.toOpenPartialHomeomorph.isOpen_inter_preimage
        isOpen_positiveCoordinateHalfPlane))

theorem mem_restricted_source (K : Set X) {p : X}
    (hp : p ∈ interior K) :
    p ∈ (restricted K p).toOpenPartialHomeomorph.source := by
  rw [restricted, AmbientRealC1OpenPartialHomeomorph.restrOpen,
    OpenPartialHomeomorph.restrOpen_source]
  have hpSource : p ∈ (centered p).toOpenPartialHomeomorph.source := by
    change p ∈ ((chartAt ℂ p).trans
      (planeHomeomorph p).toOpenPartialHomeomorph).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_chart_source ℂ p, mem_univ _⟩
  refine ⟨hpSource, hp, hpSource, ?_⟩
  change 0 < ((centered p).toOpenPartialHomeomorph p).1
  rw [centered_self_fst]
  norm_num

theorem restricted_isImage (K : Set X) {p : X}
    (_hp : p ∈ interior K) :
    (restricted K p).toOpenPartialHomeomorph.IsImage K coordinateHalfPlane := by
  intro q hq
  rw [restricted, AmbientRealC1OpenPartialHomeomorph.restrOpen,
    OpenPartialHomeomorph.restrOpen_source] at hq
  have hqInterior : q ∈ interior K := hq.2.1
  have hqPositive :
      (centered p).toOpenPartialHomeomorph q ∈ positiveCoordinateHalfPlane :=
    hq.2.2.2
  change 0 ≤ ((centered p).toOpenPartialHomeomorph q).1 ↔ q ∈ K
  exact ⟨fun _ => interior_subset hqInterior, fun _ => hqPositive.le⟩

end InteriorAmbientC1Chart

namespace AmbientC1CompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

/-- Choose a genuine ambient C¹ half-plane chart at every carrier point. -/
noncomputable def halfPlaneAtlas (K : AmbientC1CompactSurface X) :
    AmbientC1HalfPlaneAtlas X K.carrier := by
  classical
  exact {
  chart := fun p => if hp : p.1 ∈ frontier K.carrier then
      Classical.choose (K.exists_ambient_halfPlane_model hp)
    else InteriorAmbientC1Chart.restricted K.carrier p.1
  mem_source := fun p => by
    split_ifs with hp
    · exact (Classical.choose_spec (K.exists_ambient_halfPlane_model hp)).1
    · apply InteriorAmbientC1Chart.mem_restricted_source
      exact (mem_interior_iff_notMem_frontier p.2).mpr hp
  isImage := fun p => by
    split_ifs with hp
    · exact (Classical.choose_spec (K.exists_ambient_halfPlane_model hp)).2
    · apply InteriorAmbientC1Chart.restricted_isImage
      exact (mem_interior_iff_notMem_frontier p.2).mpr hp }

/-- The carrier charted-space structure induced by the ambient C¹ half-plane models. -/
@[instance_reducible]
noncomputable def chartedSpaceCarrierC1 (K : AmbientC1CompactSurface X) :
    ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
  K.halfPlaneAtlas.chartedSpace

omit [T2Space X] in
/-- A rounded compact carrier is an order-one manifold with boundary in the standard model. -/
theorem isManifold_one_carrierC1 (K : AmbientC1CompactSurface X) :
    let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
      K.chartedSpaceCarrierC1
    IsManifold (modelWithCornersEuclideanHalfSpace 2) 1 K.carrier := by
  exact K.halfPlaneAtlas.isManifold_standard

end AmbientC1CompactSurface

namespace AmbientC1SurfaceLayer

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold mℂ 1 X]
  (K L : AmbientC1CompactSurface X)

/-- Choose the reflected incoming chart, outgoing chart, or an interior chart at every layer
point, retaining the ambient C¹ data in every case. -/
noncomputable def halfPlaneAtlas
    (hKL : K.carrier ⊆ interior L.carrier) :
    AmbientC1HalfPlaneAtlas X (ambientC1SurfaceLayer K L) := by
  classical
  exact {
  chart := fun p => if hpInner : p.1 ∈ frontier K.carrier then
      Classical.choose (exists_inner_ambientC1_halfPlane_model K L hKL hpInner)
    else if hpOuter : p.1 ∈ frontier L.carrier then
      Classical.choose (exists_outer_ambientC1_halfPlane_model K L hKL hpOuter)
    else InteriorAmbientC1Chart.restricted (ambientC1SurfaceLayer K L) p.1
  mem_source := fun p => by
    split_ifs with hpInner hpOuter
    · exact (Classical.choose_spec
        (exists_inner_ambientC1_halfPlane_model K L hKL hpInner)).1
    · exact (Classical.choose_spec
        (exists_outer_ambientC1_halfPlane_model K L hKL hpOuter)).1
    · apply InteriorAmbientC1Chart.mem_restricted_source
      exact mem_interior_of_not_mem_frontiers K L p.2 hpInner hpOuter
  isImage := fun p => by
    split_ifs with hpInner hpOuter
    · exact (Classical.choose_spec
        (exists_inner_ambientC1_halfPlane_model K L hKL hpInner)).2
    · exact (Classical.choose_spec
        (exists_outer_ambientC1_halfPlane_model K L hKL hpOuter)).2
    · apply InteriorAmbientC1Chart.restricted_isImage
      exact mem_interior_of_not_mem_frontiers K L p.2 hpInner hpOuter }

/-- The order-one charted-space structure on a compact layer. -/
@[instance_reducible]
noncomputable def chartedSpaceLayerC1
    (hKL : K.carrier ⊆ interior L.carrier) :
    ChartedSpace (EuclideanHalfSpace 2) (ambientC1SurfaceLayer K L) :=
  (AmbientC1SurfaceLayer.halfPlaneAtlas K L hKL).chartedSpace

/-- A compact layer is an order-one manifold with boundary in the standard half-space model. -/
theorem isManifold_one_layerC1
    (hKL : K.carrier ⊆ interior L.carrier) :
    let _ : ChartedSpace (EuclideanHalfSpace 2)
      (ambientC1SurfaceLayer K L) :=
        AmbientC1SurfaceLayer.chartedSpaceLayerC1 K L hKL
    IsManifold (modelWithCornersEuclideanHalfSpace 2) 1
      (ambientC1SurfaceLayer K L) := by
  exact (AmbientC1SurfaceLayer.halfPlaneAtlas K L hKL).isManifold_standard

end AmbientC1SurfaceLayer

end


end Submission
