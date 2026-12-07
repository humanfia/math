import Submission.SphereTheorem.CutLocus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.Sign

open LeanEval.Geometry.SphereTheorem
open scoped Bundle ContDiff Manifold Topology
open Bundle Set SignType

namespace Submission.SphereTheorem

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M]
  [I.Boundaryless] in
theorem tangentBundleCore_coordChange_det_ne_zero
    (i j : atlas H M) (x : M)
    (hx : x ∈ (tangentBundleCore I M).baseSet i ∩
      (tangentBundleCore I M).baseSet j) :
    ((tangentBundleCore I M).coordChange i j x).det ≠ 0 := by
  let core := tangentBundleCore I M
  have hcomp :
      (core.coordChange j i x).comp (core.coordChange i j x) =
        ContinuousLinearMap.id ℝ E := by
    ext vector
    change
      core.coordChange j i x (core.coordChange i j x vector) =
        vector
    rw [core.coordChange_comp]
    · exact core.coordChange_self i x hx.1 vector
    · exact ⟨⟨hx.1, hx.2⟩, hx.1⟩
  have hcompLinear :
      (core.coordChange j i x : E →ₗ[ℝ] E).comp
          (core.coordChange i j x : E →ₗ[ℝ] E) =
        LinearMap.id :=
    congrArg ContinuousLinearMap.toLinearMap hcomp
  have hdet :
      (core.coordChange j i x).det *
          (core.coordChange i j x).det =
        1 := by
    change
      LinearMap.det (core.coordChange j i x : E →ₗ[ℝ] E) *
          LinearMap.det (core.coordChange i j x : E →ₗ[ℝ] E) =
        1
    rw [← LinearMap.det_comp, hcompLinear, LinearMap.det_id]
  intro hzero
  rw [hzero, mul_zero] at hdet
  exact zero_ne_one hdet

omit [CompleteSpace E] [I.Boundaryless] in
noncomputable def tangentOrientationCore :
    FiberBundleCore (atlas H M) M SignType where
  baseSet := (tangentBundleCore I M).baseSet
  isOpen_baseSet := (tangentBundleCore I M).isOpen_baseSet
  indexAt := (tangentBundleCore I M).indexAt
  mem_baseSet_at := (tangentBundleCore I M).mem_baseSet_at
  coordChange i j x orientation :=
    SignType.sign ((tangentBundleCore I M).coordChange i j x).det *
      orientation
  coordChange_self i x hx orientation := by
    have hself :
        (tangentBundleCore I M).coordChange i i x =
          ContinuousLinearMap.id ℝ E := by
      ext vector
      exact (tangentBundleCore I M).coordChange_self i x hx vector
    rw [hself]
    change SignType.sign (LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)) *
        orientation = orientation
    rw [LinearMap.det_id, sign_one, one_mul]
  continuousOn_coordChange i j := by
    intro point hpoint
    have hx :
        point.1 ∈ (tangentBundleCore I M).baseSet i ∩
          (tangentBundleCore I M).baseSet j :=
      hpoint.1
    have hdetNe :
        ((tangentBundleCore I M).coordChange i j point.1).det ≠ 0 :=
      tangentBundleCore_coordChange_det_ne_zero i j point.1 hx
    have hcoord :
        ContinuousWithinAt
          (fun x => (tangentBundleCore I M).coordChange i j x)
          ((tangentBundleCore I M).baseSet i ∩
            (tangentBundleCore I M).baseSet j) point.1 :=
      (tangentBundleCore I M).continuousOn_coordChange i j point.1 hx
    have hsign :
        ContinuousWithinAt
          (fun x =>
            SignType.sign
              ((tangentBundleCore I M).coordChange i j x).det)
          ((tangentBundleCore I M).baseSet i ∩
            (tangentBundleCore I M).baseSet j) point.1 :=
      by
        have hdetContinuous :
            ContinuousWithinAt
              (fun x =>
                ((tangentBundleCore I M).coordChange i j x).det)
              ((tangentBundleCore I M).baseSet i ∩
                (tangentBundleCore I M).baseSet j) point.1 := by
          simpa only [Function.comp_def] using
            ContinuousLinearMap.continuous_det.continuousAt
              |>.comp_continuousWithinAt hcoord
        simpa only [Function.comp_def] using
          (continuousAt_sign_of_ne_zero hdetNe).comp_continuousWithinAt
            (f := fun x : M =>
              ((tangentBundleCore I M).coordChange i j x).det)
            hdetContinuous
    have hsignPair :
        ContinuousWithinAt
          (fun point : M × SignType =>
            SignType.sign
              ((tangentBundleCore I M).coordChange i j point.1).det)
          (((tangentBundleCore I M).baseSet i ∩
              (tangentBundleCore I M).baseSet j) ×ˢ univ) point :=
      hsign.comp continuousWithinAt_fst (fun current hcurrent => hcurrent.1)
    have hproduct := hsignPair.mul continuousWithinAt_snd
    change
      ContinuousWithinAt
        (fun p : M × SignType =>
          SignType.sign
              ((tangentBundleCore I M).coordChange i j p.1).det *
            p.2)
        (((tangentBundleCore I M).baseSet i ∩
            (tangentBundleCore I M).baseSet j) ×ˢ univ) point at hproduct
    exact hproduct
  coordChange_comp i j k x hx orientation := by
    have hcomp :=
      (tangentBundleCore I M).coordChange_linear_comp i j k x hx
    have hdet :
        ((tangentBundleCore I M).coordChange i k x).det =
          ((tangentBundleCore I M).coordChange j k x).det *
            ((tangentBundleCore I M).coordChange i j x).det := by
      change
        LinearMap.det
            ((tangentBundleCore I M).coordChange i k x : E →ₗ[ℝ] E) =
          LinearMap.det
              ((tangentBundleCore I M).coordChange j k x : E →ₗ[ℝ] E) *
            LinearMap.det
              ((tangentBundleCore I M).coordChange i j x : E →ₗ[ℝ] E)
      rw [← LinearMap.det_comp]
      exact
        congrArg LinearMap.det
          (congrArg ContinuousLinearMap.toLinearMap hcomp).symm
    rw [hdet, sign_mul, mul_assoc]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M]
  [I.Boundaryless] in
theorem tangentOrientationCore_isCoveringMap :
    IsCoveringMap (tangentOrientationCore (I := I) (M := M)).proj := by
  let core := tangentOrientationCore (I := I) (M := M)
  letI : TopologicalSpace core.TotalSpace := core.toTopologicalSpace
  letI : ∀ x, TopologicalSpace (core.Fiber x) :=
    core.topologicalSpaceFiber
  letI : FiberBundle SignType core.Fiber := core.fiberBundle
  exact FiberBundle.isCoveringMap

noncomputable def twoFrameDet
    (basis : Module.Basis (Fin 2) ℝ E) (first second : E) : ℝ :=
  basis.det ![first, second]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem twoFrameDet_eq
    (basis : Module.Basis (Fin 2) ℝ E) (first second : E) :
    twoFrameDet basis first second =
      (basis.repr first 0) * (basis.repr second 1) -
        (basis.repr first 1) * (basis.repr second 0) := by
  rw [twoFrameDet, Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem twoFrameDet_coordChange
    (basis : Module.Basis (Fin 2) ℝ E)
    (change : E →L[ℝ] E) (first second : E) :
    twoFrameDet basis (change first) (change second) =
      change.det * twoFrameDet basis first second := by
  have hframe :
      (⇑(change : E →ₗ[ℝ] E) ∘ ![first, second]) =
        ![change first, change second] := by
    funext index
    fin_cases index <;> rfl
  rw [twoFrameDet, twoFrameDet, ← hframe]
  exact basis.det_comp (change : E →ₗ[ℝ] E) ![first, second]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem twoFrameDet_neg_second
    (basis : Module.Basis (Fin 2) ℝ E) (first second : E) :
    twoFrameDet basis first (-second) = -twoFrameDet basis first second := by
  rw [twoFrameDet_eq, twoFrameDet_eq]
  simp only [map_neg, Finsupp.neg_apply]
  ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] in
theorem twoFrameDet_ne_zero_of_tangent_orthonormal
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    (x : M)
    (basis : Module.Basis (Fin 2) ℝ E)
    (hdim : Module.finrank ℝ E = 2)
    (first second : TangentSpace I x)
    (hfirst : inner ℝ first first = 1)
    (hsecond : inner ℝ second second = 1)
    (hcross : inner ℝ first second = 0) :
    twoFrameDet basis first second ≠ 0 := by
  let frame : Fin 2 → TangentSpace I x := ![first, second]
  have hfirstNorm : ‖first‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, hfirst, Real.sqrt_one]
  have hsecondNorm : ‖second‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, hsecond, Real.sqrt_one]
  have horthonormal : Orthonormal ℝ frame := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [frame, hfirstNorm, hsecondNorm, hcross, real_inner_comm]
  have hlinear : LinearIndependent ℝ frame :=
    horthonormal.linearIndependent
  have hdimTangent : Module.finrank ℝ (TangentSpace I x) = 2 := by
    change Module.finrank ℝ E = 2
    exact hdim
  have hspan : Submodule.span ℝ (Set.range frame) = ⊤ :=
    hlinear.span_eq_top_of_card_eq_finrank
      (by simpa only [Fintype.card_fin] using hdimTangent.symm)
  have hunit : IsUnit (basis.det frame) :=
    (basis.is_basis_iff_det).mp ⟨hlinear, hspan⟩
  exact hunit.ne_zero

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] in
theorem continuousAt_twoFrameDet
    (basis : Module.Basis (Fin 2) ℝ E)
    {A : Type*} [TopologicalSpace A]
    {first second : A → E} {point : A}
    (hfirst : ContinuousAt first point)
    (hsecond : ContinuousAt second point) :
    ContinuousAt (fun current =>
      twoFrameDet basis (first current) (second current)) point := by
  have hrepr (index : Fin 2) :
      Continuous (fun vector : E => basis.repr vector index) :=
    (continuous_apply index).comp basis.continuous_coe_repr
  rw [show
      (fun current =>
        twoFrameDet basis (first current) (second current)) =
        (fun current =>
          (basis.repr (first current) 0) *
              (basis.repr (second current) 1) -
            (basis.repr (first current) 1) *
              (basis.repr (second current) 0)) by
        funext current
        exact twoFrameDet_eq basis (first current) (second current)]
  exact
    (((hrepr 0).continuousAt.comp hfirst).mul
        ((hrepr 1).continuousAt.comp hsecond)).sub
      (((hrepr 1).continuousAt.comp hfirst).mul
        ((hrepr 0).continuousAt.comp hsecond))

noncomputable def tangentFrameOrientationLift
    {A : Type*}
    (basis : Module.Basis (Fin 2) ℝ E)
    (curve : A → M)
    (first second : (current : A) → TangentSpace I (curve current)) :
    A → (tangentOrientationCore (I := I) (M := M)).TotalSpace :=
  fun current =>
    ⟨curve current,
      SignType.sign (twoFrameDet basis (first current) (second current))⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M]
  [I.Boundaryless] in
theorem tangentFrameOrientationLift_continuous
    {A : Type*} [TopologicalSpace A]
    (basis : Module.Basis (Fin 2) ℝ E)
    (curve : A → M)
    (first second : (current : A) → TangentSpace I (curve current))
    (hfirst : Continuous (fun current =>
      (⟨curve current, first current⟩ : TangentBundle I M)))
    (hsecond : Continuous (fun current =>
      (⟨curve current, second current⟩ : TangentBundle I M)))
    (hdet : ∀ current, twoFrameDet basis (first current) (second current) ≠ 0) :
    Continuous
      (tangentFrameOrientationLift
        (I := I) (M := M) basis curve first second) := by
  let tangentCore := tangentBundleCore I M
  let orientationCore := tangentOrientationCore (I := I) (M := M)
  let lift :=
    tangentFrameOrientationLift
      (I := I) (M := M) basis curve first second
  have hcurve : Continuous curve :=
    (FiberBundle.continuous_proj E
      (fun x : M => TangentSpace I x)).comp hfirst
  rw [continuous_iff_continuousAt]
  intro point
  let index := tangentCore.indexAt (curve point)
  have hbaseMem : curve point ∈ tangentCore.baseSet index :=
    tangentCore.mem_baseSet_at (curve point)
  have hbaseNear : curve ⁻¹' tangentCore.baseSet index ∈ 𝓝 point :=
    hcurve.continuousAt.preimage_mem_nhds
      (tangentCore.isOpen_baseSet index |>.mem_nhds hbaseMem)
  have hliftNear :
      lift ⁻¹' (orientationCore.localTriv index).source ∈ 𝓝 point := by
    have hpreimage :
        lift ⁻¹' (orientationCore.localTriv index).source =
          curve ⁻¹' tangentCore.baseSet index := by
      ext current
      change curve current ∈ tangentCore.baseSet index ↔
        curve current ∈ tangentCore.baseSet index
      rfl
    rw [hpreimage]
    exact hbaseNear
  rw [(orientationCore.localTriv index).toOpenPartialHomeomorph
    |>.continuousAt_iff_continuousAt_comp_left hliftNear]
  let firstState : A → TangentBundle I M :=
    fun current => ⟨curve current, first current⟩
  let secondState : A → TangentBundle I M :=
    fun current => ⟨curve current, second current⟩
  let firstCoordinate : A → E :=
    fun current => (tangentCore.localTriv index (firstState current)).2
  let secondCoordinate : A → E :=
    fun current => (tangentCore.localTriv index (secondState current)).2
  have hfirstSource :
      firstState point ∈ (tangentCore.localTriv index).source := by
    change curve point ∈ tangentCore.baseSet index
    exact hbaseMem
  have hsecondSource :
      secondState point ∈ (tangentCore.localTriv index).source := by
    change curve point ∈ tangentCore.baseSet index
    exact hbaseMem
  have hfirstCoordinate : ContinuousAt firstCoordinate point := by
    exact
      (((tangentCore.localTriv index).toOpenPartialHomeomorph
        |>.continuousAt hfirstSource).comp hfirst.continuousAt).snd
  have hsecondCoordinate : ContinuousAt secondCoordinate point := by
    exact
      (((tangentCore.localTriv index).toOpenPartialHomeomorph
        |>.continuousAt hsecondSource).comp hsecond.continuousAt).snd
  have hchangeDet :
      (tangentCore.coordChange
        (tangentCore.indexAt (curve point)) index (curve point)).det ≠ 0 :=
    tangentBundleCore_coordChange_det_ne_zero
      (tangentCore.indexAt (curve point)) index (curve point)
      ⟨tangentCore.mem_baseSet_at (curve point), hbaseMem⟩
  have hcoordinateDet :
      twoFrameDet basis (firstCoordinate point) (secondCoordinate point) ≠ 0 := by
    rw [show
      twoFrameDet basis (firstCoordinate point) (secondCoordinate point) =
        (tangentCore.coordChange
            (tangentCore.indexAt (curve point)) index (curve point)).det *
          twoFrameDet basis (first point) (second point) by
      exact twoFrameDet_coordChange basis
        (tangentCore.coordChange
          (tangentCore.indexAt (curve point)) index (curve point))
        (first point) (second point)]
    exact mul_ne_zero hchangeDet (hdet point)
  have hcoordinateSign :
      ContinuousAt
        (fun current =>
          SignType.sign
            (twoFrameDet basis
              (firstCoordinate current) (secondCoordinate current)))
        point := by
    simpa only [Function.comp_def] using
      (continuousAt_sign_of_ne_zero hcoordinateDet).comp
        (f := fun current =>
          twoFrameDet basis
            (firstCoordinate current) (secondCoordinate current))
        (continuousAt_twoFrameDet basis
          hfirstCoordinate hsecondCoordinate)
  have hlocal :
      (orientationCore.localTriv index ∘ lift) =
        fun current =>
          (curve current,
            SignType.sign
              (twoFrameDet basis
                (firstCoordinate current) (secondCoordinate current))) := by
    funext current
    apply Prod.ext
    · rfl
    · change
        SignType.sign
              (tangentCore.coordChange
                (tangentCore.indexAt (curve current)) index
                (curve current)).det *
            SignType.sign
              (twoFrameDet basis (first current) (second current)) =
          SignType.sign
            (twoFrameDet basis
              ((tangentCore.coordChange
                (tangentCore.indexAt (curve current)) index
                (curve current)) (first current))
              ((tangentCore.coordChange
                (tangentCore.indexAt (curve current)) index
                (curve current)) (second current)))
      set_option backward.isDefEq.respectTransparency false in
        rw [twoFrameDet_coordChange, sign_mul]
  change
    ContinuousAt
      ((orientationCore.localTriv index : orientationCore.TotalSpace →
        M × SignType) ∘ lift) point
  rw [hlocal]
  exact hcurve.continuousAt.prodMk hcoordinateSign

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] in
theorem tangentFrameOrientationLift_endpoint_eq
    [SimplyConnectedSpace M]
    (basis : Module.Basis (Fin 2) ℝ E)
    (curve : ℝ → M)
    (first second : (current : ℝ) → TangentSpace I (curve current))
    (hfirst : Continuous (fun current =>
      (⟨curve current, first current⟩ : TangentBundle I M)))
    (hsecond : Continuous (fun current =>
      (⟨curve current, second current⟩ : TangentBundle I M)))
    (hdet : ∀ current, twoFrameDet basis (first current) (second current) ≠ 0)
    (period : ℝ) (hperiod : curve period = curve 0) :
    tangentFrameOrientationLift
        (I := I) (M := M) basis curve first second period =
      tangentFrameOrientationLift
        (I := I) (M := M) basis curve first second 0 := by
  let orientationCore := tangentOrientationCore (I := I) (M := M)
  let lift :=
    tangentFrameOrientationLift
      (I := I) (M := M) basis curve first second
  have hcurve : Continuous curve :=
    (FiberBundle.continuous_proj E
      (fun x : M => TangentSpace I x)).comp hfirst
  have hlift : Continuous lift :=
    tangentFrameOrientationLift_continuous
      (I := I) (M := M) basis curve first second hfirst hsecond hdet
  let curveMap : C(ℝ, M) := ⟨curve, hcurve⟩
  let liftMap : C(ℝ, orientationCore.TotalSpace) := ⟨lift, hlift⟩
  let initial : orientationCore.TotalSpace := lift 0
  letI : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace H M
  have hinitial :
      orientationCore.proj initial =
        (ContinuousMap.id M) (curve 0) := by
    rfl
  let covering : IsCoveringMap orientationCore.proj :=
    tangentOrientationCore_isCoveringMap (I := I) (M := M)
  obtain ⟨orientationSection, hsection, _⟩ :=
    covering.existsUnique_continuousMap_lifts
      (ContinuousMap.id M) (curve 0) initial hinitial
  let sectionAlong : C(ℝ, orientationCore.TotalSpace) :=
    orientationSection.comp curveMap
  obtain ⟨canonical, hcanonical, hunique⟩ :=
    covering.existsUnique_continuousMap_lifts
      curveMap 0 initial (by rfl)
  have hliftProperty :
      liftMap 0 = initial ∧
        orientationCore.proj ∘ liftMap = curveMap := by
    constructor
    · rfl
    · funext current
      rfl
  have hsectionAlongProperty :
      sectionAlong 0 = initial ∧
        orientationCore.proj ∘ sectionAlong = curveMap := by
    constructor
    · exact hsection.1
    · funext current
      have hsectionProj := congrFun hsection.2 (curve current)
      change
        orientationCore.proj (orientationSection (curve current)) =
          curve current
      simpa only [Function.comp_apply, ContinuousMap.id_apply] using
        hsectionProj
  have hliftEq : liftMap = sectionAlong :=
    (hunique liftMap hliftProperty).trans
      (hunique sectionAlong hsectionAlongProperty).symm
  have hvalue :
      lift period = orientationSection (curve period) := by
    exact congrArg (fun current : C(ℝ, orientationCore.TotalSpace) =>
      current period) hliftEq
  calc
    lift period = orientationSection (curve period) := hvalue
    _ = orientationSection (curve 0) :=
      congrArg orientationSection hperiod
    _ = initial := hsection.1
    _ = lift 0 := rfl

omit [CompleteSpace E] in
theorem PeriodicUnitNormalData.endpoint_eq_of_simplyConnected
    [CompactSpace M] [Nonempty M] [SimplyConnectedSpace M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E
      (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {state : TangentBundle I M}
    {loop : MinimalCutPeriodicLoopData (I := I) (M := M) state}
    (normal : PeriodicUnitNormalData (I := I) (M := M) state loop)
    (hstate : state ∈ unitTangentStateSet (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 2) :
    normal.curve_periodic ▸ normal.parallel
        (2 * cutTimeState (I := I) (M := M) state) =
      normal.parallel 0 := by
  let period := 2 * cutTimeState (I := I) (M := M) state
  let curve := geodesic (I := I) (M := M) state.1 state.2
  let velocity : (time : ℝ) → TangentSpace I (curve time) :=
    fun time => curveVelocity (I := I) curve time
  let basis : Module.Basis (Fin 2) ℝ E :=
    Module.finBasisOfFinrankEq ℝ E hdim
  have hcurve : Continuous curve :=
    geodesic_continuous (I := I) (M := M) state.1 state.2
  have hcurveSmooth : ContMDiff 𝓘(ℝ, ℝ) I 2 curve :=
    geodesic_contMDiff_two (I := I) (M := M) state.1 state.2
  have hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time :=
    geodesic_curveCoordinate_contDiffAt_two
      (I := I) (M := M) state.1 state.2
  have hvelocityState :
      ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
        (fun time =>
          (⟨curve time, velocity time⟩ : TangentBundle I M)) :=
    parallelFieldTangentState_contMDiff_two
      (I := I) (M := M) curve velocity hcurveSmooth hcurve hposition
        (geodesic_curveVelocity_isParallelAlong
          (I := I) (M := M) state.1 state.2)
  have hnormalState :
      ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
        (fun time =>
          (⟨curve time, normal.parallel time⟩ : TangentBundle I M)) :=
    parallelFieldTangentState_contMDiff_two
      (I := I) (M := M) curve normal.parallel
        hcurveSmooth hcurve hposition normal.isParallel
  have hvelocityInner (time : ℝ) :
      inner ℝ (velocity time) (velocity time) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    have hnorm :
        ‖velocity time‖ = 1 := by
      rw [show ‖velocity time‖ =
          ‖curveVelocity (I := I) curve time‖ by rfl]
      rw [geodesic_curveVelocity_norm_eq_initial
        (I := I) (M := M) state.1 state.2 time]
      exact hstate
    rw [hnorm]
    norm_num
  have hdet (time : ℝ) :
      twoFrameDet basis (velocity time) (normal.parallel time) ≠ 0 := by
    apply twoFrameDet_ne_zero_of_tangent_orthonormal
      (I := I) (M := M) (curve time) basis hdim
    · exact hvelocityInner time
    · exact normal.unit time
    · rw [real_inner_comm]
      exact normal.normal time
  have hframeEndpoint :=
    tangentFrameOrientationLift_endpoint_eq
      (I := I) (M := M) basis curve velocity normal.parallel
        hvelocityState.continuous hnormalState.continuous hdet period
        normal.curve_periodic
  rcases normal.endpoint_eq_or_eq_neg with hsame | hnegative
  · exact hsame
  · exfalso
    have hstatePeriodic := loop.unitState_periodic (I := I) (M := M)
    have horbitPeriodic :
        globalGeodesicOrbit (I := I) (M := M) state period =
          globalGeodesicOrbit (I := I) (M := M) state 0 := by
      rw [hstatePeriodic, globalGeodesicOrbit_initial]
    have hcurveOrbit :
        curve =
          fun time =>
            (globalGeodesicOrbit
              (I := I) (M := M) state time).1 := by
      funext time
      dsimp only [curve, geodesic]
    have hvelocityOrbit (time : ℝ) :
        (show E from velocity time) =
          (show E from
            (globalGeodesicOrbit
              (I := I) (M := M) state time).2) := by
      change
        curveVelocity (I := I) curve time =
          (globalGeodesicOrbit
            (I := I) (M := M) state time).2
      rw [hcurveOrbit]
      exact
        (globalGeodesicOrbit_snd_eq_curveVelocity
          (I := I) (M := M) state time).symm
    have hvelocityRaw : velocity period = velocity 0 := by
      have horbitSnd :
          (globalGeodesicOrbit (I := I) (M := M) state period).2 =
            (globalGeodesicOrbit (I := I) (M := M) state 0).2 :=
        congrArg Bundle.TotalSpace.snd horbitPeriodic
      change (show E from velocity period) = (show E from velocity 0)
      exact
        (hvelocityOrbit period).trans
          (horbitSnd.trans (hvelocityOrbit 0).symm)
    have hnormalRaw :
        normal.parallel period = -normal.parallel 0 := by
      have hnormalRawAt :
          normal.parallel
              (2 * cutTimeState (I := I) (M := M) state) =
            -normal.parallel 0 := by
        exact eq_of_heq <|
          (eqRec_heq normal.curve_periodic
            (normal.parallel
              (2 * cutTimeState (I := I) (M := M) state))).symm.trans
            (heq_of_eq hnegative)
      simpa only [period] using hnormalRawAt
    have hdetEndpoint :
        twoFrameDet basis (velocity period) (normal.parallel period) =
          -twoFrameDet basis (velocity 0) (normal.parallel 0) := by
      rw [hvelocityRaw, hnormalRaw]
      exact twoFrameDet_neg_second basis
        (show E from velocity 0)
        (show E from normal.parallel 0)
    have hsignEndpoint :
        SignType.sign
            (twoFrameDet basis (velocity period) (normal.parallel period)) =
          SignType.sign
            (twoFrameDet basis (velocity 0) (normal.parallel 0)) :=
      congrArg Bundle.TotalSpace.snd hframeEndpoint
    rw [hdetEndpoint, Left.sign_neg] at hsignEndpoint
    have hsignNe :
        SignType.sign
            (twoFrameDet basis (velocity 0) (normal.parallel 0)) ≠
          0 :=
      sign_ne_zero.mpr (hdet 0)
    exact
      hsignNe (SignType.neg_eq_self_iff.mp hsignEndpoint)

end Submission.SphereTheorem
