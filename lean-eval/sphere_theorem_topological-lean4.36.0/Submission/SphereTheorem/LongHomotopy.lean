import Submission.SphereTheorem.Minimax
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Topology.Homotopy.Lifting

open LeanEval.Geometry.SphereTheorem
open scoped Manifold ContDiff Bundle Topology
open Bundle ContDiff Set VectorField CovariantDerivative Metric Filter

namespace Submission.SphereTheorem

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem expMapEndpointPair_contMDiffAt_two
    (state : TangentBundle I M) :
    ContMDiffAt I.tangent (I.prod I) 2
      (expMapEndpointPair (I := I) (M := M)) state := by
  have hbase :
      ContMDiffAt I.tangent I 2
        (fun input : TangentBundle I M => input.1) state :=
    Bundle.contMDiffAt_proj
      (IB := I) (n := 2) (TangentSpace I)
  have horbit :=
    globalGeodesicOrbit_fixedTime_contMDiffAt_two
      (I := I) (M := M) state 1
  have hendpoint :
      ContMDiffAt I.tangent I 2
        (fun input : TangentBundle I M =>
          expMap (I := I) (M := M) input.1 input.2) state := by
    have hprojected :=
      (Bundle.contMDiffAt_proj
        (IB := I) (n := 2) (TangentSpace I)).comp state horbit
    simpa only [Function.comp_def, expMap, geodesic] using hprojected
  exact hbase.prodMk hendpoint

namespace LongHomotopy

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M]
  [CompactSpace M] [Nonempty M]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem isLocalDiffeomorphAt_of_contDiffAt_equiv
    {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : A → B} {point : A} {derivative : A ≃L[ℝ] B}
    (hf : ContDiffAt ℝ 2 f point)
    (hderivative :
      HasFDerivAt f (derivative : A →L[ℝ] B) point) :
    IsLocalDiffeomorphAt 𝓘(ℝ, A) 𝓘(ℝ, B) 2 f point := by
  let localHomeomorph :=
    hf.toOpenPartialHomeomorph f hderivative (by norm_num)
  have hpointSource : point ∈ localHomeomorph.source :=
    hf.mem_toOpenPartialHomeomorph_source hderivative (by norm_num)
  obtain ⟨forwardSet, hforwardNhds, hforwardSmooth⟩ :=
    hf.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨forwardOpen, hforwardOpenSub, hforwardOpen,
      hpointForwardOpen⟩ :=
    _root_.mem_nhds_iff.mp hforwardNhds
  let sourceOpen := forwardOpen ∩ localHomeomorph.source
  have hsourceOpen : IsOpen sourceOpen :=
    hforwardOpen.inter localHomeomorph.open_source
  have hpointSourceOpen : point ∈ sourceOpen :=
    ⟨hpointForwardOpen, hpointSource⟩
  let sourceRestricted :=
    localHomeomorph.restrOpen sourceOpen hsourceOpen
  have himageSource : f point ∈ sourceRestricted.target := by
    apply sourceRestricted.map_source
    dsimp only [sourceRestricted]
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hpointSource, hpointSourceOpen⟩
  have hinverseAt :
      ContDiffAt ℝ 2
        (hf.localInverse hderivative (by norm_num)) (f point) :=
    hf.to_localInverse hderivative (by norm_num)
  obtain ⟨inverseSet, hinverseNhds, hinverseSmooth⟩ :=
    hinverseAt.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨inverseOpen, hinverseOpenSub, hinverseOpen,
      himageInverseOpen⟩ :=
    _root_.mem_nhds_iff.mp hinverseNhds
  let targetOpen := inverseOpen ∩ sourceRestricted.target
  have htargetOpen : IsOpen targetOpen :=
    hinverseOpen.inter sourceRestricted.open_target
  have himageTargetOpen : f point ∈ targetOpen :=
    ⟨himageInverseOpen, himageSource⟩
  let restrictedHomeomorph :=
    (sourceRestricted.symm.restrOpen targetOpen htargetOpen).symm
  let localDiffeomorph :
      PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, B) A B 2 :=
    { toPartialEquiv := restrictedHomeomorph.toPartialEquiv
      open_source := restrictedHomeomorph.open_source
      open_target := restrictedHomeomorph.open_target
      contMDiffOn_toFun := by
        apply (hforwardSmooth.mono ?_).contMDiffOn
        intro value hvalue
        change value ∈ restrictedHomeomorph.source at hvalue
        dsimp only [restrictedHomeomorph] at hvalue
        rw [OpenPartialHomeomorph.symm_source,
          OpenPartialHomeomorph.restrOpen_toPartialEquiv,
          PartialEquiv.restr_target] at hvalue
        exact hforwardOpenSub hvalue.1.2.1
      contMDiffOn_invFun := by
        apply (hinverseSmooth.mono ?_).contMDiffOn
        intro value hvalue
        change value ∈ restrictedHomeomorph.target at hvalue
        dsimp only [restrictedHomeomorph] at hvalue
        rw [OpenPartialHomeomorph.symm_target,
          OpenPartialHomeomorph.restrOpen_source] at hvalue
        exact hinverseOpenSub hvalue.2.1 }
  refine ⟨localDiffeomorph, ?_, ?_⟩
  · change point ∈ restrictedHomeomorph.source
    dsimp only [restrictedHomeomorph]
    rw [OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.restrOpen_toPartialEquiv,
      PartialEquiv.restr_target]
    constructor
    · rw [OpenPartialHomeomorph.symm_target]
      dsimp only [sourceRestricted]
      rw [OpenPartialHomeomorph.restrOpen_source]
      exact ⟨hpointSource, hpointSourceOpen⟩
    · change sourceRestricted point ∈ targetOpen
      exact himageTargetOpen
  · intro value hvalue
    change f value = restrictedHomeomorph value
    dsimp only [restrictedHomeomorph, sourceRestricted]
    rfl

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M]
  [CompactSpace M] [Nonempty M]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem fst_prod_isLocalDiffeomorphAt_of_vertical_isInvertible
    {A B C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C]
    {f : A × B → C} {point : A × B}
    (hf : ContDiffAt ℝ 2 f point)
    (hvertical :
      (fderiv ℝ f point ∘L
        ContinuousLinearMap.inr ℝ A B).IsInvertible) :
    IsLocalDiffeomorphAt
      𝓘(ℝ, A × B) 𝓘(ℝ, A × C) 2
      (fun input : A × B => (input.1, f input)) point := by
  have hfStrict : HasStrictFDerivAt f (fderiv ℝ f point) point :=
    hf.hasStrictFDerivAt_fderiv (by norm_num)
  let data :=
    hfStrict.implicitFunctionDataOfProdDomain hvertical
  let originalDerivative : (A × B) ≃L[ℝ] (C × A) :=
    data.leftDeriv.equivProdOfSurjectiveOfIsCompl
      data.rightDeriv data.range_leftDeriv data.range_rightDeriv
        data.isCompl_ker
  let swap : (C × A) ≃L[ℝ] (A × C) :=
    (LinearIsometryEquiv.prodComm ℝ C A).toContinuousLinearEquiv
  let derivative := originalDerivative.trans swap
  apply isLocalDiffeomorphAt_of_contDiffAt_equiv
    (hf := contDiffAt_fst.prodMk hf)
    (derivative := derivative)
  have hdata :
      HasStrictFDerivAt data.prodFun
        (originalDerivative : (A × B) →L[ℝ] (C × A)) point := by
    simpa [data, originalDerivative] using data.hasStrictFDerivAt
  have hswap :
      HasFDerivAt (swap : C × A → A × C)
        (swap : (C × A) →L[ℝ] (A × C)) (data.prodFun point) :=
    swap.toContinuousLinearMap.hasFDerivAt
  have hcomp := hswap.comp point hdata.hasFDerivAt
  simpa [data, derivative, originalDerivative, swap,
    ImplicitFunctionData.prodFun, Function.comp_def] using hcomp

namespace PartialDiffeomorph

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {HV HW : Type*} [TopologicalSpace HV] [TopologicalSpace HW]
  {IV : ModelWithCorners 𝕜 V HV}
  {IW : ModelWithCorners 𝕜 W HW}
  {X Y : Type*} [TopologicalSpace X] [ChartedSpace HV X]
  [TopologicalSpace Y] [ChartedSpace HW Y]
  {n : WithTop ℕ∞}

noncomputable def restrOpenSource
    (localDiffeomorph : PartialDiffeomorph IV IW X Y n)
    (source : Set X) (hsource : IsOpen source) :
    PartialDiffeomorph IV IW X Y n where
  __ := localDiffeomorph.toOpenPartialHomeomorph.restrOpen source hsource
  contMDiffOn_toFun := by
    apply localDiffeomorph.contMDiffOn_toFun.mono
    intro value hvalue
    rw [OpenPartialHomeomorph.restrOpen_source] at hvalue
    exact hvalue.1
  contMDiffOn_invFun := by
    apply localDiffeomorph.contMDiffOn_invFun.mono
    intro value hvalue
    rw [OpenPartialHomeomorph.restrOpen_toPartialEquiv,
      _root_.PartialEquiv.restr_target] at hvalue
    exact hvalue.1

end PartialDiffeomorph

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M]
  [CompactSpace M] [Nonempty M]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def extChartAtPartialDiffeomorph
    (x : M) :
    PartialDiffeomorph I 𝓘(ℝ, E) M E 2 where
  toPartialEquiv := extChartAt I x
  open_source := by
    rw [extChartAt_source]
    exact (chartAt H x).open_source
  open_target := isOpen_extChartAt_target (I := I) x
  contMDiffOn_toFun := by
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  contMDiffOn_invFun :=
    contMDiffOn_extChartAt_symm x

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M]
  [CompactSpace M] [Nonempty M]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem extChartAt_isLocalDiffeomorphAt
    (x : M) :
    IsLocalDiffeomorphAt I 𝓘(ℝ, E) 2
      (extChartAt I x) x := by
  exact (extChartAtPartialDiffeomorph (I := I) x).isLocalDiffeomorphAt
    _ _ _ (mem_extChartAt_source x)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M]
  [CompactSpace M] [Nonempty M]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem extChartAt_isLocalDiffeomorphAt_of_mem
    (anchor : M) {point : M}
    (hpoint : point ∈ (extChartAt I anchor).source) :
    IsLocalDiffeomorphAt I 𝓘(ℝ, E) 2
      (extChartAt I anchor) point :=
  (extChartAtPartialDiffeomorph (I := I) anchor).isLocalDiffeomorphAt
    _ _ _ hpoint

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M]
  [CompactSpace M] [Nonempty M]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem extChartAt_symm_isLocalDiffeomorphAt
    (x : M) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) I 2
      (extChartAt I x).symm (extChartAt I x x) := by
  exact (extChartAtPartialDiffeomorph (I := I) x).symm.isLocalDiffeomorphAt
    _ _ _ ((extChartAt I x).map_source (mem_extChartAt_source x))

namespace IsLocalDiffeomorphAt

variable
  {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {HV HW : Type*} [TopologicalSpace HV] [TopologicalSpace HW]
  {IV : ModelWithCorners ℝ V HV}
  {IW : ModelWithCorners ℝ W HW}
  {X Y : Type*} [TopologicalSpace X] [ChartedSpace HV X]
  [TopologicalSpace Y] [ChartedSpace HW Y]
  {f g : X → Y} {point : X}

theorem congr_of_eventuallyEq
    (hf : IsLocalDiffeomorphAt IV IW 2 f point)
    (hfg : f =ᶠ[𝓝 point] g) :
    IsLocalDiffeomorphAt IV IW 2 g point := by
  obtain ⟨localDiffeomorph, hpointSource, hlocal⟩ := hf
  change {value | f value = g value} ∈ 𝓝 point at hfg
  obtain ⟨agreement, hagreement, hopen, hpointAgreement⟩ :=
    _root_.mem_nhds_iff.mp hfg
  let source := agreement ∩ localDiffeomorph.source
  let restricted :=
    LongHomotopy.PartialDiffeomorph.restrOpenSource localDiffeomorph source
      (hopen.inter localDiffeomorph.open_source)
  refine ⟨restricted, ?_, ?_⟩
  · change point ∈ localDiffeomorph.source ∩ source
    exact ⟨hpointSource, hpointAgreement, hpointSource⟩
  · intro value hvalue
    change value ∈ localDiffeomorph.source ∩ source at hvalue
    have hvalueAgreement : value ∈ agreement := hvalue.2.1
    have hvalueSource : value ∈ localDiffeomorph.source := hvalue.1
    calc
      g value = f value := (hagreement hvalueAgreement).symm
      _ = localDiffeomorph value := hlocal hvalueSource
      _ = restricted value := rfl

end IsLocalDiffeomorphAt

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M]
  [CompactSpace M] [Nonempty M]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem isLocalDiffeomorphAt_of_extChartAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K]
    {J : ModelWithCorners ℝ F K}
    {N : Type*} [MetricSpace N] [ChartedSpace K N]
    [IsManifold J ∞ N] [J.Boundaryless]
    {f : M → N} {point anchor : M}
    (hpointSource : point ∈ (extChartAt I anchor).source)
    (hf : ContinuousAt f point)
    (hcoordinate :
      IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) 2
        (fun coordinate =>
          extChartAt J (f point)
            (f ((extChartAt I anchor).symm coordinate)))
        (extChartAt I anchor point)) :
    IsLocalDiffeomorphAt I J 2 f point := by
  let sourceChart := extChartAt I anchor
  let targetChart := extChartAt J (f point)
  have hsource :
      IsLocalDiffeomorphAt I 𝓘(ℝ, E) 2 sourceChart point := by
    simpa only [sourceChart] using
      extChartAt_isLocalDiffeomorphAt_of_mem
        (I := I) anchor hpointSource
  have hcoordinateValue :
      targetChart (f (sourceChart.symm (sourceChart point))) =
        targetChart (f point) := by
    rw [sourceChart.left_inv hpointSource]
  have htarget :
      IsLocalDiffeomorphAt 𝓘(ℝ, F) J 2
        targetChart.symm
        (targetChart (f (sourceChart.symm (sourceChart point)))) := by
    rw [hcoordinateValue]
    simpa only [targetChart] using
      extChartAt_symm_isLocalDiffeomorphAt (I := J) (f point)
  have hsourceCoordinate :=
    IsLocalDiffeomorphAt.comp
      (I := I) (J := 𝓘(ℝ, E)) (K := 𝓘(ℝ, F))
      (M := M) (N := E) (P := F)
      hsource hcoordinate
  have hcomposed :=
    IsLocalDiffeomorphAt.comp
      (I := I) (J := 𝓘(ℝ, F)) (K := J)
      (M := M) (N := F) (P := N)
      hsourceCoordinate htarget
  apply LongHomotopy.IsLocalDiffeomorphAt.congr_of_eventuallyEq hcomposed
  have hsourceOpen : IsOpen sourceChart.source := by
    dsimp only [sourceChart]
    rw [extChartAt_source]
    exact (chartAt H anchor).open_source
  have hsourceEventually :
      ∀ᶠ value in 𝓝 point, value ∈ sourceChart.source :=
    hsourceOpen.mem_nhds hpointSource
  have htargetOpen : IsOpen targetChart.source := by
    dsimp only [targetChart]
    rw [extChartAt_source]
    exact (chartAt K (f point)).open_source
  have htargetEventually :
      ∀ᶠ value in 𝓝 point, f value ∈ targetChart.source :=
    hf.preimage_mem_nhds
      (htargetOpen.mem_nhds (mem_extChartAt_source (f point)))
  filter_upwards [hsourceEventually, htargetEventually] with
      value hvalueSource hvalueTarget
  change
    targetChart.symm
        (targetChart (f (sourceChart.symm (sourceChart value)))) =
      f value
  rw [sourceChart.left_inv hvalueSource]
  exact targetChart.left_inv hvalueTarget

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M]
  [CompactSpace M] [Nonempty M]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem isLocalDiffeomorphAt_of_writtenInExtChartAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K]
    {J : ModelWithCorners ℝ F K}
    {N : Type*} [MetricSpace N] [ChartedSpace K N]
    [IsManifold J ∞ N] [J.Boundaryless]
    {f : M → N} {point : M}
    (hf : ContinuousAt f point)
    (hcoordinate :
      IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) 2
        (writtenInExtChartAt I J point f)
        (extChartAt I point point)) :
    IsLocalDiffeomorphAt I J 2 f point := by
  let sourceChart := extChartAt I point
  let targetChart := extChartAt J (f point)
  have hsource :
      IsLocalDiffeomorphAt I 𝓘(ℝ, E) 2 sourceChart point := by
    simpa only [sourceChart] using
      extChartAt_isLocalDiffeomorphAt (I := I) point
  have hcoordinateValue :
      writtenInExtChartAt I J point f (sourceChart point) =
        targetChart (f point) := by
    change
      targetChart (f (sourceChart.symm (sourceChart point))) =
        targetChart (f point)
    dsimp only [sourceChart]
    rw [(extChartAt I point).left_inv (mem_extChartAt_source point)]
  have htarget :
      IsLocalDiffeomorphAt 𝓘(ℝ, F) J 2
        targetChart.symm
        (writtenInExtChartAt I J point f (sourceChart point)) := by
    rw [hcoordinateValue]
    simpa only [targetChart] using
      extChartAt_symm_isLocalDiffeomorphAt (I := J) (f point)
  have hsourceCoordinate :=
    IsLocalDiffeomorphAt.comp
      (I := I) (J := 𝓘(ℝ, E)) (K := 𝓘(ℝ, F))
      (M := M) (N := E) (P := F)
      hsource hcoordinate
  have hcomposed :=
    IsLocalDiffeomorphAt.comp
      (I := I) (J := 𝓘(ℝ, F)) (K := J)
      (M := M) (N := F) (P := N)
      hsourceCoordinate htarget
  apply LongHomotopy.IsLocalDiffeomorphAt.congr_of_eventuallyEq hcomposed
  have hsourceOpen : IsOpen sourceChart.source := by
    dsimp only [sourceChart]
    rw [extChartAt_source]
    exact (chartAt H point).open_source
  have hsourceEventually :
      ∀ᶠ value in 𝓝 point, value ∈ sourceChart.source :=
    hsourceOpen.mem_nhds (mem_extChartAt_source point)
  have htargetOpen : IsOpen targetChart.source := by
    dsimp only [targetChart]
    rw [extChartAt_source]
    exact (chartAt K (f point)).open_source
  have htargetEventually :
      ∀ᶠ value in 𝓝 point, f value ∈ targetChart.source :=
    hf.preimage_mem_nhds
      (htargetOpen.mem_nhds (mem_extChartAt_source (f point)))
  filter_upwards [hsourceEventually, htargetEventually] with
      value hvalueSource hvalueTarget
  change
    targetChart.symm
        (writtenInExtChartAt I J point f (sourceChart value)) =
      f value
  have hcoordinateAtValue :
      writtenInExtChartAt I J point f (sourceChart value) =
        targetChart (f value) := by
    change
      targetChart (f (sourceChart.symm (sourceChart value))) =
        targetChart (f value)
    dsimp only [sourceChart]
    rw [(extChartAt I point).left_inv hvalueSource]
  rw [hcoordinateAtValue]
  exact targetChart.left_inv hvalueTarget

noncomputable def expMapEndpointCenterState
    (p : M) (tangent : TangentSpace I p) :
    TangentBundle I M :=
  ⟨p, tangent⟩

noncomputable def expMapEndpointZeroState (p : M) :
    TangentBundle I M :=
  Submission.NormalNeighborhood.zeroTangentState I p

noncomputable def expMapEndpointStateChart (p : M) :
    PartialEquiv (TangentBundle I M) (E × E) :=
  extChartAt I.tangent (expMapEndpointZeroState (I := I) p)

noncomputable def expMapEndpointCenterCoordinate
    (p : M) (tangent : TangentSpace I p) :
    E × E :=
  expMapEndpointStateChart (I := I) p
    (expMapEndpointCenterState (I := I) p tangent)

noncomputable def expMapEndpointValue
    (p : M) (tangent : TangentSpace I p) : M :=
  expMap (I := I) (M := M) p tangent

noncomputable def expMapEndpointStateOf
    (p : M) : E × E → TangentBundle I M :=
  (expMapEndpointStateChart (I := I) p).symm

noncomputable def expMapEndpointCoordinate
    (p : M) (tangent : TangentSpace I p) :
    E × E → E := fun coordinate =>
  extChartAt I (expMapEndpointValue (I := I) (M := M) p tangent)
    (totalExpMap (I := I) (M := M)
      (expMapEndpointStateOf (I := I) p coordinate))

noncomputable def expMapEndpointCoordinateMap
    (p : M) (tangent : TangentSpace I p) :
    E × E → E × E := fun coordinate =>
  (coordinate.1,
    expMapEndpointCoordinate (I := I) (M := M) p tangent coordinate)

noncomputable def expMapEndpointTargetPoint
    (p : M) (tangent : TangentSpace I p) :
    M × M :=
  (p, expMapEndpointValue (I := I) (M := M) p tangent)

noncomputable def expMapEndpointTargetChart
    (p : M) (tangent : TangentSpace I p) :
    PartialEquiv (M × M) (E × E) :=
  extChartAt (I.prod I)
    (expMapEndpointTargetPoint (I := I) (M := M) p tangent)

noncomputable def expMapEndpointWrittenMap
    (p : M) (tangent : TangentSpace I p) :
    E × E → E × E := fun coordinate =>
  expMapEndpointTargetChart (I := I) (M := M) p tangent
    (expMapEndpointPair (I := I) (M := M)
      (expMapEndpointStateOf (I := I) p coordinate))

omit [CompleteSpace E] [T2Space M] [CompactSpace M]
  [Nonempty M] [IsRiemannianManifold I M] in
theorem expMapEndpointCenterState_mem_stateChart_source
    (p : M) (tangent : TangentSpace I p) :
    expMapEndpointCenterState (I := I) p tangent ∈
      (expMapEndpointStateChart (I := I) p).source := by
  change (⟨p, tangent⟩ : TangentBundle I M) ∈
    (extChartAt I.tangent
      (Submission.NormalNeighborhood.zeroTangentState I p)).source
  rw [extChartAt_source]
  exact (TangentBundle.mem_chart_source_iff
    (⟨p, tangent⟩ : TangentBundle I M)
    (Submission.NormalNeighborhood.zeroTangentState I p)).2 (by
      change p ∈ (chartAt H p).source
      exact mem_chart_source H p)

omit [Nonempty M] [IsRiemannianManifold I M] in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem expMapEndpointCoordinate_isLocalDiffeomorphAt
    (p : M) (tangent : TangentSpace I p)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p tangent)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E × E) 𝓘(ℝ, E × E) 2
      (expMapEndpointCoordinateMap (I := I) (M := M) p tangent)
      (expMapEndpointCenterCoordinate (I := I) p tangent) := by
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    FiniteDimensional.of_injective
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).toLinearMap
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).injective
  let modelEquiv : TangentSpace I p ≃L[ℝ] E :=
    (Submission.GeodesicODE.tangentToModelLinearEquiv I p).toContinuousLinearEquiv
  let centerState :=
    expMapEndpointCenterState (I := I) p tangent
  let zeroState := expMapEndpointZeroState (I := I) p
  let stateChart := expMapEndpointStateChart (I := I) p
  let centerCoordinate :=
    expMapEndpointCenterCoordinate (I := I) p tangent
  let endpoint := expMapEndpointValue (I := I) (M := M) p tangent
  let stateOf := expMapEndpointStateOf (I := I) p
  let coordinateEndpoint :=
    expMapEndpointCoordinate (I := I) (M := M) p tangent
  change IsLocalDiffeomorphAt 𝓘(ℝ, E × E) 𝓘(ℝ, E × E) 2
    (fun coordinate => (coordinate.1, coordinateEndpoint coordinate))
    centerCoordinate
  have hcenterSource : centerState ∈ stateChart.source :=
    expMapEndpointCenterState_mem_stateChart_source
      (I := I) p tangent
  have hcenterTarget : centerCoordinate ∈ stateChart.target :=
    stateChart.map_source hcenterSource
  have hcenterCoordinate : centerCoordinate =
      (extChartAt I p p, modelEquiv tangent) := by
    change
      (extChartAt I.tangent
        (Submission.NormalNeighborhood.zeroTangentState I p))
          (⟨p, tangent⟩ : TangentBundle I M) =
        (extChartAt I p p, modelEquiv tangent)
    rw [Submission.GeodesicODE.extChartAt_tangent_apply]
    apply Prod.ext
    · rfl
    · change tangentCoordChange I p p p tangent = tangent
      exact tangentCoordChange_self (mem_extChartAt_source p)
  have hstateOfCenter : stateOf centerCoordinate = centerState :=
    stateChart.left_inv hcenterSource
  have hstateOfContMDiff : ContMDiffAt 𝓘(ℝ, E × E) I.tangent 2
      stateOf centerCoordinate :=
    (contMDiffOn_extChartAt_symm zeroState).contMDiffAt
      ((isOpen_extChartAt_target zeroState).mem_nhds hcenterTarget)
  have hcoordinateEndpoint :
      ContDiffAt ℝ 2 coordinateEndpoint centerCoordinate := by
    have htotal : ContMDiffAt 𝓘(ℝ, E × E) I 2
        (fun coordinate =>
          totalExpMap (I := I) (M := M) (stateOf coordinate))
        centerCoordinate :=
      (totalExpMap_contMDiff_two (I := I) (M := M)).contMDiffAt.comp
        centerCoordinate hstateOfContMDiff
    have htotalCenter :
        totalExpMap (I := I) (M := M) (stateOf centerCoordinate) =
          endpoint := by
      rw [hstateOfCenter]
      rfl
    have hchartAt : ContMDiffAt I 𝓘(ℝ, E) 2 (extChartAt I endpoint)
        (totalExpMap (I := I) (M := M) (stateOf centerCoordinate)) := by
      rw [htotalCenter]
      exact contMDiffAt_extChartAt
    have hchart := hchartAt.comp centerCoordinate htotal
    change ContDiffAt ℝ 2 coordinateEndpoint centerCoordinate
    exact hchart.contDiffAt
  have hfixedState (fiber : E) :
      stateOf (centerCoordinate.1, fiber) =
        (⟨p, modelEquiv.symm fiber⟩ : TangentBundle I M) := by
    have hbaseCoordinate :
        centerCoordinate.1 = extChartAt I p p := by
      rw [hcenterCoordinate]
    have hcoordinateTarget :
        (centerCoordinate.1, fiber) ∈ stateChart.target := by
      apply Submission.SphereTheorem.coordinate_mem_zeroTangentState_target
      rw [hbaseCoordinate]
      exact mem_extChartAt_target p
    have hright := stateChart.right_inv hcoordinateTarget
    let fixedState : TangentBundle I M := ⟨p, modelEquiv.symm fiber⟩
    have hfixedSource : fixedState ∈ stateChart.source := by
      change fixedState ∈
        (extChartAt I.tangent
          (Submission.NormalNeighborhood.zeroTangentState I p)).source
      rw [extChartAt_source]
      exact (TangentBundle.mem_chart_source_iff fixedState
        (Submission.NormalNeighborhood.zeroTangentState I p)).2 (by
          change p ∈ (chartAt H p).source
          exact mem_chart_source H p)
    have hfixedChart :
        stateChart fixedState = (centerCoordinate.1, fiber) := by
      change
        (extChartAt I.tangent
          (Submission.NormalNeighborhood.zeroTangentState I p)) fixedState =
            (centerCoordinate.1, fiber)
      rw [Submission.GeodesicODE.extChartAt_tangent_apply]
      apply Prod.ext
      · exact hbaseCoordinate.symm
      · change tangentCoordChange I p p p
          (modelEquiv.symm fiber) = fiber
        rw [tangentCoordChange_self (mem_extChartAt_source p)]
        exact modelEquiv.apply_symm_apply fiber
    rw [← hfixedChart]
    exact stateChart.left_inv hfixedSource
  let coordinateExp : TangentSpace I p → E := fun vector =>
    extChartAt I endpoint (expMap (I := I) (M := M) p vector)
  have hcoordinateFiber :
      (fun fiber : E =>
        coordinateEndpoint (centerCoordinate.1, fiber)) =
        fun fiber => coordinateExp (modelEquiv.symm fiber) := by
    funext fiber
    change
      extChartAt I endpoint
          (totalExpMap (I := I) (M := M)
            (stateOf (centerCoordinate.1, fiber))) =
        extChartAt I endpoint
          (expMap (I := I) (M := M) p (modelEquiv.symm fiber))
    rw [hfixedState]
    rfl
  have hcoordinateExp : ContDiffAt ℝ 2 coordinateExp tangent := by
    have hcomp :=
      (contMDiffAt_extChartAt (I := I) (x := endpoint) (n := 2)).comp
        tangent
        ((expMapFiber_contMDiff_two (I := I) (M := M) p).contMDiffAt)
    change ContDiffAt ℝ 2
      ((extChartAt I endpoint) ∘
        fun vector => expMap (I := I) (M := M) p vector) tangent
    exact hcomp.contDiffAt
  let derivative : TangentSpace I p →L[ℝ] E :=
    fderiv ℝ coordinateExp tangent
  have hexpDifferentiable :
      MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I
        (fun vector => expMap (I := I) (M := M) p vector) tangent :=
    ((expMapFiber_contMDiff_two
      (I := I) (M := M) p).contMDiffAt).mdifferentiableAt (by norm_num)
  have hendpointSource :
      endpoint ∈ (extChartAt I endpoint).source :=
    mem_extChartAt_source endpoint
  have htangentMap (vector : TangentSpace I p) :
      expMapTangentMap (I := I) (M := M) p tangent vector =
        Submission.GeodesicODE.modelToTangent I endpoint endpoint
          (derivative vector) := by
    unfold expMapTangentMap derivative coordinateExp endpoint
    exact mfderiv_eq_modelToTangent_fderiv_chart
      (I := I) endpoint
      (fun input => expMap (I := I) (M := M) p input)
      tangent vector hexpDifferentiable hendpointSource
  have hderivativeInjective : Function.Injective derivative := by
    intro first second hequal
    apply hinjective
    rw [htangentMap first, htangentMap second, hequal]
  have hdim :
      Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ E :=
    (Submission.GeodesicODE.tangentToModelLinearEquiv I p).finrank_eq
  have hderivativeSurjective : Function.Surjective derivative :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
      hderivativeInjective
  have hkernel : derivative.ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr hderivativeInjective
  have hrange : derivative.range = ⊤ :=
    LinearMap.range_eq_top.mpr hderivativeSurjective
  let derivativeEquiv : TangentSpace I p ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofBijective derivative hkernel hrange
  let fiberDerivative : E →L[ℝ] E :=
    derivative.comp
      (modelEquiv.symm : E →L[ℝ] TangentSpace I p)
  let fiberDerivativeEquiv : E ≃L[ℝ] E :=
    derivativeEquiv.trans modelEquiv.symm.symm
  have hfiberDerivativeEquiv :
      (fiberDerivativeEquiv : E →L[ℝ] E) = fiberDerivative := by
    rfl
  have hcoordinateFiberDerivative : HasFDerivAt
      (fun fiber : E =>
        coordinateEndpoint (centerCoordinate.1, fiber))
      fiberDerivative centerCoordinate.2 := by
    have hright :=
      (hcoordinateExp.differentiableAt (by norm_num)).hasFDerivAt.comp
        (modelEquiv tangent) modelEquiv.symm.hasFDerivAt
    have hcenterSecond :
        centerCoordinate.2 = modelEquiv tangent := by
      rw [hcenterCoordinate]
    rw [hcoordinateFiber, hcenterSecond]
    simpa only [fiberDerivative, Function.comp_def] using hright
  have hinsertionDerivative : HasFDerivAt
      (fun fiber : E => (centerCoordinate.1, fiber))
      (ContinuousLinearMap.inr ℝ E E) centerCoordinate.2 := by
    convert
      (hasFDerivAt_const centerCoordinate.1 centerCoordinate.2).prodMk
        (hasFDerivAt_id centerCoordinate.2) using 1 <;> ext <;> rfl
  have hcoordinateEndpointDerivative :=
    (hcoordinateEndpoint.differentiableAt (by norm_num)).hasFDerivAt.comp
      centerCoordinate.2 hinsertionDerivative
  have hpartialDerivative :
      (fderiv ℝ coordinateEndpoint centerCoordinate).comp
          (ContinuousLinearMap.inr ℝ E E) =
        fiberDerivative :=
    hcoordinateEndpointDerivative.unique hcoordinateFiberDerivative
  have hpartialInvertible :
      ((fderiv ℝ coordinateEndpoint centerCoordinate).comp
        (ContinuousLinearMap.inr ℝ E E)).IsInvertible := by
    rw [hpartialDerivative, ← hfiberDerivativeEquiv]
    exact ContinuousLinearMap.isInvertible_equiv
  let coordinateMap : E × E → E × E := fun coordinate =>
    (coordinate.1, coordinateEndpoint coordinate)
  have hcoordinateLocal :
      IsLocalDiffeomorphAt 𝓘(ℝ, E × E) 𝓘(ℝ, E × E) 2
        coordinateMap centerCoordinate := by
    exact fst_prod_isLocalDiffeomorphAt_of_vertical_isInvertible
      hcoordinateEndpoint hpartialInvertible
  exact hcoordinateLocal

noncomputable def expMapEndpointTargetCoordinate
    (p : M) (tangent : TangentSpace I p) : E × E :=
  expMapEndpointCoordinateMap (I := I) (M := M) p tangent
    (expMapEndpointCenterCoordinate (I := I) p tangent)

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem expMapEndpointTargetCoordinate_eq
    (p : M) (tangent : TangentSpace I p) :
    expMapEndpointTargetCoordinate (I := I) (M := M) p tangent =
      (extChartAt I p p,
        extChartAt I
          (expMap (I := I) (M := M) p tangent)
          (expMap (I := I) (M := M) p tangent)) := by
  let centerState :=
    expMapEndpointCenterState (I := I) p tangent
  let zeroState := expMapEndpointZeroState (I := I) p
  let stateChart := expMapEndpointStateChart (I := I) p
  let centerCoordinate :=
    expMapEndpointCenterCoordinate (I := I) p tangent
  let stateOf := expMapEndpointStateOf (I := I) p
  have hcenterSource : centerState ∈ stateChart.source :=
    expMapEndpointCenterState_mem_stateChart_source
      (I := I) p tangent
  have hcenterCoordinate :
      centerCoordinate =
        (extChartAt I p p,
          (Submission.GeodesicODE.tangentToModelLinearEquiv I p) tangent) := by
    change
      (extChartAt I.tangent
        (Submission.NormalNeighborhood.zeroTangentState I p))
          (⟨p, tangent⟩ : TangentBundle I M) =
        (extChartAt I p p,
          (Submission.GeodesicODE.tangentToModelLinearEquiv I p) tangent)
    rw [Submission.GeodesicODE.extChartAt_tangent_apply]
    apply Prod.ext
    · rfl
    · change tangentCoordChange I p p p tangent = tangent
      exact tangentCoordChange_self (mem_extChartAt_source p)
  have hstateOfCenter : stateOf centerCoordinate = centerState :=
    stateChart.left_inv hcenterSource
  unfold expMapEndpointTargetCoordinate expMapEndpointCoordinateMap
  apply Prod.ext
  · have hcenterFirst :
        (expMapEndpointCenterCoordinate (I := I) p tangent).1 =
          extChartAt I p p := by
      change centerCoordinate.1 = extChartAt I p p
      rw [hcenterCoordinate]
    exact hcenterFirst
  · change
      extChartAt I (expMap (I := I) (M := M) p tangent)
          (totalExpMap (I := I) (M := M) (stateOf centerCoordinate)) =
        extChartAt I (expMap (I := I) (M := M) p tangent)
          (expMap (I := I) (M := M) p tangent)
    rw [hstateOfCenter]
    rfl

noncomputable def expMapEndpointCoordinateLocalInverse
    (p : M) (tangent : TangentSpace I p)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p tangent)) :
    E × E → E × E :=
  (expMapEndpointCoordinate_isLocalDiffeomorphAt
    (I := I) (M := M) p tangent hinjective).localInverse

noncomputable def expMapEndpointCoordinateLogState
    (p : M) (tangent : TangentSpace I p)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p tangent)) :
    E × E → TangentBundle I M := fun coordinate =>
  expMapEndpointStateOf (I := I) p
    (expMapEndpointCoordinateLocalInverse
      (I := I) (M := M) p tangent hinjective coordinate)

noncomputable def expMapEndpointCoordinateEnergy
    (p : M) (tangent : TangentSpace I p)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p tangent)) :
    E × E → ℝ := fun coordinate =>
  tangentEnergy (I := I) (M := M)
    (expMapEndpointCoordinateLogState
      (I := I) (M := M) p tangent hinjective coordinate)

noncomputable def expMapEndpointDecodedPair
    (p : M) (tangent : TangentSpace I p) :
    E × E → M × M := fun coordinate =>
  ((extChartAt I p).symm coordinate.1,
    (extChartAt I
      (expMapEndpointValue (I := I) (M := M) p tangent)).symm coordinate.2)

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem expMapEndpointDecodedPair_center
    (p : M) (tangent : TangentSpace I p) :
    expMapEndpointDecodedPair (I := I) (M := M) p tangent
        (expMapEndpointTargetCoordinate (I := I) (M := M) p tangent) =
      (p, expMap (I := I) (M := M) p tangent) := by
  rw [expMapEndpointTargetCoordinate_eq]
  unfold expMapEndpointDecodedPair expMapEndpointValue
  apply Prod.ext <;> simp

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem expMapEndpointCoordinateLocalInverse_contDiffAt
    (p : M) (tangent : TangentSpace I p)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p tangent)) :
    ContDiffAt ℝ 2
      (expMapEndpointCoordinateLocalInverse
        (I := I) (M := M) p tangent hinjective)
      (expMapEndpointTargetCoordinate (I := I) (M := M) p tangent) := by
  let hlocal :=
    expMapEndpointCoordinate_isLocalDiffeomorphAt
      (I := I) (M := M) p tangent hinjective
  change ContDiffAt ℝ 2 hlocal.localInverse
    (expMapEndpointCoordinateMap (I := I) (M := M) p tangent
      (expMapEndpointCenterCoordinate (I := I) p tangent))
  exact hlocal.localInverse_contMDiffAt.contDiffAt

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem expMapEndpointCoordinateLocalInverse_center
    (p : M) (tangent : TangentSpace I p)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p tangent)) :
    expMapEndpointCoordinateLocalInverse
        (I := I) (M := M) p tangent hinjective
        (expMapEndpointTargetCoordinate (I := I) (M := M) p tangent) =
      expMapEndpointCenterCoordinate (I := I) p tangent := by
  let hlocal :=
    expMapEndpointCoordinate_isLocalDiffeomorphAt
      (I := I) (M := M) p tangent hinjective
  change hlocal.localInverse
      (expMapEndpointCoordinateMap (I := I) (M := M) p tangent
        (expMapEndpointCenterCoordinate (I := I) p tangent)) =
    expMapEndpointCenterCoordinate (I := I) p tangent
  exact hlocal.localInverse_left_inv hlocal.localInverse_mem_target

omit [CompleteSpace E] [T2Space M] [CompactSpace M]
  [Nonempty M] [IsRiemannianManifold I M] in
theorem expMapEndpointStateOf_centerCoordinate
    (p : M) (tangent : TangentSpace I p) :
    expMapEndpointStateOf (I := I) p
        (expMapEndpointCenterCoordinate (I := I) p tangent) =
      (⟨p, tangent⟩ : TangentBundle I M) := by
  let stateChart := expMapEndpointStateChart (I := I) p
  have hsource : (⟨p, tangent⟩ : TangentBundle I M) ∈ stateChart.source :=
    expMapEndpointCenterState_mem_stateChart_source (I := I) p tangent
  exact stateChart.left_inv hsource

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem expMapEndpointCoordinateLogState_center
    (p : M) (tangent : TangentSpace I p)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p tangent)) :
    expMapEndpointCoordinateLogState
        (I := I) (M := M) p tangent hinjective
        (expMapEndpointTargetCoordinate (I := I) (M := M) p tangent) =
      (⟨p, tangent⟩ : TangentBundle I M) := by
  unfold expMapEndpointCoordinateLogState
  rw [expMapEndpointCoordinateLocalInverse_center]
  exact expMapEndpointStateOf_centerCoordinate (I := I) p tangent

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem expMapEndpointCoordinateEnergy_center
    (p : M) (tangent : TangentSpace I p)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p tangent)) :
    expMapEndpointCoordinateEnergy
        (I := I) (M := M) p tangent hinjective
        (expMapEndpointTargetCoordinate (I := I) (M := M) p tangent) =
      ‖tangent‖ ^ 2 := by
  unfold expMapEndpointCoordinateEnergy
  rw [expMapEndpointCoordinateLogState_center]
  simp only [tangentEnergy, real_inner_self_eq_norm_sq]

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem expMapEndpointCoordinateLogState_contMDiffAt
    (p : M) (tangent : TangentSpace I p)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p tangent)) :
    ContMDiffAt 𝓘(ℝ, E × E) I.tangent 2
      (expMapEndpointCoordinateLogState
        (I := I) (M := M) p tangent hinjective)
      (expMapEndpointTargetCoordinate (I := I) (M := M) p tangent) := by
  let centerState :=
    expMapEndpointCenterState (I := I) p tangent
  let zeroState := expMapEndpointZeroState (I := I) p
  let centerCoordinate :=
    expMapEndpointCenterCoordinate (I := I) p tangent
  let targetCoordinate :=
    expMapEndpointTargetCoordinate (I := I) (M := M) p tangent
  let stateOf := expMapEndpointStateOf (I := I) p
  let localInverse :=
    expMapEndpointCoordinateLocalInverse
      (I := I) (M := M) p tangent hinjective
  have hcenterSource : centerState ∈
      (expMapEndpointStateChart (I := I) p).source :=
    expMapEndpointCenterState_mem_stateChart_source
      (I := I) p tangent
  have hcenterTarget : centerCoordinate ∈
      (expMapEndpointStateChart (I := I) p).target :=
    (expMapEndpointStateChart (I := I) p).map_source hcenterSource
  have hstateOf : ContMDiffAt 𝓘(ℝ, E × E) I.tangent 2
      stateOf centerCoordinate :=
    (contMDiffOn_extChartAt_symm zeroState).contMDiffAt
      ((isOpen_extChartAt_target zeroState).mem_nhds hcenterTarget)
  have hinverse : ContDiffAt ℝ 2 localInverse targetCoordinate :=
    expMapEndpointCoordinateLocalInverse_contDiffAt
      (I := I) (M := M) p tangent hinjective
  have hinverseCenter : localInverse targetCoordinate = centerCoordinate :=
    expMapEndpointCoordinateLocalInverse_center
      (I := I) (M := M) p tangent hinjective
  have hstateOfAtInverse : ContMDiffAt 𝓘(ℝ, E × E) I.tangent 2
      stateOf (localInverse targetCoordinate) := by
    rw [hinverseCenter]
    exact hstateOf
  change ContMDiffAt 𝓘(ℝ, E × E) I.tangent 2
    (stateOf ∘ localInverse) targetCoordinate
  exact hstateOfAtInverse.comp targetCoordinate hinverse.contMDiffAt

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem expMapEndpointCoordinateEnergy_contDiffAt
    (p : M) (tangent : TangentSpace I p)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p tangent)) :
    ContDiffAt ℝ 2
      (expMapEndpointCoordinateEnergy
        (I := I) (M := M) p tangent hinjective)
      (expMapEndpointTargetCoordinate (I := I) (M := M) p tangent) := by
  have hstate :=
    expMapEndpointCoordinateLogState_contMDiffAt
      (I := I) (M := M) p tangent hinjective
  have henergySmooth : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞
      (tangentEnergy (I := I) (M := M)) := by
    let base : TangentBundle I M → M := fun state => state.1
    let field : (state : TangentBundle I M) → TangentSpace I (base state) :=
      fun state => state.2
    have hfield : ContMDiff I.tangent I.tangent ∞
        (fun state : TangentBundle I M =>
          (⟨base state, field state⟩ : TangentBundle I M)) := by
      convert
        (contMDiff_id :
          ContMDiff I.tangent I.tangent ∞
            (fun state : TangentBundle I M => state)) using 1
      funext state
      rfl
    unfold tangentEnergy
    exact ContMDiff.inner_bundle
      (IB := I) (F := E)
      (E := fun point : M => TangentSpace I point)
      (b := base) (v := field) (w := field)
      hfield hfield
  have henergy : ContMDiff I.tangent 𝓘(ℝ, ℝ) 2
      (tangentEnergy (I := I) (M := M)) :=
    henergySmooth.of_le (by exact ENat.LEInfty.out)
  have hcomposition := henergy.contMDiffAt.comp
    (expMapEndpointTargetCoordinate (I := I) (M := M) p tangent) hstate
  change ContDiffAt ℝ 2
    (expMapEndpointCoordinateEnergy
      (I := I) (M := M) p tangent hinjective)
    (expMapEndpointTargetCoordinate (I := I) (M := M) p tangent)
  exact hcomposition.contDiffAt

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem eventually_expMapEndpointCoordinateLogState_base_eq_decoded
    (p : M) (tangent : TangentSpace I p)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p tangent)) :
    ∀ᶠ coordinate in 𝓝
        (expMapEndpointTargetCoordinate (I := I) (M := M) p tangent),
      (expMapEndpointCoordinateLogState
          (I := I) (M := M) p tangent hinjective coordinate).1 =
        (expMapEndpointDecodedPair
          (I := I) (M := M) p tangent coordinate).1 := by
  let centerCoordinate :=
    expMapEndpointCenterCoordinate (I := I) p tangent
  let targetCoordinate :=
    expMapEndpointTargetCoordinate (I := I) (M := M) p tangent
  let stateChart := expMapEndpointStateChart (I := I) p
  let localInverse :=
    expMapEndpointCoordinateLocalInverse
      (I := I) (M := M) p tangent hinjective
  let logState :=
    expMapEndpointCoordinateLogState
      (I := I) (M := M) p tangent hinjective
  let coordinateMap :=
    expMapEndpointCoordinateMap (I := I) (M := M) p tangent
  let localDiffeomorph :=
    expMapEndpointCoordinate_isLocalDiffeomorphAt
      (I := I) (M := M) p tangent hinjective
  have hcenterSource :
      expMapEndpointCenterState (I := I) p tangent ∈ stateChart.source :=
    expMapEndpointCenterState_mem_stateChart_source
      (I := I) p tangent
  have hcenterTarget : centerCoordinate ∈ stateChart.target :=
    stateChart.map_source hcenterSource
  have hinverseCenter : localInverse targetCoordinate = centerCoordinate :=
    expMapEndpointCoordinateLocalInverse_center
      (I := I) (M := M) p tangent hinjective
  have hinverseContinuous : ContinuousAt localInverse targetCoordinate :=
    (expMapEndpointCoordinateLocalInverse_contDiffAt
      (I := I) (M := M) p tangent hinjective).continuousAt
  have hinverseTarget :
      ∀ᶠ coordinate in 𝓝 targetCoordinate,
        localInverse coordinate ∈ stateChart.target := by
    apply hinverseContinuous.preimage_mem_nhds
    rw [hinverseCenter]
    have hopen : IsOpen stateChart.target := by
      dsimp only [stateChart, expMapEndpointStateChart]
      exact isOpen_extChartAt_target
        (Submission.NormalNeighborhood.zeroTangentState I p)
    exact hopen.mem_nhds hcenterTarget
  have hright :
      coordinateMap ∘ localInverse =ᶠ[𝓝 targetCoordinate] id := by
    exact localDiffeomorph.localInverse_eventuallyEq_right
  filter_upwards [hinverseTarget, hright] with coordinate htarget hright'
  have hstateCoordinate :
      stateChart (logState coordinate) = localInverse coordinate := by
    change stateChart
        ((expMapEndpointStateOf (I := I) p)
          (localInverse coordinate)) =
      localInverse coordinate
    exact stateChart.right_inv htarget
  have hstateSource : logState coordinate ∈ stateChart.source := by
    change (expMapEndpointStateOf (I := I) p)
        (localInverse coordinate) ∈ stateChart.source
    exact stateChart.symm.map_source htarget
  have hfirstInverse :
      (localInverse coordinate).1 = coordinate.1 := by
    have hfirst := congrArg Prod.fst hright'
    change (coordinateMap (localInverse coordinate)).1 = coordinate.1 at hfirst
    change (localInverse coordinate).1 = coordinate.1 at hfirst
    exact hfirst
  have hbaseCoordinate :
      extChartAt I p (logState coordinate).1 = coordinate.1 := by
    have hfirst := congrArg Prod.fst hstateCoordinate
    change extChartAt I p (logState coordinate).1 =
      (localInverse coordinate).1 at hfirst
    exact hfirst.trans hfirstInverse
  have hbaseSource :
      (logState coordinate).1 ∈ (extChartAt I p).source := by
    have hstateSource' : logState coordinate ∈
        (extChartAt I.tangent
          (Submission.NormalNeighborhood.zeroTangentState I p)).source :=
      hstateSource
    rw [extChartAt_source] at hstateSource'
    have hbase := (TangentBundle.mem_chart_source_iff
      (logState coordinate)
      (Submission.NormalNeighborhood.zeroTangentState I p)).1
        hstateSource'
    rw [extChartAt_source]
    exact hbase
  change (logState coordinate).1 =
    (expMapEndpointDecodedPair
      (I := I) (M := M) p tangent coordinate).1
  unfold expMapEndpointDecodedPair
  dsimp only [Prod.fst]
  rw [← hbaseCoordinate, (extChartAt I p).left_inv hbaseSource]

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem eventually_expMapEndpointCoordinateLogState_endpoint_eq_decoded
    (p : M) (tangent : TangentSpace I p)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p tangent)) :
    ∀ᶠ coordinate in 𝓝
        (expMapEndpointTargetCoordinate (I := I) (M := M) p tangent),
      expMap (I := I) (M := M)
          (expMapEndpointCoordinateLogState
            (I := I) (M := M) p tangent hinjective coordinate).1
          (expMapEndpointCoordinateLogState
            (I := I) (M := M) p tangent hinjective coordinate).2 =
        (expMapEndpointDecodedPair
          (I := I) (M := M) p tangent coordinate).2 := by
  let targetCoordinate :=
    expMapEndpointTargetCoordinate (I := I) (M := M) p tangent
  let endpoint := expMapEndpointValue (I := I) (M := M) p tangent
  let localInverse :=
    expMapEndpointCoordinateLocalInverse
      (I := I) (M := M) p tangent hinjective
  let logState :=
    expMapEndpointCoordinateLogState
      (I := I) (M := M) p tangent hinjective
  let coordinateMap :=
    expMapEndpointCoordinateMap (I := I) (M := M) p tangent
  let endpointPath : E × E → M := fun coordinate =>
    totalExpMap (I := I) (M := M) (logState coordinate)
  let localDiffeomorph :=
    expMapEndpointCoordinate_isLocalDiffeomorphAt
      (I := I) (M := M) p tangent hinjective
  have hlogState :
      ContMDiffAt 𝓘(ℝ, E × E) I.tangent 2 logState targetCoordinate :=
    expMapEndpointCoordinateLogState_contMDiffAt
      (I := I) (M := M) p tangent hinjective
  have hendpointPath :
      ContMDiffAt 𝓘(ℝ, E × E) I 2 endpointPath targetCoordinate := by
    exact (totalExpMap_contMDiff_two
      (I := I) (M := M)).contMDiffAt.comp targetCoordinate hlogState
  have hendpointCenter : endpointPath targetCoordinate = endpoint := by
    dsimp only [endpointPath]
    change totalExpMap (I := I) (M := M)
        (expMapEndpointCoordinateLogState
          (I := I) (M := M) p tangent hinjective
          (expMapEndpointTargetCoordinate
            (I := I) (M := M) p tangent)) =
      expMapEndpointValue (I := I) (M := M) p tangent
    rw [expMapEndpointCoordinateLogState_center
      (I := I) (M := M) p tangent hinjective]
    rfl
  have hendpointSource :
      ∀ᶠ coordinate in 𝓝 targetCoordinate,
        endpointPath coordinate ∈ (extChartAt I endpoint).source := by
    apply hendpointPath.continuousAt.preimage_mem_nhds
    rw [hendpointCenter]
    exact extChartAt_source_mem_nhds endpoint
  have hright :
      coordinateMap ∘ localInverse =ᶠ[𝓝 targetCoordinate] id := by
    exact localDiffeomorph.localInverse_eventuallyEq_right
  filter_upwards [hendpointSource, hright] with coordinate hsource hright'
  have hsecond :
      extChartAt I endpoint (endpointPath coordinate) = coordinate.2 := by
    have hsecond' := congrArg Prod.snd hright'
    change (coordinateMap (localInverse coordinate)).2 =
      coordinate.2 at hsecond'
    change extChartAt I endpoint (endpointPath coordinate) =
      coordinate.2 at hsecond'
    exact hsecond'
  change endpointPath coordinate =
    (expMapEndpointDecodedPair
      (I := I) (M := M) p tangent coordinate).2
  unfold expMapEndpointDecodedPair
  dsimp only [Prod.snd]
  rw [← hsecond, (extChartAt I endpoint).left_inv hsource]

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem eventually_expMapEndpointCoordinateLogState_endpoints_eq_decoded
    (p : M) (tangent : TangentSpace I p)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p tangent)) :
    ∀ᶠ coordinate in 𝓝
        (expMapEndpointTargetCoordinate (I := I) (M := M) p tangent),
      ((expMapEndpointCoordinateLogState
          (I := I) (M := M) p tangent hinjective coordinate).1,
        expMap (I := I) (M := M)
          (expMapEndpointCoordinateLogState
            (I := I) (M := M) p tangent hinjective coordinate).1
          (expMapEndpointCoordinateLogState
            (I := I) (M := M) p tangent hinjective coordinate).2) =
        expMapEndpointDecodedPair
          (I := I) (M := M) p tangent coordinate := by
  filter_upwards [
    eventually_expMapEndpointCoordinateLogState_base_eq_decoded
      (I := I) (M := M) p tangent hinjective,
    eventually_expMapEndpointCoordinateLogState_endpoint_eq_decoded
      (I := I) (M := M) p tangent hinjective] with coordinate hbase hendpoint
  exact Prod.ext hbase hendpoint

omit [Nonempty M] [IsRiemannianManifold I M] in
set_option maxHeartbeats 500000 in
theorem expMapEndpointWrittenCoordinate_isLocalDiffeomorphAt
    (p : M) (tangent : TangentSpace I p)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p tangent)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E × E) 𝓘(ℝ, E × E) 2
      (expMapEndpointWrittenMap (I := I) (M := M) p tangent)
      (expMapEndpointCenterCoordinate (I := I) p tangent) := by
  let centerState :=
    expMapEndpointCenterState (I := I) p tangent
  let zeroState := expMapEndpointZeroState (I := I) p
  let stateChart := expMapEndpointStateChart (I := I) p
  let centerCoordinate :=
    expMapEndpointCenterCoordinate (I := I) p tangent
  let endpoint := expMapEndpointValue (I := I) (M := M) p tangent
  let targetPoint :=
    expMapEndpointTargetPoint (I := I) (M := M) p tangent
  let targetChart :=
    expMapEndpointTargetChart (I := I) (M := M) p tangent
  let stateOf := expMapEndpointStateOf (I := I) p
  let coordinateEndpoint :=
    expMapEndpointCoordinate (I := I) (M := M) p tangent
  let coordinateMap :=
    expMapEndpointCoordinateMap (I := I) (M := M) p tangent
  let writtenMap :=
    expMapEndpointWrittenMap (I := I) (M := M) p tangent
  change IsLocalDiffeomorphAt 𝓘(ℝ, E × E) 𝓘(ℝ, E × E) 2
    writtenMap centerCoordinate
  have hcoordinateLocal :
      IsLocalDiffeomorphAt 𝓘(ℝ, E × E) 𝓘(ℝ, E × E) 2
        coordinateMap centerCoordinate := by
    have hlocal :=
      expMapEndpointCoordinate_isLocalDiffeomorphAt
        (I := I) (M := M) p tangent hinjective
    change IsLocalDiffeomorphAt 𝓘(ℝ, E × E) 𝓘(ℝ, E × E) 2
      coordinateMap centerCoordinate at hlocal
    exact hlocal
  have hcenterSource : centerState ∈ stateChart.source :=
    expMapEndpointCenterState_mem_stateChart_source
      (I := I) p tangent
  have hcenterTarget : centerCoordinate ∈ stateChart.target :=
    stateChart.map_source hcenterSource
  have hstateOfCenter : stateOf centerCoordinate = centerState :=
    stateChart.left_inv hcenterSource
  have hstateOfContMDiff : ContMDiffAt 𝓘(ℝ, E × E) I.tangent 2
      stateOf centerCoordinate :=
    (contMDiffOn_extChartAt_symm zeroState).contMDiffAt
      ((isOpen_extChartAt_target zeroState).mem_nhds hcenterTarget)
  have hstateOfContinuous : ContinuousAt stateOf centerCoordinate :=
    hstateOfContMDiff.continuousAt
  have hwrittenContinuous : ContinuousAt
      (fun coordinate =>
        expMapEndpointPair (I := I) (M := M) (stateOf coordinate))
      centerCoordinate :=
    (expMapEndpointPair_continuous
      (I := I) (M := M)).continuousAt.comp hstateOfContinuous
  have hwrittenCenter :
      expMapEndpointPair (I := I) (M := M) (stateOf centerCoordinate) =
        targetPoint := by
    rw [hstateOfCenter]
    rfl
  have htargetEventually :
      ∀ᶠ coordinate in 𝓝 centerCoordinate,
        expMapEndpointPair (I := I) (M := M) (stateOf coordinate) ∈
          targetChart.source := by
    apply hwrittenContinuous.preimage_mem_nhds
    rw [hwrittenCenter]
    dsimp only [targetChart]
    exact extChartAt_source_mem_nhds targetPoint
  have hstateEventually :
      ∀ᶠ coordinate in 𝓝 centerCoordinate,
        coordinate ∈ stateChart.target :=
    (isOpen_extChartAt_target zeroState).mem_nhds hcenterTarget
  have hcoordinateAgreement :
      coordinateMap =ᶠ[𝓝 centerCoordinate] writtenMap := by
    filter_upwards [hstateEventually, htargetEventually] with
        coordinate hcoordinateTarget _
    have hright := stateChart.right_inv hcoordinateTarget
    have hbaseCoordinate :
        extChartAt I p (stateOf coordinate).1 = coordinate.1 := by
      have hfirst := congrArg Prod.fst hright
      change
        ((extChartAt I.tangent
          (Submission.NormalNeighborhood.zeroTangentState I p))
            (stateOf coordinate)).1 = coordinate.1 at hfirst
      rw [Submission.GeodesicODE.extChartAt_tangent_apply] at hfirst
      exact hfirst
    apply Prod.ext
    · dsimp only [coordinateMap, writtenMap,
        expMapEndpointCoordinateMap, expMapEndpointWrittenMap,
        targetChart, expMapEndpointTargetChart,
        targetPoint, expMapEndpointTargetPoint,
        expMapEndpointPair]
      rw [extChartAt_prod]
      change coordinate.1 =
        extChartAt I p (stateOf coordinate).1
      exact hbaseCoordinate.symm
    · dsimp only [coordinateMap, writtenMap,
        expMapEndpointCoordinateMap, expMapEndpointWrittenMap,
        targetChart, expMapEndpointTargetChart,
        targetPoint, expMapEndpointTargetPoint,
        coordinateEndpoint, expMapEndpointCoordinate,
        expMapEndpointPair]
      rw [extChartAt_prod]
      rfl
  have hwrittenLocal :
      IsLocalDiffeomorphAt 𝓘(ℝ, E × E) 𝓘(ℝ, E × E) 2
        writtenMap centerCoordinate :=
    LongHomotopy.IsLocalDiffeomorphAt.congr_of_eventuallyEq
      hcoordinateLocal hcoordinateAgreement
  exact hwrittenLocal

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem exists_expMap_openPartialHomeomorph_of_tangentMap_injective
    (p : M) (tangent : TangentSpace I p)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p tangent)) :
    ∃ localHomeomorph : OpenPartialHomeomorph (TangentSpace I p) M,
      tangent ∈ localHomeomorph.source ∧
        Set.EqOn localHomeomorph
          (fun value => expMap (I := I) (M := M) p value)
          localHomeomorph.source := by
  let endpoint := expMap (I := I) (M := M) p tangent
  let coordinateExp : TangentSpace I p → E := fun value =>
    extChartAt I endpoint (expMap (I := I) (M := M) p value)
  have hcoordinateExp : ContDiffAt ℝ 2 coordinateExp tangent := by
    have hcomp :=
      (contMDiffAt_extChartAt (I := I) (x := endpoint) (n := 2)).comp tangent
        ((expMapFiber_contMDiff_two (I := I) (M := M) p).contMDiffAt)
    change ContDiffAt ℝ 2
      ((extChartAt I endpoint) ∘
        fun value => expMap (I := I) (M := M) p value) tangent
    exact hcomp.contDiffAt
  let derivative : TangentSpace I p →L[ℝ] E :=
    fderiv ℝ coordinateExp tangent
  have hexpDifferentiable :
      MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I
        (fun value => expMap (I := I) (M := M) p value) tangent :=
    ((expMapFiber_contMDiff_two
      (I := I) (M := M) p).contMDiffAt).mdifferentiableAt
        (by norm_num)
  have hendpointSource : endpoint ∈ (extChartAt I endpoint).source :=
    mem_extChartAt_source endpoint
  have htangentMap (value : TangentSpace I p) :
      expMapTangentMap (I := I) (M := M) p tangent value =
        Submission.GeodesicODE.modelToTangent
          I endpoint endpoint (derivative value) := by
    unfold expMapTangentMap derivative coordinateExp endpoint
    exact mfderiv_eq_modelToTangent_fderiv_chart
      (I := I) endpoint
      (fun input => expMap (I := I) (M := M) p input)
      tangent value hexpDifferentiable hendpointSource
  have hderivativeInjective : Function.Injective derivative := by
    intro first second hequal
    apply hinjective
    rw [htangentMap first, htangentMap second, hequal]
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    FiniteDimensional.of_injective
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).toLinearMap
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).injective
  letI : CompleteSpace (TangentSpace I p) :=
    FiniteDimensional.complete ℝ _
  have hdim :
      Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ E :=
    (Submission.GeodesicODE.tangentToModelLinearEquiv I p).finrank_eq
  have hderivativeSurjective : Function.Surjective derivative :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
      hderivativeInjective
  let derivativeEquiv : TangentSpace I p ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofBijective derivative
      (LinearMap.ker_eq_bot.mpr hderivativeInjective)
      (LinearMap.range_eq_top.mpr hderivativeSurjective)
  have hhasDerivative : HasFDerivAt coordinateExp
      (derivativeEquiv : TangentSpace I p →L[ℝ] E) tangent := by
    simpa only [derivativeEquiv, ContinuousLinearEquiv.coe_ofBijective] using
      (hcoordinateExp.differentiableAt (by norm_num)).hasFDerivAt
  let coordinateLocal :=
    hcoordinateExp.toOpenPartialHomeomorph
      coordinateExp hhasDerivative (by norm_num)
  have htangentCoordinate :
      tangent ∈ coordinateLocal.source :=
    hcoordinateExp.mem_toOpenPartialHomeomorph_source
      hhasDerivative (by norm_num)
  let chart : OpenPartialHomeomorph M E :=
    { toPartialHomeomorph :=
        { toPartialEquiv := extChartAt I endpoint
          continuousOn_toFun := continuousOn_extChartAt endpoint
          continuousOn_invFun := continuousOn_extChartAt_symm endpoint }
      open_source := isOpen_extChartAt_source endpoint
      open_target := isOpen_extChartAt_target endpoint }
  let raw := coordinateLocal.trans chart.symm
  let chartSource : Set (TangentSpace I p) :=
    (fun value => expMap (I := I) (M := M) p value) ⁻¹' chart.source
  have hchartSourceOpen : IsOpen chartSource := by
    exact chart.open_source.preimage
      (expMapFiber_contMDiff_two
        (I := I) (M := M) p).continuous
  let localHomeomorph := raw.restrOpen chartSource hchartSourceOpen
  have htangentChartSource : tangent ∈ chartSource := by
    dsimp only [chartSource, chart]
    exact hendpointSource
  have hcoordinateTarget :
      coordinateExp tangent ∈ chart.target := by
    dsimp only [coordinateExp, chart]
    exact (extChartAt I endpoint).map_source hendpointSource
  have htangentRaw : tangent ∈ raw.source := by
    exact ⟨htangentCoordinate, hcoordinateTarget⟩
  refine ⟨localHomeomorph, ⟨htangentRaw, htangentChartSource⟩, ?_⟩
  intro value hvalue
  change chart.symm (coordinateLocal value) =
    expMap (I := I) (M := M) p value
  have hvalueChart : value ∈ chartSource := hvalue.2
  have hvalueExp :
      expMap (I := I) (M := M) p value ∈ chart.source :=
    hvalueChart
  change chart.symm
      (extChartAt I endpoint
        (expMap (I := I) (M := M) p value)) =
    expMap (I := I) (M := M) p value
  exact chart.left_inv hvalueExp

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem expMap_isLocalDiffeomorphAt_of_tangentMap_injective
    (p : M) (tangent : TangentSpace I p)
    (hinjective : Function.Injective
      (expMapTangentMap (I := I) (M := M) p tangent)) :
    IsLocalDiffeomorphAt
      𝓘(ℝ, TangentSpace I p) I 1
      (fun value : TangentSpace I p =>
        expMap (I := I) (M := M) p value) tangent := by
  let endpoint := expMap (I := I) (M := M) p tangent
  let coordinateExp : TangentSpace I p → E := fun value =>
    extChartAt I endpoint (expMap (I := I) (M := M) p value)
  have hcoordinateExp : ContDiffAt ℝ 2 coordinateExp tangent := by
    have hcomp :=
      (contMDiffAt_extChartAt (I := I) (x := endpoint) (n := 2)).comp tangent
        ((expMapFiber_contMDiff_two (I := I) (M := M) p).contMDiffAt)
    change ContDiffAt ℝ 2
      ((extChartAt I endpoint) ∘
        fun value => expMap (I := I) (M := M) p value) tangent
    exact hcomp.contDiffAt
  let derivative : TangentSpace I p →L[ℝ] E :=
    fderiv ℝ coordinateExp tangent
  have hexpDifferentiable :
      MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I
        (fun value => expMap (I := I) (M := M) p value) tangent :=
    ((expMapFiber_contMDiff_two
      (I := I) (M := M) p).contMDiffAt).mdifferentiableAt
        (by norm_num)
  have hendpointSource : endpoint ∈ (extChartAt I endpoint).source :=
    mem_extChartAt_source endpoint
  have htangentMap (value : TangentSpace I p) :
      expMapTangentMap (I := I) (M := M) p tangent value =
        Submission.GeodesicODE.modelToTangent
          I endpoint endpoint (derivative value) := by
    unfold expMapTangentMap derivative coordinateExp endpoint
    exact mfderiv_eq_modelToTangent_fderiv_chart
      (I := I) endpoint
      (fun input => expMap (I := I) (M := M) p input)
      tangent value hexpDifferentiable hendpointSource
  have hderivativeInjective : Function.Injective derivative := by
    intro first second hequal
    apply hinjective
    rw [htangentMap first, htangentMap second, hequal]
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    FiniteDimensional.of_injective
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).toLinearMap
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).injective
  letI : CompleteSpace (TangentSpace I p) :=
    FiniteDimensional.complete ℝ _
  have hdim :
      Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ E :=
    (Submission.GeodesicODE.tangentToModelLinearEquiv I p).finrank_eq
  have hderivativeSurjective : Function.Surjective derivative :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
      hderivativeInjective
  let derivativeEquiv : TangentSpace I p ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofBijective derivative
      (LinearMap.ker_eq_bot.mpr hderivativeInjective)
      (LinearMap.range_eq_top.mpr hderivativeSurjective)
  have hhasDerivative : HasFDerivAt coordinateExp
      (derivativeEquiv : TangentSpace I p →L[ℝ] E) tangent := by
    simpa only [derivativeEquiv, ContinuousLinearEquiv.coe_ofBijective] using
      (hcoordinateExp.differentiableAt (by norm_num)).hasFDerivAt
  let coordinateLocal :=
    hcoordinateExp.toOpenPartialHomeomorph
      coordinateExp hhasDerivative (by norm_num)
  have htangentCoordinate :
      tangent ∈ coordinateLocal.source :=
    hcoordinateExp.mem_toOpenPartialHomeomorph_source
      hhasDerivative (by norm_num)
  have hcoordinateImage :
      coordinateExp tangent ∈ coordinateLocal.target :=
    coordinateLocal.map_source htangentCoordinate
  have hcoordinatePreimage :
      coordinateLocal.symm (coordinateExp tangent) = tangent := by
    rw [show coordinateExp tangent = coordinateLocal tangent by rfl]
    exact coordinateLocal.left_inv htangentCoordinate
  have hcoordinateInverse :
      ContDiffAt ℝ 1 coordinateLocal.symm (coordinateExp tangent) := by
    apply coordinateLocal.contDiffAt_symm
      (f₀' := derivativeEquiv) hcoordinateImage
    · rw [hcoordinatePreimage]
      exact hhasDerivative
    · rw [hcoordinatePreimage]
      exact hcoordinateExp.of_le (by norm_num)
  obtain ⟨inverseNeighborhood, hinverseNeighborhood,
      hinverseSmooth⟩ :=
    hcoordinateInverse.contDiffOn (m := 1) le_rfl (by norm_num)
  obtain ⟨inverseOpen, hinverseOpenSubset, hinverseOpen,
      hcoordinateInverseOpen⟩ :=
    _root_.mem_nhds_iff.mp hinverseNeighborhood
  let coordinateRestricted :=
    (coordinateLocal.symm.restrOpen inverseOpen hinverseOpen).symm
  have hcoordinateRestrictedSource :
      tangent ∈ coordinateRestricted.source := by
    have himageSource :
        coordinateExp tangent ∈
          (coordinateLocal.symm.restrOpen inverseOpen hinverseOpen).source := by
      rw [OpenPartialHomeomorph.restrOpen_source]
      exact ⟨hcoordinateImage, hcoordinateInverseOpen⟩
    have himageTarget :=
      (coordinateLocal.symm.restrOpen inverseOpen hinverseOpen).map_source
        himageSource
    change coordinateLocal.symm (coordinateExp tangent) ∈
      coordinateRestricted.source at himageTarget
    rwa [hcoordinatePreimage] at himageTarget
  let chart : OpenPartialHomeomorph M E :=
    { toPartialHomeomorph :=
        { toPartialEquiv := extChartAt I endpoint
          continuousOn_toFun := continuousOn_extChartAt endpoint
          continuousOn_invFun := continuousOn_extChartAt_symm endpoint }
      open_source := isOpen_extChartAt_source endpoint
      open_target := isOpen_extChartAt_target endpoint }
  let chartSource : Set (TangentSpace I p) :=
    (fun value => expMap (I := I) (M := M) p value) ⁻¹' chart.source
  have hchartSourceOpen : IsOpen chartSource := by
    exact chart.open_source.preimage
      (expMapFiber_contMDiff_two
        (I := I) (M := M) p).continuous
  let coordinateRestrictedChart :=
    coordinateRestricted.restrOpen chartSource hchartSourceOpen
  have htangentChartSource : tangent ∈ chartSource := by
    dsimp only [chartSource, chart]
    exact hendpointSource
  have htangentCoordinateRestrictedChart :
      tangent ∈ coordinateRestrictedChart.source := by
    change tangent ∈ coordinateRestricted.source ∩ chartSource
    exact ⟨hcoordinateRestrictedSource, htangentChartSource⟩
  let coordinateDiffeomorph :
      PartialDiffeomorph
        𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, E)
        (TangentSpace I p) E 1 :=
    { toPartialEquiv := coordinateRestrictedChart.toPartialEquiv
      open_source := coordinateRestrictedChart.open_source
      open_target := coordinateRestrictedChart.open_target
      contMDiffOn_toFun := by
        change ContMDiffOn
          𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, E) 1
          coordinateExp coordinateRestrictedChart.source
        apply (contMDiffOn_extChartAt
          (I := I) (x := endpoint) (n := 1)).comp
            ((expMapFiber_contMDiff_two
              (I := I) (M := M) p).of_le (by norm_num)).contMDiffOn
        intro value hvalue
        change value ∈
          coordinateRestricted.source ∩ chartSource at hvalue
        simpa only [chartSource, chart, extChartAt_source] using hvalue.2
      contMDiffOn_invFun := by
        rw [contMDiffOn_iff_contDiffOn]
        apply hinverseSmooth.mono
        intro value hvalue
        change value ∈
          (coordinateRestricted.restrOpen
            chartSource hchartSourceOpen).target at hvalue
        rw [
          OpenPartialHomeomorph.restrOpen_toPartialEquiv,
          _root_.PartialEquiv.restr_target] at hvalue
        have hvalueRestricted : value ∈ coordinateRestricted.target :=
          hvalue.1
        change value ∈
          (coordinateLocal.symm.restrOpen
            inverseOpen hinverseOpen).source at hvalueRestricted
        rw [OpenPartialHomeomorph.restrOpen_source] at hvalueRestricted
        exact hinverseOpenSubset hvalueRestricted.2 }
  let chartDiffeomorph :
      PartialDiffeomorph I 𝓘(ℝ, E) M E 1 :=
    { toPartialEquiv := chart.toPartialEquiv
      open_source := chart.open_source
      open_target := chart.open_target
      contMDiffOn_toFun := by
        simpa only [chart, extChartAt_source] using
          (contMDiffOn_extChartAt
            (I := I) (x := endpoint) (n := 1))
      contMDiffOn_invFun := by
        apply (contMDiffOn_extChartAt_symm
          (I := I) (n := 1) endpoint).congr
        intro value hvalue
        rfl }
  let raw :=
    coordinateDiffeomorph.trans chartDiffeomorph.symm
  have hcoordinateTarget :
      coordinateExp tangent ∈ chart.target := by
    dsimp only [coordinateExp, chart]
    exact (extChartAt I endpoint).map_source hendpointSource
  have htangentRaw : tangent ∈ raw.source := by
    exact ⟨htangentCoordinateRestrictedChart, hcoordinateTarget⟩
  refine ⟨raw, htangentRaw, ?_⟩
  · intro value hvalue
    change expMap (I := I) (M := M) p value =
      chart.symm (coordinateRestrictedChart value)
    have hvalueChart : value ∈ chartSource := by
      exact hvalue.1.2
    have hvalueExp :
        expMap (I := I) (M := M) p value ∈ chart.source :=
      hvalueChart
    have hcoordinateEq :
        coordinateRestrictedChart value = coordinateExp value := by
      rfl
    rw [hcoordinateEq]
    change expMap (I := I) (M := M) p value =
      chart.symm
        (extChartAt I endpoint
          (expMap (I := I) (M := M) p value))
    exact (chart.left_inv hvalueExp).symm

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem expMap_isLocalHomeomorphOn_ball_pi_div_two
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov) (p : M) :
    IsLocalHomeomorphOn
      (fun tangent : TangentSpace I p =>
        expMap (I := I) (M := M) p tangent)
      (Metric.ball (0 : TangentSpace I p) (Real.pi / 2)) := by
  apply IsLocalHomeomorphOn.mk
  intro tangent htangent
  by_cases htangentZero : tangent = 0
  · subst tangent
    let package :=
      Classical.choice
        (Submission.NormalNeighborhood.exp_local_equiv_two I M p)
    refine ⟨localExpMap (I := I) (M := M) package,
      zero_mem_localExpMap_source (I := I) (M := M) package, ?_⟩
    intro value hvalue
    exact (localExpMap_eq_expMap
      (I := I) (M := M) package hvalue).symm
  · let radius := ‖tangent‖
    have hradiusPos : 0 < radius := norm_pos_iff.mpr htangentZero
    have hradiusLt : radius < Real.pi / 2 := by
      simpa only [Metric.mem_ball, dist_zero_right, radius] using htangent
    let direction : TangentSpace I p := radius⁻¹ • tangent
    have hdirectionNorm : ‖direction‖ = 1 := by
      dsimp only [direction]
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hradiusPos)]
      exact inv_mul_cancel₀ hradiusPos.ne'
    have hscale : radius • direction = tangent := by
      dsimp only [direction]
      rw [smul_smul, mul_inv_cancel₀ hradiusPos.ne', one_smul]
    have hinjective :
        Function.Injective
          (expMapTangentMap (I := I) (M := M) p tangent) := by
      rw [← hscale]
      exact expMapTangentMap_injective_of_lt_pi_div_two
        (I := I) (M := M) cov htor hmet hpinch p direction
          hdirectionNorm radius hradiusPos hradiusLt
    obtain ⟨localHomeomorph, htangentSource, heq⟩ :=
      exists_expMap_openPartialHomeomorph_of_tangentMap_injective
        (I := I) (M := M) p tangent hinjective
    refine ⟨localHomeomorph, htangentSource, ?_⟩
    intro value hvalue
    exact (heq hvalue).symm

noncomputable def piDivTwoTangentBall (p : M) :
    TopologicalSpace.Opens (TangentSpace I p) :=
  ⟨Metric.ball (0 : TangentSpace I p) (Real.pi / 2),
    Metric.isOpen_ball⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem zero_mem_piDivTwoTangentBall (p : M) :
    (0 : TangentSpace I p) ∈ piDivTwoTangentBall (I := I) p := by
  change dist (0 : TangentSpace I p) 0 < Real.pi / 2
  rw [dist_self]
  positivity

noncomputable def expMapOnPiDivTwoTangentBall (p : M) :
    piDivTwoTangentBall (I := I) p → M := fun tangent =>
  expMap (I := I) (M := M) p tangent

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem expMapOnPiDivTwoTangentBall_isLocalHomeomorph
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov) (p : M) :
    IsLocalHomeomorph
      (expMapOnPiDivTwoTangentBall (I := I) (M := M) p) := by
  have hlocal :=
    expMap_isLocalHomeomorphOn_ball_pi_div_two
      (I := I) (M := M) cov htor hmet hpinch p
  have hdomainNonempty :
      Nonempty (piDivTwoTangentBall (I := I) p) :=
    ⟨⟨0, zero_mem_piDivTwoTangentBall (I := I) (M := M) p⟩⟩
  apply IsLocalHomeomorph.mk
  intro tangent
  obtain ⟨localHomeomorph, htangentSource, heq⟩ :=
    hlocal tangent tangent.property
  let restricted :=
    localHomeomorph.subtypeRestr hdomainNonempty
  refine ⟨restricted, ?_, ?_⟩
  · change tangent ∈
      (localHomeomorph.subtypeRestr hdomainNonempty).source
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact htangentSource
  · intro value hvalue
    change expMap (I := I) (M := M) p value.1 =
      localHomeomorph value.1
    exact congr_fun heq value.1

omit [CompleteSpace E] [IsRiemannianManifold I M] in
noncomputable def localExpMapPartialDiffeomorph
    {p : M}
    (package : Submission.NormalNeighborhood.LocalExpC2Package I M p) :
    PartialDiffeomorph
      𝓘(ℝ, TangentSpace I p) I (TangentSpace I p) M 2 := by
  let tangentDiffeomorph :=
    (localExpC2TangentEquiv
      (I := I) (M := M) package).symm.toDiffeomorph
  let tangentPartial :
      PartialDiffeomorph
        𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, E)
        (TangentSpace I p) E 2 :=
    { toPartialEquiv := tangentDiffeomorph.toHomeomorph.toPartialEquiv
      open_source := isOpen_univ
      open_target := isOpen_univ
      contMDiffOn_toFun :=
        (localExpC2TangentEquiv
          (I := I) (M := M) package).symm.contDiff.contMDiff.contMDiffOn
      contMDiffOn_invFun :=
        (localExpC2TangentEquiv
          (I := I) (M := M) package).contDiff.contMDiff.contMDiffOn }
  let slice :=
    localExpC2Slice (I := I) (M := M) package
  let sliceDiffeomorph :
      PartialDiffeomorph 𝓘(ℝ, E) I E M 2 :=
    { toPartialEquiv := slice.toPartialEquiv
      open_source := slice.open_source
      open_target := slice.open_target
      contMDiffOn_toFun := by
        apply package.sliceEquiv_contMDiffOn_two.mono
        intro value hvalue
        change value ∈
          (localExpC2Slice (I := I) (M := M) package).source at hvalue
        rw [localExpC2Slice,
          OpenPartialHomeomorph.restrOpen_source] at hvalue
        exact hvalue.1
      contMDiffOn_invFun := by
        apply package.sliceEquiv_symm_contMDiffOn_two.mono
        intro value hvalue
        change value ∈
          (localExpC2Slice (I := I) (M := M) package).target at hvalue
        rw [localExpC2Slice,
          OpenPartialHomeomorph.restrOpen_toPartialEquiv,
          PartialEquiv.restr_target] at hvalue
        exact hvalue.1 }
  exact tangentPartial.trans sliceDiffeomorph

omit [CompleteSpace E] [T2Space M] [CompactSpace M] [Nonempty M]
  [IsRiemannianManifold I M] in
theorem localExpMapPartialDiffeomorph_toFun
    {p : M}
    (package : Submission.NormalNeighborhood.LocalExpC2Package I M p) :
    (localExpMapPartialDiffeomorph
      (I := I) (M := M) package :
        TangentSpace I p → M) =
      localExpMap (I := I) (M := M) package := by
  funext tangent
  rfl

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem expMap_isLocalDiffeomorphAt_zero (p : M) :
    IsLocalDiffeomorphAt
      𝓘(ℝ, TangentSpace I p) I 2
      (fun tangent : TangentSpace I p =>
        expMap (I := I) (M := M) p tangent) 0 := by
  let package :=
    Classical.choice
      (Submission.NormalNeighborhood.exp_local_equiv_two I M p)
  let localDiffeomorph :=
    localExpMapPartialDiffeomorph
      (I := I) (M := M) package
  refine ⟨localDiffeomorph, ?_, ?_⟩
  · change (0 : TangentSpace I p) ∈
      (localExpMap (I := I) (M := M) package).source
    exact zero_mem_localExpMap_source
      (I := I) (M := M) package
  · intro tangent htangent
    change expMap (I := I) (M := M) p tangent =
      localDiffeomorph tangent
    rw [show localDiffeomorph tangent =
      localExpMap (I := I) (M := M) package tangent by
        exact congr_fun
          (localExpMapPartialDiffeomorph_toFun
            (I := I) (M := M) package) tangent]
    exact (localExpMap_eq_expMap
      (I := I) (M := M) package htangent).symm

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem expMapTangentMap_injective_zero (p : M) :
    Function.Injective
      (expMapTangentMap (I := I) (M := M) p 0) := by
  have hlocal :=
    expMap_isLocalDiffeomorphAt_zero
      (I := I) (M := M) p
  change Function.Injective
    (mfderiv 𝓘(ℝ, TangentSpace I p) I
      (fun tangent : TangentSpace I p =>
        expMap (I := I) (M := M) p tangent) 0)
  rw [← hlocal.mfderivToContinuousLinearEquiv_coe (by norm_num)]
  exact (hlocal.mfderivToContinuousLinearEquiv (by norm_num)).injective

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem expMapTangentMap_injective_of_norm_lt_pi_div_two
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : M) (tangent : TangentSpace I p)
    (htangent : ‖tangent‖ < Real.pi / 2) :
    Function.Injective
      (expMapTangentMap (I := I) (M := M) p tangent) := by
  by_cases htangentZero : tangent = 0
  · subst tangent
    exact expMapTangentMap_injective_zero
      (I := I) (M := M) p
  · let radius := ‖tangent‖
    have hradiusPos : 0 < radius :=
      norm_pos_iff.mpr htangentZero
    let direction : TangentSpace I p := radius⁻¹ • tangent
    have hdirectionNorm : ‖direction‖ = 1 := by
      dsimp only [direction]
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hradiusPos)]
      exact inv_mul_cancel₀ hradiusPos.ne'
    have hscale : radius • direction = tangent := by
      dsimp only [direction]
      rw [smul_smul, mul_inv_cancel₀ hradiusPos.ne', one_smul]
    rw [← hscale]
    exact expMapTangentMap_injective_of_lt_pi_div_two
      (I := I) (M := M) cov htor hmet hpinch p direction
        hdirectionNorm radius hradiusPos htangent

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem contDiffAt_of_continuous_expMap_lift
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : M) (path : ℝ → M)
    (lift : ℝ → TangentSpace I p) (time : ℝ)
    (hpath : ContMDiffAt 𝓘(ℝ, ℝ) I 1 path time)
    (hliftContinuous : ContinuousAt lift time)
    (hliftNorm : ‖lift time‖ < Real.pi / 2)
    (hexp : ∀ᶠ current in 𝓝 time,
      expMap (I := I) (M := M) p (lift current) = path current) :
    ContDiffAt ℝ 1 lift time := by
  have hinjective :=
    expMapTangentMap_injective_of_norm_lt_pi_div_two
      (I := I) (M := M) cov htor hmet hpinch p
        (lift time) hliftNorm
  let localDiffeomorph :=
    expMap_isLocalDiffeomorphAt_of_tangentMap_injective
      (I := I) (M := M) p (lift time) hinjective
  have hliftTarget :
      ∀ᶠ current in 𝓝 time,
        lift current ∈ localDiffeomorph.localInverse.target :=
    hliftContinuous.preimage_mem_nhds
      (localDiffeomorph.localInverse.open_target.mem_nhds
        localDiffeomorph.localInverse_mem_target)
  have hliftEq :
      lift =ᶠ[𝓝 time]
        localDiffeomorph.localInverse ∘ path := by
    filter_upwards [hliftTarget, hexp] with current htarget hcurrent
    calc
      lift current =
          localDiffeomorph.localInverse
            (expMap (I := I) (M := M) p (lift current)) :=
        (localDiffeomorph.localInverse_left_inv htarget).symm
      _ = (localDiffeomorph.localInverse ∘ path) current := by
        rw [Function.comp_apply, hcurrent]
  have htimeExp :
      expMap (I := I) (M := M) p (lift time) = path time :=
    (show
      (fun current =>
        expMap (I := I) (M := M) p (lift current)) =ᶠ[𝓝 time]
          path from hexp).eq_of_nhds
  have hinverseSmooth :=
    localDiffeomorph.localInverse_contMDiffAt
  rw [htimeExp] at hinverseSmooth
  have hinversePath :
      ContMDiffAt 𝓘(ℝ, ℝ)
        𝓘(ℝ, TangentSpace I p) 1
        (localDiffeomorph.localInverse ∘ path) time :=
    hinverseSmooth.comp time hpath
  exact hinversePath.contDiffAt.congr_of_eventuallyEq hliftEq

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem contDiffWithinAt_of_continuous_expMap_lift
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : M) (path : ℝ → M)
    (lift : ℝ → TangentSpace I p) (set : Set ℝ) (time : ℝ)
    (htime : time ∈ set)
    (hpath : ContMDiffWithinAt 𝓘(ℝ, ℝ) I 1 path set time)
    (hliftContinuous : ContinuousWithinAt lift set time)
    (hliftNorm : ‖lift time‖ < Real.pi / 2)
    (hexp : (fun current =>
      expMap (I := I) (M := M) p (lift current)) =ᶠ[𝓝[set] time]
        path) :
    ContDiffWithinAt ℝ 1 lift set time := by
  have hinjective :=
    expMapTangentMap_injective_of_norm_lt_pi_div_two
      (I := I) (M := M) cov htor hmet hpinch p
        (lift time) hliftNorm
  let localDiffeomorph :=
    expMap_isLocalDiffeomorphAt_of_tangentMap_injective
      (I := I) (M := M) p (lift time) hinjective
  have hliftTarget :
      ∀ᶠ current in 𝓝[set] time,
        lift current ∈ localDiffeomorph.localInverse.target :=
    hliftContinuous.preimage_mem_nhdsWithin
      (localDiffeomorph.localInverse.open_target.mem_nhds
        localDiffeomorph.localInverse_mem_target)
  have hliftEq :
      lift =ᶠ[𝓝[set] time]
        localDiffeomorph.localInverse ∘ path := by
    filter_upwards [hliftTarget, hexp] with current htarget hcurrent
    calc
      lift current =
          localDiffeomorph.localInverse
            (expMap (I := I) (M := M) p (lift current)) :=
        (localDiffeomorph.localInverse_left_inv htarget).symm
      _ = (localDiffeomorph.localInverse ∘ path) current := by
        rw [Function.comp_apply, hcurrent]
  have htimeExp :
      expMap (I := I) (M := M) p (lift time) = path time :=
    hexp.eq_of_nhdsWithin htime
  have hinverseSmooth :=
    localDiffeomorph.localInverse_contMDiffAt
  rw [htimeExp] at hinverseSmooth
  have hinversePath :
      ContMDiffWithinAt 𝓘(ℝ, ℝ)
        𝓘(ℝ, TangentSpace I p) 1
        (localDiffeomorph.localInverse ∘ path) set time :=
    hinverseSmooth.contMDiffWithinAt.comp time hpath
      (fun _ _ => Set.mem_univ _)
  exact hinversePath.contDiffWithinAt.congr_of_eventuallyEq
    hliftEq (hliftEq.eq_of_nhdsWithin htime)

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem contDiffOn_of_continuous_expMap_lift
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : M) (path : ℝ → M)
    (lift : ℝ → TangentSpace I p) (set : Set ℝ)
    (hpath : ContMDiffOn 𝓘(ℝ, ℝ) I 1 path set)
    (hliftContinuous : ContinuousOn lift set)
    (hliftNorm : ∀ time ∈ set, ‖lift time‖ < Real.pi / 2)
    (hexp : Set.EqOn
      (fun current =>
        expMap (I := I) (M := M) p (lift current))
      path set) :
    ContDiffOn ℝ 1 lift set := by
  intro time htime
  apply contDiffWithinAt_of_continuous_expMap_lift
    (I := I) (M := M) cov htor hmet hpinch p path lift set time
      htime (hpath time htime) (hliftContinuous time htime)
      (hliftNorm time htime)
  filter_upwards [self_mem_nhdsWithin] with current hcurrent
  exact hexp hcurrent

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M]
  [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem curveVelocity_heq_of_eventuallyEq
    (firstCurve secondCurve : ℝ → M) (time : ℝ)
    (hcurves : firstCurve =ᶠ[𝓝 time] secondCurve) :
    HEq (curveVelocity (I := I) firstCurve time)
      (curveVelocity (I := I) secondCurve time) := by
  have hvalue : firstCurve time = secondCurve time :=
    hcurves.eq_of_nhds
  have hcoordinates :
      curveCoordinate (I := I) (secondCurve time) firstCurve =ᶠ[𝓝 time]
        curveCoordinate (I := I) (secondCurve time) secondCurve := by
    filter_upwards [hcurves] with current hcurrent
    simp only [curveCoordinate, hcurrent]
  unfold curveVelocity
  rw [hvalue, hcoordinates.deriv_eq]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M]
  [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem norm_curveVelocity_eq_of_eventuallyEq
    (firstCurve secondCurve : ℝ → M) (time : ℝ)
    (hcurves : firstCurve =ᶠ[𝓝 time] secondCurve) :
    ‖curveVelocity (I := I) firstCurve time‖ =
      ‖curveVelocity (I := I) secondCurve time‖ := by
  have hvalue : firstCurve time = secondCurve time :=
    hcurves.eq_of_nhds
  have hcoordinates :
      curveCoordinate (I := I) (secondCurve time) firstCurve =ᶠ[𝓝 time]
        curveCoordinate (I := I) (secondCurve time) secondCurve := by
    filter_upwards [hcurves] with current hcurrent
    simp only [curveCoordinate, hcurrent]
  unfold curveVelocity
  rw [hvalue, hcoordinates.deriv_eq]

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem hasDerivAt_norm_sq_of_expMap_lift
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (lift : ℝ → TangentSpace I p)
    (liftDerivative : TangentSpace I p) (time : ℝ)
    (hlift : HasDerivAt lift liftDerivative time) :
    HasDerivAt
      (fun current => ‖lift current‖ ^ 2)
      (2 * inner ℝ
        (expMapTangentMap (I := I) (M := M) p
          (lift time) liftDerivative)
        (curveVelocity (I := I)
          (geodesic (I := I) (M := M) p (lift time)) 1))
      time := by
  have hradialPairing :=
    inner_expMapTangentMap_curveVelocity
      (I := I) (M := M) cov htor hmet p (lift time) liftDerivative
  have hnormSq := hlift.norm_sq
  change HasDerivAt (fun current => ‖lift current‖ ^ 2) _ time
  convert hnormSq using 1
  exact congrArg (fun value : ℝ => 2 * value)
    (hradialPairing.trans
      (real_inner_comm (lift time) liftDerivative))

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem curveVelocity_expMap_lift
    (p : M) (lift : ℝ → TangentSpace I p) (time : ℝ)
    (hlift : ContDiffAt ℝ 1 lift time) :
    curveVelocity (I := I)
        (fun current =>
          expMap (I := I) (M := M) p (lift current)) time =
      expMapTangentMap (I := I) (M := M) p (lift time)
        (deriv lift time) := by
  let endpointCurve : ℝ → M := fun current =>
    expMap (I := I) (M := M) p (lift current)
  have hliftManifold :
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) 1 lift time :=
    hlift.contMDiffAt
  have hexponential :
      ContMDiffAt 𝓘(ℝ, TangentSpace I p) I 1
        (fun tangent : TangentSpace I p =>
          expMap (I := I) (M := M) p tangent)
        (lift time) :=
    (expMapFiber_contMDiff_two
      (I := I) (M := M) p).contMDiffAt.of_le (by norm_num)
  have hendpointCurve :
      ContMDiffAt 𝓘(ℝ, ℝ) I 1 endpointCurve time :=
    hexponential.comp time hliftManifold
  calc
    curveVelocity (I := I) endpointCurve time =
        mfderiv 𝓘(ℝ, ℝ) I endpointCurve time 1 :=
      (mfderiv_apply_one_eq_curveVelocity_of_contMDiffAt
        (I := I) endpointCurve time hendpointCurve).symm
    _ = expMapTangentMap (I := I) (M := M) p (lift time)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p)
          lift time 1) :=
      mfderiv_expMap_endpointSweep
        (I := I) (M := M) p lift time
          (hliftManifold.mdifferentiableAt (by norm_num))
    _ = expMapTangentMap (I := I) (M := M) p (lift time)
        (deriv lift time) := by
      rw [mfderiv_modelWithCornersSelf_apply_one]

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem abs_deriv_norm_lift_le_expMapTangentMap_norm
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (lift : ℝ → TangentSpace I p) (time : ℝ)
    (hlift : ContDiffAt ℝ 1 lift time)
    (hliftNe : lift time ≠ 0) :
    |deriv (fun current => ‖lift current‖) time| ≤
      ‖expMapTangentMap (I := I) (M := M) p
        (lift time) (deriv lift time)‖ := by
  let radius : ℝ → ℝ := fun current => ‖lift current‖
  let radialVelocity :=
    curveVelocity (I := I)
      (geodesic (I := I) (M := M) p (lift time)) 1
  have hliftHasDeriv :
      HasDerivAt lift (deriv lift time) time :=
    (hlift.differentiableAt (by norm_num)).hasDerivAt
  have hradiusDifferentiable : DifferentiableAt ℝ radius time := by
    exact (hlift.differentiableAt (by norm_num)).norm ℝ hliftNe
  have hradiusHasDeriv :
      HasDerivAt radius (deriv radius time) time :=
    hradiusDifferentiable.hasDerivAt
  have hproduct :
      HasDerivAt (fun current => radius current ^ 2)
        (2 * radius time * deriv radius time) time := by
    have hpow := hradiusHasDeriv.pow 2
    have hfunction :
        (fun current => radius current ^ 2) =ᶠ[𝓝 time]
          radius ^ (2 : ℕ) :=
      Filter.Eventually.of_forall fun current => by
        rw [Pi.pow_apply]
    have hpow' := hpow.congr_of_eventuallyEq hfunction
    exact hpow'.congr_deriv (by ring)
  have hgauss :=
    hasDerivAt_norm_sq_of_expMap_lift
      (I := I) (M := M) cov htor hmet p lift
        (deriv lift time) time hliftHasDeriv
  have hderivativeIdentity :
      2 * radius time * deriv radius time =
        2 * inner ℝ
          (expMapTangentMap (I := I) (M := M) p
            (lift time) (deriv lift time))
          radialVelocity := by
    exact hproduct.unique hgauss
  have hradiusPos : 0 < radius time := by
    exact norm_pos_iff.mpr hliftNe
  have hderivFormula :
      deriv radius time =
        inner ℝ
          (expMapTangentMap (I := I) (M := M) p
            (lift time) (deriv lift time))
          radialVelocity / radius time := by
    apply (eq_div_iff hradiusPos.ne').2
    nlinarith
  have hinnerBound :
      |inner ℝ
          (expMapTangentMap (I := I) (M := M) p
            (lift time) (deriv lift time))
          radialVelocity| ≤
        ‖expMapTangentMap (I := I) (M := M) p
          (lift time) (deriv lift time)‖ * ‖radialVelocity‖ :=
    abs_real_inner_le_norm _ _
  have hradialNorm : ‖radialVelocity‖ = radius time := by
    exact geodesic_curveVelocity_norm
      (I := I) (M := M) p (lift time) 1
  rw [hderivFormula, abs_div, abs_of_pos hradiusPos]
  calc
    |inner ℝ
        (expMapTangentMap (I := I) (M := M) p
          (lift time) (deriv lift time))
        radialVelocity| / radius time ≤
        (‖expMapTangentMap (I := I) (M := M) p
          (lift time) (deriv lift time)‖ * ‖radialVelocity‖) /
          radius time :=
      div_le_div_of_nonneg_right hinnerBound hradiusPos.le
    _ = ‖expMapTangentMap (I := I) (M := M) p
          (lift time) (deriv lift time)‖ := by
      rw [hradialNorm, mul_div_cancel_right₀ _ hradiusPos.ne']

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem abs_deriv_norm_lift_le_curveVelocity
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (lift : ℝ → TangentSpace I p) (time : ℝ)
    (hlift : ContDiffAt ℝ 1 lift time)
    (hliftNe : lift time ≠ 0) :
    |deriv (fun current => ‖lift current‖) time| ≤
      ‖curveVelocity (I := I)
        (fun current =>
          expMap (I := I) (M := M) p (lift current)) time‖ := by
  have hbound :=
    abs_deriv_norm_lift_le_expMapTangentMap_norm
      (I := I) (M := M) cov htor hmet p lift time hlift hliftNe
  rw [curveVelocity_expMap_lift
    (I := I) (M := M) p lift time hlift]
  exact hbound

noncomputable def regularizedLiftRadius
    (epsilon : ℝ) {p : M} (lift : ℝ → TangentSpace I p) (time : ℝ) : ℝ :=
  Real.sqrt (‖lift time‖ ^ 2 + epsilon ^ 2)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem regularizedLiftRadius_contDiffAt
    {p : M} (lift : ℝ → TangentSpace I p)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (time : ℝ)
    (hlift : ContDiffAt ℝ 1 lift time) :
    ContDiffAt ℝ 1
      (regularizedLiftRadius (I := I) epsilon lift) time := by
  have hinside :
      ContDiffAt ℝ 1
        (fun current => ‖lift current‖ ^ 2 + epsilon ^ 2) time :=
    (hlift.norm_sq ℝ).add contDiffAt_const
  apply hinside.sqrt
  positivity

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem abs_deriv_regularizedLiftRadius_le_expMapTangentMap_norm
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (lift : ℝ → TangentSpace I p)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (time : ℝ)
    (hlift : ContDiffAt ℝ 1 lift time) :
    |deriv (regularizedLiftRadius (I := I) epsilon lift) time| ≤
      ‖expMapTangentMap (I := I) (M := M) p
        (lift time) (deriv lift time)‖ := by
  let radialVelocity :=
    curveVelocity (I := I)
      (geodesic (I := I) (M := M) p (lift time)) 1
  let inside : ℝ :=
    ‖lift time‖ ^ 2 + epsilon ^ 2
  let smoothed : ℝ := Real.sqrt inside
  have hliftHasDeriv :
      HasDerivAt lift (deriv lift time) time :=
    (hlift.differentiableAt (by norm_num)).hasDerivAt
  have hgauss :=
    hasDerivAt_norm_sq_of_expMap_lift
      (I := I) (M := M) cov htor hmet p lift
        (deriv lift time) time hliftHasDeriv
  have hinsidePos : 0 < inside := by
    dsimp only [inside]
    positivity
  have hsmoothedPos : 0 < smoothed :=
    Real.sqrt_pos.2 hinsidePos
  have hregularized :
      HasDerivAt (regularizedLiftRadius (I := I) epsilon lift)
        ((2 * inner ℝ
          (expMapTangentMap (I := I) (M := M) p
            (lift time) (deriv lift time))
          radialVelocity) / (2 * smoothed)) time := by
    have hinsideHas :=
      hgauss.add_const (epsilon ^ 2)
    have hsqrt := hinsideHas.sqrt hinsidePos.ne'
    change HasDerivAt
      (fun current => Real.sqrt (‖lift current‖ ^ 2 + epsilon ^ 2))
      ((2 * inner ℝ
        (expMapTangentMap (I := I) (M := M) p
          (lift time) (deriv lift time))
        (curveVelocity (I := I)
          (geodesic (I := I) (M := M) p (lift time)) 1)) /
        (2 * Real.sqrt (‖lift time‖ ^ 2 + epsilon ^ 2))) time
    exact hsqrt
  have hderiv :
      deriv (regularizedLiftRadius (I := I) epsilon lift) time =
        inner ℝ
          (expMapTangentMap (I := I) (M := M) p
            (lift time) (deriv lift time))
          radialVelocity / smoothed := by
    rw [hregularized.deriv]
    field_simp [hsmoothedPos.ne']
  have hinnerBound :
      |inner ℝ
          (expMapTangentMap (I := I) (M := M) p
            (lift time) (deriv lift time))
          radialVelocity| ≤
        ‖expMapTangentMap (I := I) (M := M) p
          (lift time) (deriv lift time)‖ * ‖radialVelocity‖ :=
    abs_real_inner_le_norm _ _
  have hradialNorm : ‖radialVelocity‖ = ‖lift time‖ := by
    exact geodesic_curveVelocity_norm
      (I := I) (M := M) p (lift time) 1
  have hnormLe : ‖lift time‖ ≤ smoothed := by
    rw [Real.le_sqrt (norm_nonneg _) hinsidePos.le]
    dsimp only [inside]
    nlinarith [sq_nonneg epsilon]
  rw [hderiv, abs_div, abs_of_pos hsmoothedPos]
  calc
    |inner ℝ
        (expMapTangentMap (I := I) (M := M) p
          (lift time) (deriv lift time))
        radialVelocity| / smoothed ≤
        (‖expMapTangentMap (I := I) (M := M) p
          (lift time) (deriv lift time)‖ * ‖radialVelocity‖) /
          smoothed :=
      div_le_div_of_nonneg_right hinnerBound hsmoothedPos.le
    _ = (‖expMapTangentMap (I := I) (M := M) p
          (lift time) (deriv lift time)‖ * ‖lift time‖) /
          smoothed := by
      rw [hradialNorm]
    _ ≤ (‖expMapTangentMap (I := I) (M := M) p
          (lift time) (deriv lift time)‖ * smoothed) /
          smoothed := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnormLe (norm_nonneg _))
        hsmoothedPos.le
    _ = ‖expMapTangentMap (I := I) (M := M) p
          (lift time) (deriv lift time)‖ := by
      rw [mul_div_cancel_right₀ _ hsmoothedPos.ne']

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem abs_deriv_regularizedLiftRadius_le_curveVelocity
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (lift : ℝ → TangentSpace I p)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (time : ℝ)
    (hlift : ContDiffAt ℝ 1 lift time) :
    |deriv (regularizedLiftRadius (I := I) epsilon lift) time| ≤
      ‖curveVelocity (I := I)
        (fun current =>
          expMap (I := I) (M := M) p (lift current)) time‖ := by
  have hbound :=
    abs_deriv_regularizedLiftRadius_le_expMapTangentMap_norm
      (I := I) (M := M) cov htor hmet p lift
        epsilon hepsilon time hlift
  rw [curveVelocity_expMap_lift
    (I := I) (M := M) p lift time hlift]
  exact hbound

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem regularizedLiftRadius_sub_le_integral_curveVelocity
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (lift : ℝ → TangentSpace I p)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    {first last : ℝ} (hfirstLast : first ≤ last)
    (hlift : ContDiffOn ℝ 1 lift (Icc first last))
    (hspeedIntegrable : IntervalIntegrable
      (fun time => ‖curveVelocity (I := I)
        (fun current =>
          expMap (I := I) (M := M) p (lift current)) time‖)
      MeasureTheory.volume first last) :
    regularizedLiftRadius (I := I) epsilon lift last -
        regularizedLiftRadius (I := I) epsilon lift first ≤
      ∫ time in first..last,
        ‖curveVelocity (I := I)
          (fun current =>
            expMap (I := I) (M := M) p (lift current)) time‖ := by
  let radius := regularizedLiftRadius (I := I) epsilon lift
  let speed : ℝ → ℝ := fun time =>
    ‖curveVelocity (I := I)
      (fun current =>
        expMap (I := I) (M := M) p (lift current)) time‖
  have hradiusContinuous : ContinuousOn radius (Icc first last) := by
    dsimp only [radius, regularizedLiftRadius]
    exact Real.continuous_sqrt.comp_continuousOn
      (((hlift.continuousOn.norm).pow 2).add continuousOn_const)
  have hradiusDifferentiable :
      DifferentiableOn ℝ radius (Ioo first last) := by
    intro time htime
    have hliftAt : ContDiffAt ℝ 1 lift time :=
      hlift.contDiffAt
        (Filter.mem_of_superset
          (Ioo_mem_nhds htime.1 htime.2) Ioo_subset_Icc_self)
    exact (regularizedLiftRadius_contDiffAt
      lift epsilon hepsilon time hliftAt).differentiableAt
          (by norm_num) |>.differentiableWithinAt
  have hderivBound :
      ∀ᵐ time, time ∈ Ioo first last →
        ‖deriv radius time‖ ≤ speed time := by
    filter_upwards [] with time htime
    have hliftAt : ContDiffAt ℝ 1 lift time :=
      hlift.contDiffAt
        (Filter.mem_of_superset
          (Ioo_mem_nhds htime.1 htime.2) Ioo_subset_Icc_self)
    simpa only [Real.norm_eq_abs, radius, speed] using
      abs_deriv_regularizedLiftRadius_le_curveVelocity
        (I := I) (M := M) cov htor hmet p lift
          epsilon hepsilon time
          hliftAt
  have hdisplacement :=
    norm_sub_le_integral_of_norm_deriv_le_of_le
      hfirstLast hradiusContinuous hradiusDifferentiable
        hderivBound hspeedIntegrable
  exact (le_abs_self
    (radius last - radius first)).trans
      (by simpa only [Real.norm_eq_abs, radius, speed] using hdisplacement)

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem norm_lift_last_le_norm_first_add_integral_curveVelocity
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (lift : ℝ → TangentSpace I p)
    {first last : ℝ} (hfirstLast : first ≤ last)
    (hlift : ContDiffOn ℝ 1 lift (Icc first last))
    (hspeedIntegrable : IntervalIntegrable
      (fun time => ‖curveVelocity (I := I)
        (fun current =>
          expMap (I := I) (M := M) p (lift current)) time‖)
      MeasureTheory.volume first last) :
    ‖lift last‖ ≤ ‖lift first‖ +
      ∫ time in first..last,
        ‖curveVelocity (I := I)
          (fun current =>
            expMap (I := I) (M := M) p (lift current)) time‖ := by
  apply le_of_forall_pos_le_add
  intro epsilon hepsilon
  have hregularized :=
    regularizedLiftRadius_sub_le_integral_curveVelocity
      (I := I) (M := M) cov htor hmet p lift
        epsilon hepsilon hfirstLast hlift hspeedIntegrable
  have hlastLe :
      ‖lift last‖ ≤
        regularizedLiftRadius (I := I) epsilon lift last := by
    rw [regularizedLiftRadius,
      Real.le_sqrt (norm_nonneg _)]
    · nlinarith [sq_nonneg epsilon]
    · positivity
  have hfirstLe :
      regularizedLiftRadius (I := I) epsilon lift first ≤
        ‖lift first‖ + epsilon := by
    rw [regularizedLiftRadius, Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [norm_nonneg (lift first), sq_nonneg (‖lift first‖ - epsilon)]
  linarith

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem norm_lift_last_le_integral_curveVelocity
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (p : M) (lift : ℝ → TangentSpace I p)
    {first last : ℝ} (hfirstLast : first ≤ last)
    (hlift : ContDiffOn ℝ 1 lift (Icc first last))
    (hliftFirst : lift first = 0)
    (hspeedIntegrable : IntervalIntegrable
      (fun time => ‖curveVelocity (I := I)
        (fun current =>
          expMap (I := I) (M := M) p (lift current)) time‖)
      MeasureTheory.volume first last) :
    ‖lift last‖ ≤
      ∫ time in first..last,
        ‖curveVelocity (I := I)
          (fun current =>
            expMap (I := I) (M := M) p (lift current)) time‖ := by
  apply le_of_forall_pos_le_add
  intro epsilon hepsilon
  have hregularized :=
    regularizedLiftRadius_sub_le_integral_curveVelocity
      (I := I) (M := M) cov htor hmet p lift
        epsilon hepsilon hfirstLast hlift hspeedIntegrable
  have hlastLe :
      ‖lift last‖ ≤
        regularizedLiftRadius (I := I) epsilon lift last := by
    rw [regularizedLiftRadius,
      Real.le_sqrt (norm_nonneg _)]
    · nlinarith [sq_nonneg epsilon]
    · positivity
  have hfirstValue :
      regularizedLiftRadius (I := I) epsilon lift first = epsilon := by
    rw [regularizedLiftRadius, hliftFirst, norm_zero, zero_pow (by norm_num),
      zero_add, Real.sqrt_sq hepsilon.le]
  rw [hfirstValue] at hregularized
  linarith

structure ContinuousShortExpMapPathLift
    (p : M) (first last : ℝ) (path : ℝ → M) where
  lift : ℝ → TangentSpace I p
  continuousOn : ContinuousOn lift (Icc first last)
  first_eq_zero : lift first = 0
  expMap_eq : Set.EqOn
    (fun time => expMap (I := I) (M := M) p (lift time))
    path (Icc first last)
  norm_lt_pi_div_two :
    ∀ time ∈ Icc first last, ‖lift time‖ < Real.pi / 2

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem ContinuousShortExpMapPathLift.contDiffOn
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {p : M} {first last : ℝ} {path : ℝ → M}
    (lift : ContinuousShortExpMapPathLift
      (I := I) (M := M) p first last path)
    (hpath : ContMDiffOn 𝓘(ℝ, ℝ) I 1 path (Icc first last)) :
    ContDiffOn ℝ 1 lift.lift (Icc first last) :=
  contDiffOn_of_continuous_expMap_lift
    (I := I) (M := M) cov htor hmet hpinch
      p path lift.lift (Icc first last) hpath lift.continuousOn
      lift.norm_lt_pi_div_two lift.expMap_eq

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem ContinuousShortExpMapPathLift.speedNorm_eqOn_uIoo
    {p : M} {first last : ℝ} {path : ℝ → M}
    (lift : ContinuousShortExpMapPathLift
      (I := I) (M := M) p first last path)
    (hfirstLast : first ≤ last) :
    Set.EqOn
      (fun time => ‖curveVelocity (I := I)
        (fun current =>
          expMap (I := I) (M := M) p (lift.lift current)) time‖)
      (fun time => ‖curveVelocity (I := I) path time‖)
      (uIoo first last) := by
  rw [uIoo_of_le hfirstLast]
  intro time htime
  have hcurves :
      (fun current =>
        expMap (I := I) (M := M) p (lift.lift current)) =ᶠ[𝓝 time]
      path :=
    Filter.eventuallyEq_of_mem
      (Icc_mem_nhds htime.1 htime.2)
      lift.expMap_eq
  exact norm_curveVelocity_eq_of_eventuallyEq
    _ path time hcurves

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem ContinuousShortExpMapPathLift.norm_last_le_integral_pathVelocity
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {p : M} {first last : ℝ} {path : ℝ → M}
    (lift : ContinuousShortExpMapPathLift
      (I := I) (M := M) p first last path)
    (hfirstLast : first ≤ last)
    (hpath : ContMDiffOn 𝓘(ℝ, ℝ) I 1 path (Icc first last))
    (hpathSpeedIntegrable : IntervalIntegrable
      (fun time => ‖curveVelocity (I := I) path time‖)
      MeasureTheory.volume first last) :
    ‖lift.lift last‖ ≤
      ∫ time in first..last,
        ‖curveVelocity (I := I) path time‖ := by
  let liftedCurve : ℝ → M := fun time =>
    expMap (I := I) (M := M) p (lift.lift time)
  have hspeedEq :
      Set.EqOn
        (fun time => ‖curveVelocity (I := I) liftedCurve time‖)
        (fun time => ‖curveVelocity (I := I) path time‖)
        (uIoo first last) := by
    rw [uIoo_of_le hfirstLast]
    intro time htime
    have hcurves : liftedCurve =ᶠ[𝓝 time] path :=
      Filter.eventuallyEq_of_mem
        (Icc_mem_nhds htime.1 htime.2)
        lift.expMap_eq
    exact norm_curveVelocity_eq_of_eventuallyEq
      liftedCurve path time hcurves
  have hliftedSpeedIntegrable : IntervalIntegrable
      (fun time => ‖curveVelocity (I := I) liftedCurve time‖)
      MeasureTheory.volume first last :=
    hpathSpeedIntegrable.congr_uIoo hspeedEq.symm
  have hintegral :
      (∫ time in first..last,
        ‖curveVelocity (I := I) liftedCurve time‖) =
      ∫ time in first..last,
        ‖curveVelocity (I := I) path time‖ := by
    have hspeedIoo :
        Set.EqOn
          (fun time => ‖curveVelocity (I := I) liftedCurve time‖)
          (fun time => ‖curveVelocity (I := I) path time‖)
          (Ioo first last) := by
      simpa only [uIoo_of_le hfirstLast] using hspeedEq
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hfirstLast,
      ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    exact MeasureTheory.ae_restrict_of_forall_mem
      measurableSet_Ioo hspeedIoo
  have hbound :=
    norm_lift_last_le_integral_curveVelocity
      (I := I) (M := M) cov htor hmet p lift.lift
        hfirstLast
        (lift.contDiffOn
          (I := I) (M := M) cov htor hmet hpinch hpath)
        lift.first_eq_zero hliftedSpeedIntegrable
  simpa only [liftedCurve, hintegral] using hbound

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem ContinuousShortExpMapPathLift.norm_last_le_total_pathVelocity
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {p : M} {last : ℝ} {path : ℝ → M}
    (lift : ContinuousShortExpMapPathLift
      (I := I) (M := M) p 0 last path)
    (hlast : last ∈ Icc (0 : ℝ) 1)
    (hpath : ContMDiffOn 𝓘(ℝ, ℝ) I 1 path (Icc (0 : ℝ) 1))
    (hpathSpeedIntegrable : IntervalIntegrable
      (fun time => ‖curveVelocity (I := I) path time‖)
      MeasureTheory.volume 0 1) :
    ‖lift.lift last‖ ≤
      ∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I) path time‖ := by
  have hpathLast :
      ContMDiffOn 𝓘(ℝ, ℝ) I 1 path (Icc (0 : ℝ) last) :=
    hpath.mono (Icc_subset_Icc_right hlast.2)
  have hspeedLast : IntervalIntegrable
      (fun time => ‖curveVelocity (I := I) path time‖)
      MeasureTheory.volume 0 last := by
    apply hpathSpeedIntegrable.mono_set
    rw [uIcc_of_le hlast.1, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc_right hlast.2
  have hprefix :=
    lift.norm_last_le_integral_pathVelocity
      (I := I) (M := M) cov htor hmet hpinch
        hlast.1 hpathLast hspeedLast
  have hintegral :
      (∫ time in (0 : ℝ)..last,
        ‖curveVelocity (I := I) path time‖) ≤
      ∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I) path time‖ := by
    apply intervalIntegral.integral_mono_interval
      (c := 0) (d := 1)
      le_rfl hlast.1 hlast.2
    · exact Filter.Eventually.of_forall fun time =>
        norm_nonneg (curveVelocity (I := I) path time)
    · exact hpathSpeedIntegrable
  exact hprefix.trans hintegral

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M]
  [CompactSpace M] [Nonempty M] [IsManifold I ∞ M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def ContinuousShortExpMapPathLift.extendRight
    {p : M} {first cut next : ℝ} {path : ℝ → M}
    (lift : ContinuousShortExpMapPathLift
      (I := I) (M := M) p first cut path)
    (hfirstCut : first ≤ cut)
    (hpathContinuous : ContinuousOn path (Icc first next))
    (chart : OpenPartialHomeomorph (TangentSpace I p) M)
    (hchartSource : chart.source ⊆
      Metric.ball (0 : TangentSpace I p) (Real.pi / 2))
    (hchartEq : Set.EqOn chart
      (fun tangent =>
        expMap (I := I) (M := M) p tangent)
      chart.source)
    (hcutSource : lift.lift cut ∈ chart.source)
    (hpathTarget : MapsTo path (Icc cut next) chart.target) :
    ContinuousShortExpMapPathLift
      (I := I) (M := M) p first next path where
  lift := fun time =>
    if time ≤ cut then lift.lift time else chart.symm (path time)
  continuousOn := by
    have hboundary :
        chart.symm (path cut) = lift.lift cut := by
      have hcutInterval : cut ∈ Icc first cut :=
        ⟨hfirstCut, le_rfl⟩
      calc
        chart.symm (path cut) =
            chart.symm
              (expMap (I := I) (M := M) p (lift.lift cut)) := by
          exact congrArg chart.symm
            (lift.expMap_eq hcutInterval).symm
        _ = chart.symm (chart (lift.lift cut)) := by
          exact congrArg chart.symm
            (hchartEq hcutSource).symm
        _ = lift.lift cut := chart.left_inv hcutSource
    apply ContinuousOn.if
    · intro time htime
      have htimeEq : time = cut := by
        exact Set.mem_singleton_iff.mp
          (frontier_Iic_subset cut htime.2)
      subst time
      exact hboundary.symm
    · apply lift.continuousOn.mono
      intro time htime
      change time ∈ Icc first next ∩ closure (Iic cut) at htime
      rw [closure_Iic] at htime
      exact ⟨htime.1.1, htime.2⟩
    · apply chart.continuousOn_symm.comp
        (hpathContinuous.mono ?_) ?_
      · intro time htime
        rw [show {value : ℝ | ¬value ≤ cut} = Ioi cut by ext; simp,
          closure_Ioi] at htime
        exact htime.1
      · intro time htime
        rw [show {value : ℝ | ¬value ≤ cut} = Ioi cut by ext; simp,
          closure_Ioi] at htime
        exact hpathTarget ⟨htime.2, htime.1.2⟩
  first_eq_zero := by
    simp only [if_pos hfirstCut, lift.first_eq_zero]
  expMap_eq := by
    intro time htime
    by_cases htimeCut : time ≤ cut
    · simp only [htimeCut, if_true]
      exact lift.expMap_eq ⟨htime.1, htimeCut⟩
    · simp only [htimeCut, if_false]
      have htarget :=
        hpathTarget ⟨le_of_not_ge htimeCut, htime.2⟩
      have hsource := chart.map_target htarget
      calc
        expMap (I := I) (M := M) p (chart.symm (path time)) =
            chart (chart.symm (path time)) :=
          (hchartEq hsource).symm
        _ = path time := chart.right_inv htarget
  norm_lt_pi_div_two := by
    intro time htime
    by_cases htimeCut : time ≤ cut
    · simp only [htimeCut, if_true]
      exact lift.norm_lt_pi_div_two time ⟨htime.1, htimeCut⟩
    · simp only [htimeCut, if_false]
      have hsource :=
        chart.map_target
          (hpathTarget ⟨le_of_not_ge htimeCut, htime.2⟩)
      simpa only [Metric.mem_ball, dist_zero_right] using
        hchartSource hsource

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem ContinuousShortExpMapPathLift.exists_extendRight
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {p : M} {first cut last : ℝ} {path : ℝ → M}
    (lift : ContinuousShortExpMapPathLift
      (I := I) (M := M) p first cut path)
    (hfirstCut : first ≤ cut) (hcutLast : cut < last)
    (hpathContinuous : ContinuousOn path (Icc first last)) :
    ∃ next, cut < next ∧ next < last ∧
      Nonempty (ContinuousShortExpMapPathLift
        (I := I) (M := M) p first next path) := by
  have hcutInterval : cut ∈ Icc first last :=
    ⟨hfirstCut, hcutLast.le⟩
  have hcutBall :
      lift.lift cut ∈
        Metric.ball (0 : TangentSpace I p) (Real.pi / 2) := by
    simpa only [Metric.mem_ball, dist_zero_right] using
      lift.norm_lt_pi_div_two cut ⟨hfirstCut, le_rfl⟩
  have hlocal :=
    expMap_isLocalHomeomorphOn_ball_pi_div_two
      (I := I) (M := M) cov htor hmet hpinch p
  obtain ⟨chart, hcutSource, hchartEq⟩ :=
    hlocal (lift.lift cut) hcutBall
  let radialBall :=
    Metric.ball (0 : TangentSpace I p) (Real.pi / 2)
  let restrictedChart :=
    chart.restrOpen radialBall Metric.isOpen_ball
  have hcutRestricted :
      lift.lift cut ∈ restrictedChart.source := by
    change lift.lift cut ∈ chart.source ∩ radialBall
    exact ⟨hcutSource, hcutBall⟩
  have htargetCut :
      path cut ∈ restrictedChart.target := by
    have himage :=
      restrictedChart.map_source hcutRestricted
    have hpathCut :
        path cut =
          expMap (I := I) (M := M) p (lift.lift cut) :=
      (lift.expMap_eq ⟨hfirstCut, le_rfl⟩).symm
    have hchartCut :
        chart (lift.lift cut) =
          expMap (I := I) (M := M) p (lift.lift cut) :=
      (congr_fun hchartEq (lift.lift cut)).symm
    change restrictedChart (lift.lift cut) ∈ restrictedChart.target at himage
    rw [show restrictedChart (lift.lift cut) =
      chart (lift.lift cut) by rfl, hchartCut, ← hpathCut] at himage
    exact himage
  have htargetPreimage :
      path ⁻¹' restrictedChart.target ∈ 𝓝[Icc first last] cut :=
    (hpathContinuous cut hcutInterval).preimage_mem_nhdsWithin
      (restrictedChart.open_target.mem_nhds htargetCut)
  obtain ⟨neighborhood, hneighborhood, hneighborhoodSubset⟩ :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mp htargetPreimage
  obtain ⟨epsilon, hepsilon, hballSubset⟩ :=
    Metric.mem_nhds_iff.mp hneighborhood
  let delta := min (epsilon / 2) ((last - cut) / 2)
  have hdelta : 0 < delta := by
    rw [lt_min_iff]
    constructor <;> linarith
  let next := cut + delta
  have hcutNext : cut < next := by
    dsimp only [next]
    linarith
  have hnextLast : next < last := by
    have hdeltaLe : delta ≤ (last - cut) / 2 :=
      min_le_right _ _
    dsimp only [next]
    linarith
  have hpathTarget :
      MapsTo path (Icc cut next) restrictedChart.target := by
    intro time htime
    apply hneighborhoodSubset
    constructor
    · apply hballSubset
      have hdeltaLe : delta ≤ epsilon / 2 :=
        min_le_left _ _
      have htimeSub : time - cut ≤ delta := by
        dsimp only [next] at htime
        apply sub_le_iff_le_add.mpr
        simpa only [add_comm] using htime.2
      have htimeDist : dist time cut = time - cut := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htime.1)]
      rw [Metric.mem_ball, htimeDist]
      exact htimeSub.trans_lt (by linarith)
    · exact ⟨hfirstCut.trans htime.1,
        htime.2.trans hnextLast.le⟩
  have hpathNext :
      ContinuousOn path (Icc first next) :=
    hpathContinuous.mono (Icc_subset_Icc_right hnextLast.le)
  have hrestrictedSource :
      restrictedChart.source ⊆ radialBall := by
    intro tangent htangent
    change tangent ∈ chart.source ∩ radialBall at htangent
    exact htangent.2
  have hrestrictedEq :
      Set.EqOn restrictedChart
        (fun tangent =>
          expMap (I := I) (M := M) p tangent)
        restrictedChart.source := by
    intro tangent _
    change chart tangent =
      expMap (I := I) (M := M) p tangent
    exact (congr_fun hchartEq tangent).symm
  refine ⟨next, hcutNext, hnextLast, ?_⟩
  exact ⟨lift.extendRight hfirstCut hpathNext
    restrictedChart hrestrictedSource hrestrictedEq
      hcutRestricted hpathTarget⟩

noncomputable def shortLiftReachable
    (p : M) (path : ℝ → M) : Set ℝ :=
  {time | time ∈ Icc (0 : ℝ) 1 ∧
    Nonempty (ContinuousShortExpMapPathLift
      (I := I) (M := M) p 0 time path)}

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M]
  [CompactSpace M] [Nonempty M] [IsManifold I ∞ M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def initialContinuousShortExpMapPathLift
    (p : M) (path : ℝ → M) (hpathZero : path 0 = p) :
    ContinuousShortExpMapPathLift
      (I := I) (M := M) p 0 0 path where
  lift := fun _ => 0
  continuousOn := continuous_const.continuousOn
  first_eq_zero := rfl
  expMap_eq := by
    intro time htime
    have htimeZero : time = 0 := by
      exact le_antisymm htime.2 htime.1
    subst time
    rw [expMap_zero, hpathZero]
  norm_lt_pi_div_two := by
    intro time _
    simp only [norm_zero]
    positivity

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem zero_mem_shortLiftReachable
    (p : M) (path : ℝ → M) (hpathZero : path 0 = p) :
    0 ∈ shortLiftReachable (I := I) (M := M) p path :=
  ⟨⟨le_rfl, by norm_num⟩,
    ⟨initialContinuousShortExpMapPathLift
      (I := I) (M := M) p path hpathZero⟩⟩

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem exists_reachable_endpoint_limit
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : M) (path : ℝ → M)
    (hpath : ContMDiffOn 𝓘(ℝ, ℝ) I 1 path (Icc (0 : ℝ) 1))
    (hpathSpeedIntegrable : IntervalIntegrable
      (fun time => ‖curveVelocity (I := I) path time‖)
      MeasureTheory.volume 0 1)
    (times : ℕ → ℝ)
    (htimes : ∀ index,
      times index ∈ shortLiftReachable (I := I) (M := M) p path) :
    ∃ lifts : ∀ index,
        ContinuousShortExpMapPathLift
          (I := I) (M := M) p 0 (times index) path,
      ∃ endpoint ∈ Metric.closedBall
          (0 : TangentSpace I p)
          (∫ time in (0 : ℝ)..1,
            ‖curveVelocity (I := I) path time‖),
        ∃ subsequence : ℕ → ℕ,
          StrictMono subsequence ∧
            Tendsto
              (fun index =>
                (lifts (subsequence index)).lift
                  (times (subsequence index)))
              atTop (𝓝 endpoint) := by
  let lifts : ∀ index,
      ContinuousShortExpMapPathLift
        (I := I) (M := M) p 0 (times index) path :=
    fun index => Classical.choice (htimes index).2
  let endpoints : ℕ → TangentSpace I p := fun index =>
    (lifts index).lift (times index)
  have hendpoints : ∀ index,
      endpoints index ∈ Metric.closedBall
        (0 : TangentSpace I p)
        (∫ time in (0 : ℝ)..1,
          ‖curveVelocity (I := I) path time‖) := by
    intro index
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (lifts index).norm_last_le_total_pathVelocity
      (I := I) (M := M) cov htor hmet hpinch
        (htimes index).1 hpath hpathSpeedIntegrable
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    FiniteDimensional.of_injective
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).toLinearMap
      (Submission.GeodesicODE.tangentToModelLinearEquiv I p).injective
  letI : ProperSpace (TangentSpace I p) :=
    FiniteDimensional.proper ℝ _
  obtain ⟨endpoint, hendpoint, subsequence,
      hsubsequence, htendsto⟩ :=
    (ProperSpace.isCompact_closedBall
      (0 : TangentSpace I p)
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I) path time‖)).tendsto_subseq
      hendpoints
  refine ⟨lifts, endpoint, hendpoint, subsequence,
    hsubsequence, ?_⟩
  exact htendsto

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem exists_continuousShortExpMapPathLift_of_reachable_tendsto
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : M) (path : ℝ → M)
    (hpath : ContMDiff 𝓘(ℝ, ℝ) I 1 path)
    (hpathSpeedIntegrable : IntervalIntegrable
      (fun time => ‖curveVelocity (I := I) path time‖)
      MeasureTheory.volume 0 1)
    (htotal :
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I) path time‖) < Real.pi / 2)
    (times : ℕ → ℝ) (limit : ℝ)
    (htimes : ∀ index,
      times index ∈ shortLiftReachable (I := I) (M := M) p path)
    (htimesLe : ∀ index, times index ≤ limit)
    (htimesTendsto : Tendsto times atTop (𝓝 limit))
    (hlimit : limit ∈ Icc (0 : ℝ) 1) :
    Nonempty (ContinuousShortExpMapPathLift
      (I := I) (M := M) p 0 limit path) := by
  obtain ⟨lifts, endpoint, hendpoint, subsequence,
      hsubsequence, hendpointTendsto⟩ :=
    exists_reachable_endpoint_limit
      (I := I) (M := M) cov htor hmet hpinch p path
        hpath.contMDiffOn hpathSpeedIntegrable times htimes
  let endpointValues : ℕ → TangentSpace I p := fun index =>
    (lifts (subsequence index)).lift
      (times (subsequence index))
  have hsubsequenceTendsto :
      Tendsto (fun index => times (subsequence index))
        atTop (𝓝 limit) :=
    htimesTendsto.comp hsubsequence.tendsto_atTop
  have hexpTendsto :
      Tendsto
        (fun index =>
          expMap (I := I) (M := M) p (endpointValues index))
        atTop
        (𝓝 (expMap (I := I) (M := M) p endpoint)) :=
    ((expMapFiber_contMDiff_two
      (I := I) (M := M) p).continuous.tendsto endpoint).comp
        hendpointTendsto
  have hpathTendsto :
      Tendsto
        (fun index => path (times (subsequence index)))
        atTop (𝓝 (path limit)) :=
    (hpath.continuous.tendsto limit).comp hsubsequenceTendsto
  have hsequenceEq :
      (fun index =>
        expMap (I := I) (M := M) p (endpointValues index)) =
      fun index => path (times (subsequence index)) := by
    funext index
    exact (lifts (subsequence index)).expMap_eq
      ⟨(htimes (subsequence index)).1.1, le_rfl⟩
  rw [hsequenceEq] at hexpTendsto
  have hendpointExp :
      expMap (I := I) (M := M) p endpoint = path limit :=
    tendsto_nhds_unique hexpTendsto hpathTendsto
  have hendpointNorm :
      ‖endpoint‖ ≤
        ∫ time in (0 : ℝ)..1,
          ‖curveVelocity (I := I) path time‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hendpoint
  have hendpointBall :
      endpoint ∈
        Metric.ball (0 : TangentSpace I p) (Real.pi / 2) := by
    simpa only [Metric.mem_ball, dist_zero_right] using
      hendpointNorm.trans_lt htotal
  have hlocal :=
    expMap_isLocalHomeomorphOn_ball_pi_div_two
      (I := I) (M := M) cov htor hmet hpinch p
  obtain ⟨chart, hendpointSource, hchartEq⟩ :=
    hlocal endpoint hendpointBall
  let radialBall :=
    Metric.ball (0 : TangentSpace I p) (Real.pi / 2)
  let restrictedChart :=
    chart.restrOpen radialBall Metric.isOpen_ball
  have hendpointRestricted :
      endpoint ∈ restrictedChart.source := by
    change endpoint ∈ chart.source ∩ radialBall
    exact ⟨hendpointSource, hendpointBall⟩
  have htargetLimit :
      path limit ∈ restrictedChart.target := by
    have himage :=
      restrictedChart.map_source hendpointRestricted
    change restrictedChart endpoint ∈ restrictedChart.target at himage
    have hchartEndpoint :
        restrictedChart endpoint =
          expMap (I := I) (M := M) p endpoint := by
      change chart endpoint =
        expMap (I := I) (M := M) p endpoint
      exact (congr_fun hchartEq endpoint).symm
    rwa [hchartEndpoint, hendpointExp] at himage
  have hpathTargetNhds :
      path ⁻¹' restrictedChart.target ∈ 𝓝 limit :=
    hpath.continuous.continuousAt.preimage_mem_nhds
      (restrictedChart.open_target.mem_nhds htargetLimit)
  obtain ⟨epsilon, hepsilon, hballSubset⟩ :=
    Metric.mem_nhds_iff.mp hpathTargetNhds
  have heventuallySource :
      ∀ᶠ index in atTop,
        endpointValues index ∈ restrictedChart.source :=
    hendpointTendsto
      (restrictedChart.open_source.mem_nhds hendpointRestricted)
  have heventuallyTime :
      ∀ᶠ index in atTop,
        times (subsequence index) ∈ Metric.ball limit epsilon :=
    hsubsequenceTendsto
      (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self hepsilon))
  obtain ⟨index, hindexSource, hindexTime⟩ :=
    (heventuallySource.and heventuallyTime).exists
  let cut := times (subsequence index)
  have hcutInterval : cut ∈ Icc (0 : ℝ) 1 :=
    (htimes (subsequence index)).1
  have hcutLimit : cut ≤ limit :=
    htimesLe (subsequence index)
  have hpathTarget :
      MapsTo path (Icc cut limit) restrictedChart.target := by
    intro time htime
    apply hballSubset
    rw [Metric.mem_ball]
    have hcutNear : limit - cut < epsilon := by
      have hdistance :
          dist cut limit = limit - cut := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hcutLimit)]
        ring
      have hindexDistance : dist cut limit < epsilon := by
        simpa only [Metric.mem_ball, cut] using hindexTime
      rwa [hdistance] at hindexDistance
    have htimeDist :
        dist time limit = limit - time := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htime.2)]
      ring
    rw [htimeDist]
    exact (sub_le_sub_left htime.1 limit).trans_lt hcutNear
  have hrestrictedSource :
      restrictedChart.source ⊆ radialBall := by
    intro tangent htangent
    change tangent ∈ chart.source ∩ radialBall at htangent
    exact htangent.2
  have hrestrictedEq :
      Set.EqOn restrictedChart
        (fun tangent =>
          expMap (I := I) (M := M) p tangent)
        restrictedChart.source := by
    intro tangent _
    change chart tangent =
      expMap (I := I) (M := M) p tangent
    exact (congr_fun hchartEq tangent).symm
  have hcutSource :
      (lifts (subsequence index)).lift cut ∈
        restrictedChart.source := by
    exact hindexSource
  exact ⟨(lifts (subsequence index)).extendRight
    hcutInterval.1
    (hpath.continuous.continuousOn.mono
      (Icc_subset_Icc_right hlimit.2))
    restrictedChart hrestrictedSource hrestrictedEq
      hcutSource hpathTarget⟩

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem exists_continuousShortExpMapPathLift
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : M) (path : ℝ → M)
    (hpathZero : path 0 = p)
    (hpath : ContMDiff 𝓘(ℝ, ℝ) I 1 path)
    (hpathSpeedIntegrable : IntervalIntegrable
      (fun time => ‖curveVelocity (I := I) path time‖)
      MeasureTheory.volume 0 1)
    (htotal :
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I) path time‖) < Real.pi / 2) :
    Nonempty (ContinuousShortExpMapPathLift
      (I := I) (M := M) p 0 1 path) := by
  let reachable :=
    shortLiftReachable (I := I) (M := M) p path
  have hzero : (0 : ℝ) ∈ reachable :=
    zero_mem_shortLiftReachable
      (I := I) (M := M) p path hpathZero
  have hnonempty : reachable.Nonempty :=
    ⟨0, hzero⟩
  have hbounded : BddAbove reachable := by
    refine ⟨1, ?_⟩
    intro time htime
    exact htime.1.2
  let supremum := sSup reachable
  have hsupremumLower : 0 ≤ supremum :=
    le_csSup hbounded hzero
  have hsupremumUpper : supremum ≤ 1 :=
    csSup_le hnonempty fun time htime => htime.1.2
  have hsupremumInterval :
      supremum ∈ Icc (0 : ℝ) 1 :=
    ⟨hsupremumLower, hsupremumUpper⟩
  obtain ⟨times, _, htimesTendsto, htimes⟩ :=
    exists_seq_tendsto_sSup hnonempty hbounded
  have htimesLe : ∀ index, times index ≤ supremum := by
    intro index
    exact le_csSup hbounded (htimes index)
  have hsupremumLift :
      Nonempty (ContinuousShortExpMapPathLift
        (I := I) (M := M) p 0 supremum path) :=
    exists_continuousShortExpMapPathLift_of_reachable_tendsto
      (I := I) (M := M) cov htor hmet hpinch p path
        hpath hpathSpeedIntegrable htotal times supremum
        htimes htimesLe htimesTendsto hsupremumInterval
  have hsupremumEq : supremum = 1 := by
    apply le_antisymm hsupremumUpper
    by_contra hnot
    have hsupremumLt : supremum < 1 :=
      lt_of_not_ge hnot
    let lift := Classical.choice hsupremumLift
    obtain ⟨next, hsupremumNext, hnextOne, hnextLift⟩ :=
      lift.exists_extendRight
        (I := I) (M := M) cov htor hmet hpinch
          hsupremumLower hsupremumLt hpath.continuous.continuousOn
    have hnextReachable : next ∈ reachable := by
      exact ⟨⟨hsupremumLower.trans hsupremumNext.le, hnextOne.le⟩,
        hnextLift⟩
    have hnextLe : next ≤ supremum :=
      le_csSup hbounded hnextReachable
    exact (not_le_of_gt hsupremumNext) hnextLe
  rwa [hsupremumEq] at hsupremumLift

structure SmoothShortExpMapPathLift
    (p : M) (first last : ℝ) (path : ℝ → M) where
  lift : ℝ → TangentSpace I p
  contDiffOn : ContDiffOn ℝ 1 lift (Icc first last)
  first_eq_zero : lift first = 0
  expMap_eq : Set.EqOn
    (fun time => expMap (I := I) (M := M) p (lift time))
    path (Icc first last)
  prefixSpeedIntegrable :
    ∀ time ∈ Icc first last, IntervalIntegrable
      (fun current => ‖curveVelocity (I := I)
        (fun parameter =>
          expMap (I := I) (M := M) p (lift parameter)) current‖)
      MeasureTheory.volume first time
  prefixSpeed_lt_pi_div_two :
    ∀ time ∈ Icc first last,
      (∫ current in first..time,
        ‖curveVelocity (I := I)
          (fun parameter =>
            expMap (I := I) (M := M) p (lift parameter)) current‖) <
        Real.pi / 2

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M]
  [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E
    (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def SmoothShortExpMapPathLift.castPath
    {p : M} {first last : ℝ} {path path' : ℝ → M}
    (lift : SmoothShortExpMapPathLift
      (I := I) (M := M) p first last path)
    (hpath : path = path') :
    SmoothShortExpMapPathLift
      (I := I) (M := M) p first last path' := by
  subst path'
  exact lift

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem SmoothShortExpMapPathLift.castPath_lift
    {p : M} {first last : ℝ} {path path' : ℝ → M}
    (lift : SmoothShortExpMapPathLift
      (I := I) (M := M) p first last path)
    (hpath : path = path') (time : ℝ) :
    (lift.castPath hpath).lift time = lift.lift time := by
  subst path'
  rfl

omit [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def ContinuousShortExpMapPathLift.toSmooth
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {p : M} {path : ℝ → M}
    (lift : ContinuousShortExpMapPathLift
      (I := I) (M := M) p 0 1 path)
    (hpath : ContMDiff 𝓘(ℝ, ℝ) I 1 path)
    (hpathSpeedIntegrable : IntervalIntegrable
      (fun time => ‖curveVelocity (I := I) path time‖)
      MeasureTheory.volume 0 1)
    (htotal :
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I) path time‖) < Real.pi / 2) :
    SmoothShortExpMapPathLift
      (I := I) (M := M) p 0 1 path where
  lift := lift.lift
  contDiffOn :=
    lift.contDiffOn
      (I := I) (M := M) cov htor hmet hpinch
        hpath.contMDiffOn
  first_eq_zero := lift.first_eq_zero
  expMap_eq := lift.expMap_eq
  prefixSpeedIntegrable := by
    intro time htime
    have hpathPrefix : IntervalIntegrable
        (fun current => ‖curveVelocity (I := I) path current‖)
        MeasureTheory.volume 0 time := by
      apply hpathSpeedIntegrable.mono_set
      rw [uIcc_of_le htime.1,
        uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc_right htime.2
    have hspeedPrefix :
        Set.EqOn
          (fun current => ‖curveVelocity (I := I)
            (fun parameter =>
              expMap (I := I) (M := M) p
                (lift.lift parameter)) current‖)
          (fun current => ‖curveVelocity (I := I) path current‖)
          (uIoo (0 : ℝ) time) := by
      apply
        (ContinuousShortExpMapPathLift.speedNorm_eqOn_uIoo
          lift (by norm_num : (0 : ℝ) ≤ 1)).mono
      rw [uIoo_of_le htime.1,
        uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      intro current hcurrent
      exact ⟨hcurrent.1, hcurrent.2.trans_le htime.2⟩
    exact hpathPrefix.congr_uIoo
      hspeedPrefix.symm
  prefixSpeed_lt_pi_div_two := by
    intro time htime
    have hspeedEq :
        Set.EqOn
          (fun current => ‖curveVelocity (I := I)
            (fun parameter =>
              expMap (I := I) (M := M) p
                (lift.lift parameter)) current‖)
          (fun current => ‖curveVelocity (I := I) path current‖)
          (uIoo (0 : ℝ) time) := by
      apply
        (ContinuousShortExpMapPathLift.speedNorm_eqOn_uIoo
          lift (by norm_num : (0 : ℝ) ≤ 1)).mono
      rw [uIoo_of_le htime.1,
        uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      intro current hcurrent
      exact ⟨hcurrent.1, hcurrent.2.trans_le htime.2⟩
    have hintegralEq :
        (∫ current in (0 : ℝ)..time,
          ‖curveVelocity (I := I)
            (fun parameter =>
              expMap (I := I) (M := M) p
                (lift.lift parameter)) current‖) =
        ∫ current in (0 : ℝ)..time,
          ‖curveVelocity (I := I) path current‖ := by
      have hspeedIoo :
          Set.EqOn
            (fun current => ‖curveVelocity (I := I)
              (fun parameter =>
                expMap (I := I) (M := M) p
                  (lift.lift parameter)) current‖)
            (fun current => ‖curveVelocity (I := I) path current‖)
            (Ioo (0 : ℝ) time) := by
        simpa only [uIoo_of_le htime.1] using hspeedEq
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le htime.1,
        ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
      exact MeasureTheory.ae_restrict_of_forall_mem
        measurableSet_Ioo hspeedIoo
    rw [hintegralEq]
    have hintegralLe :
        (∫ current in (0 : ℝ)..time,
          ‖curveVelocity (I := I) path current‖) ≤
        ∫ current in (0 : ℝ)..1,
          ‖curveVelocity (I := I) path current‖ := by
      apply intervalIntegral.integral_mono_interval
        (c := 0) (d := 1)
        le_rfl htime.1 htime.2
      · exact Filter.Eventually.of_forall fun current =>
          norm_nonneg (curveVelocity (I := I) path current)
      · exact hpathSpeedIntegrable
    exact hintegralLe.trans_lt htotal

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem exists_smoothShortExpMapPathLift
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : M) (path : ℝ → M)
    (hpathZero : path 0 = p)
    (hpath : ContMDiff 𝓘(ℝ, ℝ) I 1 path)
    (hpathSpeedIntegrable : IntervalIntegrable
      (fun time => ‖curveVelocity (I := I) path time‖)
      MeasureTheory.volume 0 1)
    (htotal :
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I) path time‖) < Real.pi / 2) :
    Nonempty (SmoothShortExpMapPathLift
      (I := I) (M := M) p 0 1 path) := by
  let continuousLift :=
    Classical.choice
      (exists_continuousShortExpMapPathLift
        (I := I) (M := M) cov htor hmet hpinch
          p path hpathZero hpath hpathSpeedIntegrable htotal)
  exact ⟨continuousLift.toSmooth
    (I := I) (M := M) cov htor hmet hpinch
      hpath hpathSpeedIntegrable htotal⟩

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem SmoothShortExpMapPathLift.norm_lt_pi_div_two
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {p : M} {first last : ℝ} {path : ℝ → M}
    (lift : SmoothShortExpMapPathLift
      (I := I) (M := M) p first last path)
    {time : ℝ} (htime : time ∈ Icc first last) :
    ‖lift.lift time‖ < Real.pi / 2 := by
  have hnorm :=
    norm_lift_last_le_integral_curveVelocity
      (I := I) (M := M) cov htor hmet p lift.lift
        htime.1
        (lift.contDiffOn.mono
          (Icc_subset_Icc_right htime.2))
        lift.first_eq_zero
        (lift.prefixSpeedIntegrable time htime)
  exact hnorm.trans_lt
    (lift.prefixSpeed_lt_pi_div_two time htime)

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem SmoothShortExpMapPathLift.mem_ball_pi_div_two
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {p : M} {first last : ℝ} {path : ℝ → M}
    (lift : SmoothShortExpMapPathLift
      (I := I) (M := M) p first last path)
    {time : ℝ} (htime : time ∈ Icc first last) :
    lift.lift time ∈
      Metric.ball (0 : TangentSpace I p) (Real.pi / 2) := by
  simpa only [Metric.mem_ball, dist_zero_right] using
    lift.norm_lt_pi_div_two
      (I := I) (M := M) cov htor hmet htime

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem SmoothShortExpMapPathLift.eqOn
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {p : M} {first last : ℝ} (hfirstLast : first ≤ last)
    {path : ℝ → M}
    (firstLift secondLift : SmoothShortExpMapPathLift
      (I := I) (M := M) p first last path) :
    Set.EqOn firstLift.lift secondLift.lift (Icc first last) := by
  let domain := piDivTwoTangentBall (I := I) p
  let restrictedExp :=
    expMapOnPiDivTwoTangentBall (I := I) (M := M) p
  have hlocal :
      IsLocalHomeomorph restrictedExp :=
    expMapOnPiDivTwoTangentBall_isLocalHomeomorph
      (I := I) (M := M) cov htor hmet hpinch p
  let firstBallLift : Icc first last → domain := fun time =>
    ⟨firstLift.lift time,
      firstLift.mem_ball_pi_div_two
        (I := I) (M := M) cov htor hmet time.property⟩
  let secondBallLift : Icc first last → domain := fun time =>
    ⟨secondLift.lift time,
      secondLift.mem_ball_pi_div_two
        (I := I) (M := M) cov htor hmet time.property⟩
  have hfirstContinuous : Continuous firstBallLift := by
    apply Continuous.subtype_mk
      (continuousOn_iff_continuous_restrict.mp
        firstLift.contDiffOn.continuousOn)
  have hsecondContinuous : Continuous secondBallLift := by
    apply Continuous.subtype_mk
      (continuousOn_iff_continuous_restrict.mp
        secondLift.contDiffOn.continuousOn)
  have hcomp :
      restrictedExp ∘ firstBallLift =
        restrictedExp ∘ secondBallLift := by
    funext time
    change expMap (I := I) (M := M) p (firstLift.lift time) =
      expMap (I := I) (M := M) p (secondLift.lift time)
    exact (firstLift.expMap_eq time.property).trans
      (secondLift.expMap_eq time.property).symm
  letI : PreconnectedSpace (Icc first last) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let start : Icc first last :=
    ⟨first, ⟨le_rfl, hfirstLast⟩⟩
  have hstart : firstBallLift start = secondBallLift start := by
    apply Subtype.ext
    change firstLift.lift first = secondLift.lift first
    rw [firstLift.first_eq_zero, secondLift.first_eq_zero]
  have heq :
      firstBallLift = secondBallLift :=
    (T2Space.isSeparatedMap restrictedExp).eq_of_comp_eq
      hlocal.isLocallyInjective
      hfirstContinuous hsecondContinuous hcomp start hstart
  intro time htime
  exact congrArg Subtype.val (congr_fun heq ⟨time, htime⟩)

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem SmoothShortExpMapPathLift.endpoint_eq_of_path_eq
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {p : M} {first last : ℝ} (hfirstLast : first ≤ last)
    {firstPath secondPath : ℝ → M}
    (firstLift : SmoothShortExpMapPathLift
      (I := I) (M := M) p first last firstPath)
    (secondLift : SmoothShortExpMapPathLift
      (I := I) (M := M) p first last secondPath)
    (hpaths : firstPath = secondPath) :
    firstLift.lift last = secondLift.lift last := by
  subst secondPath
  exact firstLift.eqOn
    (I := I) (M := M) cov htor hmet hpinch hfirstLast
      secondLift ⟨hfirstLast, le_rfl⟩

omit [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def SmoothShortExpMapPathLift.toBallContinuousMap
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {p : M} {path : ℝ → M}
    (lift : SmoothShortExpMapPathLift
      (I := I) (M := M) p 0 1 path) :
    C(unitInterval, piDivTwoTangentBall (I := I) p) where
  toFun time :=
    ⟨lift.lift time,
      lift.mem_ball_pi_div_two
        (I := I) (M := M) cov htor hmet time.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
      (continuousOn_iff_continuous_restrict.mp
        lift.contDiffOn.continuousOn)

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem SmoothShortExpMapPathLift.toBallContinuousMap_lifts
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {p : M} {path : ℝ → M}
    (lift : SmoothShortExpMapPathLift
      (I := I) (M := M) p 0 1 path) :
    expMapOnPiDivTwoTangentBall (I := I) (M := M) p ∘
        lift.toBallContinuousMap
          (I := I) (M := M) cov htor hmet =
      path ∘ ((↑) : unitInterval → ℝ) := by
  funext time
  exact lift.expMap_eq time.property

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem continuous_shortExpMap_endpoint_of_pathFamily
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    (p : M) (pathFamily : unitInterval → ℝ → M)
    (hfamily : Continuous
      (fun parameter : unitInterval × unitInterval =>
        pathFamily parameter.2 parameter.1))
    (lifts : ∀ parameter : unitInterval,
      SmoothShortExpMapPathLift
        (I := I) (M := M) p 0 1 (pathFamily parameter)) :
    Continuous
      (fun parameter : unitInterval =>
        (lifts parameter).toBallContinuousMap
          (I := I) (M := M) cov htor hmet (1 : unitInterval)) := by
  let restrictedExp :=
    expMapOnPiDivTwoTangentBall (I := I) (M := M) p
  have hlocal :
      IsLocalHomeomorph restrictedExp :=
    expMapOnPiDivTwoTangentBall_isLocalHomeomorph
      (I := I) (M := M) cov htor hmet hpinch p
  let family : C(unitInterval × unitInterval, M) :=
    ⟨fun parameter => pathFamily parameter.2 parameter.1, hfamily⟩
  let liftedFamily :
      unitInterval × unitInterval →
        piDivTwoTangentBall (I := I) p :=
    fun parameter =>
      (lifts parameter.2).toBallContinuousMap
        (I := I) (M := M) cov htor hmet parameter.1
  have hlifts :
      restrictedExp ∘ liftedFamily = family := by
    funext parameter
    change expMap (I := I) (M := M) p
      ((lifts parameter.2).lift parameter.1) =
        pathFamily parameter.2 parameter.1
    exact (lifts parameter.2).expMap_eq parameter.1.property
  have hzero :
      Continuous (fun parameter : unitInterval =>
        liftedFamily (0, parameter)) := by
    have hconstant :
        (fun parameter : unitInterval =>
          liftedFamily (0, parameter)) =
        fun _ => (⟨0, zero_mem_piDivTwoTangentBall
          (I := I) (M := M) p⟩ :
          piDivTwoTangentBall (I := I) p) := by
      funext parameter
      apply Subtype.ext
      exact (lifts parameter).first_eq_zero
    rw [hconstant]
    exact continuous_const
  have hpaths :
      ∀ parameter : unitInterval,
        Continuous (fun time : unitInterval =>
          liftedFamily (time, parameter)) := by
    intro parameter
    exact (lifts parameter).toBallContinuousMap
      (I := I) (M := M) cov htor hmet |>.continuous
  have hjoint :
      Continuous liftedFamily :=
    hlocal.continuous_lift
      (T2Space.isSeparatedMap restrictedExp)
      family hlifts hzero hpaths
  exact hjoint.comp
    (continuous_const.prodMk continuous_id)

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem shortExpMapLift_endpoints_eq_of_homotopyRel
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {p : M}
    (pathFamily : unitInterval → ℝ → M)
    (lifts : ∀ parameter : unitInterval,
      SmoothShortExpMapPathLift
        (I := I) (M := M) p 0 1 (pathFamily parameter))
    {firstPath lastPath : C(unitInterval, M)}
    (homotopy : firstPath.HomotopyRel lastPath {0, 1})
    (hpath : ∀ parameter time : unitInterval,
      pathFamily parameter time = homotopy (parameter, time)) :
    (lifts 0).lift 1 = (lifts 1).lift 1 := by
  let restrictedExp :=
    expMapOnPiDivTwoTangentBall (I := I) (M := M) p
  have hlocal :
      IsLocalHomeomorph restrictedExp :=
    expMapOnPiDivTwoTangentBall_isLocalHomeomorph
      (I := I) (M := M) cov htor hmet hpinch p
  let liftedFamily :
      unitInterval →
        C(unitInterval, piDivTwoTangentBall (I := I) p) :=
    fun parameter =>
      (lifts parameter).toBallContinuousMap
        (I := I) (M := M) cov htor hmet
  have hlifts (parameter time : unitInterval) :
      restrictedExp (liftedFamily parameter time) =
        homotopy (parameter, time) := by
    change expMap (I := I) (M := M) p
      ((lifts parameter).lift time) =
        homotopy (parameter, time)
    exact ((lifts parameter).expMap_eq time.property).trans
      (hpath parameter time)
  have hzero (parameter : unitInterval) :
      liftedFamily parameter 0 = liftedFamily 0 0 := by
    apply Subtype.ext
    change (lifts parameter).lift 0 = (lifts 0).lift 0
    rw [(lifts parameter).first_eq_zero, (lifts 0).first_eq_zero]
  have hend :=
    hlocal.monodromy_theorem
      (T2Space.isSeparatedMap restrictedExp)
      homotopy liftedFamily hlifts hzero (1 : unitInterval)
  exact (congrArg Subtype.val hend).symm

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem continuous_shortExpMap_endpoint_lifts_eq
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov) (p : M)
    (firstLift secondLift :
      C(unitInterval, piDivTwoTangentBall (I := I) p))
    (himages : ∀ parameter : unitInterval,
      expMapOnPiDivTwoTangentBall (I := I) (M := M) p
          (firstLift parameter) =
        expMapOnPiDivTwoTangentBall (I := I) (M := M) p
          (secondLift parameter))
    (hend : firstLift 1 = secondLift 1) :
    firstLift = secondLift := by
  let restrictedExp :=
    expMapOnPiDivTwoTangentBall (I := I) (M := M) p
  have hlocal :
      IsLocalHomeomorph restrictedExp :=
    expMapOnPiDivTwoTangentBall_isLocalHomeomorph
      (I := I) (M := M) cov htor hmet hpinch p
  have hcomp :
      restrictedExp ∘ firstLift =
        restrictedExp ∘ secondLift := by
    funext parameter
    exact himages parameter
  apply ContinuousMap.ext
  exact congr_fun
    ((T2Space.isSeparatedMap restrictedExp).eq_of_comp_eq
      hlocal.isLocallyInjective firstLift.continuous secondLift.continuous
        hcomp (1 : unitInterval) hend)

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem distinct_initial_shortExpMap_endpoint_lifts_obstruct
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov) (p : M)
    (firstLift secondLift :
      C(unitInterval, piDivTwoTangentBall (I := I) p))
    (himages : ∀ parameter : unitInterval,
      expMapOnPiDivTwoTangentBall (I := I) (M := M) p
          (firstLift parameter) =
        expMapOnPiDivTwoTangentBall (I := I) (M := M) p
          (secondLift parameter))
    (hend : firstLift 1 = secondLift 1)
    (hstart : firstLift 0 ≠ secondLift 0) :
    False := by
  have heq :=
    continuous_shortExpMap_endpoint_lifts_eq
      (I := I) (M := M) cov htor hmet hpinch p
        firstLift secondLift himages hend
  exact hstart (congrArg (fun lift => lift 0) heq)

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem shortExpMapLift_families_obstruct
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov) (p : M)
    (firstFamily secondFamily : unitInterval → ℝ → M)
    (hfirstFamily : Continuous
      (fun parameter : unitInterval × unitInterval =>
        firstFamily parameter.2 parameter.1))
    (hsecondFamily : Continuous
      (fun parameter : unitInterval × unitInterval =>
        secondFamily parameter.2 parameter.1))
    (firstLifts : ∀ parameter : unitInterval,
      SmoothShortExpMapPathLift
        (I := I) (M := M) p 0 1 (firstFamily parameter))
    (secondLifts : ∀ parameter : unitInterval,
      SmoothShortExpMapPathLift
        (I := I) (M := M) p 0 1 (secondFamily parameter))
    (himages : ∀ parameter : unitInterval,
      firstFamily parameter 1 = secondFamily parameter 1)
    (hend :
      (firstLifts 1).lift 1 = (secondLifts 1).lift 1)
    (hstart :
      (firstLifts 0).lift 1 ≠ (secondLifts 0).lift 1) :
    False := by
  let firstEndpoint :
      C(unitInterval, piDivTwoTangentBall (I := I) p) :=
    ⟨fun parameter =>
      (firstLifts parameter).toBallContinuousMap
        (I := I) (M := M) cov htor hmet (1 : unitInterval),
      continuous_shortExpMap_endpoint_of_pathFamily
        (I := I) (M := M) cov htor hmet hpinch p
          firstFamily hfirstFamily firstLifts⟩
  let secondEndpoint :
      C(unitInterval, piDivTwoTangentBall (I := I) p) :=
    ⟨fun parameter =>
      (secondLifts parameter).toBallContinuousMap
        (I := I) (M := M) cov htor hmet (1 : unitInterval),
      continuous_shortExpMap_endpoint_of_pathFamily
        (I := I) (M := M) cov htor hmet hpinch p
          secondFamily hsecondFamily secondLifts⟩
  apply distinct_initial_shortExpMap_endpoint_lifts_obstruct
    (I := I) (M := M) cov htor hmet hpinch p
      firstEndpoint secondEndpoint
  · intro parameter
    change expMap (I := I) (M := M) p
        ((firstLifts parameter).lift 1) =
      expMap (I := I) (M := M) p
        ((secondLifts parameter).lift 1)
    exact ((firstLifts parameter).expMap_eq
      (by constructor <;> norm_num)).trans
        ((himages parameter).trans
          ((secondLifts parameter).expMap_eq
            (by constructor <;> norm_num)).symm)
  · apply Subtype.ext
    exact hend
  · intro hequal
    apply hstart
    exact congrArg Subtype.val hequal

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M]
  [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem curveVelocity_const (p : M) (time : ℝ) :
    curveVelocity (I := I) (fun _ : ℝ => p) time = 0 := by
  unfold curveVelocity curveCoordinate
  simp only [deriv_const]
  exact modelToTangent_zero (I := I) p p
    (FiberBundle.mem_baseSet_trivializationAt
      E (fun x : M => TangentSpace I x) p)

omit [IsRiemannianManifold I M] in
noncomputable def constantShortExpMapPathLift (p : M) :
    SmoothShortExpMapPathLift
      (I := I) (M := M) p 0 1 (fun _ => p) where
  lift := fun _ => 0
  contDiffOn := contDiff_const.contDiffOn
  first_eq_zero := rfl
  expMap_eq := by
    intro time _
    exact expMap_zero (I := I) (M := M) p
  prefixSpeedIntegrable := by
    intro time _
    have hspeed :
        (fun current => ‖curveVelocity (I := I)
          (fun _ : ℝ =>
            expMap (I := I) (M := M) p
              (0 : TangentSpace I p)) current‖) =
          fun _ => (0 : ℝ) := by
      funext current
      rw [expMap_zero, curveVelocity_const, norm_zero]
    rw [hspeed]
    exact intervalIntegrable_const
  prefixSpeed_lt_pi_div_two := by
    intro time _
    have hspeed :
        (fun current => ‖curveVelocity (I := I)
          (fun _ : ℝ =>
            expMap (I := I) (M := M) p
              (0 : TangentSpace I p)) current‖) =
          fun _ => (0 : ℝ) := by
      funext current
      rw [expMap_zero, curveVelocity_const, norm_zero]
    rw [hspeed, intervalIntegral.integral_zero]
    positivity

omit [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def radialShortExpMapPathLift
    (p : M) (tangent : TangentSpace I p)
    (htangent : ‖tangent‖ < Real.pi / 2) :
    SmoothShortExpMapPathLift
      (I := I) (M := M) p 0 1
        (geodesic (I := I) (M := M) p tangent) where
  lift := fun time => time • tangent
  contDiffOn := (contDiff_id.smul contDiff_const).contDiffOn
  first_eq_zero := by simp
  expMap_eq := by
    intro time _
    exact expMap_smul (I := I) (M := M) p tangent time
  prefixSpeedIntegrable := by
    intro time _
    have hcurve :
        (fun parameter : ℝ =>
          expMap (I := I) (M := M) p (parameter • tangent)) =
          geodesic (I := I) (M := M) p tangent := by
      funext parameter
      exact expMap_smul (I := I) (M := M) p tangent parameter
    have hspeed :
        (fun current => ‖curveVelocity (I := I)
          (fun parameter : ℝ =>
            expMap (I := I) (M := M) p
              (parameter • tangent)) current‖) =
          fun _ => ‖tangent‖ := by
      funext current
      exact (congrArg
        (fun curve : ℝ → M =>
          ‖curveVelocity (I := I) curve current‖)
        hcurve).trans
          (geodesic_curveVelocity_norm
            (I := I) (M := M) p tangent current)
    rw [hspeed]
    exact intervalIntegrable_const
  prefixSpeed_lt_pi_div_two := by
    intro time htime
    have hcurve :
        (fun parameter : ℝ =>
          expMap (I := I) (M := M) p (parameter • tangent)) =
          geodesic (I := I) (M := M) p tangent := by
      funext parameter
      exact expMap_smul (I := I) (M := M) p tangent parameter
    have hspeed :
        (fun current => ‖curveVelocity (I := I)
          (fun parameter : ℝ =>
            expMap (I := I) (M := M) p
              (parameter • tangent)) current‖) =
          fun _ => ‖tangent‖ := by
      funext current
      exact (congrArg
        (fun curve : ℝ → M =>
          ‖curveVelocity (I := I) curve current‖)
        hcurve).trans
          (geodesic_curveVelocity_norm
            (I := I) (M := M) p tangent current)
    rw [hspeed, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    have htimeNorm : time * ‖tangent‖ ≤ ‖tangent‖ := by
      exact mul_le_of_le_one_left (norm_nonneg tangent) htime.2
    exact htimeNorm.trans_lt htangent

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem smoothShortPathFamilies_obstruct_of_initialLifts
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov) (p : M)
    (firstFamily secondFamily : unitInterval → ℝ → M)
    (hfirstFamily : Continuous
      (fun parameter : unitInterval × unitInterval =>
        firstFamily parameter.2 parameter.1))
    (hsecondFamily : Continuous
      (fun parameter : unitInterval × unitInterval =>
        secondFamily parameter.2 parameter.1))
    (hfirstZero : ∀ parameter, firstFamily parameter 0 = p)
    (hsecondZero : ∀ parameter, secondFamily parameter 0 = p)
    (hfirstSmooth : ∀ parameter,
      ContMDiff 𝓘(ℝ, ℝ) I 1 (firstFamily parameter))
    (hsecondSmooth : ∀ parameter,
      ContMDiff 𝓘(ℝ, ℝ) I 1 (secondFamily parameter))
    (hfirstIntegrable : ∀ parameter,
      IntervalIntegrable
        (fun time => ‖curveVelocity (I := I)
          (firstFamily parameter) time‖)
        MeasureTheory.volume 0 1)
    (hsecondIntegrable : ∀ parameter,
      IntervalIntegrable
        (fun time => ‖curveVelocity (I := I)
          (secondFamily parameter) time‖)
        MeasureTheory.volume 0 1)
    (hfirstShort : ∀ parameter,
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I) (firstFamily parameter) time‖) <
          Real.pi / 2)
    (hsecondShort : ∀ parameter,
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I) (secondFamily parameter) time‖) <
          Real.pi / 2)
    (himages : ∀ parameter,
      firstFamily parameter 1 = secondFamily parameter 1)
    (firstInitial :
      SmoothShortExpMapPathLift
        (I := I) (M := M) p 0 1 (firstFamily 0))
    (secondInitial :
      SmoothShortExpMapPathLift
        (I := I) (M := M) p 0 1 (secondFamily 0))
    (hstart : firstInitial.lift 1 ≠ secondInitial.lift 1)
    (hfirstTerminal : firstFamily 1 = fun _ => p)
    (hsecondTerminal : secondFamily 1 = fun _ => p) :
    False := by
  let firstLifts : ∀ parameter : unitInterval,
      SmoothShortExpMapPathLift
        (I := I) (M := M) p 0 1 (firstFamily parameter) :=
    fun parameter =>
      Classical.choice
        (exists_smoothShortExpMapPathLift
          (I := I) (M := M) cov htor hmet hpinch p
            (firstFamily parameter) (hfirstZero parameter)
            (hfirstSmooth parameter) (hfirstIntegrable parameter)
            (hfirstShort parameter))
  let secondLifts : ∀ parameter : unitInterval,
      SmoothShortExpMapPathLift
        (I := I) (M := M) p 0 1 (secondFamily parameter) :=
    fun parameter =>
      Classical.choice
        (exists_smoothShortExpMapPathLift
          (I := I) (M := M) cov htor hmet hpinch p
            (secondFamily parameter) (hsecondZero parameter)
            (hsecondSmooth parameter) (hsecondIntegrable parameter)
            (hsecondShort parameter))
  have hfirstStart :
      (firstLifts 0).lift 1 = firstInitial.lift 1 :=
    SmoothShortExpMapPathLift.endpoint_eq_of_path_eq
      (I := I) (M := M) cov htor hmet hpinch
        (by norm_num) (firstLifts 0) firstInitial rfl
  have hsecondStart :
      (secondLifts 0).lift 1 = secondInitial.lift 1 :=
    SmoothShortExpMapPathLift.endpoint_eq_of_path_eq
      (I := I) (M := M) cov htor hmet hpinch
        (by norm_num) (secondLifts 0) secondInitial rfl
  have hfirstEnd :
      (firstLifts 1).lift 1 = 0 := by
    calc
      (firstLifts 1).lift 1 =
          (constantShortExpMapPathLift
            (I := I) (M := M) p).lift 1 :=
        SmoothShortExpMapPathLift.endpoint_eq_of_path_eq
          (I := I) (M := M) cov htor hmet hpinch
            (by norm_num) (firstLifts 1)
            (constantShortExpMapPathLift
              (I := I) (M := M) p)
            hfirstTerminal
      _ = 0 := rfl
  have hsecondEnd :
      (secondLifts 1).lift 1 = 0 := by
    calc
      (secondLifts 1).lift 1 =
          (constantShortExpMapPathLift
            (I := I) (M := M) p).lift 1 :=
        SmoothShortExpMapPathLift.endpoint_eq_of_path_eq
          (I := I) (M := M) cov htor hmet hpinch
            (by norm_num) (secondLifts 1)
            (constantShortExpMapPathLift
              (I := I) (M := M) p)
            hsecondTerminal
      _ = 0 := rfl
  apply shortExpMapLift_families_obstruct
    (I := I) (M := M) cov htor hmet hpinch p
      firstFamily secondFamily hfirstFamily hsecondFamily
      firstLifts secondLifts himages
  · rw [hfirstEnd, hsecondEnd]
  · rw [hfirstStart, hsecondStart]
    exact hstart

omit [Nonempty M] [IsRiemannianManifold I M] in
theorem smoothShortPathFamilies_obstruct
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov) (p : M)
    (firstFamily secondFamily : unitInterval → ℝ → M)
    (hfirstFamily : Continuous
      (fun parameter : unitInterval × unitInterval =>
        firstFamily parameter.2 parameter.1))
    (hsecondFamily : Continuous
      (fun parameter : unitInterval × unitInterval =>
        secondFamily parameter.2 parameter.1))
    (hfirstZero : ∀ parameter, firstFamily parameter 0 = p)
    (hsecondZero : ∀ parameter, secondFamily parameter 0 = p)
    (hfirstSmooth : ∀ parameter,
      ContMDiff 𝓘(ℝ, ℝ) I 1 (firstFamily parameter))
    (hsecondSmooth : ∀ parameter,
      ContMDiff 𝓘(ℝ, ℝ) I 1 (secondFamily parameter))
    (hfirstIntegrable : ∀ parameter,
      IntervalIntegrable
        (fun time => ‖curveVelocity (I := I)
          (firstFamily parameter) time‖)
        MeasureTheory.volume 0 1)
    (hsecondIntegrable : ∀ parameter,
      IntervalIntegrable
        (fun time => ‖curveVelocity (I := I)
          (secondFamily parameter) time‖)
        MeasureTheory.volume 0 1)
    (hfirstShort : ∀ parameter,
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I) (firstFamily parameter) time‖) <
          Real.pi / 2)
    (hsecondShort : ∀ parameter,
      (∫ time in (0 : ℝ)..1,
        ‖curveVelocity (I := I) (secondFamily parameter) time‖) <
          Real.pi / 2)
    (himages : ∀ parameter,
      firstFamily parameter 1 = secondFamily parameter 1)
    (firstTangent secondTangent : TangentSpace I p)
    (hfirstTangent : ‖firstTangent‖ < Real.pi / 2)
    (hsecondTangent : ‖secondTangent‖ < Real.pi / 2)
    (htangents : firstTangent ≠ secondTangent)
    (hfirstInitial :
      firstFamily 0 =
        geodesic (I := I) (M := M) p firstTangent)
    (hsecondInitial :
      secondFamily 0 =
        geodesic (I := I) (M := M) p secondTangent)
    (hfirstTerminal : firstFamily 1 = fun _ => p)
    (hsecondTerminal : secondFamily 1 = fun _ => p) :
    False := by
  let firstLifts : ∀ parameter : unitInterval,
      SmoothShortExpMapPathLift
        (I := I) (M := M) p 0 1 (firstFamily parameter) :=
    fun parameter =>
      Classical.choice
        (exists_smoothShortExpMapPathLift
          (I := I) (M := M) cov htor hmet hpinch p
            (firstFamily parameter) (hfirstZero parameter)
            (hfirstSmooth parameter) (hfirstIntegrable parameter)
            (hfirstShort parameter))
  let secondLifts : ∀ parameter : unitInterval,
      SmoothShortExpMapPathLift
        (I := I) (M := M) p 0 1 (secondFamily parameter) :=
    fun parameter =>
      Classical.choice
        (exists_smoothShortExpMapPathLift
          (I := I) (M := M) cov htor hmet hpinch p
            (secondFamily parameter) (hsecondZero parameter)
            (hsecondSmooth parameter) (hsecondIntegrable parameter)
            (hsecondShort parameter))
  have hfirstStart :
      (firstLifts 0).lift 1 = firstTangent := by
    calc
      (firstLifts 0).lift 1 =
          (radialShortExpMapPathLift
            (I := I) (M := M) p firstTangent
              hfirstTangent).lift 1 :=
        SmoothShortExpMapPathLift.endpoint_eq_of_path_eq
          (I := I) (M := M) cov htor hmet hpinch
            (by norm_num) (firstLifts 0)
            (radialShortExpMapPathLift
              (I := I) (M := M) p firstTangent
                hfirstTangent)
            hfirstInitial
      _ = firstTangent := by
        simp only [radialShortExpMapPathLift, one_smul]
  have hsecondStart :
      (secondLifts 0).lift 1 = secondTangent := by
    calc
      (secondLifts 0).lift 1 =
          (radialShortExpMapPathLift
            (I := I) (M := M) p secondTangent
              hsecondTangent).lift 1 :=
        SmoothShortExpMapPathLift.endpoint_eq_of_path_eq
          (I := I) (M := M) cov htor hmet hpinch
            (by norm_num) (secondLifts 0)
            (radialShortExpMapPathLift
              (I := I) (M := M) p secondTangent
                hsecondTangent)
            hsecondInitial
      _ = secondTangent := by
        simp only [radialShortExpMapPathLift, one_smul]
  have hfirstEnd :
      (firstLifts 1).lift 1 = 0 := by
    calc
      (firstLifts 1).lift 1 =
          (constantShortExpMapPathLift
            (I := I) (M := M) p).lift 1 :=
        SmoothShortExpMapPathLift.endpoint_eq_of_path_eq
          (I := I) (M := M) cov htor hmet hpinch
            (by norm_num) (firstLifts 1)
            (constantShortExpMapPathLift
              (I := I) (M := M) p)
            hfirstTerminal
      _ = 0 := rfl
  have hsecondEnd :
      (secondLifts 1).lift 1 = 0 := by
    calc
      (secondLifts 1).lift 1 =
          (constantShortExpMapPathLift
            (I := I) (M := M) p).lift 1 :=
        SmoothShortExpMapPathLift.endpoint_eq_of_path_eq
          (I := I) (M := M) cov htor hmet hpinch
            (by norm_num) (secondLifts 1)
            (constantShortExpMapPathLift
              (I := I) (M := M) p)
            hsecondTerminal
      _ = 0 := rfl
  apply shortExpMapLift_families_obstruct
    (I := I) (M := M) cov htor hmet hpinch p
      firstFamily secondFamily hfirstFamily hsecondFamily
      firstLifts secondLifts himages
  · rw [hfirstEnd, hsecondEnd]
  · rw [hfirstStart, hsecondStart]
    exact htangents

end LongHomotopy

end Submission.SphereTheorem
