import Submission.GeodesicFlowEstimates
import Mathlib.Algebra.Group.Ext
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Geometry.Manifold.Riemannian.Basic

open Bundle Manifold MeasureTheory Metric Set
open scoped NNReal ContDiff Manifold Topology Interval

namespace Submission.NormalNeighborhood

attribute [local irreducible] Real.instMul Real.instAdd Real.instNeg Real.instSub Real.instInv
  Real.instZero Real.instOne


open Submission.GeodesicFlow

set_option synthInstance.maxHeartbeats 200000

/-- The linearization of the coordinate geodesic spray at a zero-velocity
state. -/
def zeroVelocityLinearization
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E × E) →L[ℝ] (E × E) :=
  (ContinuousLinearMap.snd ℝ E E).prod 0

/-- The solution operator at time `time` for the linearization of the spray
at a zero-velocity state. -/
def zeroVelocityFlowLinearization
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (time : ℝ) :
    (E × E) →L[ℝ] (E × E) :=
  ((ContinuousLinearMap.fst ℝ E E) +
      time • ContinuousLinearMap.snd ℝ E E).prod
    (ContinuousLinearMap.snd ℝ E E)

@[simp]
theorem zeroVelocityFlowLinearization_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (time : ℝ) (state : E × E) :
    zeroVelocityFlowLinearization E time state =
      (state.1 + time • state.2, state.2) := by
  rfl

theorem zeroVelocityFlowLinearization_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (time : ℝ) :
    HasDerivAt (zeroVelocityFlowLinearization E)
      (zeroVelocityLinearization E) time := by
  let fstMap := ContinuousLinearMap.fst ℝ E E
  let sndMap := ContinuousLinearMap.snd ℝ E E
  have hfirst : HasDerivAt (fun s : ℝ => fstMap + s • sndMap) sndMap time := by
    convert (hasDerivAt_const time fstMap).add
      ((hasDerivAt_id time).smul_const sndMap) using 1
    all_goals try { apply _root_.AddCommGroup.ext; rfl }
    all_goals try { apply _root_.Module.ext; rfl }
    all_goals try { apply _root_.TopologicalSpace.ext; ext set; simp only [isOpen_iff_mem_nhds] }
    · rfl
    · simp
  have hsecond : HasDerivAt (fun _ : ℝ => sndMap) 0 time :=
    hasDerivAt_const time sndMap
  have hpair := hfirst.prodMk hsecond
  have hprod := (ContinuousLinearMap.prodL (E := E × E)
    (F := E) (G := E) ℝ).hasFDerivAt.comp_hasDerivAt
    time hpair
  convert hprod using 1
  all_goals try { apply _root_.AddCommGroup.ext; rfl }
  all_goals try { apply _root_.Module.ext; rfl }
  all_goals try { apply _root_.TopologicalSpace.ext; ext set; simp only [isOpen_iff_mem_nhds] }
  · funext scalar
    ext state <;> simp [zeroVelocityFlowLinearization, fstMap, sndMap]
  · ext state <;> simp [zeroVelocityLinearization, sndMap]

/-- The derivative of `(initial point, endpoint)` at a constant geodesic. -/
def endpointPairLinearMap
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (time : ℝ) :
    (E × E) →L[ℝ] (E × E) :=
  (ContinuousLinearMap.fst ℝ E E).prod
    ((ContinuousLinearMap.fst ℝ E E) +
      time • ContinuousLinearMap.snd ℝ E E)

@[simp]
theorem endpointPairLinearMap_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (time : ℝ) (state : E × E) :
    endpointPairLinearMap E time state =
      (state.1, state.1 + time • state.2) := by
  rfl

private noncomputable def endpointPairInverseLinearMap
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (time : ℝ) :
    (E × E) →L[ℝ] (E × E) :=
  (ContinuousLinearMap.fst ℝ E E).prod
    (time⁻¹ • ((ContinuousLinearMap.snd ℝ E E) -
      ContinuousLinearMap.fst ℝ E E))

/-- For nonzero time, the derivative of the two-endpoint map is a continuous
linear equivalence. -/
noncomputable def endpointPairLinearEquiv
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (time : ℝ) (htime : time ≠ 0) : (E × E) ≃L[ℝ] (E × E) :=
  ContinuousLinearEquiv.equivOfInverse
    (endpointPairLinearMap E time)
    (endpointPairInverseLinearMap E time)
    (by
      intro state
      ext <;> simp [endpointPairInverseLinearMap, htime])
    (by
      intro state
      ext <;> simp [endpointPairInverseLinearMap, htime])

@[simp]
theorem endpointPairLinearEquiv_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (time : ℝ) (htime : time ≠ 0) (state : E × E) :
    endpointPairLinearEquiv E time htime state =
      (state.1, state.1 + time • state.2) := by
  rfl

/-- At zero velocity the Christoffel term is quadratic, so the coordinate
spray linearizes to `(δu, δv) ↦ (δv, 0)`. -/
theorem coordinateField_hasFDerivAt_zeroVelocity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (u : E) (hu : u ∈ (extChartAt I p).target) :
    fderiv ℝ (Submission.GeodesicODE.coordinateField I M p) (u, 0) =
      zeroVelocityLinearization E := by
  have hchristoffel : HasFDerivAt
      (fun state : E × E => Submission.GeodesicODE.christoffel I M p state.1)
      (fderiv ℝ
        (fun state : E × E => Submission.GeodesicODE.christoffel I M p state.1)
        (u, 0)) (u, 0) := by
    have hbase : ContDiffAt ℝ 1 (Submission.GeodesicODE.christoffel I M p) u :=
      ((Submission.GeodesicODE.christoffel_contDiffOn I M p) u hu).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hu)
    have hcomp : ContDiffAt ℝ 1
        (fun state : E × E => Submission.GeodesicODE.christoffel I M p state.1)
        ((u, 0) : E × E) :=
      hbase.comp ((u, 0) : E × E) contDiffAt_fst
    exact (hcomp.differentiableAt (by norm_num)).hasFDerivAt
  have hfirst := hchristoffel.clm_apply
    (hasFDerivAt_snd (𝕜 := ℝ) (p := ((u, 0) : E × E)))
  have hsecond := hfirst.clm_apply
    (hasFDerivAt_snd (𝕜 := ℝ) (p := ((u, 0) : E × E)))
  have hquadratic : HasFDerivAt
      (fun state : E × E =>
        Submission.GeodesicODE.christoffel I M p state.1 state.2 state.2)
      (0 : (E × E) →L[ℝ] E) (u, 0) := by
    simpa using hsecond
  change fderiv ℝ
    (fun state : E × E =>
      (state.2, (-fun point : E × E =>
        Submission.GeodesicODE.christoffel I M p point.1 point.2 point.2) state))
    (u, 0) = (ContinuousLinearMap.snd ℝ E E).prod 0
  rw [(differentiableAt_snd (𝕜 := ℝ) (p := ((u, 0) : E × E))).fderiv_prodMk
    hquadratic.neg.differentiableAt]
  rw [fderiv_snd, hquadratic.neg.fderiv]
  simp only [neg_zero]

/-- Every selected chart-local orbit through a zero-velocity state in the
common state domain is constant. -/
theorem chartLocalFlow_zeroVelocity_jointFlow_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state₀ : E × E}
    (package : ChartLocalFlowPackage I M p state₀ 0)
    {x : E} (hinitial : (x, 0) ∈ package.stateDomain)
    {time : ℝ}
    (htime : time ∈ Icc (0 - package.variation.ε) (0 + package.variation.ε)) :
    package.jointFlow ((x, 0), time) = (x, 0) := by
  let interval : Set ℝ :=
    Icc (0 - package.variation.ε) (0 + package.variation.ε)
  have hab : 0 - package.variation.ε ≤ 0 + package.variation.ε := by
    linarith [package.variation.ε_pos]
  let selected : ℝ → E × E := fun time =>
    package.variation.selected (x, 0)
      (projIcc (0 - package.variation.ε) (0 + package.variation.ε) hab time)
  let constant : ℝ → E × E := fun _ => (x, 0)
  have hselectedContinuous : ContinuousOn selected interval := by
    exact (package.variation.selected (x, 0)).continuous.comp_continuousOn
      continuous_projIcc.continuousOn
  have hselectedDeriv :
      ∀ time ∈ Ioo (0 - package.variation.ε) (0 + package.variation.ε),
      HasDerivAt selected
        (Submission.GeodesicODE.coordinateField I M p (selected time)) time := by
    intro time htime
    have htimeIcc : time ∈ interval := Ioo_subset_Icc_self htime
    have hderiv := (package.flow_hasDerivWithinAt (x, 0) hinitial
      time htimeIcc).hasDerivAt (Icc_mem_nhds htime.1 htime.2)
    have heq : selected =ᶠ[𝓝 time]
        (fun s => package.variation.flow ((x, 0), s)) := by
      filter_upwards [Ioo_mem_nhds htime.1 htime.2] with s hs
      change package.variation.selected (x, 0)
          (projIcc (0 - package.variation.ε) (0 + package.variation.ε) hab s) =
        package.variation.flow ((x, 0), s)
      rw [Set.projIcc_of_mem hab (Ioo_subset_Icc_self hs)]
      simpa only [Prod.fst, Prod.snd,
        Set.projIcc_of_mem hab (Ioo_subset_Icc_self hs)] using
          ((package.jointFlow_eq_selected ((x, 0), s)).symm.trans
            (package.jointFlow_eq_flow ((x, 0), s)
              ⟨hinitial, Ioo_subset_Icc_self hs⟩))
    have hpoint : selected time = package.variation.flow ((x, 0), time) :=
      heq.self_of_nhds
    rw [hpoint]
    exact hderiv.congr_of_eventuallyEq heq
  have hselectedMem : ∀ time ∈ interval,
      selected time ∈ (extChartAt I p).target ×ˢ (Set.univ : Set E) := by
    intro time htime
    change package.variation.selected (x, 0)
        (projIcc (0 - package.variation.ε) (0 + package.variation.ε) hab time) ∈ _
    exact package.selected_mem_chart (x, 0) hinitial _
  have hconstantContinuous : ContinuousOn constant interval := continuousOn_const
  have hconstantDeriv :
      ∀ time ∈ Ioo (0 - package.variation.ε) (0 + package.variation.ε),
      HasDerivAt constant
        (Submission.GeodesicODE.coordinateField I M p (constant time)) time := by
    intro time _
    have hconst := (hasDerivAt_const time x).prodMk
      (hasDerivAt_const time (0 : E))
    convert hconst using 1
    simp [constant, Submission.GeodesicODE.coordinateField]
  have hinitial : selected 0 = constant 0 := by
    have hzero : (0 : ℝ) ∈ interval := by
      constructor <;> linarith [package.variation.ε_pos]
    change package.variation.selected (x, 0)
        (projIcc (0 - package.variation.ε) (0 + package.variation.ε) hab 0) = (x, 0)
    rw [Set.projIcc_of_mem hab hzero]
    simpa only [Prod.fst, Prod.snd, Set.projIcc_of_mem hab hzero] using
      ((package.jointFlow_eq_selected ((x, 0), 0)).symm.trans
        ((package.jointFlow_eq_flow ((x, 0), 0)
          ⟨hinitial, hzero⟩).trans
            (package.flow_initial (x, 0) hinitial)))
  have heq := coordinate_solution_unique_on_Icc_of_contDiffOn
    ((isOpen_extChartAt_target p).prod isOpen_univ)
    (Submission.GeodesicODE.coordinateField_contDiffOn I M p)
    (show (0 : ℝ) ∈
        Ioo (0 - package.variation.ε) (0 + package.variation.ε) by
      constructor <;> linarith [package.variation.ε_pos])
    hselectedContinuous hselectedDeriv hselectedMem
    hconstantContinuous hconstantDeriv hinitial
  have hselected := heq htime
  rw [package.jointFlow_eq_selected]
  simpa [selected, constant, Set.projIcc_of_mem hab htime] using hselected

/-- The selected chart-local orbit through the distinguished zero-velocity
state is the constant orbit. -/
private theorem chartLocalFlow_zero_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (u : E)
    (package : ChartLocalFlowPackage I M p (u, 0) 0) :
    ∀ time : Icc (0 - package.variation.ε) (0 + package.variation.ε),
      package.variation.selected (u, 0) time = (u, 0) := by
  intro time
  have hconstant := chartLocalFlow_zeroVelocity_jointFlow_eq I M p package
    package.state₀_mem time.2
  rw [package.jointFlow_eq_selected] at hconstant
  simpa only [Set.projIcc_of_mem (by linarith [package.variation.ε_pos]) time.2]
    using hconstant

set_option maxHeartbeats 1000000 in
/-- At a zero-velocity state, the initial-state variation is the elementary
linear flow `(δu, δv) ↦ (δu + t • δv, δv)`. -/
private theorem chartLocalVariation_zero_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (u : E) (hu : u ∈ (extChartAt I p).target)
    (package : ChartLocalFlowPackage I M p (u, 0) 0) :
    ∀ time : Icc (0 - package.variation.ε) (0 + package.variation.ε),
      package.variation.initialVariation time =
        zeroVelocityFlowLinearization E time := by
  have hanchor : zeroVelocityFlowLinearization E 0 = 1 := by
    ext state <;> simp
  have hcontinuous : ContinuousOn (zeroVelocityFlowLinearization E)
      (Icc (0 - package.variation.ε) (0 + package.variation.ε)) := by
    intro time _
    exact (zeroVelocityFlowLinearization_hasDerivAt time).continuousAt.continuousWithinAt
  have hderiv :
      ∀ (time : ℝ)
        (htime : time ∈ Ioo (0 - package.variation.ε) (0 + package.variation.ε)),
        HasDerivAt (zeroVelocityFlowLinearization E)
          (fderiv ℝ (Submission.GeodesicODE.coordinateField I M p)
              (package.variation.selected (u, 0)
                ⟨time, Ioo_subset_Icc_self htime⟩) ∘L
            zeroVelocityFlowLinearization E time) time := by
    intro time htime
    have hselected := chartLocalFlow_zero_eq I M p u package
      ⟨time, Ioo_subset_Icc_self htime⟩
    rw [hselected, coordinateField_hasFDerivAt_zeroVelocity I M p u hu]
    convert zeroVelocityFlowLinearization_hasDerivAt time using 1
    ext state <;> simp [zeroVelocityLinearization]
  have heq := package.variation.variation_unique
    (zeroVelocityFlowLinearization E) hanchor hcontinuous hderiv
  intro time
  exact (heq time.2).symm

/-- The coordinate two-endpoint map sends an initial state to its initial and
time-`ε/2` positions. -/
noncomputable def coordinateEndpointPair
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state₀ : E × E}
    (package : ChartLocalFlowPackage I M p state₀ 0) (initial : E × E) : E × E :=
  (initial.1,
    (package.jointFlow (initial, package.variation.ε / 2)).1)

/-- The two-endpoint map obtained by evaluating one chart-local flow at the
certified positive time is `C²` on the common initial-state domain. -/
theorem coordinateEndpointPair_contDiffOn_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state₀ : E × E}
    (package : ChartLocalFlowC2Package I M p state₀ 0) :
    ContDiffOn ℝ 2
      (coordinateEndpointPair I M p package.toChartLocalFlowPackage)
      package.stateDomain := by
  let c2Package := package
  let package := c2Package.toChartLocalFlowPackage
  have htime : package.variation.ε / 2 ∈
      Ioo (0 - package.variation.ε) (0 + package.variation.ε) := by
    constructor <;> linarith [package.variation.ε_pos]
  let halfTime : Icc (0 - package.variation.ε) (0 + package.variation.ε) :=
    ⟨package.variation.ε / 2, Ioo_subset_Icc_self htime⟩
  have hselected : ContDiffOn ℝ 2
      (fun initial : E × E =>
        package.variation.selected initial halfTime) package.stateDomain := by
    have hcomposition := c2Package.selected_contDiffOn_two.continuousLinearMap_comp
      (ContinuousMap.evalCLM ℝ halfTime :
        Submission.DifferentiableFlow.IccPath
          (0 - package.variation.ε) (0 + package.variation.ε) (E × E) →L[ℝ]
          (E × E))
    convert hcomposition using 1
    funext initial
    rfl
  apply (contDiffOn_fst.prodMk hselected.fst).congr
  intro initial _
  change (initial.1, (package.jointFlow (initial, package.variation.ε / 2)).1) =
    (initial.1, (package.variation.selected initial halfTime).1)
  rw [package.jointFlow_eq_selected]
  rw [Set.projIcc_of_mem (by linarith [package.variation.ε_pos])
    (Ioo_subset_Icc_self htime)]

/-- Source-compatible `C¹` endpoint-map interface. -/
theorem coordinateEndpointPair_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state₀ : E × E}
    (package : ChartLocalFlowPackage I M p state₀ 0) :
    ContDiffOn ℝ 1 (coordinateEndpointPair I M p package)
      package.stateDomain := by
  have htime : package.variation.ε / 2 ∈
      Ioo (0 - package.variation.ε) (0 + package.variation.ε) := by
    constructor <;> linarith [package.variation.ε_pos]
  let halfTime : Icc (0 - package.variation.ε) (0 + package.variation.ε) :=
    ⟨package.variation.ε / 2, Ioo_subset_Icc_self htime⟩
  have hselected : ContDiffOn ℝ 1
      (fun initial : E × E =>
        package.variation.selected initial halfTime) package.stateDomain := by
    have hcomposition := package.selected_contDiffOn.continuousLinearMap_comp
      (ContinuousMap.evalCLM ℝ halfTime :
        Submission.DifferentiableFlow.IccPath
          (0 - package.variation.ε) (0 + package.variation.ε) (E × E) →L[ℝ]
          (E × E))
    convert hcomposition using 1
    funext initial
    rfl
  apply (contDiffOn_fst.prodMk hselected.fst).congr
  intro initial _
  change (initial.1, (package.jointFlow (initial, package.variation.ε / 2)).1) =
    (initial.1, (package.variation.selected initial halfTime).1)
  rw [package.jointFlow_eq_selected]
  rw [Set.projIcc_of_mem (by linarith [package.variation.ε_pos])
    (Ioo_subset_Icc_self htime)]

set_option maxHeartbeats 1000000 in
/-- At a constant orbit, the two-endpoint map has the expected invertible
derivative `(δu, δv) ↦ (δu, δu + (ε/2) • δv)`. -/
theorem coordinateEndpointPair_hasStrictFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (u : E) (hu : u ∈ (extChartAt I p).target)
    (package : ChartLocalFlowPackage I M p (u, 0) 0) :
    HasStrictFDerivAt (coordinateEndpointPair I M p package)
      (endpointPairLinearMap E (package.variation.ε / 2)) (u, 0) := by
  let halfTime : ℝ := package.variation.ε / 2
  have hhalfIoo : halfTime ∈
      Ioo (0 - package.variation.ε) (0 + package.variation.ε) := by
    dsimp [halfTime]
    constructor <;> linarith [package.variation.ε_pos]
  have hhalfIcc : halfTime ∈
      Icc (0 - package.variation.ε) (0 + package.variation.ε) :=
    Ioo_subset_Icc_self hhalfIoo
  let halfTimeSubtype :
      Icc (0 - package.variation.ε) (0 + package.variation.ε) :=
    ⟨halfTime, hhalfIcc⟩
  have hselectedDerivative : HasFDerivAt package.variation.selected
      (fderiv ℝ package.variation.selected (u, 0)) (u, 0) :=
    (package.variation.selected_contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
  have hevaluated := (ContinuousMap.evalCLM ℝ halfTimeSubtype).hasFDerivAt.comp
    (u, 0) hselectedDerivative
  have hselectedFlow : HasFDerivAt
      (fun initial => package.variation.selected initial halfTimeSubtype)
      (package.variation.initialVariation halfTime) (u, 0) := by
    convert hevaluated using 1
    all_goals try { apply _root_.AddCommGroup.ext; rfl }
    all_goals try { apply _root_.Module.ext; rfl }
    all_goals try { apply _root_.TopologicalSpace.ext; ext set; simp only [isOpen_iff_mem_nhds] }
    · funext initial
      rfl
    · rw [← show (halfTimeSubtype : ℝ) = halfTime by rfl]
      exact package.variation.variation_eq halfTimeSubtype
  have hjointFlow : HasFDerivAt
      (fun initial => package.jointFlow (initial, halfTime))
      (package.variation.initialVariation halfTime) (u, 0) := by
    apply hselectedFlow.congr_of_eventuallyEq
    filter_upwards [] with initial
    rw [package.jointFlow_eq_selected]
    congr 1
    apply Subtype.ext
    exact congrArg Subtype.val (Set.projIcc_of_mem _ hhalfIcc)
  have hjointContDiff : ContDiffAt ℝ 1
      (fun initial => package.jointFlow (initial, halfTime)) (u, 0) := by
    have hpair : ContDiffAt ℝ 1 (fun initial : E × E => (initial, halfTime)) (u, 0) :=
      contDiffAt_id.prodMk contDiffAt_const
    have hjointAt := (package.jointFlow_contDiffOn ((u, 0), halfTime)
      ⟨package.state₀_mem, hhalfIoo⟩).contDiffAt
        ((package.stateDomain_open.prod isOpen_Ioo).mem_nhds
          ⟨package.state₀_mem, hhalfIoo⟩)
    exact hjointAt.comp (u, 0) hpair
  have hendpointContDiff : ContDiffAt ℝ 1
      (coordinateEndpointPair I M p package) (u, 0) := by
    change ContDiffAt ℝ 1
      (fun initial : E × E =>
        (initial.1, (package.jointFlow (initial, halfTime)).1)) (u, 0)
    exact contDiffAt_fst.prodMk hjointContDiff.fst
  have hvariation := chartLocalVariation_zero_eq I M p u hu package halfTimeSubtype
  have hendpointDerivative : HasFDerivAt
      (coordinateEndpointPair I M p package)
      (endpointPairLinearMap E halfTime) (u, 0) := by
    have hpair := hasFDerivAt_fst.prodMk hjointFlow.fst
    change HasFDerivAt
      (fun initial : E × E =>
        (initial.1, (package.jointFlow (initial, halfTime)).1)) _ (u, 0)
    apply hpair.congr_fderiv
    rw [hvariation]
    ext state <;> simp [endpointPairLinearMap, zeroVelocityFlowLinearization]
    rw [show (halfTimeSubtype : ℝ) = halfTime by rfl]
  exact hendpointContDiff.hasStrictFDerivAt hendpointDerivative one_ne_zero

private noncomputable def extChartOpenPartialHomeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (p : M) : OpenPartialHomeomorph M E where
  toPartialHomeomorph := {
    toPartialEquiv := extChartAt I p
    continuousOn_toFun := continuousOn_extChartAt p
    continuousOn_invFun := continuousOn_extChartAt_symm p
  }
  open_source := isOpen_extChartAt_source p
  open_target := isOpen_extChartAt_target p

/-- A common chart-local flow together with a local inverse for the map from
an initial state to its ordered pair of endpoints. This is the totally-normal
neighborhood supplied directly by the inverse function theorem; strong
convexity is obtained only after the radial minimality argument. -/
structure TotallyNormalCoordinatePackage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) where
  center : E
  center_eq : center = extChartAt I p p
  flowPackage : ChartLocalFlowPackage I M p (center, 0) 0
  time : ℝ
  time_eq : time = flowPackage.variation.ε / 2
  time_pos : 0 < time
  time_mem : time ∈
    Ioo (0 - flowPackage.variation.ε) (0 + flowPackage.variation.ε)
  endpointEquiv : OpenPartialHomeomorph (E × E) (E × E)
  endpointEquiv_apply : ∀ initial,
    endpointEquiv initial = coordinateEndpointPair I M p flowPackage initial
  endpointEquiv_contDiffOn : ContDiffOn ℝ 1 endpointEquiv endpointEquiv.source
  endpointEquiv_symm_contDiffAt_center :
    ContDiffAt ℝ 1 endpointEquiv.symm (center, center)
  centerState_mem_source : (center, 0) ∈ endpointEquiv.source
  map_centerState : endpointEquiv (center, 0) = (center, center)
  source_subset_flowDomain : endpointEquiv.source ⊆ flowPackage.stateDomain
  pairRadius : ℝ
  pairRadius_pos : 0 < pairRadius
  pairBall_subset_target :
    ball center pairRadius ×ˢ ball center pairRadius ⊆ endpointEquiv.target

structure TotallyNormalCoordinateC2Package
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) extends TotallyNormalCoordinatePackage I M p where
  flowPackageC2 : ChartLocalFlowC2Package I M p (center, 0) 0
  flowPackageC2_toFlowPackage :
    flowPackageC2.toChartLocalFlowPackage = flowPackage
  endpointEquiv_contDiffOn_two : ContDiffOn ℝ 2 endpointEquiv endpointEquiv.source
  endpointEquiv_symm_contDiffOn :
    ContDiffOn ℝ 2 endpointEquiv.symm endpointEquiv.target

set_option maxHeartbeats 1000000 in
/-- The two-point inverse function theorem gives one neighborhood in which
every sufficiently close ordered endpoint pair has a unique chart-local
radial spray segment, lying in a common ambient chart neighborhood. -/
theorem totallyNormal_local_equiv_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) : Nonempty (TotallyNormalCoordinateC2Package I M p) := by
  let center : E := extChartAt I p p
  have hcenter : center ∈ (extChartAt I p).target := by
    simpa only [center] using mem_extChartAt_target p
  obtain ⟨flowPackageC2⟩ := exists_chartLocalFlowPackage_two I M p
    (center, (0 : E)) ⟨hcenter, Set.mem_univ _⟩ 0
  let flowPackage := flowPackageC2.toChartLocalFlowPackage
  let time : ℝ := flowPackage.variation.ε / 2
  have htimePos : 0 < time := by
    dsimp [time]
    linarith [flowPackage.variation.ε_pos]
  have htimeMem : time ∈
      Ioo (0 - flowPackage.variation.ε) (0 + flowPackage.variation.ε) := by
    dsimp [time]
    constructor <;> linarith [flowPackage.variation.ε_pos]
  have htimeNe : time ≠ 0 := ne_of_gt htimePos
  have hstrictMap := coordinateEndpointPair_hasStrictFDerivAt
    I M p center hcenter flowPackage
  have hstrictEquiv : HasStrictFDerivAt
      (coordinateEndpointPair I M p flowPackage)
      ((endpointPairLinearEquiv E time htimeNe : (E × E) ≃L[ℝ] (E × E)) :
        (E × E) →L[ℝ] (E × E)) (center, 0) := by
    apply hstrictMap.congr_fderiv
    change endpointPairLinearMap E (flowPackage.variation.ε / 2) =
      endpointPairLinearMap E time
    rfl
  let rawEquiv := hstrictEquiv.toOpenPartialHomeomorph
    (coordinateEndpointPair I M p flowPackage)
  let endpointEquiv := rawEquiv.restrOpen flowPackage.stateDomain
    flowPackage.stateDomain_open
  have hcenterSource : (center, (0 : E)) ∈ endpointEquiv.source := by
    exact ⟨hstrictEquiv.mem_toOpenPartialHomeomorph_source,
      flowPackage.state₀_mem⟩
  have htimeIcc : time ∈
      Icc (0 - flowPackage.variation.ε) (0 + flowPackage.variation.ε) :=
    Ioo_subset_Icc_self htimeMem
  let timeSubtype :
      Icc (0 - flowPackage.variation.ε) (0 + flowPackage.variation.ε) :=
    ⟨time, htimeIcc⟩
  have hselectedZero := chartLocalFlow_zero_eq I M p center flowPackage timeSubtype
  have hjointZero : flowPackage.jointFlow ((center, (0 : E)), time) = (center, 0) := by
    calc
      flowPackage.jointFlow ((center, (0 : E)), time) =
          flowPackage.variation.selected (center, 0) timeSubtype := by
        rw [flowPackage.jointFlow_eq_selected]
        congr 1
        apply Subtype.ext
        exact congrArg Subtype.val (Set.projIcc_of_mem _ htimeIcc)
      _ = (center, 0) := hselectedZero
  have hmapCenter : endpointEquiv (center, (0 : E)) = (center, center) := by
    change coordinateEndpointPair I M p flowPackage (center, (0 : E)) =
      (center, center)
    change (center, (flowPackage.jointFlow ((center, (0 : E)), time)).1) =
      (center, center)
    rw [hjointZero]
  have hcenterTarget : (center, center) ∈ endpointEquiv.target := by
    rw [← hmapCenter]
    exact endpointEquiv.map_source hcenterSource
  have hendpointContDiffOn : ContDiffOn ℝ 2 endpointEquiv endpointEquiv.source := by
    change ContDiffOn ℝ 2 (coordinateEndpointPair I M p flowPackage) endpointEquiv.source
    exact (coordinateEndpointPair_contDiffOn_two I M p flowPackageC2).mono
      (fun _ hinitial => hinitial.2)
  have hendpointDerivative : HasFDerivAt endpointEquiv
      ((endpointPairLinearEquiv E time htimeNe : (E × E) ≃L[ℝ] (E × E)) :
        (E × E) →L[ℝ] (E × E)) (center, 0) := by
    exact hstrictEquiv.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hendpointContDiffAt : ContDiffAt ℝ 2 endpointEquiv (center, 0) :=
    (hendpointContDiffOn (center, 0) hcenterSource).contDiffAt
      (endpointEquiv.open_source.mem_nhds hcenterSource)
  have hinverseCenter : endpointEquiv.symm (center, center) = (center, 0) := by
    rw [← hmapCenter]
    exact endpointEquiv.left_inv hcenterSource
  have hendpointDerivativeAtInverse : HasFDerivAt endpointEquiv
      ((endpointPairLinearEquiv E time htimeNe : (E × E) ≃L[ℝ] (E × E)) :
        (E × E) →L[ℝ] (E × E)) (endpointEquiv.symm (center, center)) := by
    simpa only [hinverseCenter] using hendpointDerivative
  have hendpointContDiffAtInverse :
      ContDiffAt ℝ 2 endpointEquiv (endpointEquiv.symm (center, center)) := by
    simpa only [hinverseCenter] using hendpointContDiffAt
  have hinverseContDiffAt : ContDiffAt ℝ 2 endpointEquiv.symm (center, center) := by
    letI : CompleteSpace E := FiniteDimensional.complete ℝ E
    exact endpointEquiv.contDiffAt_symm hcenterTarget hendpointDerivativeAtInverse
      hendpointContDiffAtInverse
  have htwoNe : (2 : ℕ∞ω) ≠ ∞ := by norm_num
  let smoothEquiv := endpointEquiv.restrContDiff ℝ 2 htwoNe
  have hsmoothCenterSource : (center, (0 : E)) ∈ smoothEquiv.source := by
    change (center, (0 : E)) ∈
      (endpointEquiv.restrContDiff ℝ 2 htwoNe).source
    rw [OpenPartialHomeomorph.restrContDiff_source]
    exact ⟨hcenterSource, hendpointContDiffAt, by
      rw [hmapCenter]
      exact hinverseContDiffAt⟩
  have hsmoothMapCenter : smoothEquiv (center, (0 : E)) = (center, center) := by
    change (endpointEquiv.restrContDiff ℝ 2 htwoNe) (center, (0 : E)) =
      (center, center)
    rw [OpenPartialHomeomorph.restrContDiff_apply]
    exact hmapCenter
  have hsmoothCenterTarget : (center, center) ∈ smoothEquiv.target := by
    rw [← hsmoothMapCenter]
    exact smoothEquiv.map_source hsmoothCenterSource
  have hsmoothContDiffOn : ContDiffOn ℝ 2 smoothEquiv smoothEquiv.source := by
    change ContDiffOn ℝ 2 (endpointEquiv.restrContDiff ℝ 2 htwoNe)
      (endpointEquiv.restrContDiff ℝ 2 htwoNe).source
    apply (endpointEquiv.contDiffOn_restrContDiff_source ℝ htwoNe).congr
    intro initial _
    exact (OpenPartialHomeomorph.restrContDiff_apply ℝ endpointEquiv 2 htwoNe initial).symm
  have hsmoothSymmContDiffOn :
      ContDiffOn ℝ 2 smoothEquiv.symm smoothEquiv.target := by
    change ContDiffOn ℝ 2 (endpointEquiv.restrContDiff ℝ 2 htwoNe).symm
      (endpointEquiv.restrContDiff ℝ 2 htwoNe).target
    apply (endpointEquiv.contDiffOn_restrContDiff_target ℝ htwoNe).congr
    intro endpoints _
    exact (OpenPartialHomeomorph.restrContDiff_symm_apply
      ℝ endpointEquiv 2 htwoNe endpoints).symm
  have hsmoothSymmContDiffAtCenter :
      ContDiffAt ℝ 1 smoothEquiv.symm (center, center) :=
    (((hsmoothSymmContDiffOn (center, center) hsmoothCenterTarget).contDiffAt
      (smoothEquiv.open_target.mem_nhds hsmoothCenterTarget)).of_le (by norm_num))
  obtain ⟨pairRadius, hpairRadius, hpairBall⟩ := Metric.mem_nhds_iff.mp
    (smoothEquiv.open_target.mem_nhds hsmoothCenterTarget)
  refine ⟨{
    toTotallyNormalCoordinatePackage := {
      center := center
      center_eq := rfl
      flowPackage := flowPackage
      time := time
      time_eq := rfl
      time_pos := htimePos
      time_mem := htimeMem
      endpointEquiv := smoothEquiv
      endpointEquiv_apply := ?_
      endpointEquiv_contDiffOn := hsmoothContDiffOn.of_le (by norm_num)
      endpointEquiv_symm_contDiffAt_center := hsmoothSymmContDiffAtCenter
      centerState_mem_source := hsmoothCenterSource
      map_centerState := hsmoothMapCenter
      source_subset_flowDomain := ?_
      pairRadius := pairRadius
      pairRadius_pos := hpairRadius
      pairBall_subset_target := ?_
    }
    flowPackageC2 := flowPackageC2
    flowPackageC2_toFlowPackage := rfl
    endpointEquiv_contDiffOn_two := hsmoothContDiffOn
    endpointEquiv_symm_contDiffOn := hsmoothSymmContDiffOn
  }⟩
  · intro initial
    exact OpenPartialHomeomorph.restrContDiff_apply ℝ endpointEquiv 2 htwoNe initial
  · intro initial hinitial
    change initial ∈ (endpointEquiv.restrContDiff ℝ 2 htwoNe).source at hinitial
    rw [OpenPartialHomeomorph.restrContDiff_source] at hinitial
    exact hinitial.1.2
  · intro endpoints hendpoints
    apply hpairBall
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt hendpoints.1 hendpoints.2

/-- The lower-order totally-normal coordinate package. -/
theorem totallyNormal_local_equiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) : Nonempty (TotallyNormalCoordinatePackage I M p) := by
  obtain ⟨package⟩ := totallyNormal_local_equiv_two I M p
  exact ⟨package.toTotallyNormalCoordinatePackage⟩

/-- The zero tangent state over the center of a totally-normal coordinate
package. -/
noncomputable def zeroTangentState
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) :
    TangentBundle I M :=
  ⟨p, (0 : E)⟩

namespace TotallyNormalCoordinatePackage

theorem zeroState_coordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p) :
    GeodesicODE.centeredStateCoordinates I (zeroTangentState I p) =
      (package.center, 0) := by
  ext
  · exact package.center_eq.symm
  · rfl

/-- The coordinate flow package reconstructed intrinsically at the zero
tangent state over the center. -/
noncomputable def intrinsicFlowPackage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p) :
    IntrinsicLocalFlowPackage I M (zeroTangentState I p) 0 where
  coordinatePackage := package.zeroState_coordinates.symm ▸ package.flowPackage

end TotallyNormalCoordinatePackage

private theorem cast_chartLocalFlowPackage_stateDomain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state state' : E × E} (hstate : state = state')
    (package : ChartLocalFlowPackage I M p state 0) :
    (hstate ▸ package).stateDomain = package.stateDomain := by
  subst state'
  rfl

private theorem coordinate_mem_zeroState_tangentTarget
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M}
    {coordinate : E × E}
    (hcoordinate : coordinate.1 ∈ (extChartAt I p).target) :
    coordinate ∈ (extChartAt I.tangent (zeroTangentState I p)).target := by
  rw [extChartAt_target] at hcoordinate ⊢
  rcases hcoordinate with ⟨hchart, ⟨base, hbase⟩⟩
  constructor
  · apply (TangentBundle.mem_chart_target_iff
      (I.tangent.symm coordinate) (zeroTangentState I p)).2
    change I.symm coordinate.1 ∈ (chartAt H p).target
    exact hchart
  · refine ⟨(base, coordinate.2), ?_⟩
    change (I base, coordinate.2) = coordinate
    exact Prod.ext hbase rfl

theorem _root_.Submission.GeodesicFlow.ChartLocalFlowPackage.stateDomain_fst_mem_chartTarget
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} {state₀ : E × E} {t₀ : ℝ}
    (package : ChartLocalFlowPackage I M p state₀ t₀)
    {initial : E × E} (hinitial : initial ∈ package.stateDomain) :
    initial.1 ∈ (extChartAt I p).target := by
  let t₀Icc : Icc (t₀ - package.variation.ε)
      (t₀ + package.variation.ε) :=
    ⟨t₀, by constructor <;> linarith [package.variation.ε_pos]⟩
  have hmem := package.selected_mem_chart initial hinitial t₀Icc
  have hselectedEq : package.variation.selected initial t₀Icc = initial := by
    calc
      package.variation.selected initial t₀Icc =
          package.jointFlow (initial, t₀) := by
        rw [package.jointFlow_eq_selected]
        congr 1
        exact (Set.projIcc_of_mem _ t₀Icc.2).symm
      _ = package.variation.flow (initial, t₀) :=
        package.jointFlow_eq_flow (initial, t₀) ⟨hinitial, t₀Icc.2⟩
      _ = initial := package.flow_initial initial hinitial
  rw [hselectedEq] at hmem
  exact hmem.1

private noncomputable def totallyNormalManifoldEquivCore
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (package : TotallyNormalCoordinatePackage I M p) :
    OpenPartialHomeomorph (TangentBundle I M) (M × M) :=
  ((extChartOpenPartialHomeomorph I.tangent (zeroTangentState I p)).trans
      package.endpointEquiv).trans
    ((extChartOpenPartialHomeomorph I p).prod
      (extChartOpenPartialHomeomorph I p)).symm

/-- The manifold neighborhood represented by the coordinate pair ball. -/
noncomputable def totallyNormalNeighborhood
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p) : Set M :=
  (chartAt H p).source ∩
    extChartAt I p ⁻¹' ball package.center package.pairRadius

/-- A single manifold normal neighborhood, its transported two-endpoint
equivalence, and second-order regularity in both directions. -/
structure TotallyNormalManifoldC2Package
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) where
  coordinatePackage : TotallyNormalCoordinateC2Package I M p
  endpointEquiv : OpenPartialHomeomorph (TangentBundle I M) (M × M)
  endpointEquiv_eq : endpointEquiv =
    totallyNormalManifoldEquivCore I M p coordinatePackage.toTotallyNormalCoordinatePackage
  neighborhood_prod_subset_target :
    totallyNormalNeighborhood coordinatePackage.toTotallyNormalCoordinatePackage ×ˢ
      totallyNormalNeighborhood coordinatePackage.toTotallyNormalCoordinatePackage ⊆
        endpointEquiv.target
  source_subset_stateDomain : endpointEquiv.source ⊆
    coordinatePackage.toTotallyNormalCoordinatePackage.intrinsicFlowPackage.stateDomain
  endpointEquiv_contMDiffOn_two :
    ContMDiffOn I.tangent (I.prod I) 2 endpointEquiv endpointEquiv.source
  endpointEquiv_symm_contMDiffOn_two :
    ContMDiffOn (I.prod I) I.tangent 2 endpointEquiv.symm endpointEquiv.target

theorem totallyNormalNeighborhood_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p) :
    IsOpen (totallyNormalNeighborhood package) :=
  isOpen_extChartAt_preimage p isOpen_ball

theorem center_mem_totallyNormalNeighborhood
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p) :
    p ∈ totallyNormalNeighborhood package := by
  constructor
  · rw [← extChartAt_source I p]
    exact mem_extChartAt_source p
  · rw [package.center_eq]
    exact mem_ball_self package.pairRadius_pos

set_option maxHeartbeats 1000000 in
/-- Transport the common coordinate two-endpoint equivalence through the
tangent and base charts. -/
theorem totallyNormal_manifold_local_equiv_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) : Nonempty (TotallyNormalManifoldC2Package I M p) := by
  obtain ⟨coordinatePackage⟩ := totallyNormal_local_equiv_two I M p
  let package := coordinatePackage.toTotallyNormalCoordinatePackage
  let tangentChart := extChartOpenPartialHomeomorph I.tangent (zeroTangentState I p)
  let baseChart := extChartOpenPartialHomeomorph I p
  let endpointEquiv := totallyNormalManifoldEquivCore I M p package
  have hsourceState : endpointEquiv.source ⊆
      package.intrinsicFlowPackage.stateDomain := by
    intro initial hinitial
    change initial ∈
      ((tangentChart.trans package.endpointEquiv).trans
        (baseChart.prod baseChart).symm).source at hinitial
    rw [OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.trans_source] at hinitial
    refine ⟨?_, ?_⟩
    · simpa only [tangentChart, extChartOpenPartialHomeomorph,
        extChartAt_source] using hinitial.1.1
    · have hdomains : package.intrinsicFlowPackage.coordinatePackage.stateDomain =
          package.flowPackage.stateDomain := by
        exact cast_chartLocalFlowPackage_stateDomain I M p
          package.zeroState_coordinates.symm package.flowPackage
      change tangentChart initial ∈
        package.intrinsicFlowPackage.coordinatePackage.stateDomain
      rw [hdomains]
      exact package.source_subset_flowDomain hinitial.1.2
  have htarget : totallyNormalNeighborhood package ×ˢ
      totallyNormalNeighborhood package ⊆ endpointEquiv.target := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hxBall : extChartAt I p x ∈ ball package.center package.pairRadius := hx.2
    have hyBall : extChartAt I p y ∈ ball package.center package.pairRadius := hy.2
    let coordinateInitial := package.endpointEquiv.symm
      (extChartAt I p x, extChartAt I p y)
    have hcoordinateSource : coordinateInitial ∈ package.endpointEquiv.source :=
      package.endpointEquiv.map_target (package.pairBall_subset_target ⟨hxBall, hyBall⟩)
    have hcoordinatePosition : coordinateInitial.1 ∈ (extChartAt I p).target :=
      package.flowPackage.stateDomain_fst_mem_chartTarget
        (package.source_subset_flowDomain hcoordinateSource)
    have hcoordinateTangent : coordinateInitial ∈
        (extChartAt I.tangent (zeroTangentState I p)).target :=
      coordinate_mem_zeroState_tangentTarget hcoordinatePosition
    let initial := (extChartAt I.tangent (zeroTangentState I p)).symm coordinateInitial
    have hinitialTangent : initial ∈ tangentChart.source := by
      change initial ∈ (extChartAt I.tangent (zeroTangentState I p)).source
      exact (extChartAt I.tangent (zeroTangentState I p)).map_target hcoordinateTangent
    have hinitialCoordinate : tangentChart initial = coordinateInitial := by
      change extChartAt I.tangent (zeroTangentState I p) initial = coordinateInitial
      exact (extChartAt I.tangent (zeroTangentState I p)).right_inv hcoordinateTangent
    have hendpointsCoordinate : package.endpointEquiv coordinateInitial =
        (extChartAt I p x, extChartAt I p y) := by
      exact package.endpointEquiv.right_inv
        (package.pairBall_subset_target ⟨hxBall, hyBall⟩)
    have hendpointsBaseTarget :
        (extChartAt I p x, extChartAt I p y) ∈ (baseChart.prod baseChart).target := by
      rw [OpenPartialHomeomorph.prod_target]
      exact ⟨(extChartAt I p).map_source (by
          simpa only [extChartAt_source] using hx.1),
        (extChartAt I p).map_source (by
          simpa only [extChartAt_source] using hy.1)⟩
    have hinitialSource : initial ∈ endpointEquiv.source := by
      change initial ∈
        ((tangentChart.trans package.endpointEquiv).trans
          (baseChart.prod baseChart).symm).source
      rw [OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.trans_source]
      refine ⟨⟨hinitialTangent, ?_⟩, ?_⟩
      · change tangentChart initial ∈ package.endpointEquiv.source
        rw [hinitialCoordinate]
        exact hcoordinateSource
      · change package.endpointEquiv (tangentChart initial) ∈
          (baseChart.prod baseChart).symm.source
        rw [OpenPartialHomeomorph.symm_source, hinitialCoordinate,
          hendpointsCoordinate]
        exact hendpointsBaseTarget
    have hmap : endpointEquiv initial = (x, y) := by
      change (baseChart.prod baseChart).symm
          (package.endpointEquiv (tangentChart initial)) = (x, y)
      rw [hinitialCoordinate, hendpointsCoordinate]
      have hxySource : (x, y) ∈ (baseChart.prod baseChart).source := by
        rw [OpenPartialHomeomorph.prod_source]
        constructor
        · change x ∈ baseChart.source
          simpa only [baseChart, extChartOpenPartialHomeomorph,
            extChartAt_source] using hx.1
        · change y ∈ baseChart.source
          simpa only [baseChart, extChartOpenPartialHomeomorph,
            extChartAt_source] using hy.1
      exact (baseChart.prod baseChart).left_inv hxySource
    rw [← hmap]
    exact endpointEquiv.map_source hinitialSource
  have hforward : ContMDiffOn I.tangent (I.prod I) 2 endpointEquiv
      endpointEquiv.source := by
    let domain := endpointEquiv.source
    have htangent : ContMDiffOn I.tangent 𝓘(ℝ, E × E) 2 tangentChart domain := by
      exact (contMDiffOn_extChartAt (I := I.tangent)).mono (fun initial hinitial => by
        change initial ∈
          ((tangentChart.trans package.endpointEquiv).trans
            (baseChart.prod baseChart).symm).source at hinitial
        rw [OpenPartialHomeomorph.trans_source,
          OpenPartialHomeomorph.trans_source] at hinitial
        rw [← extChartAt_source I.tangent]
        change initial ∈ tangentChart.source
        exact hinitial.1.1)
    have hcoordinate : ContMDiffOn I.tangent 𝓘(ℝ, E × E) 2
        (fun initial => package.endpointEquiv (tangentChart initial)) domain := by
      exact coordinatePackage.endpointEquiv_contDiffOn_two.contMDiffOn.comp
        htangent (fun initial hinitial => by
          change initial ∈
            ((tangentChart.trans package.endpointEquiv).trans
              (baseChart.prod baseChart).symm).source at hinitial
          rw [OpenPartialHomeomorph.trans_source,
            OpenPartialHomeomorph.trans_source] at hinitial
          exact hinitial.1.2)
    have hbaseInverseFirst : ContMDiffOn 𝓘(ℝ, E × E) I 2
        (fun endpoints : E × E => (extChartAt I p).symm endpoints.1)
        ((extChartAt I p).target ×ˢ (extChartAt I p).target) :=
      (contMDiffOn_extChartAt_symm p).comp contDiffOn_fst.contMDiffOn
        (fun _ hendpoints => hendpoints.1)
    have hbaseInverseSecond : ContMDiffOn 𝓘(ℝ, E × E) I 2
        (fun endpoints : E × E => (extChartAt I p).symm endpoints.2)
        ((extChartAt I p).target ×ˢ (extChartAt I p).target) :=
      (contMDiffOn_extChartAt_symm p).comp contDiffOn_snd.contMDiffOn
        (fun _ hendpoints => hendpoints.2)
    have hbaseInverse : ContMDiffOn 𝓘(ℝ, E × E) (I.prod I) 2
        (fun endpoints : E × E =>
          ((extChartAt I p).symm endpoints.1, (extChartAt I p).symm endpoints.2))
        ((extChartAt I p).target ×ˢ (extChartAt I p).target) :=
      hbaseInverseFirst.prodMk hbaseInverseSecond
    have hcomposed := hbaseInverse.comp hcoordinate (fun initial hinitial => by
      change initial ∈
        ((tangentChart.trans package.endpointEquiv).trans
          (baseChart.prod baseChart).symm).source at hinitial
      rw [OpenPartialHomeomorph.trans_source] at hinitial
      have hmaps := hinitial.2
      change package.endpointEquiv (tangentChart initial) ∈
        (baseChart.prod baseChart).symm.source at hmaps
      rw [OpenPartialHomeomorph.symm_source,
        OpenPartialHomeomorph.prod_target] at hmaps
      exact hmaps)
    apply hcomposed.congr
    intro initial _
    rfl
  have hinverse : ContMDiffOn (I.prod I) I.tangent 2 endpointEquiv.symm
      endpointEquiv.target := by
    let domain := endpointEquiv.target
    have hbaseFirst : ContMDiffOn (I.prod I) 𝓘(ℝ, E) 2
        (fun endpoints : M × M => extChartAt I p endpoints.1) domain := by
      exact (contMDiffOn_extChartAt (I := I)).comp contMDiffOn_fst
        (fun endpoints hendpoints => by
          change endpoints ∈
            ((tangentChart.trans package.endpointEquiv).trans
              (baseChart.prod baseChart).symm).target at hendpoints
          rw [OpenPartialHomeomorph.trans_target] at hendpoints
          rw [← extChartAt_source I]
          exact hendpoints.1.1)
    have hbaseSecond : ContMDiffOn (I.prod I) 𝓘(ℝ, E) 2
        (fun endpoints : M × M => extChartAt I p endpoints.2) domain := by
      exact (contMDiffOn_extChartAt (I := I)).comp contMDiffOn_snd
        (fun endpoints hendpoints => by
          change endpoints ∈
            ((tangentChart.trans package.endpointEquiv).trans
              (baseChart.prod baseChart).symm).target at hendpoints
          rw [OpenPartialHomeomorph.trans_target] at hendpoints
          rw [← extChartAt_source I]
          exact hendpoints.1.2)
    have hbase : ContMDiffOn (I.prod I) 𝓘(ℝ, E × E) 2
        (fun endpoints : M × M =>
          (extChartAt I p endpoints.1, extChartAt I p endpoints.2)) domain :=
      hbaseFirst.prodMk_space hbaseSecond
    have hcoordinateInverse : ContMDiffOn (I.prod I) 𝓘(ℝ, E × E) 2
        (fun endpoints => package.endpointEquiv.symm
          (extChartAt I p endpoints.1, extChartAt I p endpoints.2)) domain := by
      exact coordinatePackage.endpointEquiv_symm_contDiffOn.contMDiffOn.comp
        hbase (fun endpoints hendpoints => by
          change endpoints ∈
            ((tangentChart.trans package.endpointEquiv).trans
              (baseChart.prod baseChart).symm).target at hendpoints
          rw [OpenPartialHomeomorph.trans_target,
            OpenPartialHomeomorph.trans_target] at hendpoints
          exact hendpoints.2.1)
    have htangentInverse : ContMDiffOn 𝓘(ℝ, E × E) I.tangent 2
        (extChartAt I.tangent (zeroTangentState I p)).symm
        (extChartAt I.tangent (zeroTangentState I p)).target :=
      contMDiffOn_extChartAt_symm (zeroTangentState I p)
    have hcomposed := htangentInverse.comp hcoordinateInverse
      (fun endpoints hendpoints => by
        change endpoints ∈
          ((tangentChart.trans package.endpointEquiv).trans
            (baseChart.prod baseChart).symm).target at hendpoints
        rw [OpenPartialHomeomorph.trans_target,
          OpenPartialHomeomorph.trans_target] at hendpoints
        have hmaps := hendpoints.2.2
        change package.endpointEquiv.symm
          ((baseChart.prod baseChart).symm.symm endpoints) ∈ tangentChart.target at hmaps
        exact hmaps)
    apply hcomposed.congr
    intro endpoints _
    rfl
  exact ⟨{
    coordinatePackage := coordinatePackage
    endpointEquiv := endpointEquiv
    endpointEquiv_eq := rfl
    neighborhood_prod_subset_target := htarget
    source_subset_stateDomain := hsourceState
    endpointEquiv_contMDiffOn_two := hforward
    endpointEquiv_symm_contMDiffOn_two := hinverse
  }⟩

namespace TotallyNormalCoordinatePackage

noncomputable def initialState
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    (x y : E) : E × E :=
  package.endpointEquiv.symm (x, y)

theorem endpoints_mem_target
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x y : E} (hx : x ∈ ball package.center package.pairRadius)
    (hy : y ∈ ball package.center package.pairRadius) :
    (x, y) ∈ package.endpointEquiv.target :=
  package.pairBall_subset_target ⟨hx, hy⟩

theorem initialState_mem_source
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x y : E} (hx : x ∈ ball package.center package.pairRadius)
    (hy : y ∈ ball package.center package.pairRadius) :
    package.initialState x y ∈ package.endpointEquiv.source :=
  package.endpointEquiv.map_target (package.endpoints_mem_target hx hy)

theorem initialState_mem_flowDomain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x y : E} (hx : x ∈ ball package.center package.pairRadius)
    (hy : y ∈ ball package.center package.pairRadius) :
    package.initialState x y ∈ package.flowPackage.stateDomain :=
  package.source_subset_flowDomain (package.initialState_mem_source hx hy)

theorem endpointPair_initialState
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x y : E} (hx : x ∈ ball package.center package.pairRadius)
    (hy : y ∈ ball package.center package.pairRadius) :
    coordinateEndpointPair I M p package.flowPackage (package.initialState x y) =
      (x, y) := by
  rw [← package.endpointEquiv_apply]
  exact package.endpointEquiv.right_inv (package.endpoints_mem_target hx hy)

theorem initialState_fst
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x y : E} (hx : x ∈ ball package.center package.pairRadius)
    (hy : y ∈ ball package.center package.pairRadius) :
    (package.initialState x y).1 = x := by
  have h := congrArg Prod.fst (package.endpointPair_initialState hx hy)
  simpa only [coordinateEndpointPair] using h

theorem terminalPosition
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x y : E} (hx : x ∈ ball package.center package.pairRadius)
    (hy : y ∈ ball package.center package.pairRadius) :
    (package.flowPackage.jointFlow
      (package.initialState x y, package.time)).1 = y := by
  have h := congrArg Prod.snd (package.endpointPair_initialState hx hy)
  rw [package.time_eq]
  simpa only [coordinateEndpointPair] using h

noncomputable def radialState
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    (x y : E) (time : ℝ) : E × E :=
  package.flowPackage.jointFlow (package.initialState x y, time)

theorem radialState_hasDerivWithinAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x y : E} (hx : x ∈ ball package.center package.pairRadius)
    (hy : y ∈ ball package.center package.pairRadius)
    {time : ℝ} (htime : time ∈
      Icc (0 - package.flowPackage.variation.ε)
        (0 + package.flowPackage.variation.ε)) :
    HasDerivWithinAt (package.radialState x y)
      (Submission.GeodesicODE.coordinateField I M p
        (package.radialState x y time))
      (Icc (0 - package.flowPackage.variation.ε)
        (0 + package.flowPackage.variation.ε)) time := by
  have hflow := package.flowPackage.flow_hasDerivWithinAt
    (package.initialState x y) (package.initialState_mem_flowDomain hx hy) time htime
  have heq : Set.EqOn (package.radialState x y)
      (fun nearby => package.flowPackage.variation.flow
        (package.initialState x y, nearby))
      (Icc (0 - package.flowPackage.variation.ε)
        (0 + package.flowPackage.variation.ε)) := by
    intro nearby hnearby
    exact package.flowPackage.jointFlow_eq_flow
      (package.initialState x y, nearby) ⟨package.initialState_mem_flowDomain hx hy,
        hnearby⟩
  rw [heq htime]
  exact hflow.congr heq (heq htime)

theorem radialState_mem_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x y : E} (hx : x ∈ ball package.center package.pairRadius)
    (hy : y ∈ ball package.center package.pairRadius)
    (time : Icc (0 - package.flowPackage.variation.ε)
      (0 + package.flowPackage.variation.ε)) :
    package.radialState x y time ∈
      (extChartAt I p).target ×ˢ (Set.univ : Set E) := by
  rw [radialState, package.flowPackage.jointFlow_eq_selected]
  exact package.flowPackage.selected_mem_chart (package.initialState x y)
    (package.initialState_mem_flowDomain hx hy) _

theorem initialState_unique
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x y : E} (hx : x ∈ ball package.center package.pairRadius)
    (hy : y ∈ ball package.center package.pairRadius)
    {initial : E × E} (hinitial : initial ∈ package.endpointEquiv.source)
    (hendpoints : coordinateEndpointPair I M p package.flowPackage initial = (x, y)) :
    initial = package.initialState x y := by
  apply package.endpointEquiv.injOn hinitial (package.initialState_mem_source hx hy)
  rw [package.endpointEquiv_apply, package.endpointEquiv_apply,
    hendpoints, package.endpointPair_initialState hx hy]

theorem initialState_self
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x : E} (hx : x ∈ ball package.center package.pairRadius)
    (hzero : (x, 0) ∈ package.endpointEquiv.source) :
    package.initialState x x = (x, 0) := by
  symm
  apply package.initialState_unique hx hx hzero
  unfold coordinateEndpointPair
  have htime : package.flowPackage.variation.ε / 2 ∈
      Icc (0 - package.flowPackage.variation.ε)
        (0 + package.flowPackage.variation.ε) := by
    rw [← package.time_eq]
    exact Ioo_subset_Icc_self package.time_mem
  rw [chartLocalFlow_zeroVelocity_jointFlow_eq I M p package.flowPackage
    (package.source_subset_flowDomain hzero) htime]

end TotallyNormalCoordinatePackage

private theorem cast_chartLocalFlowPackage_jointFlow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state state' : E × E} (hstate : state = state')
    (package : ChartLocalFlowPackage I M p state 0) :
    (hstate ▸ package).jointFlow = package.jointFlow := by
  subst state'
  rfl

private theorem cast_chartLocalFlowPackage_epsilon
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state state' : E × E} (hstate : state = state')
    (package : ChartLocalFlowPackage I M p state 0) :
    (hstate ▸ package).variation.ε = package.variation.ε := by
  subst state'
  rfl

namespace TotallyNormalCoordinatePackage

theorem intrinsicFlowPackage_stateDomain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p) :
    package.intrinsicFlowPackage.coordinatePackage.stateDomain =
      package.flowPackage.stateDomain :=
  cast_chartLocalFlowPackage_stateDomain I M p package.zeroState_coordinates.symm
    package.flowPackage

theorem intrinsicFlowPackage_jointFlow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p) :
    package.intrinsicFlowPackage.coordinatePackage.jointFlow =
      package.flowPackage.jointFlow :=
  cast_chartLocalFlowPackage_jointFlow I M p package.zeroState_coordinates.symm
    package.flowPackage

theorem intrinsicFlowPackage_epsilon
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p) :
    package.intrinsicFlowPackage.coordinatePackage.variation.ε =
      package.flowPackage.variation.ε :=
  cast_chartLocalFlowPackage_epsilon I M p package.zeroState_coordinates.symm
    package.flowPackage

end TotallyNormalCoordinatePackage

namespace TotallyNormalManifoldC2Package

noncomputable def neighborhood
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p) : Set M :=
  totallyNormalNeighborhood package.coordinatePackage.toTotallyNormalCoordinatePackage

theorem neighborhood_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p) :
    IsOpen package.neighborhood :=
  totallyNormalNeighborhood_open _

theorem center_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p) :
    p ∈ package.neighborhood :=
  center_mem_totallyNormalNeighborhood _

noncomputable def intrinsicFlowPackage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p) :
    IntrinsicLocalFlowPackage I M (zeroTangentState I p) 0 :=
  package.coordinatePackage.toTotallyNormalCoordinatePackage.intrinsicFlowPackage

noncomputable def initialState
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p)
    (x y : M) : TangentBundle I M :=
  (extChartAt I.tangent (zeroTangentState I p)).symm
    (package.coordinatePackage.toTotallyNormalCoordinatePackage.initialState
      (extChartAt I p x) (extChartAt I p y))

theorem endpoints_mem_target
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p)
    {x y : M} (hx : x ∈ package.neighborhood) (hy : y ∈ package.neighborhood) :
    (x, y) ∈ package.endpointEquiv.target :=
  package.neighborhood_prod_subset_target ⟨hx, hy⟩

theorem initialState_mem_source
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p)
    {x y : M} (hx : x ∈ package.neighborhood) (hy : y ∈ package.neighborhood) :
    package.initialState x y ∈ package.endpointEquiv.source := by
  rw [package.endpointEquiv_eq]
  let coordinatePackage := package.coordinatePackage.toTotallyNormalCoordinatePackage
  let tangentChart := extChartOpenPartialHomeomorph I.tangent (zeroTangentState I p)
  let baseChart := extChartOpenPartialHomeomorph I p
  let coordinateInitial := coordinatePackage.initialState
    (extChartAt I p x) (extChartAt I p y)
  have hxBall : extChartAt I p x ∈
      ball coordinatePackage.center coordinatePackage.pairRadius := hx.2
  have hyBall : extChartAt I p y ∈
      ball coordinatePackage.center coordinatePackage.pairRadius := hy.2
  have hcoordinateSource : coordinateInitial ∈ coordinatePackage.endpointEquiv.source :=
    coordinatePackage.initialState_mem_source hxBall hyBall
  have hcoordinatePosition : coordinateInitial.1 ∈ (extChartAt I p).target :=
    coordinatePackage.flowPackage.stateDomain_fst_mem_chartTarget
      (coordinatePackage.source_subset_flowDomain hcoordinateSource)
  have hcoordinateTangent : coordinateInitial ∈
      (extChartAt I.tangent (zeroTangentState I p)).target :=
    coordinate_mem_zeroState_tangentTarget hcoordinatePosition
  have hinitialTangent : package.initialState x y ∈ tangentChart.source := by
    change (extChartAt I.tangent (zeroTangentState I p)).symm coordinateInitial ∈
      (extChartAt I.tangent (zeroTangentState I p)).source
    exact (extChartAt I.tangent (zeroTangentState I p)).map_target hcoordinateTangent
  have hinitialCoordinate : tangentChart (package.initialState x y) = coordinateInitial := by
    exact (extChartAt I.tangent (zeroTangentState I p)).right_inv hcoordinateTangent
  have hendpointsCoordinate : coordinatePackage.endpointEquiv coordinateInitial =
      (extChartAt I p x, extChartAt I p y) := by
    rw [coordinatePackage.endpointEquiv_apply]
    exact coordinatePackage.endpointPair_initialState hxBall hyBall
  change package.initialState x y ∈
    ((tangentChart.trans coordinatePackage.endpointEquiv).trans
      (baseChart.prod baseChart).symm).source
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
  refine ⟨⟨hinitialTangent, ?_⟩, ?_⟩
  · change tangentChart (package.initialState x y) ∈ coordinatePackage.endpointEquiv.source
    rw [hinitialCoordinate]
    exact hcoordinateSource
  · change coordinatePackage.endpointEquiv (tangentChart (package.initialState x y)) ∈
      (baseChart.prod baseChart).symm.source
    rw [OpenPartialHomeomorph.symm_source, hinitialCoordinate, hendpointsCoordinate,
      OpenPartialHomeomorph.prod_target]
    exact ⟨(extChartAt I p).map_source (by
        simpa only [extChartAt_source] using hx.1),
      (extChartAt I p).map_source (by
        simpa only [extChartAt_source] using hy.1)⟩

private theorem tangentChart_symm_fst
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} {coordinate : E × E}
    (hcoordinate : coordinate ∈
      (extChartAt I.tangent (zeroTangentState I p)).target) :
    ((extChartAt I.tangent (zeroTangentState I p)).symm coordinate).1 =
      (extChartAt I p).symm coordinate.1 := by
  let state := (extChartAt I.tangent (zeroTangentState I p)).symm coordinate
  have hstateSource : state ∈
      (extChartAt I.tangent (zeroTangentState I p)).source :=
    (extChartAt I.tangent (zeroTangentState I p)).map_target hcoordinate
  have hstateBaseSource : state.1 ∈ (extChartAt I p).source := by
    rw [extChartAt_source]
    exact (TangentBundle.mem_chart_source_iff state
      (zeroTangentState I p)).mp (by
        simpa only [extChartAt_source] using hstateSource)
  have hright :=
    (extChartAt I.tangent (zeroTangentState I p)).right_inv hcoordinate
  have hfirst := congrArg Prod.fst hright
  rw [GeodesicODE.extChartAt_tangent_apply] at hfirst
  calc
    state.1 = (extChartAt I p).symm (extChartAt I p state.1) :=
      ((extChartAt I p).left_inv hstateBaseSource).symm
    _ = (extChartAt I p).symm coordinate.1 := congrArg _ hfirst

/-- On its transported source, the manifold endpoint equivalence is exactly
the pair of base projections of the shared intrinsic flow at the initial and
package endpoint times. -/
theorem endpointEquiv_eq_flowEndpoints
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p)
    {initial : TangentBundle I M} (hinitial : initial ∈ package.endpointEquiv.source) :
    package.endpointEquiv initial =
      ((package.intrinsicFlowPackage.flow initial 0).1,
        (package.intrinsicFlowPackage.flow initial
          package.coordinatePackage.toTotallyNormalCoordinatePackage.time).1) := by
  let coordinatePackage := package.coordinatePackage.toTotallyNormalCoordinatePackage
  let tangentChart := extChartOpenPartialHomeomorph I.tangent (zeroTangentState I p)
  let baseChart := extChartOpenPartialHomeomorph I p
  let coordinateInitial := extChartAt I.tangent (zeroTangentState I p) initial
  have hstateDomain := package.source_subset_stateDomain hinitial
  have htransportSource := hinitial
  rw [package.endpointEquiv_eq] at htransportSource
  change initial ∈
    ((tangentChart.trans coordinatePackage.endpointEquiv).trans
      (baseChart.prod baseChart).symm).source at htransportSource
  rw [OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.trans_source] at htransportSource
  have hinitialChart : initial ∈
      (extChartAt I.tangent (zeroTangentState I p)).source := by
    exact htransportSource.1.1
  have hcoordinateSource : coordinateInitial ∈
      coordinatePackage.endpointEquiv.source :=
    htransportSource.1.2
  have hcoordinateTarget : coordinateInitial ∈
      (extChartAt I.tangent (zeroTangentState I p)).target :=
    (extChartAt I.tangent (zeroTangentState I p)).map_source hinitialChart
  have hinitialBase : (extChartAt I p).symm coordinateInitial.1 = initial.1 := by
    have hrecover := tangentChart_symm_fst hcoordinateTarget
    have hleft :=
      (extChartAt I.tangent (zeroTangentState I p)).left_inv hinitialChart
    rw [hleft] at hrecover
    exact hrecover.symm
  have htime : coordinatePackage.time ∈ Icc
      (0 - coordinatePackage.flowPackage.variation.ε)
      (0 + coordinatePackage.flowPackage.variation.ε) :=
    Ioo_subset_Icc_self coordinatePackage.time_mem
  have hjointPosition :
      (coordinatePackage.flowPackage.jointFlow
        (coordinateInitial, coordinatePackage.time)).1 ∈ (extChartAt I p).target := by
    rw [coordinatePackage.flowPackage.jointFlow_eq_selected]
    exact (coordinatePackage.flowPackage.selected_mem_chart coordinateInitial
      (coordinatePackage.source_subset_flowDomain hcoordinateSource) _).1
  have hjointTarget : coordinatePackage.flowPackage.jointFlow
      (coordinateInitial, coordinatePackage.time) ∈
      (extChartAt I.tangent (zeroTangentState I p)).target :=
    coordinate_mem_zeroState_tangentTarget hjointPosition
  have hterminalBase :
      (extChartAt I p).symm
          (coordinatePackage.flowPackage.jointFlow
            (coordinateInitial, coordinatePackage.time)).1 =
        (package.intrinsicFlowPackage.flow initial coordinatePackage.time).1 := by
    have hflowEq : package.intrinsicFlowPackage.flow initial coordinatePackage.time =
        (extChartAt I.tangent (zeroTangentState I p)).symm
          (coordinatePackage.flowPackage.jointFlow
            (coordinateInitial, coordinatePackage.time)) := by
      unfold IntrinsicLocalFlowPackage.flow
      change (extChartAt I.tangent (zeroTangentState I p)).symm
          (coordinatePackage.intrinsicFlowPackage.coordinatePackage.jointFlow
            (coordinateInitial, coordinatePackage.time)) = _
      rw [coordinatePackage.intrinsicFlowPackage_jointFlow]
    rw [hflowEq]
    exact (tangentChart_symm_fst hjointTarget).symm
  have hinitialFlow : package.intrinsicFlowPackage.flow initial 0 = initial :=
    package.intrinsicFlowPackage.flow_initial hstateDomain
  rw [package.endpointEquiv_eq]
  change ((extChartAt I p).symm
      (coordinatePackage.endpointEquiv coordinateInitial).1,
    (extChartAt I p).symm
      (coordinatePackage.endpointEquiv coordinateInitial).2) = _
  rw [coordinatePackage.endpointEquiv_apply]
  change ((extChartAt I p).symm coordinateInitial.1,
    (extChartAt I p).symm
      (coordinatePackage.flowPackage.jointFlow
        (coordinateInitial, coordinatePackage.flowPackage.variation.ε / 2)).1) = _
  rw [← coordinatePackage.time_eq, hinitialBase, hterminalBase, hinitialFlow]

theorem endpointEquiv_initialState
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p)
    {x y : M} (hx : x ∈ package.neighborhood) (hy : y ∈ package.neighborhood) :
    package.endpointEquiv (package.initialState x y) = (x, y) := by
  let coordinatePackage := package.coordinatePackage.toTotallyNormalCoordinatePackage
  let coordinateInitial := coordinatePackage.initialState
    (extChartAt I p x) (extChartAt I p y)
  have hxBall : extChartAt I p x ∈
      ball coordinatePackage.center coordinatePackage.pairRadius := hx.2
  have hyBall : extChartAt I p y ∈
      ball coordinatePackage.center coordinatePackage.pairRadius := hy.2
  have hcoordinateSource : coordinateInitial ∈ coordinatePackage.endpointEquiv.source :=
    coordinatePackage.initialState_mem_source hxBall hyBall
  have hcoordinatePosition : coordinateInitial.1 ∈ (extChartAt I p).target :=
    coordinatePackage.flowPackage.stateDomain_fst_mem_chartTarget
      (coordinatePackage.source_subset_flowDomain hcoordinateSource)
  have hcoordinateTangent : coordinateInitial ∈
      (extChartAt I.tangent (zeroTangentState I p)).target :=
    coordinate_mem_zeroState_tangentTarget hcoordinatePosition
  have hinitialCoordinate :
      extChartAt I.tangent (zeroTangentState I p) (package.initialState x y) =
        coordinateInitial :=
    (extChartAt I.tangent (zeroTangentState I p)).right_inv hcoordinateTangent
  have hendpointsCoordinate : coordinatePackage.endpointEquiv coordinateInitial =
      (extChartAt I p x, extChartAt I p y) := by
    rw [coordinatePackage.endpointEquiv_apply]
    exact coordinatePackage.endpointPair_initialState hxBall hyBall
  rw [package.endpointEquiv_eq]
  change ((extChartAt I p).symm
      (coordinatePackage.endpointEquiv
        (extChartAt I.tangent (zeroTangentState I p) (package.initialState x y))).1,
    (extChartAt I p).symm
      (coordinatePackage.endpointEquiv
        (extChartAt I.tangent (zeroTangentState I p) (package.initialState x y))).2) =
      (x, y)
  rw [hinitialCoordinate, hendpointsCoordinate]
  exact Prod.ext ((extChartAt I p).left_inv (by
      simpa only [extChartAt_source] using hx.1))
    ((extChartAt I p).left_inv (by
      simpa only [extChartAt_source] using hy.1))

/-- A source state is determined by its ordered endpoint pair. -/
theorem initialState_unique
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p)
    {x y : M} (hx : x ∈ package.neighborhood) (hy : y ∈ package.neighborhood)
    {initial : TangentBundle I M} (hinitial : initial ∈ package.endpointEquiv.source)
    (hendpoints : package.endpointEquiv initial = (x, y)) :
    initial = package.initialState x y := by
  apply package.endpointEquiv.injOn hinitial (package.initialState_mem_source hx hy)
  rw [hendpoints, package.endpointEquiv_initialState hx hy]

theorem initialState_mem_stateDomain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p)
    {x y : M} (hx : x ∈ package.neighborhood) (hy : y ∈ package.neighborhood) :
    package.initialState x y ∈ package.intrinsicFlowPackage.stateDomain :=
  package.source_subset_stateDomain (package.initialState_mem_source hx hy)

theorem initialState_fst
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p)
    {x y : M} (hx : x ∈ package.neighborhood) (hy : y ∈ package.neighborhood) :
    (package.initialState x y).1 = x := by
  let coordinatePackage := package.coordinatePackage.toTotallyNormalCoordinatePackage
  let coordinateInitial := coordinatePackage.initialState
    (extChartAt I p x) (extChartAt I p y)
  have hxBall : extChartAt I p x ∈
      ball coordinatePackage.center coordinatePackage.pairRadius := hx.2
  have hyBall : extChartAt I p y ∈
      ball coordinatePackage.center coordinatePackage.pairRadius := hy.2
  have hcoordinateSource : coordinateInitial ∈ coordinatePackage.endpointEquiv.source :=
    coordinatePackage.initialState_mem_source hxBall hyBall
  have hcoordinatePosition : coordinateInitial.1 ∈ (extChartAt I p).target :=
    coordinatePackage.flowPackage.stateDomain_fst_mem_chartTarget
      (coordinatePackage.source_subset_flowDomain hcoordinateSource)
  have hcoordinateTangent : coordinateInitial ∈
      (extChartAt I.tangent (zeroTangentState I p)).target :=
    coordinate_mem_zeroState_tangentTarget hcoordinatePosition
  have hinitialCoordinate :
      extChartAt I.tangent (zeroTangentState I p) (package.initialState x y) =
        coordinateInitial :=
    (extChartAt I.tangent (zeroTangentState I p)).right_inv hcoordinateTangent
  have hinitialTangentSource : package.initialState x y ∈
      (extChartAt I.tangent (zeroTangentState I p)).source :=
    (extChartAt I.tangent (zeroTangentState I p)).map_target hcoordinateTangent
  have hinitialBaseSource : (package.initialState x y).1 ∈ (extChartAt I p).source := by
    rw [extChartAt_source]
    exact (TangentBundle.mem_chart_source_iff
      (package.initialState x y) (zeroTangentState I p)).mp (by
        simpa only [extChartAt_source] using hinitialTangentSource)
  apply (extChartAt I p).injOn hinitialBaseSource (by
    simpa only [extChartAt_source] using hx.1)
  have hfst := congrArg Prod.fst hinitialCoordinate
  rw [GeodesicODE.extChartAt_tangent_apply,
    coordinatePackage.initialState_fst hxBall hyBall] at hfst
  exact hfst

noncomputable def radialOrbit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p)
    (x y : M) (time : ℝ) : TangentBundle I M :=
  package.intrinsicFlowPackage.flow (package.initialState x y) time

theorem radialOrbit_start
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p)
    {x y : M} (hx : x ∈ package.neighborhood) (hy : y ∈ package.neighborhood) :
    (package.radialOrbit x y 0).1 = x := by
  rw [radialOrbit, package.intrinsicFlowPackage.flow_initial
    (package.initialState_mem_stateDomain hx hy)]
  exact package.initialState_fst hx hy

theorem radialOrbit_end
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p)
    {x y : M} (hx : x ∈ package.neighborhood) (hy : y ∈ package.neighborhood) :
    (package.radialOrbit x y
      package.coordinatePackage.toTotallyNormalCoordinatePackage.time).1 = y := by
  let coordinatePackage := package.coordinatePackage.toTotallyNormalCoordinatePackage
  let coordinateInitial := coordinatePackage.initialState
    (extChartAt I p x) (extChartAt I p y)
  have hxBall : extChartAt I p x ∈
      ball coordinatePackage.center coordinatePackage.pairRadius := hx.2
  have hyBall : extChartAt I p y ∈
      ball coordinatePackage.center coordinatePackage.pairRadius := hy.2
  have hcoordinateSource : coordinateInitial ∈ coordinatePackage.endpointEquiv.source :=
    coordinatePackage.initialState_mem_source hxBall hyBall
  have hcoordinatePosition : coordinateInitial.1 ∈ (extChartAt I p).target :=
    coordinatePackage.flowPackage.stateDomain_fst_mem_chartTarget
      (coordinatePackage.source_subset_flowDomain hcoordinateSource)
  have hcoordinateTangent : coordinateInitial ∈
      (extChartAt I.tangent (zeroTangentState I p)).target :=
    coordinate_mem_zeroState_tangentTarget hcoordinatePosition
  have hinitialCoordinate :
      extChartAt I.tangent (zeroTangentState I p) (package.initialState x y) =
        coordinateInitial :=
    (extChartAt I.tangent (zeroTangentState I p)).right_inv hcoordinateTangent
  have htime : coordinatePackage.time ∈ Icc
      (0 - package.intrinsicFlowPackage.coordinatePackage.variation.ε)
      (0 + package.intrinsicFlowPackage.coordinatePackage.variation.ε) := by
    change coordinatePackage.time ∈ Icc
      (0 - coordinatePackage.intrinsicFlowPackage.coordinatePackage.variation.ε)
      (0 + coordinatePackage.intrinsicFlowPackage.coordinatePackage.variation.ε)
    rw [coordinatePackage.intrinsicFlowPackage_epsilon]
    exact Ioo_subset_Icc_self coordinatePackage.time_mem
  have horbitCoordinate := package.intrinsicFlowPackage.flow_inCoordinates
    (package.initialState_mem_stateDomain hx hy) htime
  have hjoint : package.intrinsicFlowPackage.coordinatePackage.jointFlow =
      coordinatePackage.flowPackage.jointFlow :=
    coordinatePackage.intrinsicFlowPackage_jointFlow
  have hterminalCoordinate :
      extChartAt I p (package.radialOrbit x y coordinatePackage.time).1 =
        extChartAt I p y := by
    have hfst := congrArg Prod.fst horbitCoordinate
    rw [GeodesicODE.extChartAt_tangent_apply, hjoint,
      hinitialCoordinate, coordinatePackage.terminalPosition hxBall hyBall] at hfst
    simpa only [radialOrbit, zeroTangentState] using hfst
  have horbitTangentSource : package.radialOrbit x y coordinatePackage.time ∈
      (extChartAt I.tangent (zeroTangentState I p)).source :=
    package.intrinsicFlowPackage.flow_mem_chartSource
      (package.initialState_mem_stateDomain hx hy) htime
  have horbitBaseSource : (package.radialOrbit x y coordinatePackage.time).1 ∈
      (extChartAt I p).source := by
    rw [extChartAt_source]
    exact (TangentBundle.mem_chart_source_iff
      (package.radialOrbit x y coordinatePackage.time)
      (zeroTangentState I p)).mp (by
        simpa only [extChartAt_source] using horbitTangentSource)
  apply (extChartAt I p).injOn horbitBaseSource (by
    simpa only [extChartAt_source] using hy.1)
  exact hterminalCoordinate

theorem radialOrbit_isMIntegralCurveOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p)
    {x y : M} (hx : x ∈ package.neighborhood) (hy : y ∈ package.neighborhood) :
    IsMIntegralCurveOn (package.radialOrbit x y)
      (GeodesicODE.geodesicSpray I M)
      (Ioo (0 - package.intrinsicFlowPackage.coordinatePackage.variation.ε)
        (0 + package.intrinsicFlowPackage.coordinatePackage.variation.ε)) :=
  package.intrinsicFlowPackage.flow_isMIntegralCurveOn
    (package.initialState_mem_stateDomain hx hy)

theorem radialOrbit_unique
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p)
    {x y : M} (hx : x ∈ package.neighborhood) (hy : y ∈ package.neighborhood)
    {candidate : ℝ → TangentBundle I M}
    (hcandidate : IsMIntegralCurveOn candidate (GeodesicODE.geodesicSpray I M)
      (Ioo (0 - package.intrinsicFlowPackage.coordinatePackage.variation.ε)
        (0 + package.intrinsicFlowPackage.coordinatePackage.variation.ε)))
    (hcandidateInitial : candidate 0 = package.initialState x y) :
    EqOn candidate (package.radialOrbit x y)
      (Ioo (0 - package.intrinsicFlowPackage.coordinatePackage.variation.ε)
        (0 + package.intrinsicFlowPackage.coordinatePackage.variation.ε)) :=
  package.intrinsicFlowPackage.flow_unique
    (package.initialState_mem_stateDomain hx hy) hcandidate hcandidateInitial

/-- A short spray integral curve whose initial state lies in the transported
source is determined by its ordered base endpoints. -/
theorem radialOrbit_unique_of_endpoints
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p)
    {x y : M} (hx : x ∈ package.neighborhood) (hy : y ∈ package.neighborhood)
    {candidate : ℝ → TangentBundle I M}
    (hcandidate : IsMIntegralCurveOn candidate (GeodesicODE.geodesicSpray I M)
      (Ioo (0 - package.intrinsicFlowPackage.coordinatePackage.variation.ε)
        (0 + package.intrinsicFlowPackage.coordinatePackage.variation.ε)))
    (hcandidateSource : candidate 0 ∈ package.endpointEquiv.source)
    (hcandidateStart : (candidate 0).1 = x)
    (hcandidateEnd :
      (candidate package.coordinatePackage.toTotallyNormalCoordinatePackage.time).1 = y) :
    EqOn candidate (package.radialOrbit x y)
      (Ioo (0 - package.intrinsicFlowPackage.coordinatePackage.variation.ε)
        (0 + package.intrinsicFlowPackage.coordinatePackage.variation.ε)) := by
  let coordinatePackage := package.coordinatePackage.toTotallyNormalCoordinatePackage
  have hcandidateStateDomain := package.source_subset_stateDomain hcandidateSource
  have hcandidateFlow := package.intrinsicFlowPackage.flow_unique
    hcandidateStateDomain hcandidate rfl
  have hzero : (0 : ℝ) ∈
      Ioo (0 - package.intrinsicFlowPackage.coordinatePackage.variation.ε)
        (0 + package.intrinsicFlowPackage.coordinatePackage.variation.ε) := by
    constructor <;>
      linarith [package.intrinsicFlowPackage.coordinatePackage.variation.ε_pos]
  have htime : coordinatePackage.time ∈
      Ioo (0 - package.intrinsicFlowPackage.coordinatePackage.variation.ε)
        (0 + package.intrinsicFlowPackage.coordinatePackage.variation.ε) := by
    change coordinatePackage.time ∈
      Ioo (0 - coordinatePackage.intrinsicFlowPackage.coordinatePackage.variation.ε)
        (0 + coordinatePackage.intrinsicFlowPackage.coordinatePackage.variation.ε)
    rw [coordinatePackage.intrinsicFlowPackage_epsilon]
    exact coordinatePackage.time_mem
  have hflowStart :
      (package.intrinsicFlowPackage.flow (candidate 0) 0).1 = x := by
    rw [← hcandidateFlow hzero]
    exact hcandidateStart
  have hflowEnd :
      (package.intrinsicFlowPackage.flow (candidate 0) coordinatePackage.time).1 = y := by
    rw [← hcandidateFlow htime]
    exact hcandidateEnd
  have hendpoints := package.endpointEquiv_eq_flowEndpoints hcandidateSource
  rw [hflowStart, hflowEnd] at hendpoints
  have hinitial := package.initialState_unique hx hy hcandidateSource hendpoints
  exact package.radialOrbit_unique hx hy hcandidate hinitial

end TotallyNormalManifoldC2Package

/-- The strict endpoint remainder estimate gives the identity as the strict
derivative of the coordinate endpoint map at zero. -/
theorem endpoint_hasStrictFDerivAt_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (package : TimeOneFlowEstimatePackage I M p) :
    HasStrictFDerivAt (package.flowPackage.endpoint I M p)
      (1 : E →L[ℝ] E) 0 := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let δ : ℝ := min package.radius (c / (2 * package.C))
  have htwoC : 0 < 2 * package.C := mul_pos (by norm_num) package.C_pos
  have hδ : 0 < δ := lt_min package.radius_pos (div_pos hc htwoC)
  have hfirst : ∀ᶠ w : E in 𝓝 0, ‖w‖ < δ := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with w hw
    simpa only [Metric.mem_ball, dist_zero_right] using hw
  have hsecond : ∀ᶠ z : E in 𝓝 0, ‖z‖ < δ := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with z hz
    simpa only [Metric.mem_ball, dist_zero_right] using hz
  rw [nhds_prod_eq]
  filter_upwards [hfirst.prod_mk hsecond] with wz hwz
  rcases hwz with ⟨hw, hz⟩
  have hδradius : δ ≤ package.radius := min_le_left _ _
  have hδcoefficient : δ ≤ c / (2 * package.C) := min_le_right _ _
  have hcoefficient : package.C * (‖wz.1‖ + ‖wz.2‖) ≤ c := by
    apply le_of_lt
    rw [mul_comm]
    apply (lt_div_iff₀ package.C_pos).mp
    calc
      ‖wz.1‖ + ‖wz.2‖ < δ + δ := add_lt_add hw hz
      _ ≤ c / (2 * package.C) + c / (2 * package.C) :=
        add_le_add hδcoefficient hδcoefficient
      _ = c / package.C := by field_simp; ring
  have hestimate := package.endpoint_estimate wz.1 wz.2
    (hw.trans_le hδradius) (hz.trans_le hδradius)
  simpa only [one_apply_eq_self] using hestimate.trans
    (mul_le_mul_of_nonneg_right hcoefficient (norm_nonneg (wz.1 - wz.2)))

private noncomputable def endpointLocalEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (package : TimeOneFlowEstimatePackage I M p) :
    OpenPartialHomeomorph E E := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hstrict : HasStrictFDerivAt (package.flowPackage.endpoint I M p)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) 0 := by
    convert endpoint_hasStrictFDerivAt_zero I M p package using 1
    ext x
    simp
  exact (hstrict.toOpenPartialHomeomorph
    (package.flowPackage.endpoint I M p)).restrOpen
      (ball (0 : E) package.radius) isOpen_ball

private noncomputable def expLocalEquivCore
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (package : TimeOneFlowEstimatePackage I M p) :
    OpenPartialHomeomorph E M :=
  (endpointLocalEquiv I M p package).trans
    ((Homeomorph.addLeft package.flowPackage.u₀).toOpenPartialHomeomorph.trans
      (extChartOpenPartialHomeomorph I p).symm)

structure LocalExpPackage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) where
  estimates : TimeOneFlowEstimatePackage I M p
  equiv : OpenPartialHomeomorph E M
  equiv_eq : equiv = expLocalEquivCore I M p estimates
  zero_mem_source : 0 ∈ equiv.source
  map_zero : equiv 0 = p
  radialRadius : ℝ
  radialRadius_pos : 0 < radialRadius
  velocityBall_subset_source : ball 0 radialRadius ⊆ equiv.source
  source_subset_velocityBall : equiv.source ⊆ ball 0 estimates.radius

/-- The coordinate endpoint map, translated back through the manifold chart,
is a local homeomorphism from a neighborhood of zero onto a neighborhood of
the base point. All witnesses come from one time-one flow package. -/
theorem exp_local_equiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) : Nonempty (LocalExpPackage I M p) := by
  obtain ⟨estimates⟩ := timeOneFlowNearZero I M p
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let hstrict : HasStrictFDerivAt (estimates.flowPackage.endpoint I M p)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) 0 := by
    convert endpoint_hasStrictFDerivAt_zero I M p estimates using 1
    ext x
    simp
  let endpointEquiv := hstrict.toOpenPartialHomeomorph
    (estimates.flowPackage.endpoint I M p)
  have hzeroEndpointSource : (0 : E) ∈ endpointEquiv.source :=
    hstrict.mem_toOpenPartialHomeomorph_source
  have hzeroRestricted :
      (0 : E) ∈ (endpointEquiv.restrOpen (ball 0 estimates.radius) isOpen_ball).source := by
    exact ⟨hzeroEndpointSource, by simpa using estimates.radius_pos⟩
  have hendpointZero : estimates.flowPackage.endpoint I M p 0 = 0 :=
    timeOneFlow_endpoint_zero I M p estimates.flowPackage
  have htranslatedTarget : estimates.flowPackage.u₀ ∈ (extChartAt I p).target := by
    rw [estimates.flowPackage.u₀_eq]
    exact mem_extChartAt_target p
  have hzeroCore : (0 : E) ∈ (expLocalEquivCore I M p estimates).source := by
    change (0 : E) ∈ (endpointLocalEquiv I M p estimates).source ∧
      endpointLocalEquiv I M p estimates 0 ∈
        ((Homeomorph.addLeft estimates.flowPackage.u₀).toOpenPartialHomeomorph.trans
          (extChartOpenPartialHomeomorph I p).symm).source
    constructor
    · simpa only [endpointLocalEquiv] using hzeroRestricted
    · have hendpointApply : endpointLocalEquiv I M p estimates 0 = 0 := by
        have hcore : endpointLocalEquiv I M p estimates 0 =
            estimates.flowPackage.endpoint I M p 0 := by
          rfl
        exact hcore.trans hendpointZero
      change endpointLocalEquiv I M p estimates 0 ∈ Set.univ ∧
        estimates.flowPackage.u₀ + endpointLocalEquiv I M p estimates 0 ∈
          (extChartAt I p).target
      rw [hendpointApply]
      exact ⟨Set.mem_univ _, by simpa using htranslatedTarget⟩
  obtain ⟨radialRadius, hradialRadius, hradialBall⟩ := Metric.mem_nhds_iff.mp
    ((expLocalEquivCore I M p estimates).open_source.mem_nhds hzeroCore)
  refine ⟨{
    estimates := estimates
    equiv := expLocalEquivCore I M p estimates
    equiv_eq := rfl
    zero_mem_source := hzeroCore
    map_zero := ?_
    radialRadius := radialRadius
    radialRadius_pos := hradialRadius
    velocityBall_subset_source := hradialBall
    source_subset_velocityBall := ?_
  }⟩
  · have hendpointApply : endpointLocalEquiv I M p estimates 0 = 0 := by
      have hcore : endpointLocalEquiv I M p estimates 0 =
          estimates.flowPackage.endpoint I M p 0 := by
        rfl
      exact hcore.trans hendpointZero
    simp only [expLocalEquivCore, OpenPartialHomeomorph.trans_apply,
      Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_addLeft,
      hendpointApply]
    change (extChartAt I p).symm (estimates.flowPackage.u₀ + 0) = p
    rw [add_zero, estimates.flowPackage.u₀_eq]
    exact extChartAt_to_inv (I := I) p
  · intro w hw
    exact hw.1.2

private noncomputable def fixedCenterCoordinateEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (package : TotallyNormalCoordinatePackage I M p) :
    OpenPartialHomeomorph E E where
  toPartialHomeomorph := {
    toPartialEquiv := {
      toFun := fun velocity => (package.endpointEquiv (package.center, velocity)).2
      invFun := fun endpoint => (package.endpointEquiv.symm (package.center, endpoint)).2
      source := {velocity | (package.center, velocity) ∈ package.endpointEquiv.source}
      target := {endpoint | (package.center, endpoint) ∈ package.endpointEquiv.target}
      map_source' := by
        intro velocity hvelocity
        have hmap := package.endpointEquiv.map_source hvelocity
        have hfirst : (package.endpointEquiv (package.center, velocity)).1 =
            package.center := by
          rw [package.endpointEquiv_apply]
          rfl
        change (package.center, (package.endpointEquiv (package.center, velocity)).2) ∈
          package.endpointEquiv.target
        rwa [show (package.center,
            (package.endpointEquiv (package.center, velocity)).2) =
              package.endpointEquiv (package.center, velocity) by
          exact Prod.ext hfirst.symm rfl]
      map_target' := by
        intro endpoint hendpoint
        have hmap := package.endpointEquiv.map_target hendpoint
        have hright := package.endpointEquiv.right_inv hendpoint
        have hfirst : (package.endpointEquiv.symm (package.center, endpoint)).1 =
            package.center := by
          have hfirstEq := congrArg Prod.fst hright
          rw [package.endpointEquiv_apply] at hfirstEq
          exact hfirstEq
        change (package.center,
          (package.endpointEquiv.symm (package.center, endpoint)).2) ∈
            package.endpointEquiv.source
        rwa [show (package.center,
            (package.endpointEquiv.symm (package.center, endpoint)).2) =
              package.endpointEquiv.symm (package.center, endpoint) by
          exact Prod.ext hfirst.symm rfl]
      left_inv' := by
        intro velocity hvelocity
        have hmap := package.endpointEquiv.map_source hvelocity
        have hfirst : (package.endpointEquiv (package.center, velocity)).1 =
            package.center := by
          rw [package.endpointEquiv_apply]
          rfl
        have hleft := package.endpointEquiv.left_inv hvelocity
        have hpair : (package.center,
            (package.endpointEquiv (package.center, velocity)).2) =
              package.endpointEquiv (package.center, velocity) :=
          Prod.ext hfirst.symm rfl
        rw [hpair]
        exact congrArg Prod.snd hleft
      right_inv' := by
        intro endpoint hendpoint
        have hright := package.endpointEquiv.right_inv hendpoint
        have hfirst : (package.endpointEquiv.symm (package.center, endpoint)).1 =
            package.center := by
          have hfirstEq := congrArg Prod.fst hright
          rw [package.endpointEquiv_apply] at hfirstEq
          exact hfirstEq
        have hpair : (package.center,
            (package.endpointEquiv.symm (package.center, endpoint)).2) =
              package.endpointEquiv.symm (package.center, endpoint) :=
          Prod.ext hfirst.symm rfl
        rw [hpair]
        exact congrArg Prod.snd hright
    }
    continuousOn_toFun := by
      let embedding : E → E × E := fun velocity => (package.center, velocity)
      have hembedding : Continuous embedding := continuous_const.prodMk continuous_id
      exact (package.endpointEquiv.continuousOn.comp hembedding.continuousOn
        (fun _ hvelocity => hvelocity)).snd
    continuousOn_invFun := by
      let embedding : E → E × E := fun endpoint => (package.center, endpoint)
      have hembedding : Continuous embedding := continuous_const.prodMk continuous_id
      exact (package.endpointEquiv.continuousOn_symm.comp hembedding.continuousOn
        (fun _ hendpoint => hendpoint)).snd
  }
  open_source := package.endpointEquiv.open_source.preimage
    (continuous_const.prodMk continuous_id)
  open_target := package.endpointEquiv.open_target.preimage
    (continuous_const.prodMk continuous_id)

private noncomputable def fixedCenterExpEquivCore
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (package : TotallyNormalCoordinatePackage I M p) :
    OpenPartialHomeomorph E M :=
  (fixedCenterCoordinateEquiv I M p package).trans
    (extChartOpenPartialHomeomorph I p).symm

private theorem fixedCenterCoordinateEquiv_contDiffOn_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (package : TotallyNormalCoordinateC2Package I M p) :
    ContDiffOn ℝ 2
      (fixedCenterCoordinateEquiv I M p package.toTotallyNormalCoordinatePackage)
      (fixedCenterCoordinateEquiv I M p
        package.toTotallyNormalCoordinatePackage).source := by
  let lower := package.toTotallyNormalCoordinatePackage
  have hembedding : ContDiffOn ℝ 2 (fun velocity : E => (lower.center, velocity))
      (fixedCenterCoordinateEquiv I M p lower).source :=
    contDiffOn_const.prodMk contDiffOn_id
  have hendpoint := package.endpointEquiv_contDiffOn_two.comp hembedding
    (fun _ hvelocity => hvelocity)
  apply hendpoint.snd.congr
  intro velocity _
  rfl

private theorem fixedCenterCoordinateEquiv_symm_contDiffOn_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (package : TotallyNormalCoordinateC2Package I M p) :
    ContDiffOn ℝ 2
      (fixedCenterCoordinateEquiv I M p
        package.toTotallyNormalCoordinatePackage).symm
      (fixedCenterCoordinateEquiv I M p
        package.toTotallyNormalCoordinatePackage).target := by
  let lower := package.toTotallyNormalCoordinatePackage
  have hembedding : ContDiffOn ℝ 2 (fun endpoint : E => (lower.center, endpoint))
      (fixedCenterCoordinateEquiv I M p lower).target :=
    contDiffOn_const.prodMk contDiffOn_id
  have hendpoint := package.endpointEquiv_symm_contDiffOn.comp hembedding
    (fun _ hendpoint => hendpoint)
  apply hendpoint.snd.congr
  intro endpoint _
  rfl

/-- The fixed-center slice of a manifold totally-normal `C²` package. The
legacy `LocalExpPackage` remains a separate compatibility API because it is
built from an independently selected time-one flow. -/
structure LocalExpC2Package
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) where
  normalPackage : TotallyNormalManifoldC2Package I M p
  sliceEquiv : OpenPartialHomeomorph E M
  sliceEquiv_eq : sliceEquiv = fixedCenterExpEquivCore I M p
    normalPackage.coordinatePackage.toTotallyNormalCoordinatePackage
  zero_mem_source : 0 ∈ sliceEquiv.source
  map_zero : sliceEquiv 0 = p
  neighborhood_subset_target : normalPackage.neighborhood ⊆ sliceEquiv.target
  sliceEquiv_contMDiffOn_two :
    ContMDiffOn 𝓘(ℝ, E) I 2 sliceEquiv sliceEquiv.source
  sliceEquiv_symm_contMDiffOn_two :
    ContMDiffOn I 𝓘(ℝ, E) 2 sliceEquiv.symm sliceEquiv.target
  radialRadius : ℝ
  radialRadius_pos : 0 < radialRadius
  velocityBall_subset_source : ball 0 radialRadius ⊆ sliceEquiv.source

set_option maxHeartbeats 1000000 in
/-- The fixed-center slice of the common manifold normal package is a `C²`
local exponential equivalence. -/
theorem exp_local_equiv_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) : Nonempty (LocalExpC2Package I M p) := by
  obtain ⟨normalPackage⟩ := totallyNormal_manifold_local_equiv_two I M p
  let coordinatePackage := normalPackage.coordinatePackage.toTotallyNormalCoordinatePackage
  let coordinateSlice := fixedCenterCoordinateEquiv I M p coordinatePackage
  let baseChart := extChartOpenPartialHomeomorph I p
  let sliceEquiv := fixedCenterExpEquivCore I M p coordinatePackage
  have hzeroCoordinate : (0 : E) ∈ coordinateSlice.source := by
    exact coordinatePackage.centerState_mem_source
  have hzeroCoordinateMap : coordinateSlice 0 = coordinatePackage.center := by
    change (coordinatePackage.endpointEquiv (coordinatePackage.center, 0)).2 =
      coordinatePackage.center
    rw [coordinatePackage.map_centerState]
  have hcenterTarget : coordinatePackage.center ∈ baseChart.target := by
    change coordinatePackage.center ∈ (extChartAt I p).target
    rw [coordinatePackage.center_eq]
    exact mem_extChartAt_target p
  have hzero : (0 : E) ∈ sliceEquiv.source := by
    change (0 : E) ∈ (coordinateSlice.trans baseChart.symm).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hzeroCoordinate, ?_⟩
    change coordinateSlice 0 ∈ baseChart.symm.source
    ·
      rw [hzeroCoordinateMap, OpenPartialHomeomorph.symm_source]
      exact hcenterTarget
  have hmapZero : sliceEquiv 0 = p := by
    change baseChart.symm (coordinateSlice 0) = p
    rw [hzeroCoordinateMap]
    change (extChartAt I p).symm coordinatePackage.center = p
    rw [coordinatePackage.center_eq]
    exact extChartAt_to_inv p
  have htarget : normalPackage.neighborhood ⊆ sliceEquiv.target := by
    intro y hy
    change y ∈ (coordinateSlice.trans baseChart.symm).target
    rw [OpenPartialHomeomorph.trans_target]
    constructor
    · rw [OpenPartialHomeomorph.symm_target]
      change y ∈ (extChartAt I p).source
      simpa only [extChartAt_source] using hy.1
    · change baseChart.symm.symm y ∈ coordinateSlice.target
      change (coordinatePackage.center, extChartAt I p y) ∈
        coordinatePackage.endpointEquiv.target
      exact coordinatePackage.pairBall_subset_target ⟨
        mem_ball_self coordinatePackage.pairRadius_pos, hy.2⟩
  have hforward : ContMDiffOn 𝓘(ℝ, E) I 2 sliceEquiv sliceEquiv.source := by
    let domain := sliceEquiv.source
    have hcoordinate : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 2 coordinateSlice domain :=
      (fixedCenterCoordinateEquiv_contDiffOn_two I M p
        normalPackage.coordinatePackage).contMDiffOn.mono (fun velocity hvelocity => by
          change velocity ∈ (coordinateSlice.trans baseChart.symm).source at hvelocity
          rw [OpenPartialHomeomorph.trans_source] at hvelocity
          exact hvelocity.1)
    have hcomposed := (contMDiffOn_extChartAt_symm p).comp hcoordinate
      (fun velocity hvelocity => by
        change velocity ∈ (coordinateSlice.trans baseChart.symm).source at hvelocity
        rw [OpenPartialHomeomorph.trans_source] at hvelocity
        have hmaps := hvelocity.2
        change coordinateSlice velocity ∈ baseChart.symm.source at hmaps
        rw [OpenPartialHomeomorph.symm_source] at hmaps
        exact hmaps)
    apply hcomposed.congr
    intro velocity _
    rfl
  have hinverse : ContMDiffOn I 𝓘(ℝ, E) 2 sliceEquiv.symm sliceEquiv.target := by
    let domain := sliceEquiv.target
    have hchart : ContMDiffOn I 𝓘(ℝ, E) 2 (extChartAt I p) domain :=
      (contMDiffOn_extChartAt (I := I)).mono (fun y hy => by
        change y ∈ (coordinateSlice.trans baseChart.symm).target at hy
        rw [OpenPartialHomeomorph.trans_target] at hy
        rw [← extChartAt_source I]
        change y ∈ baseChart.source
        simpa only [OpenPartialHomeomorph.symm_target] using hy.1)
    have hcomposed :=
      (fixedCenterCoordinateEquiv_symm_contDiffOn_two I M p
        normalPackage.coordinatePackage).contMDiffOn.comp hchart (fun y hy => by
          change y ∈ (coordinateSlice.trans baseChart.symm).target at hy
          rw [OpenPartialHomeomorph.trans_target] at hy
          have hmaps := hy.2
          change baseChart.symm.symm y ∈ coordinateSlice.target at hmaps
          change extChartAt I p y ∈ coordinateSlice.target at hmaps
          exact hmaps)
    apply hcomposed.congr
    intro y _
    rfl
  obtain ⟨radialRadius, hradialRadius, hradialBall⟩ := Metric.mem_nhds_iff.mp
    (sliceEquiv.open_source.mem_nhds hzero)
  exact ⟨{
    normalPackage := normalPackage
    sliceEquiv := sliceEquiv
    sliceEquiv_eq := rfl
    zero_mem_source := hzero
    map_zero := hmapZero
    neighborhood_subset_target := htarget
    sliceEquiv_contMDiffOn_two := hforward
    sliceEquiv_symm_contMDiffOn_two := hinverse
    radialRadius := radialRadius
    radialRadius_pos := hradialRadius
    velocityBall_subset_source := hradialBall
  }⟩

theorem LocalExpC2Package.sliceEquiv_fixedCenter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : LocalExpC2Package I M p) (velocity : E) :
    package.normalPackage.endpointEquiv
      ((extChartAt I.tangent (zeroTangentState I p)).symm
        (package.normalPackage.coordinatePackage.center, velocity)) =
      (p, package.sliceEquiv velocity) := by
  let coordinatePackage :=
    package.normalPackage.coordinatePackage.toTotallyNormalCoordinatePackage
  have hcenterTarget : coordinatePackage.center ∈ (extChartAt I p).target := by
    rw [coordinatePackage.center_eq]
    exact mem_extChartAt_target p
  have hcoordinateTangent : (coordinatePackage.center, velocity) ∈
      (extChartAt I.tangent (zeroTangentState I p)).target :=
    coordinate_mem_zeroState_tangentTarget hcenterTarget
  have htangentRight :
      extChartAt I.tangent (zeroTangentState I p)
          ((extChartAt I.tangent (zeroTangentState I p)).symm
            (coordinatePackage.center, velocity)) =
        (coordinatePackage.center, velocity) :=
    (extChartAt I.tangent (zeroTangentState I p)).right_inv hcoordinateTangent
  have hendpointFirst :
      (coordinatePackage.endpointEquiv (coordinatePackage.center, velocity)).1 =
        coordinatePackage.center := by
    rw [coordinatePackage.endpointEquiv_apply]
    rfl
  rw [package.normalPackage.endpointEquiv_eq, package.sliceEquiv_eq]
  change ((extChartAt I p).symm
      (coordinatePackage.endpointEquiv
        (extChartAt I.tangent (zeroTangentState I p)
          ((extChartAt I.tangent (zeroTangentState I p)).symm
            (coordinatePackage.center, velocity)))).1,
    (extChartAt I p).symm
      (coordinatePackage.endpointEquiv
        (extChartAt I.tangent (zeroTangentState I p)
          ((extChartAt I.tangent (zeroTangentState I p)).symm
            (coordinatePackage.center, velocity)))).2) =
      (p, (extChartAt I p).symm
        (coordinatePackage.endpointEquiv (coordinatePackage.center, velocity)).2)
  rw [htangentRight]
  apply Prod.ext
  · rw [hendpointFirst, coordinatePackage.center_eq]
    exact extChartAt_to_inv p
  · rfl

/-- Coordinate form of Levi--Civita metric compatibility. This is the
identity used by the energy and Gauss-lemma calculations. -/
theorem coordinate_metric_compatibility
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (u : E) (hu : u ∈ (extChartAt I p).target) (a v w : E) :
    fderiv ℝ (Submission.GeodesicODE.coordMetric I M p) u a v w =
      Submission.GeodesicODE.coordMetric I M p u
          (Submission.GeodesicODE.christoffel I M p u a v) w +
        Submission.GeodesicODE.coordMetric I M p u v
          (Submission.GeodesicODE.christoffel I M p u a w) := by
  have hmetricDiff : DifferentiableAt ℝ
      (Submission.GeodesicODE.coordMetric I M p) u :=
    (((Submission.GeodesicODE.coordMetric_contDiffOn I M p) u hu).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hu)).differentiableAt (by norm_num)
  have hmetricSymmDeriv :
      fderiv ℝ (Submission.GeodesicODE.coordMetric I M p) u a w v =
        fderiv ℝ (Submission.GeodesicODE.coordMetric I M p) u a v w := by
    have heq : (fun y => Submission.GeodesicODE.coordMetric I M p y w v) =ᶠ[𝓝 u]
        (fun y => Submission.GeodesicODE.coordMetric I M p y v w) := by
      filter_upwards [(isOpen_extChartAt_target p).mem_nhds hu] with y hy
      exact Submission.GeodesicODE.coordMetric_symm I M p hy w v
    rw [← Submission.GeodesicODE.fderiv_metric_apply_const
        (Submission.GeodesicODE.coordMetric I M p) u a w v hmetricDiff,
      ← Submission.GeodesicODE.fderiv_metric_apply_const
        (Submission.GeodesicODE.coordMetric I M p) u a v w hmetricDiff]
    exact congrArg (fun derivative : E →L[ℝ] ℝ => derivative a)
      (heq.fderiv_eq (𝕜 := ℝ))
  rw [Submission.GeodesicODE.coordMetric_christoffel I M p u hu a v w,
    Submission.GeodesicODE.coordMetric_symm I M p hu v
      (Submission.GeodesicODE.christoffel I M p u a w),
    Submission.GeodesicODE.coordMetric_christoffel I M p u hu a w v,
    Submission.GeodesicODE.koszulOperator_apply,
    Submission.GeodesicODE.koszulOperator_apply,
    hmetricSymmDeriv]
  ring

noncomputable def coordinatePairing
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (state : E × E) (first second : E) : ℝ :=
  Submission.GeodesicODE.coordMetric I M p state.1 first second

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
theorem coordinatePairing_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (orbit : ℝ → E × E) (first second : ℝ → E)
    (first' second' : E) (time : ℝ)
    (horbitMem : (orbit time).1 ∈ (extChartAt I p).target)
    (horbit : HasDerivAt orbit
      (Submission.GeodesicODE.coordinateField I M p (orbit time)) time)
    (hfirst : HasDerivAt first first' time)
    (hsecond : HasDerivAt second second' time) :
    HasDerivAt
      (fun s => coordinatePairing I M p (orbit s) (first s) (second s))
      (Submission.GeodesicODE.coordMetric I M p (orbit time).1
          (first' + Submission.GeodesicODE.christoffel I M p (orbit time).1
            (orbit time).2 (first time)) (second time) +
        Submission.GeodesicODE.coordMetric I M p (orbit time).1 (first time)
          (second' + Submission.GeodesicODE.christoffel I M p (orbit time).1
            (orbit time).2 (second time))) time := by
  have hposition : HasDerivAt (fun s => (orbit s).1) (orbit time).2 time := by
    have h := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt time horbit
    have h' : HasDerivAt (Prod.fst ∘ orbit) (orbit time).2 time := by
      simpa [Submission.GeodesicODE.coordinateField] using h
    exact h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hmetric : HasFDerivAt (Submission.GeodesicODE.coordMetric I M p)
      (fderiv ℝ (Submission.GeodesicODE.coordMetric I M p) (orbit time).1)
      (orbit time).1 :=
    ((((Submission.GeodesicODE.coordMetric_contDiffOn I M p)
      (orbit time).1 horbitMem).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds horbitMem)).differentiableAt
          (by norm_num)).hasFDerivAt
  have hmetricCurveComp := HasFDerivAt.comp_hasDerivAt
    (f := fun s => (orbit s).1)
    (l := Submission.GeodesicODE.coordMetric I M p) time hmetric hposition
  have hmetricCurve : HasDerivAt
      (fun s => Submission.GeodesicODE.coordMetric I M p (orbit s).1)
      (fderiv ℝ (Submission.GeodesicODE.coordMetric I M p) (orbit time).1
        (orbit time).2) time :=
    hmetricCurveComp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hfirstEvaluation := hmetricCurve.clm_apply hfirst
  have hpairing := hfirstEvaluation.clm_apply hsecond
  have hderivative :
      (fderiv ℝ (Submission.GeodesicODE.coordMetric I M p) (orbit time).1
            (orbit time).2 (first time) +
          Submission.GeodesicODE.coordMetric I M p (orbit time).1 first')
        (second time) +
        Submission.GeodesicODE.coordMetric I M p (orbit time).1 (first time)
          second' =
        Submission.GeodesicODE.coordMetric I M p (orbit time).1
            (first' + Submission.GeodesicODE.christoffel I M p (orbit time).1
              (orbit time).2 (first time)) (second time) +
          Submission.GeodesicODE.coordMetric I M p (orbit time).1 (first time)
            (second' + Submission.GeodesicODE.christoffel I M p (orbit time).1
              (orbit time).2 (second time)) := by
    simp only [add_apply, map_add]
    rw [coordinate_metric_compatibility I M p (orbit time).1 horbitMem
      (orbit time).2 (first time) (second time)]
    ring
  change HasDerivAt
    (fun s => Submission.GeodesicODE.coordMetric I M p
      (orbit s).1 (first s) (second s)) _ time
  exact hpairing.congr_deriv hderivative

/-- Gauss transport identity in coordinates. Along a geodesic, a variation
field whose covariant derivative is pointwise orthogonal to the velocity has
constant pairing with that velocity. For the radial variation, the remaining
orthogonality premise is supplied by differentiating the common energy of the
two-parameter spray flow. -/
theorem gauss_transport_identity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {a b t₀ : ℝ} (orbit : ℝ → E × E) (variation : ℝ → E)
    (variation' : ℝ → E) (ht₀ : t₀ ∈ Ioo a b)
    (horbitMem : ∀ time ∈ Ioo a b,
      (orbit time).1 ∈ (extChartAt I p).target)
    (horbit : ∀ time ∈ Ioo a b, HasDerivAt orbit
      (Submission.GeodesicODE.coordinateField I M p (orbit time)) time)
    (hvariation : ∀ time ∈ Ioo a b,
      HasDerivAt variation (variation' time) time)
    (horthogonal : ∀ time ∈ Ioo a b,
      Submission.GeodesicODE.coordMetric I M p (orbit time).1 (orbit time).2
        (variation' time + Submission.GeodesicODE.christoffel I M p
          (orbit time).1 (orbit time).2 (variation time)) = 0) :
    ∀ time ∈ Ioo a b,
      coordinatePairing I M p (orbit time) (orbit time).2 (variation time) =
        coordinatePairing I M p (orbit t₀) (orbit t₀).2 (variation t₀) := by
  let pairing : ℝ → ℝ := fun time =>
    coordinatePairing I M p (orbit time) (orbit time).2 (variation time)
  have hpairingDeriv (time : ℝ) (htime : time ∈ Ioo a b) :
      HasDerivAt pairing 0 time := by
    have hvelocity : HasDerivAt (fun s => (orbit s).2)
        (-Submission.GeodesicODE.christoffel I M p (orbit time).1
          (orbit time).2 (orbit time).2) time := by
      have h := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt
        time (horbit time htime)
      have h' : HasDerivAt (Prod.snd ∘ orbit)
          (-Submission.GeodesicODE.christoffel I M p (orbit time).1
            (orbit time).2 (orbit time).2) time := by
        simpa [Submission.GeodesicODE.coordinateField] using h
      exact h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hpair := coordinatePairing_hasDerivAt I M p orbit
      (fun s => (orbit s).2) variation
      (-Submission.GeodesicODE.christoffel I M p (orbit time).1
        (orbit time).2 (orbit time).2)
      (variation' time) time (horbitMem time htime) (horbit time htime)
      hvelocity (hvariation time htime)
    have hzero :
        Submission.GeodesicODE.coordMetric I M p (orbit time).1
            (-Submission.GeodesicODE.christoffel I M p (orbit time).1
                (orbit time).2 (orbit time).2 +
              Submission.GeodesicODE.christoffel I M p (orbit time).1
                (orbit time).2 (orbit time).2) (variation time) +
          Submission.GeodesicODE.coordMetric I M p (orbit time).1 (orbit time).2
            (variation' time + Submission.GeodesicODE.christoffel I M p
              (orbit time).1 (orbit time).2 (variation time)) = 0 := by
      rw [neg_add_cancel, map_zero, zero_apply, zero_add, horthogonal time htime]
    exact hpair.congr_deriv hzero
  have hpairingDifferentiable : DifferentiableOn ℝ pairing (Ioo a b) :=
    fun time htime =>
      (hpairingDeriv time htime).differentiableAt.differentiableWithinAt
  obtain ⟨constant, hconstant⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    isPreconnected_Ioo hpairingDifferentiable
    (fun time htime => (hpairingDeriv time htime).deriv)
  intro time htime
  exact (hconstant time htime).trans (hconstant t₀ ht₀).symm

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 1000000 in
theorem gauss_transport_affine_identity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {a b t₀ : ℝ} (orbit : ℝ → E × E) (variation : ℝ → E)
    (variation' : ℝ → E) (constant : ℝ) (ht₀ : t₀ ∈ Ioo a b)
    (horbitMem : ∀ time ∈ Ioo a b,
      (orbit time).1 ∈ (extChartAt I p).target)
    (horbit : ∀ time ∈ Ioo a b, HasDerivAt orbit
      (Submission.GeodesicODE.coordinateField I M p (orbit time)) time)
    (hvariation : ∀ time ∈ Ioo a b,
      HasDerivAt variation (variation' time) time)
    (hcovariant : ∀ time ∈ Ioo a b,
      Submission.GeodesicODE.coordMetric I M p (orbit time).1 (orbit time).2
        (variation' time + Submission.GeodesicODE.christoffel I M p
          (orbit time).1 (orbit time).2 (variation time)) = constant) :
    ∀ time ∈ Ioo a b,
      coordinatePairing I M p (orbit time) (orbit time).2 (variation time) =
        coordinatePairing I M p (orbit t₀) (orbit t₀).2 (variation t₀) +
          (time - t₀) * constant := by
  let pairing : ℝ → ℝ := fun time =>
    coordinatePairing I M p (orbit time) (orbit time).2 (variation time)
  have hpairingDeriv (time : ℝ) (htime : time ∈ Ioo a b) :
      HasDerivAt pairing constant time := by
    have hvelocity : HasDerivAt (fun s => (orbit s).2)
        (-Submission.GeodesicODE.christoffel I M p (orbit time).1
          (orbit time).2 (orbit time).2) time := by
      have h := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt
        time (horbit time htime)
      have h' : HasDerivAt (Prod.snd ∘ orbit)
          (-Submission.GeodesicODE.christoffel I M p (orbit time).1
            (orbit time).2 (orbit time).2) time := by
        simpa [Submission.GeodesicODE.coordinateField] using h
      exact h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hpair := coordinatePairing_hasDerivAt I M p orbit
      (fun s => (orbit s).2) variation
      (-Submission.GeodesicODE.christoffel I M p (orbit time).1
        (orbit time).2 (orbit time).2)
      (variation' time) time (horbitMem time htime) (horbit time htime)
      hvelocity (hvariation time htime)
    have hconstant :
        Submission.GeodesicODE.coordMetric I M p (orbit time).1
            (-Submission.GeodesicODE.christoffel I M p (orbit time).1
                (orbit time).2 (orbit time).2 +
              Submission.GeodesicODE.christoffel I M p (orbit time).1
                (orbit time).2 (orbit time).2) (variation time) +
          Submission.GeodesicODE.coordMetric I M p (orbit time).1 (orbit time).2
            (variation' time + Submission.GeodesicODE.christoffel I M p
              (orbit time).1 (orbit time).2 (variation time)) = constant := by
      rw [neg_add_cancel, map_zero, zero_apply, zero_add, hcovariant time htime]
    exact hpair.congr_deriv hconstant
  let corrected : ℝ → ℝ := fun time => pairing time - time * constant
  have hcorrectedDeriv (time : ℝ) (htime : time ∈ Ioo a b) :
      HasDerivAt corrected 0 time := by
    have hlinear : HasDerivAt (fun s : ℝ => s * constant) constant time :=
      by simpa using (hasDerivAt_id time).mul_const constant
    exact ((hpairingDeriv time htime).sub hlinear).congr_deriv (by ring)
  have hcorrectedDifferentiable : DifferentiableOn ℝ corrected (Ioo a b) :=
    fun time htime =>
      (hcorrectedDeriv time htime).differentiableAt.differentiableWithinAt
  obtain ⟨value, hvalue⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    isPreconnected_Ioo hcorrectedDifferentiable
    (fun time htime => (hcorrectedDeriv time htime).deriv)
  intro time htime
  have heq := (hvalue time htime).trans (hvalue t₀ ht₀).symm
  dsimp only [corrected, pairing] at heq
  linarith

noncomputable def coordinateEnergy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (state : E × E) : ℝ :=
  Submission.GeodesicODE.coordMetric I M p state.1 state.2 state.2

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
private theorem coordinateEnergy_hasDerivAt_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (orbit : ℝ → E × E) (time : ℝ)
    (horbitMem : (orbit time).1 ∈ (extChartAt I p).target)
    (horbit : HasDerivAt orbit
      (Submission.GeodesicODE.coordinateField I M p (orbit time)) time) :
    HasDerivAt (fun s => coordinateEnergy I M p (orbit s)) 0 time := by
  have hposition : HasDerivAt (fun s => (orbit s).1) (orbit time).2 time := by
    have h := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt time horbit
    have h' : HasDerivAt (Prod.fst ∘ orbit) (orbit time).2 time := by
      simpa [Submission.GeodesicODE.coordinateField] using h
    exact h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hvelocity : HasDerivAt (fun s => (orbit s).2)
      (-Submission.GeodesicODE.christoffel I M p (orbit time).1
        (orbit time).2 (orbit time).2) time := by
    have h := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt time horbit
    have h' : HasDerivAt (Prod.snd ∘ orbit)
        (-Submission.GeodesicODE.christoffel I M p (orbit time).1
          (orbit time).2 (orbit time).2) time := by
      simpa [Submission.GeodesicODE.coordinateField] using h
    exact h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hmetric : HasFDerivAt (Submission.GeodesicODE.coordMetric I M p)
      (fderiv ℝ (Submission.GeodesicODE.coordMetric I M p) (orbit time).1)
      (orbit time).1 :=
    ((((Submission.GeodesicODE.coordMetric_contDiffOn I M p)
      (orbit time).1 horbitMem).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds horbitMem)).differentiableAt
          (by norm_num)).hasFDerivAt
  have hmetricCurveComp := HasFDerivAt.comp_hasDerivAt
    (f := fun s => (orbit s).1)
    (l := Submission.GeodesicODE.coordMetric I M p) time hmetric hposition
  have hmetricCurve : HasDerivAt
      (fun s => Submission.GeodesicODE.coordMetric I M p (orbit s).1)
      (fderiv ℝ (Submission.GeodesicODE.coordMetric I M p) (orbit time).1
        (orbit time).2) time :=
    hmetricCurveComp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hfirstEvaluation := hmetricCurve.clm_apply hvelocity
  have henergy := hfirstEvaluation.clm_apply hvelocity
  have hderivativeZero :
      (((fderiv ℝ (Submission.GeodesicODE.coordMetric I M p) (orbit time).1
            (orbit time).2) (orbit time).2 +
          Submission.GeodesicODE.coordMetric I M p (orbit time).1
            (-Submission.GeodesicODE.christoffel I M p (orbit time).1
              (orbit time).2 (orbit time).2)) (orbit time).2 +
        Submission.GeodesicODE.coordMetric I M p (orbit time).1 (orbit time).2
          (-Submission.GeodesicODE.christoffel I M p (orbit time).1
            (orbit time).2 (orbit time).2)) = 0 := by
    simp only [add_apply, map_neg]
    rw [coordinate_metric_compatibility I M p (orbit time).1 horbitMem
        (orbit time).2 (orbit time).2 (orbit time).2,
      Submission.GeodesicODE.coordMetric_symm I M p horbitMem
        (orbit time).2
        (Submission.GeodesicODE.christoffel I M p (orbit time).1
          (orbit time).2 (orbit time).2)]
    simp
  change HasDerivAt
    (fun s => Submission.GeodesicODE.coordMetric I M p
      (orbit s).1 (orbit s).2 (orbit s).2) 0 time
  exact henergy.congr_deriv hderivativeZero

/-- The coordinate Riemannian energy is constant along every chart-contained
geodesic-spray orbit. -/
theorem energy_conservation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {a b : ℝ} (orbit : ℝ → E × E)
    (horbitMem : ∀ time ∈ Ioo a b,
      (orbit time).1 ∈ (extChartAt I p).target)
    (horbit : ∀ time ∈ Ioo a b, HasDerivAt orbit
      (Submission.GeodesicODE.coordinateField I M p (orbit time)) time) :
    ∃ energy : ℝ, ∀ time ∈ Ioo a b,
      coordinateEnergy I M p (orbit time) = energy := by
  let energy : ℝ → ℝ := fun time => coordinateEnergy I M p (orbit time)
  have henergyDeriv (time : ℝ) (htime : time ∈ Ioo a b) :
      HasDerivAt energy 0 time :=
    coordinateEnergy_hasDerivAt_zero I M p orbit time
      (horbitMem time htime) (horbit time htime)
  have henergyDifferentiable : DifferentiableOn ℝ energy (Ioo a b) :=
    fun time htime => (henergyDeriv time htime).differentiableAt.differentiableWithinAt
  obtain ⟨constant, hconstant⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    isPreconnected_Ioo henergyDifferentiable
    (fun time htime => (henergyDeriv time htime).deriv)
  exact ⟨constant, hconstant⟩

/-- Energy conservation with the constant identified by any chosen interior
time. -/
theorem energy_conservation_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {a b t₀ : ℝ} (orbit : ℝ → E × E)
    (ht₀ : t₀ ∈ Ioo a b)
    (horbitMem : ∀ time ∈ Ioo a b,
      (orbit time).1 ∈ (extChartAt I p).target)
    (horbit : ∀ time ∈ Ioo a b, HasDerivAt orbit
      (Submission.GeodesicODE.coordinateField I M p (orbit time)) time) :
    ∀ time ∈ Ioo a b,
      coordinateEnergy I M p (orbit time) = coordinateEnergy I M p (orbit t₀) := by
  obtain ⟨energy, henergy⟩ := energy_conservation I M p orbit horbitMem horbit
  intro time htime
  exact (henergy time htime).trans (henergy t₀ ht₀).symm

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 1000000 in
theorem coordinateEnergy_fderiv_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (state variation : E × E)
    (hstate : state.1 ∈ (extChartAt I p).target) :
    fderiv ℝ (coordinateEnergy I M p) state variation =
      fderiv ℝ (Submission.GeodesicODE.coordMetric I M p) state.1
          variation.1 state.2 state.2 +
        Submission.GeodesicODE.coordMetric I M p state.1 variation.2 state.2 +
        Submission.GeodesicODE.coordMetric I M p state.1 state.2 variation.2 := by
  have hmetric : HasFDerivAt (Submission.GeodesicODE.coordMetric I M p)
      (fderiv ℝ (Submission.GeodesicODE.coordMetric I M p) state.1) state.1 :=
    ((((Submission.GeodesicODE.coordMetric_contDiffOn I M p) state.1 hstate).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hstate)).differentiableAt
        (by norm_num)).hasFDerivAt
  have hfst : HasFDerivAt (fun z : E × E => z.1)
      (ContinuousLinearMap.fst ℝ E E) state := hasFDerivAt_fst
  have hmetricState : HasFDerivAt
      (Submission.GeodesicODE.coordMetric I M p ∘ fun z : E × E => z.1)
      (fderiv ℝ (Submission.GeodesicODE.coordMetric I M p) state.1 ∘L
        ContinuousLinearMap.fst ℝ E E) state :=
    HasFDerivAt.comp (E := E × E) (F := E)
      (G := E →L[ℝ] E →L[ℝ] ℝ) state hmetric hfst
  have hvelocity : HasFDerivAt (fun z : E × E => z.2)
      (ContinuousLinearMap.snd ℝ E E) state := hasFDerivAt_snd
  have henergy := (hmetricState.clm_apply hvelocity).clm_apply hvelocity
  have henergy' : HasFDerivAt (coordinateEnergy I M p)
      (((Submission.GeodesicODE.coordMetric I M p ∘ fun z : E × E => z.1) state
          state.2).comp (ContinuousLinearMap.snd ℝ E E) +
        (((Submission.GeodesicODE.coordMetric I M p ∘ fun z : E × E => z.1) state).comp
            (ContinuousLinearMap.snd ℝ E E) +
          (fderiv ℝ (Submission.GeodesicODE.coordMetric I M p) state.1 ∘L
            ContinuousLinearMap.fst ℝ E E).flip state.2).flip state.2) state := by
    apply henergy.congr_of_eventuallyEq
    filter_upwards [] with z
    rfl
  rw [henergy'.fderiv]
  change
    Submission.GeodesicODE.coordMetric I M p state.1 state.2 variation.2 +
        (Submission.GeodesicODE.coordMetric I M p state.1 variation.2 state.2 +
          fderiv ℝ (Submission.GeodesicODE.coordMetric I M p) state.1
            variation.1 state.2 state.2) = _
  ring

set_option maxHeartbeats 1000000 in
theorem coordinateMetric_fderiv_symm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (u : E) (hu : u ∈ (extChartAt I p).target) (a v w : E) :
    fderiv ℝ (Submission.GeodesicODE.coordMetric I M p) u a v w =
      fderiv ℝ (Submission.GeodesicODE.coordMetric I M p) u a w v := by
  have hmetricDiff : DifferentiableAt ℝ
      (Submission.GeodesicODE.coordMetric I M p) u :=
    (((Submission.GeodesicODE.coordMetric_contDiffOn I M p) u hu).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hu)).differentiableAt (by norm_num)
  have heq : (fun y => Submission.GeodesicODE.coordMetric I M p y v w) =ᶠ[𝓝 u]
      (fun y => Submission.GeodesicODE.coordMetric I M p y w v) := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hu] with y hy
    exact Submission.GeodesicODE.coordMetric_symm I M p hy v w
  rw [← Submission.GeodesicODE.fderiv_metric_apply_const
      (Submission.GeodesicODE.coordMetric I M p) u a v w hmetricDiff,
    ← Submission.GeodesicODE.fderiv_metric_apply_const
      (Submission.GeodesicODE.coordMetric I M p) u a w v hmetricDiff]
  have hderivative :
      fderiv ℝ (fun y => Submission.GeodesicODE.coordMetric I M p y v w) u =
        fderiv ℝ (fun y => Submission.GeodesicODE.coordMetric I M p y w v) u :=
    Filter.EventuallyEq.fderiv_eq heq
  exact congrArg (fun derivative : E →L[ℝ] ℝ => derivative a) hderivative

set_option maxHeartbeats 1000000 in
theorem christoffel_symm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (u : E) (hu : u ∈ (extChartAt I p).target) (v w : E) :
    Submission.GeodesicODE.christoffel I M p u v w =
      Submission.GeodesicODE.christoffel I M p u w v := by
  apply (Submission.GeodesicODE.coordMetricEquiv I M p u hu).injective
  ext z
  change Submission.GeodesicODE.coordMetric I M p u
      (Submission.GeodesicODE.christoffel I M p u v w) z =
    Submission.GeodesicODE.coordMetric I M p u
      (Submission.GeodesicODE.christoffel I M p u w v) z
  rw [Submission.GeodesicODE.coordMetric_christoffel I M p u hu,
    Submission.GeodesicODE.coordMetric_christoffel I M p u hu]
  simp only [Submission.GeodesicODE.koszulOperator_apply]
  rw [coordinateMetric_fderiv_symm I M p u hu z v w]
  ring


set_option maxHeartbeats 1000000 in
theorem selectedAt_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (state₀ : E × E) (t₀ : ℝ)
    (package : GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (time : Icc (t₀ - package.variation.ε) (t₀ + package.variation.ε)) :
    HasFDerivAt (fun initial => package.variation.selected initial time)
      (package.variation.initialVariation time) state₀ := by
  have hselectedDerivative : HasFDerivAt package.variation.selected
      (fderiv ℝ package.variation.selected state₀) state₀ :=
    (package.variation.selected_contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
  have hevaluated := (ContinuousMap.evalCLM ℝ time).hasFDerivAt.comp
    state₀ hselectedDerivative
  convert hevaluated using 1
  all_goals try { apply _root_.AddCommGroup.ext; rfl }
  all_goals try { apply _root_.Module.ext; rfl }
  all_goals try { apply _root_.TopologicalSpace.ext; ext set; simp only [isOpen_iff_mem_nhds] }
  · funext initial
    rfl
  · exact package.variation.variation_eq time

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 2000000 in
theorem radialEnergy_variation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (state₀ : E × E) (t₀ : ℝ)
    (package : GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (time : Ioo (t₀ - package.variation.ε) (t₀ + package.variation.ε))
    (variation : E × E) :
    fderiv ℝ (coordinateEnergy I M p)
        (package.variation.selected state₀
          ⟨time, Ioo_subset_Icc_self time.2⟩)
        (package.variation.initialVariation time variation) =
      fderiv ℝ (coordinateEnergy I M p) state₀ variation := by
  let timeIcc : Icc (t₀ - package.variation.ε)
      (t₀ + package.variation.ε) := ⟨time, Ioo_subset_Icc_self time.2⟩
  let t₀Icc : Icc (t₀ - package.variation.ε)
      (t₀ + package.variation.ε) :=
    ⟨t₀, by constructor <;> linarith [package.variation.ε_pos]⟩
  change fderiv ℝ (coordinateEnergy I M p)
      (package.variation.selected state₀ timeIcc)
      (package.variation.initialVariation timeIcc variation) =
    fderiv ℝ (coordinateEnergy I M p) state₀ variation
  have ht₀ : t₀ ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε) := by
    constructor <;> linarith [package.variation.ε_pos]
  have hselectedAt := selectedAt_hasFDerivAt I M p state₀ t₀ package timeIcc
  have horbitMem := package.variation.localDomain_subset_chart
    (package.variation.selected_center_mem timeIcc)
  have hstate₀ : state₀.1 ∈ (extChartAt I p).target := by
    have hselectedInitial := package.flow_initial state₀ package.state₀_mem
    have hjoint := package.jointFlow_eq_flow (state₀, t₀)
      ⟨package.state₀_mem, Ioo_subset_Icc_self ht₀⟩
    have hselected := package.jointFlow_eq_selected (state₀, t₀)
    have hstateEq : package.variation.selected state₀ t₀Icc = state₀ := by
      calc
        package.variation.selected state₀ t₀Icc = package.jointFlow (state₀, t₀) := by
          rw [hselected]
          congr 1
          exact (Set.projIcc_of_mem _ (Ioo_subset_Icc_self ht₀)).symm
        _ = package.variation.flow (state₀, t₀) := hjoint
        _ = state₀ := hselectedInitial
    have hmem := package.variation.localDomain_subset_chart
      (package.variation.selected_center_mem t₀Icc)
    rw [hstateEq] at hmem
    exact hmem.1
  have hmetricAtOrbit : DifferentiableAt ℝ
      (fun state : E × E => GeodesicODE.coordMetric I M p state.1)
      (package.variation.selected state₀ timeIcc) :=
    ((((GeodesicODE.coordMetric_contDiffOn I M p) _ horbitMem.1).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds horbitMem.1)).differentiableAt
        (by norm_num)).comp _ differentiableAt_fst
  have henergyAtOrbit : HasFDerivAt (coordinateEnergy I M p)
      (fderiv ℝ (coordinateEnergy I M p)
        (package.variation.selected state₀ timeIcc))
      (package.variation.selected state₀ timeIcc) := by
    exact ((hmetricAtOrbit.clm_apply differentiableAt_snd).clm_apply
      differentiableAt_snd).hasFDerivAt
  have hleft := henergyAtOrbit.comp state₀ hselectedAt
  have henergyEventually :
      (fun initial => coordinateEnergy I M p
        (package.variation.selected initial timeIcc)) =ᶠ[𝓝 state₀]
        coordinateEnergy I M p := by
    filter_upwards [package.variation.flow_eventually] with initial hinitial
    rcases hinitial with
      ⟨hflowInitial, hflowDerivative, _hfieldDerivative,
        hselectedMem, hselectedEq, _hpicard⟩
    have hmem : ∀ s ∈ Ioo (t₀ - package.variation.ε)
        (t₀ + package.variation.ε),
        (package.variation.flow (initial, s)).1 ∈ (extChartAt I p).target := by
      intro s hs
      have hselectedLocal := package.variation.localDomain_subset_chart
        (hselectedMem ⟨s, Ioo_subset_Icc_self hs⟩)
      rw [hselectedEq ⟨s, Ioo_subset_Icc_self hs⟩] at hselectedLocal
      exact hselectedLocal.1
    have hderiv : ∀ s ∈ Ioo (t₀ - package.variation.ε)
        (t₀ + package.variation.ε),
        HasDerivAt (fun r => package.variation.flow (initial, r))
          (GeodesicODE.coordinateField I M p
            (package.variation.flow (initial, s))) s := by
      intro s hs
      exact (hflowDerivative s (Ioo_subset_Icc_self hs)).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)
    have henergy := energy_conservation_eq I M p
      (fun s => package.variation.flow (initial, s)) ht₀ hmem hderiv time time.2
    rw [hselectedEq timeIcc, henergy, hflowInitial]
  have hmetricAtInitial : DifferentiableAt ℝ
      (fun state : E × E => GeodesicODE.coordMetric I M p state.1) state₀ :=
    ((((GeodesicODE.coordMetric_contDiffOn I M p) _ hstate₀).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hstate₀)).differentiableAt
        (by norm_num)).comp _ differentiableAt_fst
  have hright : HasFDerivAt (coordinateEnergy I M p)
      (fderiv ℝ (coordinateEnergy I M p) state₀) state₀ := by
    exact ((hmetricAtInitial.clm_apply differentiableAt_snd).clm_apply
      differentiableAt_snd).hasFDerivAt
  have hleftAsRight := hleft.congr_of_eventuallyEq henergyEventually.symm
  have hlinear := hleftAsRight.unique hright
  exact congrArg (fun derivative => derivative variation) hlinear



set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 2000000 in
theorem radialEnergy_covariant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (u v : E) (hu : u ∈ (extChartAt I p).target) (t₀ : ℝ)
    (package : GeodesicFlow.ChartLocalFlowPackage I M p (u, v) t₀)
    (time : Ioo (t₀ - package.variation.ε) (t₀ + package.variation.ε))
    (w : E) :
    let orbit := package.variation.selected (u, v)
      ⟨time, Ioo_subset_Icc_self time.2⟩
    let variation := package.variation.initialVariation time (0, w)
    GeodesicODE.coordMetric I M p orbit.1 orbit.2
        (variation.2 + GeodesicODE.christoffel I M p orbit.1
          orbit.2 variation.1) =
      GeodesicODE.coordMetric I M p u v w := by
  let timeIcc : Icc (t₀ - package.variation.ε)
      (t₀ + package.variation.ε) := ⟨time, Ioo_subset_Icc_self time.2⟩
  let orbit := package.variation.selected (u, v) timeIcc
  let variation := package.variation.initialVariation timeIcc (0, w)
  have horbitMem := (package.variation.localDomain_subset_chart
    (package.variation.selected_center_mem timeIcc)).1
  have henergy := radialEnergy_variation I M p (u, v) t₀ package time (0, w)
  have horbitDerivative := coordinateEnergy_fderiv_apply I M p orbit variation horbitMem
  have hinitialDerivative := coordinateEnergy_fderiv_apply I M p (u, v) (0, w) hu
  have hmetricSymmOrbit (first second : E) :
      GeodesicODE.coordMetric I M p orbit.1 first second =
        GeodesicODE.coordMetric I M p orbit.1 second first :=
    GeodesicODE.coordMetric_symm I M p horbitMem first second
  have hmetricSymmInitial :
      GeodesicODE.coordMetric I M p u w v =
        GeodesicODE.coordMetric I M p u v w :=
    GeodesicODE.coordMetric_symm I M p hu w v
  have hchristoffel :
      GeodesicODE.christoffel I M p orbit.1 variation.1 orbit.2 =
        GeodesicODE.christoffel I M p orbit.1 orbit.2 variation.1 :=
    christoffel_symm I M p orbit.1 horbitMem variation.1 orbit.2
  rw [horbitDerivative, hinitialDerivative] at henergy
  simp only [map_zero, zero_apply] at henergy
  rw [coordinate_metric_compatibility I M p orbit.1 horbitMem variation.1
      orbit.2 orbit.2, hchristoffel,
    hmetricSymmOrbit
      (GeodesicODE.christoffel I M p orbit.1 orbit.2 variation.1) orbit.2,
    hmetricSymmOrbit variation.2 orbit.2, hmetricSymmInitial] at henergy
  change GeodesicODE.coordMetric I M p orbit.1 orbit.2
      (variation.2 + GeodesicODE.christoffel I M p orbit.1 orbit.2 variation.1) = _
  simp only [map_add]
  linarith


set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 2000000 in
theorem initialVariation_position_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (u v : E) (t₀ : ℝ)
    (package : GeodesicFlow.ChartLocalFlowPackage I M p (u, v) t₀)
    (w : E) {time : ℝ}
    (htime : time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε)) :
    HasDerivAt (fun s => (package.variation.initialVariation s (0, w)).1)
      (package.variation.initialVariation time (0, w)).2 time := by
  have htimeIcc := Ioo_subset_Icc_self htime
  have hvariation := (package.variation.variation_hasDerivWithinAt time htimeIcc).hasDerivAt
    (Icc_mem_nhds htime.1 htime.2)
  have hevaluated := hvariation.clm_apply (hasDerivAt_const time (0, w))
  have hevaluated' : HasDerivAt
      (fun s => package.variation.initialVariation s (0, w))
      ((fderiv ℝ (GeodesicODE.coordinateField I M p)
          (package.variation.selected (u, v) ⟨time, htimeIcc⟩) ∘L
        package.variation.initialVariation time) (0, w)) time := by
    convert hevaluated using 1
    all_goals try { apply _root_.AddCommGroup.ext; rfl }
    all_goals try { apply _root_.Module.ext; rfl }
    all_goals try { apply _root_.TopologicalSpace.ext; ext set; simp only [isOpen_iff_mem_nhds] }
    · rw [map_zero, add_zero]
  let orbit := package.variation.selected (u, v) ⟨time, htimeIcc⟩
  let varied := package.variation.initialVariation time (0, w)
  have horbitMem := (package.variation.localDomain_subset_chart
    (package.variation.selected_center_mem ⟨time, htimeIcc⟩)).1
  have hfield : HasFDerivAt (GeodesicODE.coordinateField I M p)
      (fderiv ℝ (GeodesicODE.coordinateField I M p) orbit) orbit :=
    ((GeodesicODE.coordinateField_contDiffOn I M p) orbit ⟨horbitMem, Set.mem_univ _⟩).contDiffAt
      (((isOpen_extChartAt_target p).prod isOpen_univ).mem_nhds
        ⟨horbitMem, Set.mem_univ _⟩) |>.differentiableAt (by norm_num) |>.hasFDerivAt
  have hfirstDerivative :
      (ContinuousLinearMap.fst ℝ E E ∘L
        fderiv ℝ (GeodesicODE.coordinateField I M p) orbit) =
      ContinuousLinearMap.snd ℝ E E := by
    have hfirst := hfield.fst
    have hfirst' : HasFDerivAt (fun state : E × E => state.2)
        (ContinuousLinearMap.fst ℝ E E ∘L
          fderiv ℝ (GeodesicODE.coordinateField I M p) orbit) orbit := by
      apply hfirst.congr_of_eventuallyEq
      filter_upwards [] with state
      rfl
    exact hfirst'.unique hasFDerivAt_snd
  have hposition := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt
    time hevaluated'
  convert hposition using 1
  · rfl
  · change varied.2 = (ContinuousLinearMap.fst ℝ E E ∘L
        (fderiv ℝ (GeodesicODE.coordinateField I M p) orbit ∘L
          package.variation.initialVariation time)) (0, w)
    rw [← ContinuousLinearMap.comp_assoc, hfirstDerivative]
    rfl

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 2000000 in
theorem sharedFlow_energy_variation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (time : Ioo (t₀ - package.variation.ε) (t₀ + package.variation.ε))
    (direction : E × E) :
    fderiv ℝ (coordinateEnergy I M p)
        (package.jointFlow (initial, time))
        (package.initialVariationAt I M p initial time direction) =
      fderiv ℝ (coordinateEnergy I M p) initial direction := by
  let timeIcc : Icc (t₀ - package.variation.ε)
      (t₀ + package.variation.ε) := ⟨time, Ioo_subset_Icc_self time.2⟩
  let t₀Icc : Icc (t₀ - package.variation.ε)
      (t₀ + package.variation.ε) :=
    ⟨t₀, by constructor <;> linarith [package.variation.ε_pos]⟩
  have ht₀ : t₀ ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε) := by
    constructor <;> linarith [package.variation.ε_pos]
  have hjointAt := package.jointFlow_initial_hasFDerivAt
    I M p initial hinitial time
  have horbitMem : (package.jointFlow (initial, time)).1 ∈
      (extChartAt I p).target := by
    rw [package.jointFlow_eq_selected]
    exact (package.selected_mem_chart initial hinitial _).1
  have hinitialMem : initial.1 ∈ (extChartAt I p).target := by
    have hmem := package.selected_mem_chart initial hinitial t₀Icc
    have hselectedEq : package.variation.selected initial t₀Icc = initial := by
      calc
        package.variation.selected initial t₀Icc =
            package.jointFlow (initial, t₀) := by
          rw [package.jointFlow_eq_selected]
          congr 1
          exact (Set.projIcc_of_mem _ t₀Icc.2).symm
        _ = package.variation.flow (initial, t₀) :=
          package.jointFlow_eq_flow (initial, t₀) ⟨hinitial, t₀Icc.2⟩
        _ = initial := package.flow_initial initial hinitial
    rw [hselectedEq] at hmem
    exact hmem.1
  have hmetricAtOrbit : DifferentiableAt ℝ
      (fun state : E × E => GeodesicODE.coordMetric I M p state.1)
      (package.jointFlow (initial, time)) :=
    ((((GeodesicODE.coordMetric_contDiffOn I M p) _ horbitMem).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds horbitMem)).differentiableAt
        (by norm_num)).comp _ differentiableAt_fst
  have henergyAtOrbit : HasFDerivAt (coordinateEnergy I M p)
      (fderiv ℝ (coordinateEnergy I M p)
        (package.jointFlow (initial, time)))
      (package.jointFlow (initial, time)) := by
    exact ((hmetricAtOrbit.clm_apply differentiableAt_snd).clm_apply
      differentiableAt_snd).hasFDerivAt
  have hleft := henergyAtOrbit.comp initial hjointAt
  have henergyEventually :
      (fun nearby => coordinateEnergy I M p
        (package.jointFlow (nearby, time))) =ᶠ[𝓝 initial]
        coordinateEnergy I M p := by
    filter_upwards [package.stateDomain_open.mem_nhds hinitial] with nearby hnearby
    have hmem : ∀ s ∈ Ioo (t₀ - package.variation.ε)
        (t₀ + package.variation.ε),
        (package.variation.flow (nearby, s)).1 ∈ (extChartAt I p).target := by
      intro s hs
      have hselected := package.selected_mem_chart nearby hnearby
        ⟨s, Ioo_subset_Icc_self hs⟩
      have hjointSelected := package.jointFlow_eq_selected (nearby, s)
      have hjointFlow := package.jointFlow_eq_flow (nearby, s)
        ⟨hnearby, Ioo_subset_Icc_self hs⟩
      have hselectedEq : package.variation.selected nearby
          ⟨s, Ioo_subset_Icc_self hs⟩ = package.variation.flow (nearby, s) := by
        calc
          package.variation.selected nearby ⟨s, Ioo_subset_Icc_self hs⟩ =
              package.jointFlow (nearby, s) := by
            rw [hjointSelected]
            congr 1
            exact (Set.projIcc_of_mem _ (Ioo_subset_Icc_self hs)).symm
          _ = package.variation.flow (nearby, s) := hjointFlow
      rw [hselectedEq] at hselected
      exact hselected.1
    have hderiv : ∀ s ∈ Ioo (t₀ - package.variation.ε)
        (t₀ + package.variation.ε),
        HasDerivAt (fun r => package.variation.flow (nearby, r))
          (GeodesicODE.coordinateField I M p
            (package.variation.flow (nearby, s))) s := by
      intro s hs
      exact (package.flow_hasDerivWithinAt nearby hnearby s
        (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have henergy := energy_conservation_eq I M p
      (fun s => package.variation.flow (nearby, s)) ht₀ hmem hderiv time time.2
    rw [package.jointFlow_eq_flow (nearby, time)
      ⟨hnearby, Ioo_subset_Icc_self time.2⟩, henergy,
      package.flow_initial nearby hnearby]
  have hmetricAtInitial : DifferentiableAt ℝ
      (fun state : E × E => GeodesicODE.coordMetric I M p state.1) initial :=
    ((((GeodesicODE.coordMetric_contDiffOn I M p) _ hinitialMem).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hinitialMem)).differentiableAt
        (by norm_num)).comp _ differentiableAt_fst
  have hright : HasFDerivAt (coordinateEnergy I M p)
      (fderiv ℝ (coordinateEnergy I M p) initial) initial := by
    exact ((hmetricAtInitial.clm_apply differentiableAt_snd).clm_apply
      differentiableAt_snd).hasFDerivAt
  have hleftAsRight := hleft.congr_of_eventuallyEq henergyEventually.symm
  have hlinear := hleftAsRight.unique hright
  exact congrArg (fun derivative => derivative direction) hlinear

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 2000000 in
theorem sharedFlow_radialEnergy_covariant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (hinitialMem : initial.1 ∈ (extChartAt I p).target)
    (time : Ioo (t₀ - package.variation.ε) (t₀ + package.variation.ε))
    (w : E) :
    let orbit := package.jointFlow (initial, time)
    let variation := package.initialVariationAt I M p initial time (0, w)
    GeodesicODE.coordMetric I M p orbit.1 orbit.2
        (variation.2 + GeodesicODE.christoffel I M p orbit.1
          orbit.2 variation.1) =
      GeodesicODE.coordMetric I M p initial.1 initial.2 w := by
  let orbit := package.jointFlow (initial, time)
  let variation := package.initialVariationAt I M p initial time (0, w)
  have horbitMem : orbit.1 ∈ (extChartAt I p).target := by
    dsimp only [orbit]
    rw [package.jointFlow_eq_selected]
    exact (package.selected_mem_chart initial hinitial _).1
  have henergy := sharedFlow_energy_variation I M p package initial hinitial time (0, w)
  have horbitDerivative := coordinateEnergy_fderiv_apply I M p orbit variation horbitMem
  have hinitialDerivative := coordinateEnergy_fderiv_apply I M p initial (0, w) hinitialMem
  have hmetricSymmOrbit (first second : E) :
      GeodesicODE.coordMetric I M p orbit.1 first second =
        GeodesicODE.coordMetric I M p orbit.1 second first :=
    GeodesicODE.coordMetric_symm I M p horbitMem first second
  have hmetricSymmInitial :
      GeodesicODE.coordMetric I M p initial.1 w initial.2 =
        GeodesicODE.coordMetric I M p initial.1 initial.2 w :=
    GeodesicODE.coordMetric_symm I M p hinitialMem w initial.2
  have hchristoffel :
      GeodesicODE.christoffel I M p orbit.1 variation.1 orbit.2 =
        GeodesicODE.christoffel I M p orbit.1 orbit.2 variation.1 :=
    christoffel_symm I M p orbit.1 horbitMem variation.1 orbit.2
  rw [horbitDerivative, hinitialDerivative] at henergy
  simp only [map_zero, zero_apply] at henergy
  rw [coordinate_metric_compatibility I M p orbit.1 horbitMem variation.1
      orbit.2 orbit.2, hchristoffel,
    hmetricSymmOrbit
      (GeodesicODE.christoffel I M p orbit.1 orbit.2 variation.1) orbit.2,
    hmetricSymmOrbit variation.2 orbit.2, hmetricSymmInitial] at henergy
  change GeodesicODE.coordMetric I M p orbit.1 orbit.2
      (variation.2 + GeodesicODE.christoffel I M p orbit.1 orbit.2 variation.1) = _
  simp only [map_add]
  linarith

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 2000000 in
theorem sharedFlow_initialVariation_position_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain)
    (w : E) {time : ℝ}
    (htime : time ∈ Ioo (t₀ - package.variation.ε)
      (t₀ + package.variation.ε)) :
    HasDerivAt
      (fun s => (package.initialVariationAt I M p initial s (0, w)).1)
      (package.initialVariationAt I M p initial time (0, w)).2 time := by
  have htimeIcc := Ioo_subset_Icc_self htime
  have hvariation := (package.initialVariationAt_hasDerivWithinAt
    I M p initial hinitial time htimeIcc).hasDerivAt
      (Icc_mem_nhds htime.1 htime.2)
  have hevaluated := hvariation.clm_apply (hasDerivAt_const time (0, w))
  have hevaluated' : HasDerivAt
      (fun s => package.initialVariationAt I M p initial s (0, w))
      ((fderiv ℝ (GeodesicODE.coordinateField I M p)
          (package.variation.selected initial ⟨time, htimeIcc⟩) ∘L
        package.initialVariationAt I M p initial time) (0, w)) time := by
    convert hevaluated using 1
    all_goals try { apply _root_.AddCommGroup.ext; rfl }
    all_goals try { apply _root_.Module.ext; rfl }
    all_goals try { apply _root_.TopologicalSpace.ext; ext set; simp only [isOpen_iff_mem_nhds] }
    · rw [map_zero, add_zero]
  let orbit := package.variation.selected initial ⟨time, htimeIcc⟩
  let varied := package.initialVariationAt I M p initial time (0, w)
  have horbitMem := (package.selected_mem_chart initial hinitial
    ⟨time, htimeIcc⟩).1
  have hfield : HasFDerivAt (GeodesicODE.coordinateField I M p)
      (fderiv ℝ (GeodesicODE.coordinateField I M p) orbit) orbit :=
    ((GeodesicODE.coordinateField_contDiffOn I M p) orbit
      ⟨horbitMem, Set.mem_univ _⟩).contDiffAt
      (((isOpen_extChartAt_target p).prod isOpen_univ).mem_nhds
        ⟨horbitMem, Set.mem_univ _⟩) |>.differentiableAt (by norm_num) |>.hasFDerivAt
  have hfirstDerivative :
      (ContinuousLinearMap.fst ℝ E E ∘L
        fderiv ℝ (GeodesicODE.coordinateField I M p) orbit) =
      ContinuousLinearMap.snd ℝ E E := by
    have hfirst := hfield.fst
    have hfirst' : HasFDerivAt (fun state : E × E => state.2)
        (ContinuousLinearMap.fst ℝ E E ∘L
          fderiv ℝ (GeodesicODE.coordinateField I M p) orbit) orbit := by
      apply hfirst.congr_of_eventuallyEq
      filter_upwards [] with state
      rfl
    exact hfirst'.unique hasFDerivAt_snd
  have hposition := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt
    time hevaluated'
  convert hposition using 1
  · rfl
  · change varied.2 = (ContinuousLinearMap.fst ℝ E E ∘L
        (fderiv ℝ (GeodesicODE.coordinateField I M p) orbit ∘L
          package.initialVariationAt I M p initial time)) (0, w)
    rw [← ContinuousLinearMap.comp_assoc, hfirstDerivative]
    rfl

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 3000000 in
/-- General radial Gauss pairing identity for every initial state in one
shared chart-local flow package. -/
theorem gauss_lemma
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain) (w : E) :
    ∀ time ∈ Ioo (t₀ - package.variation.ε)
        (t₀ + package.variation.ε),
      coordinatePairing I M p (package.jointFlow (initial, time))
          (package.jointFlow (initial, time)).2
          (package.initialVariationAt I M p initial time (0, w)).1 =
        (time - t₀) * GeodesicODE.coordMetric I M p
          initial.1 initial.2 w := by
  let a := t₀ - package.variation.ε
  let b := t₀ + package.variation.ε
  let orbit : ℝ → E × E := fun time => package.jointFlow (initial, time)
  let variation : ℝ → E := fun time =>
    (package.initialVariationAt I M p initial time (0, w)).1
  let variation' : ℝ → E := fun time =>
    (package.initialVariationAt I M p initial time (0, w)).2
  let constant := GeodesicODE.coordMetric I M p initial.1 initial.2 w
  have ht₀ : t₀ ∈ Ioo a b := by
    dsimp [a, b]
    constructor <;> linarith [package.variation.ε_pos]
  have hinitialMem : initial.1 ∈ (extChartAt I p).target := by
    have htimeIcc := Ioo_subset_Icc_self ht₀
    have hmem := package.selected_mem_chart initial hinitial ⟨t₀, htimeIcc⟩
    have hselectedEq : package.variation.selected initial ⟨t₀, htimeIcc⟩ =
        initial := by
      calc
        package.variation.selected initial ⟨t₀, htimeIcc⟩ =
            package.jointFlow (initial, t₀) := by
          rw [package.jointFlow_eq_selected]
          congr 1
          exact (Set.projIcc_of_mem _ htimeIcc).symm
        _ = package.variation.flow (initial, t₀) :=
          package.jointFlow_eq_flow (initial, t₀) ⟨hinitial, htimeIcc⟩
        _ = initial := package.flow_initial initial hinitial
    rw [hselectedEq] at hmem
    exact hmem.1
  have horbitMem : ∀ time ∈ Ioo a b,
      (orbit time).1 ∈ (extChartAt I p).target := by
    intro time htime
    change (package.jointFlow (initial, time)).1 ∈ (extChartAt I p).target
    rw [package.jointFlow_eq_selected]
    exact (package.selected_mem_chart initial hinitial _).1
  have horbit : ∀ time ∈ Ioo a b, HasDerivAt orbit
      (GeodesicODE.coordinateField I M p (orbit time)) time := by
    intro time htime
    have htimeIcc : time ∈ Icc (t₀ - package.variation.ε)
        (t₀ + package.variation.ε) := Ioo_subset_Icc_self htime
    have hflow := package.flow_hasDerivWithinAt initial hinitial time htimeIcc
    have hjoint : HasDerivWithinAt orbit
        (GeodesicODE.coordinateField I M p
          (package.variation.flow (initial, time)))
        (Icc (t₀ - package.variation.ε)
          (t₀ + package.variation.ε)) time := by
      apply hflow.congr
      · intro s hs
        exact package.jointFlow_eq_flow (initial, s) ⟨hinitial, hs⟩
      · exact package.jointFlow_eq_flow (initial, time) ⟨hinitial, htimeIcc⟩
    have hjointAt := hjoint.hasDerivAt (Icc_mem_nhds htime.1 htime.2)
    apply hjointAt.congr_deriv
    exact congrArg (GeodesicODE.coordinateField I M p)
      (package.jointFlow_eq_flow (initial, time) ⟨hinitial, htimeIcc⟩).symm
  have hvariation : ∀ time ∈ Ioo a b,
      HasDerivAt variation (variation' time) time := by
    intro time htime
    exact sharedFlow_initialVariation_position_hasDerivAt
      I M p package initial hinitial w htime
  have hcovariant : ∀ time ∈ Ioo a b,
      GeodesicODE.coordMetric I M p (orbit time).1 (orbit time).2
        (variation' time + GeodesicODE.christoffel I M p
          (orbit time).1 (orbit time).2 (variation time)) = constant := by
    intro time htime
    let timeIoo : Ioo (t₀ - package.variation.ε)
        (t₀ + package.variation.ε) := ⟨time, htime⟩
    exact sharedFlow_radialEnergy_covariant I M p package initial hinitial
      hinitialMem timeIoo w
  have htransport := gauss_transport_affine_identity I M p orbit variation variation'
    constant ht₀ horbitMem horbit hvariation hcovariant
  have horbitInitial : orbit t₀ = initial := by
    have htimeIcc := Ioo_subset_Icc_self ht₀
    dsimp only [orbit]
    rw [package.jointFlow_eq_flow (initial, t₀) ⟨hinitial, htimeIcc⟩,
      package.flow_initial initial hinitial]
  have hvariationInitial : variation t₀ = 0 := by
    dsimp only [variation]
    rw [package.initialVariationAt_anchor I M p initial hinitial]
    rfl
  intro time htime
  have h := htransport time htime
  rw [horbitInitial, hvariationInitial] at h
  simpa only [coordinatePairing, map_zero, zero_apply, zero_add, constant] using h

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 1000000 in
theorem coordinateEndpointPair_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state₀ : E × E}
    (package : GeodesicFlow.ChartLocalFlowPackage I M p state₀ 0)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain) :
    HasFDerivAt (coordinateEndpointPair I M p package)
      ((ContinuousLinearMap.fst ℝ E E).prod
        (ContinuousLinearMap.fst ℝ E E ∘L
          package.initialVariationAt I M p initial
            (package.variation.ε / 2))) initial := by
  let time : Ioo (0 - package.variation.ε)
      (0 + package.variation.ε) :=
    ⟨package.variation.ε / 2, by
      constructor <;> linarith [package.variation.ε_pos]⟩
  have hflow := package.jointFlow_initial_hasFDerivAt I M p initial hinitial time
  have hposition := hflow.fst
  have hpair := hasFDerivAt_fst.prodMk hposition
  convert hpair using 1
  all_goals try { apply _root_.AddCommGroup.ext; rfl }
  all_goals try { apply _root_.Module.ext; rfl }
  all_goals try { apply _root_.TopologicalSpace.ext; ext set; simp only [isOpen_iff_mem_nhds] }
  · funext nearby
    rfl

/-- The second component of the two-endpoint derivative is exactly the
position component of the same shared-flow initial variation. -/
theorem coordinateEndpointPair_fderiv_velocity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state₀ : E × E}
    (package : GeodesicFlow.ChartLocalFlowPackage I M p state₀ 0)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain) (w : E) :
    (fderiv ℝ (coordinateEndpointPair I M p package) initial (0, w)).2 =
      (package.initialVariationAt I M p initial
        (package.variation.ε / 2) (0, w)).1 := by
  rw [(coordinateEndpointPair_hasFDerivAt I M p package initial hinitial).fderiv]
  rfl

/-- Tangent-sphere specialization of the general affine Gauss identity. -/
theorem gauss_lemma_sphere_tangent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state₀ : E × E} {t₀ : ℝ}
    (package : GeodesicFlow.ChartLocalFlowPackage I M p state₀ t₀)
    (initial : E × E) (hinitial : initial ∈ package.stateDomain) (w : E)
    (horthogonal : GeodesicODE.coordMetric I M p initial.1 initial.2 w = 0) :
    ∀ time ∈ Ioo (t₀ - package.variation.ε)
        (t₀ + package.variation.ε),
      coordinatePairing I M p (package.jointFlow (initial, time))
          (package.jointFlow (initial, time)).2
          (package.initialVariationAt I M p initial time (0, w)).1 = 0 := by
  intro time htime
  rw [gauss_lemma I M p package initial hinitial w time htime, horthogonal, mul_zero]

/-- For a radial state selected by the totally-normal endpoint inverse, the
image of every tangent-sphere velocity direction under the existing endpoint
map is orthogonal to the terminal radial velocity. -/
theorem TotallyNormalCoordinatePackage.endpoint_sphere_orthogonal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x y : E} (hx : x ∈ ball package.center package.pairRadius)
    (hy : y ∈ ball package.center package.pairRadius) (w : E)
    (horthogonal : GeodesicODE.coordMetric I M p
      (package.initialState x y).1 (package.initialState x y).2 w = 0) :
    GeodesicODE.coordMetric I M p (package.radialState x y package.time).1
      (package.radialState x y package.time).2
      (fderiv ℝ (coordinateEndpointPair I M p package.flowPackage)
        (package.initialState x y) (0, w)).2 = 0 := by
  have hinitial := package.initialState_mem_flowDomain hx hy
  have hgauss := gauss_lemma_sphere_tangent I M p package.flowPackage
    (package.initialState x y) hinitial w horthogonal package.time package.time_mem
  rw [coordinateEndpointPair_fderiv_velocity I M p package.flowPackage
    (package.initialState x y) hinitial w]
  rw [package.time_eq] at hgauss ⊢
  simpa only [coordinatePairing, TotallyNormalCoordinatePackage.radialState] using hgauss


end Submission.NormalNeighborhood

open scoped ENNReal
set_option synthInstance.maxHeartbeats 300000

namespace Submission.NormalNeighborhood

lemma pathELength_ge_of_riemannianEDist_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M]
    [∀ x : M, ENorm (TangentSpace I x)]
    [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)]
    {comparison : ℝ → M} {a b t : ℝ} {radius : ℝ≥0∞}
    (ht : t ∈ Icc a b)
    (hcomparison : CMDiff[Icc a b] 1 comparison)
    (hradius : radius ≤ Manifold.riemannianEDist I (comparison a) (comparison t)) :
    radius ≤ Manifold.pathELength I comparison a b := by
  have hsmooth : CMDiff[Icc a t] 1 comparison :=
    hcomparison.mono (Icc_subset_Icc_right ht.2)
  exact hradius.trans <| (Manifold.riemannianEDist_le_pathELength hsmooth rfl rfl ht.1).trans <|
    Manifold.pathELength_mono le_rfl ht.2

end Submission.NormalNeighborhood

namespace Submission.NormalNeighborhood

lemma radial_displacement_le_pathELength
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M]
    [∀ x : M, ENorm (TangentSpace I x)]
    {comparison : ℝ → M} {radius : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hradius : ContDiffOn ℝ 1 radius (Icc a b))
    (hspeed : ∀ t ∈ Icc a b,
      ‖derivWithin radius (Icc a b) t‖ₑ ≤
        ‖mfderiv[Icc a b] comparison t 1‖ₑ) :
    ‖radius b - radius a‖ₑ ≤ Manifold.pathELength I comparison a b := by
  calc
    ‖radius b - radius a‖ₑ ≤
        ∫⁻ t in Icc a b, ‖derivWithin radius (Icc a b) t‖ₑ :=
      enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hradius hab
    _ ≤ ∫⁻ t in Icc a b, ‖mfderiv[Icc a b] comparison t 1‖ₑ := by
      exact setLIntegral_mono' measurableSet_Icc hspeed
    _ = Manifold.pathELength I comparison a b :=
      (Manifold.pathELength_eq_lintegral_mfderivWithin_Icc).symm

end Submission.NormalNeighborhood

namespace Submission.NormalNeighborhood.TotallyNormalCoordinatePackage

lemma radialState_energy_eq_initial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x y : E} (hx : x ∈ ball package.center package.pairRadius)
    (hy : y ∈ ball package.center package.pairRadius)
    {time : ℝ} (htime : time ∈ Ioo
      (0 - package.flowPackage.variation.ε)
      (0 + package.flowPackage.variation.ε)) :
    coordinateEnergy I M p (package.radialState x y time) =
      coordinateEnergy I M p (package.initialState x y) := by
  have hzero : (0 : ℝ) ∈ Ioo
      (0 - package.flowPackage.variation.ε)
      (0 + package.flowPackage.variation.ε) := by
    constructor <;> linarith [package.flowPackage.variation.ε_pos]
  have hmem : ∀ s ∈ Ioo
      (0 - package.flowPackage.variation.ε)
      (0 + package.flowPackage.variation.ε),
      (package.radialState x y s).1 ∈ (extChartAt I p).target := by
    intro s hs
    exact (package.radialState_mem_chart hx hy
      ⟨s, Ioo_subset_Icc_self hs⟩).1
  have hderiv : ∀ s ∈ Ioo
      (0 - package.flowPackage.variation.ε)
      (0 + package.flowPackage.variation.ε),
      HasDerivAt (package.radialState x y)
        (GeodesicODE.coordinateField I M p (package.radialState x y s)) s := by
    intro s hs
    exact (package.radialState_hasDerivWithinAt hx hy
      (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have henergy := energy_conservation_eq I M p (package.radialState x y)
    hzero hmem hderiv time htime
  have hinitial : package.radialState x y 0 = package.initialState x y := by
    rw [radialState, package.flowPackage.jointFlow_eq_flow]
    · exact package.flowPackage.flow_initial _ (package.initialState_mem_flowDomain hx hy)
    · exact ⟨package.initialState_mem_flowDomain hx hy,
        Ioo_subset_Icc_self hzero⟩
  rwa [hinitial] at henergy

end Submission.NormalNeighborhood.TotallyNormalCoordinatePackage

namespace Submission.NormalNeighborhood.TotallyNormalCoordinatePackage

lemma gauss_radial_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {initial initialDerivative : E × E} {endpointDerivative : E}
    (hinitial : initial ∈ package.flowPackage.stateDomain)
    (hfirst : initialDerivative.1 = 0)
    (hendpoint : fderiv ℝ (coordinateEndpointPair I M p package.flowPackage)
      initial initialDerivative = (0, endpointDerivative)) :
    package.time * GeodesicODE.coordMetric I M p initial.1 initial.2
        initialDerivative.2 =
      GeodesicODE.coordMetric I M p
        (package.flowPackage.jointFlow (initial, package.time)).1
        (package.flowPackage.jointFlow (initial, package.time)).2
        endpointDerivative := by
  have hgauss := gauss_lemma I M p package.flowPackage initial hinitial
    initialDerivative.2 package.time package.time_mem
  have hvariation := coordinateEndpointPair_fderiv_velocity I M p
    package.flowPackage initial hinitial initialDerivative.2
  have hinitialDerivative : initialDerivative = (0, initialDerivative.2) := by
    ext
    · exact hfirst
    · rfl
  have hendpointSecond := congrArg Prod.snd hendpoint
  rw [hinitialDerivative] at hendpointSecond
  rw [hvariation] at hendpointSecond
  simp only at hendpointSecond
  rw [← package.time_eq] at hendpointSecond
  rw [← hendpointSecond]
  simpa only [sub_zero, coordinatePairing] using hgauss.symm

end Submission.NormalNeighborhood.TotallyNormalCoordinatePackage

namespace Submission.NormalNeighborhood

lemma abs_coordMetric_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} {u : E} (hu : u ∈ (extChartAt I p).target) (v w : E) :
    |GeodesicODE.coordMetric I M p u v w| ≤
      Real.sqrt (GeodesicODE.coordMetric I M p u v v) *
        Real.sqrt (GeodesicODE.coordMetric I M p u w w) := by
  rw [GeodesicODE.coordMetric_apply I M p hu,
    GeodesicODE.coordMetric_apply I M p hu,
    GeodesicODE.coordMetric_apply I M p hu,
    ← GeodesicODE.inner_eq_metricCoefficients,
    ← GeodesicODE.inner_eq_metricCoefficients,
    ← GeodesicODE.inner_eq_metricCoefficients]
  simpa only [norm_eq_sqrt_real_inner] using
    abs_real_inner_le_norm
      (GeodesicODE.modelToTangent I p ((extChartAt I p).symm u) v)
      (GeodesicODE.modelToTangent I p ((extChartAt I p).symm u) w)

end Submission.NormalNeighborhood

namespace Submission.NormalNeighborhood

lemma coordinateEnergy_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state : E × E}
    (hstate : state.1 ∈ (extChartAt I p).target) :
    HasFDerivAt (coordinateEnergy I M p)
      (fderiv ℝ (coordinateEnergy I M p) state) state := by
  have hmetric : DifferentiableAt ℝ
      (fun z : E × E => GeodesicODE.coordMetric I M p z.1) state :=
    ((((GeodesicODE.coordMetric_contDiffOn I M p) _ hstate).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hstate)).differentiableAt
        (by norm_num)).comp _ differentiableAt_fst
  exact ((hmetric.clm_apply differentiableAt_snd).clm_apply
    differentiableAt_snd).hasFDerivAt

lemma coordinateEnergy_fderiv_vertical
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state : E × E} (hstate : state.1 ∈ (extChartAt I p).target)
    (w : E) :
    fderiv ℝ (coordinateEnergy I M p) state (0, w) =
      2 * GeodesicODE.coordMetric I M p state.1 state.2 w := by
  rw [coordinateEnergy_fderiv_apply I M p state (0, w) hstate]
  simp only [map_zero, zero_apply, zero_add]
  rw [GeodesicODE.coordMetric_symm I M p hstate w state.2]
  ring

end Submission.NormalNeighborhood

namespace Submission.NormalNeighborhood.TotallyNormalCoordinateC2Package

noncomputable def initialStateCurve
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    (x : E) (endpoint : ℝ → E) (t : ℝ) : E × E :=
  package.toTotallyNormalCoordinatePackage.initialState x (endpoint t)

lemma initialStateCurve_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {x : E} {endpoint : ℝ → E} {s : Set ℝ}
    (hendpoint : ContDiffOn ℝ 1 endpoint s)
    (hmaps : ∀ t ∈ s,
      (x, endpoint t) ∈ package.toTotallyNormalCoordinatePackage.endpointEquiv.target) :
    ContDiffOn ℝ 1 (package.initialStateCurve x endpoint) s := by
  have hpair : ContDiffOn ℝ 1 (fun t => (x, endpoint t)) s :=
    contDiffOn_const.prodMk hendpoint
  exact package.endpointEquiv_symm_contDiffOn.of_le (by norm_num) |>.comp
    hpair hmaps

lemma initialStateCurve_fst
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {x : E} {endpoint : ℝ → E} {t : ℝ}
    (hx : x ∈ ball package.center package.pairRadius)
    (hendpoint : endpoint t ∈ ball package.center package.pairRadius) :
    (package.initialStateCurve x endpoint t).1 = x :=
  package.toTotallyNormalCoordinatePackage.initialState_fst hx hendpoint

end Submission.NormalNeighborhood.TotallyNormalCoordinateC2Package

namespace Submission.NormalNeighborhood.TotallyNormalCoordinateC2Package

lemma initialStateCurve_derivative_data
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {x : E} {endpoint : ℝ → E} {t : ℝ}
    (hx : x ∈ ball package.center package.pairRadius)
    (hendpointMem : endpoint t ∈ ball package.center package.pairRadius)
    (hendpoint : ContDiffAt ℝ 1 endpoint t) :
    let initial := package.initialStateCurve x endpoint
    let initialDerivative := deriv initial t
    initialDerivative.1 = 0 ∧
      fderiv ℝ (coordinateEndpointPair I M p package.flowPackage)
        (initial t) initialDerivative = (0, deriv endpoint t) := by
  let lower := package.toTotallyNormalCoordinatePackage
  let pair : ℝ → E × E := fun s => (x, endpoint s)
  let initial := package.initialStateCurve x endpoint
  have hpairMem : pair t ∈ lower.endpointEquiv.target :=
    lower.endpoints_mem_target hx hendpointMem
  have hpair : HasDerivAt pair (0, deriv endpoint t) t := by
    exact (hasDerivAt_const t x).prodMk
      ((hendpoint.differentiableAt (by norm_num)).hasDerivAt)
  have hinverse : HasFDerivAt lower.endpointEquiv.symm
      (fderiv ℝ lower.endpointEquiv.symm (pair t)) (pair t) :=
    ((package.endpointEquiv_symm_contDiffOn (pair t) hpairMem).contDiffAt
      (lower.endpointEquiv.open_target.mem_nhds hpairMem)).differentiableAt
        (by norm_num) |>.hasFDerivAt
  have hinitial : HasDerivAt initial
      (fderiv ℝ lower.endpointEquiv.symm (pair t) (0, deriv endpoint t)) t := by
    exact hinverse.comp_hasDerivAt t hpair
  have hinitialValue : initial t = lower.initialState x (endpoint t) := rfl
  have hinitialMem : initial t ∈ lower.flowPackage.stateDomain := by
    rw [hinitialValue]
    exact lower.initialState_mem_flowDomain hx hendpointMem
  have hforward :=
    coordinateEndpointPair_hasFDerivAt I M p lower.flowPackage
      (initial t) hinitialMem
  have hcomposed := hforward.comp_hasDerivAt t hinitial
  have heventuallyTarget : ∀ᶠ s in 𝓝 t, pair s ∈ lower.endpointEquiv.target :=
    hpair.continuousAt (lower.endpointEquiv.open_target.mem_nhds hpairMem)
  have heventuallyEq :
      (fun s => coordinateEndpointPair I M p lower.flowPackage (initial s)) =ᶠ[𝓝 t]
        pair := by
    filter_upwards [heventuallyTarget] with s hs
    change coordinateEndpointPair I M p lower.flowPackage
      (lower.endpointEquiv.symm (pair s)) = pair s
    rw [← lower.endpointEquiv_apply]
    exact lower.endpointEquiv.right_inv hs
  have hendpointDerivative :
      fderiv ℝ (coordinateEndpointPair I M p lower.flowPackage) (initial t)
          (deriv initial t) = (0, deriv endpoint t) := by
    have hinitialDeriv : deriv initial t =
        fderiv ℝ lower.endpointEquiv.symm (pair t) (0, deriv endpoint t) :=
      hinitial.deriv
    rw [hforward.fderiv, hinitialDeriv]
    have heventuallyEq' : pair =ᶠ[𝓝 t]
        (coordinateEndpointPair I M p lower.flowPackage) ∘ initial := by
      change pair =ᶠ[𝓝 t]
        fun s => coordinateEndpointPair I M p lower.flowPackage (initial s)
      exact heventuallyEq.symm
    exact (hcomposed.congr_of_eventuallyEq heventuallyEq').unique hpair
  have heventuallyBall : ∀ᶠ s in 𝓝 t,
      endpoint s ∈ ball lower.center lower.pairRadius :=
    hendpoint.continuousAt <| isOpen_ball.mem_nhds hendpointMem
  have heventuallyFst : (fun s => (initial s).1) =ᶠ[𝓝 t] fun _ => x := by
    filter_upwards [heventuallyBall] with s hs
    exact lower.initialState_fst hx hs
  have hfirstDerivative : (deriv initial t).1 = 0 := by
    have hfst : HasDerivAt (fun s => (initial s).1)
        (fderiv ℝ lower.endpointEquiv.symm (pair t)
          (0, deriv endpoint t)).1 t := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hinitial
    have hconst := hasDerivAt_const t x
    have hconst' := hfst.congr_of_eventuallyEq heventuallyFst.symm
    rw [hinitial.deriv]
    exact hconst'.unique hconst
  exact ⟨hfirstDerivative, hendpointDerivative⟩

end Submission.NormalNeighborhood.TotallyNormalCoordinateC2Package

namespace Submission.NormalNeighborhood

lemma coordinateEnergy_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state : E × E} (hstate : state.1 ∈ (extChartAt I p).target) :
    0 ≤ coordinateEnergy I M p state := by
  by_cases hvelocity : state.2 = 0
  · simp [coordinateEnergy, hvelocity]
  · exact (GeodesicODE.coordMetric_pos I M p hstate hvelocity).le

end Submission.NormalNeighborhood

namespace Submission.NormalNeighborhood.TotallyNormalCoordinateC2Package

lemma initialStateCurve_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {x : E} {endpoint : ℝ → E} {t : ℝ}
    (hx : x ∈ ball package.center package.pairRadius)
    (hendpointMem : endpoint t ∈ ball package.center package.pairRadius)
    (hendpoint : ContDiffAt ℝ 1 endpoint t) :
    ContDiffAt ℝ 1 (package.initialStateCurve x endpoint) t := by
  let lower := package.toTotallyNormalCoordinatePackage
  have hpair : ContDiffAt ℝ 1 (fun s => (x, endpoint s)) t :=
    contDiffAt_const.prodMk hendpoint
  have hpairMem : (x, endpoint t) ∈ lower.endpointEquiv.target :=
    lower.endpoints_mem_target hx hendpointMem
  have hinverse : ContDiffAt ℝ 1 lower.endpointEquiv.symm (x, endpoint t) :=
    ((package.endpointEquiv_symm_contDiffOn.of_le (by norm_num)
      (x, endpoint t) hpairMem).contDiffAt
        (lower.endpointEquiv.open_target.mem_nhds hpairMem))
  have hcomp := ContDiffAt.comp (f := fun s => (x, endpoint s))
    (g := lower.endpointEquiv.symm) t hinverse hpair
  change ContDiffAt ℝ 1
    (lower.endpointEquiv.symm ∘ fun s => (x, endpoint s)) t
  exact hcomp

noncomputable def regularizedRadius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    (x : E) (endpoint : ℝ → E) (δ t : ℝ) : ℝ :=
  package.time * Real.sqrt
    (coordinateEnergy I M p (package.initialStateCurve x endpoint t) + δ)

set_option maxHeartbeats 2000000 in
lemma regularizedRadius_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {x : E} {endpoint : ℝ → E} {δ t : ℝ}
    (hx : x ∈ ball package.center package.pairRadius)
    (hendpointMem : endpoint t ∈ ball package.center package.pairRadius)
    (hendpoint : ContDiffAt ℝ 1 endpoint t) (hδ : 0 < δ) :
    HasDerivAt (package.regularizedRadius x endpoint δ)
      (package.time *
        (GeodesicODE.coordMetric I M p
          (package.initialStateCurve x endpoint t).1
          (package.initialStateCurve x endpoint t).2
          (deriv (package.initialStateCurve x endpoint) t).2 /
        Real.sqrt (coordinateEnergy I M p
          (package.initialStateCurve x endpoint t) + δ))) t := by
  let lower := package.toTotallyNormalCoordinatePackage
  let initial := package.initialStateCurve x endpoint
  have hinitialCont := package.initialStateCurve_contDiffAt hx hendpointMem hendpoint
  have hinitialDeriv : HasDerivAt initial (deriv initial t) t :=
    (hinitialCont.differentiableAt (by norm_num)).hasDerivAt
  have hinitialMem := lower.initialState_mem_flowDomain hx hendpointMem
  have hstate : (initial t).1 ∈ (extChartAt I p).target :=
    lower.flowPackage.stateDomain_fst_mem_chartTarget hinitialMem
  have henergy := (coordinateEnergy_hasFDerivAt p hstate).comp_hasDerivAt t hinitialDeriv
  have hfirst := (package.initialStateCurve_derivative_data hx hendpointMem hendpoint).1
  have henergyDerivative : fderiv ℝ (coordinateEnergy I M p) (initial t)
      (deriv initial t) =
      2 * GeodesicODE.coordMetric I M p (initial t).1 (initial t).2
        (deriv initial t).2 := by
    have hvertical : deriv initial t = (0, (deriv initial t).2) := by
      ext
      · exact hfirst
      · rfl
    rw [hvertical]
    exact coordinateEnergy_fderiv_vertical p hstate _
  have henergy' : HasDerivAt (fun s => coordinateEnergy I M p (initial s))
      (2 * GeodesicODE.coordMetric I M p (initial t).1 (initial t).2
        (deriv initial t).2) t := by
    exact henergy.congr_deriv henergyDerivative
  have henergyNonneg := coordinateEnergy_nonneg p hstate
  have hpositive : coordinateEnergy I M p (initial t) + δ ≠ 0 := by
    linarith
  have hsqrt := Real.hasDerivAt_sqrt hpositive |>.comp t (henergy'.add_const δ)
  have hscaled := hsqrt.const_mul package.time
  convert hscaled using 1
  all_goals try { apply _root_.AddCommGroup.ext; rfl }
  all_goals try { apply _root_.Module.ext; rfl }
  all_goals try { apply _root_.TopologicalSpace.ext; ext set; simp only [isOpen_iff_mem_nhds] }
  · funext s
    rfl
  · have hsqrtPos : 0 < Real.sqrt
        (coordinateEnergy I M p (package.initialStateCurve x endpoint t) + δ) :=
      Real.sqrt_pos.2 (by
        have := coordinateEnergy_nonneg p hstate
        change 0 ≤ coordinateEnergy I M p
          (package.initialStateCurve x endpoint t) at this
        linarith)
    field_simp [ne_of_gt hsqrtPos]
    dsimp only [initial]
    ring

end Submission.NormalNeighborhood.TotallyNormalCoordinateC2Package

namespace Submission.NormalNeighborhood.TotallyNormalCoordinateC2Package

lemma abs_deriv_regularizedRadius_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {x : E} {endpoint : ℝ → E} {δ t : ℝ}
    (hx : x ∈ ball package.center package.pairRadius)
    (hendpointMem : endpoint t ∈ ball package.center package.pairRadius)
    (hendpoint : ContDiffAt ℝ 1 endpoint t) (hδ : 0 < δ) :
    |deriv (package.regularizedRadius x endpoint δ) t| ≤
      Real.sqrt (GeodesicODE.coordMetric I M p (endpoint t)
        (deriv endpoint t) (deriv endpoint t)) := by
  let lower := package.toTotallyNormalCoordinatePackage
  let initial := package.initialStateCurve x endpoint
  let initialDerivative := deriv initial t
  let terminal := lower.flowPackage.jointFlow (initial t, lower.time)
  have hdata := package.initialStateCurve_derivative_data hx hendpointMem hendpoint
  have hinitialMem : initial t ∈ lower.flowPackage.stateDomain :=
    lower.initialState_mem_flowDomain hx hendpointMem
  have hgauss := lower.gauss_radial_derivative hinitialMem hdata.1 hdata.2
  have hterminalEq : terminal = lower.radialState x (endpoint t) lower.time := rfl
  have hterminalMem : terminal.1 ∈ (extChartAt I p).target := by
    rw [hterminalEq]
    exact (lower.radialState_mem_chart hx hendpointMem
      ⟨lower.time, Ioo_subset_Icc_self lower.time_mem⟩).1
  have hterminalPosition : terminal.1 = endpoint t := by
    rw [hterminalEq]
    exact lower.terminalPosition hx hendpointMem
  have hinitialPosition : (initial t).1 ∈ (extChartAt I p).target :=
    lower.flowPackage.stateDomain_fst_mem_chartTarget hinitialMem
  have henergy := lower.radialState_energy_eq_initial hx hendpointMem lower.time_mem
  have henergyEq : GeodesicODE.coordMetric I M p terminal.1 terminal.2 terminal.2 =
      GeodesicODE.coordMetric I M p (initial t).1 (initial t).2 (initial t).2 := by
    change coordinateEnergy I M p terminal = coordinateEnergy I M p (initial t)
    rw [hterminalEq]
    exact henergy
  have hcauchy := abs_coordMetric_le hterminalMem terminal.2 (deriv endpoint t)
  rw [henergyEq, hterminalPosition] at hcauchy
  have hinitialNonneg : 0 ≤ coordinateEnergy I M p (initial t) :=
    coordinateEnergy_nonneg p hinitialPosition
  have hendpointNonneg : 0 ≤ GeodesicODE.coordMetric I M p (endpoint t)
      (deriv endpoint t) (deriv endpoint t) := by
    rw [← hterminalPosition]
    exact coordinateEnergy_nonneg p hterminalMem
      (state := (terminal.1, deriv endpoint t))
  have hsqrtInitial : 0 ≤ Real.sqrt (coordinateEnergy I M p (initial t)) :=
    Real.sqrt_nonneg _
  have hsqrtEndpoint : 0 ≤ Real.sqrt (GeodesicODE.coordMetric I M p (endpoint t)
      (deriv endpoint t) (deriv endpoint t)) := Real.sqrt_nonneg _
  have hsqrtRegularizedPos : 0 < Real.sqrt
      (coordinateEnergy I M p (initial t) + δ) :=
    Real.sqrt_pos.2 (by linarith)
  have hsqrtMono : Real.sqrt (coordinateEnergy I M p (initial t)) ≤
      Real.sqrt (coordinateEnergy I M p (initial t) + δ) :=
    Real.sqrt_le_sqrt (by linarith)
  rw [(package.regularizedRadius_hasDerivAt hx hendpointMem hendpoint hδ).deriv]
  rw [abs_mul, abs_of_pos lower.time_pos, abs_div,
    abs_of_pos hsqrtRegularizedPos]
  have habsGauss := congrArg abs hgauss
  rw [abs_mul, abs_of_pos lower.time_pos] at habsGauss
  rw [mul_div_assoc']
  rw [habsGauss]
  apply (div_le_iff₀ hsqrtRegularizedPos).2
  calc
    |GeodesicODE.coordMetric I M p terminal.1 terminal.2 (deriv endpoint t)| ≤
        Real.sqrt (coordinateEnergy I M p (initial t)) *
          Real.sqrt (GeodesicODE.coordMetric I M p (endpoint t)
            (deriv endpoint t) (deriv endpoint t)) := by
      rw [hterminalPosition]
      simpa only [coordinateEnergy] using hcauchy
    _ ≤ Real.sqrt (coordinateEnergy I M p (initial t) + δ) *
          Real.sqrt (GeodesicODE.coordMetric I M p (endpoint t)
            (deriv endpoint t) (deriv endpoint t)) := by
      exact mul_le_mul_of_nonneg_right hsqrtMono hsqrtEndpoint
    _ = Real.sqrt (GeodesicODE.coordMetric I M p (endpoint t)
          (deriv endpoint t) (deriv endpoint t)) *
          Real.sqrt (coordinateEnergy I M p (initial t) + δ) := mul_comm _ _

end Submission.NormalNeighborhood.TotallyNormalCoordinateC2Package

namespace Submission.NormalNeighborhood

lemma mfderivWithin_extChartAt_symm_apply_eq_modelToTangent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (p : M) {u : E} (hu : u ∈ (extChartAt I p).target) (v : E) :
    mfderiv[range I] (extChartAt I p).symm u v =
      GeodesicODE.modelToTangent I p ((extChartAt I p).symm u) v := by
  let x := (extChartAt I p).symm u
  have hx : x ∈ (chartAt H p).source := by
    simpa only [← extChartAt_source I p] using (extChartAt I p).map_target hu
  rw [GeodesicODE.modelToTangent,
    ← (trivializationAt E (TangentSpace I) p).symmL_apply (R := ℝ) hx,
    TangentBundle.symmL_trivializationAt hx,
    (extChartAt I p).right_inv hu]
  rfl

end Submission.NormalNeighborhood

namespace Submission.NormalNeighborhood

lemma mfderivWithin_chartPath_apply_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (p : M) {endpoint : ℝ → E} {s : Set ℝ} {t : ℝ}
    (ht : t ∈ s) (hunique : UniqueDiffOn ℝ s)
    (hendpoint : DifferentiableWithinAt ℝ endpoint s t)
    (hmem : ∀ u ∈ s, endpoint u ∈ (extChartAt I p).target) :
    mfderiv[s] (fun u => (extChartAt I p).symm (endpoint u)) t 1 =
      GeodesicODE.modelToTangent I p ((extChartAt I p).symm (endpoint t))
        (derivWithin endpoint s t) := by
  have htarget : endpoint t ∈ (extChartAt I p).target := hmem t ht
  have hcomp := mfderivWithin_comp t
    (mdifferentiableWithinAt_extChartAt_symm htarget)
    hendpoint.mdifferentiableWithinAt
    (fun u hu => extChartAt_target_subset_range p (hmem u hu))
    ((hunique.uniqueDiffWithinAt ht).uniqueMDiffWithinAt)
  rw [show (fun u => (extChartAt I p).symm (endpoint u)) =
      (extChartAt I p).symm ∘ endpoint by rfl, hcomp]
  rw [ContinuousLinearMap.comp_apply]
  rw [mfderivWithin_extChartAt_symm_apply_eq_modelToTangent p htarget
    ((mfderiv[s] endpoint t) 1)]
  rw [mfderivWithin_eq_fderivWithin]
  rfl

end Submission.NormalNeighborhood

namespace Submission.NormalNeighborhood

lemma enorm_modelToTangent_eq_coordMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} {u : E} (hu : u ∈ (extChartAt I p).target) (v : E) :
    ‖GeodesicODE.modelToTangent I p ((extChartAt I p).symm u) v‖ₑ =
      ENNReal.ofReal (Real.sqrt (GeodesicODE.coordMetric I M p u v v)) := by
  rw [← ofReal_norm]
  congr 1
  rw [norm_eq_sqrt_real_inner, GeodesicODE.coordMetric_apply I M p hu,
    ← GeodesicODE.inner_eq_metricCoefficients]

end Submission.NormalNeighborhood

namespace Submission.NormalNeighborhood

lemma coordinateEnergy_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {state : E × E}
    (hstate : state.1 ∈ (extChartAt I p).target) :
    ContDiffAt ℝ 1 (coordinateEnergy I M p) state := by
  have hmetric : ContDiffAt ℝ 1 (GeodesicODE.coordMetric I M p) state.1 :=
    (((GeodesicODE.coordMetric_contDiffOn I M p) state.1 hstate).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hstate)).of_le (by norm_num)
  have hmetricState := hmetric.comp state contDiffAt_fst
  have hfirstApply := hmetricState.clm_apply contDiffAt_snd
  have hsecondApply := hfirstApply.clm_apply contDiffAt_snd
  exact hsecondApply

end Submission.NormalNeighborhood

namespace Submission.NormalNeighborhood.TotallyNormalCoordinateC2Package

lemma regularizedRadius_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {x : E} {endpoint : ℝ → E} {δ t : ℝ}
    (hx : x ∈ ball package.center package.pairRadius)
    (hendpointMem : endpoint t ∈ ball package.center package.pairRadius)
    (hendpoint : ContDiffAt ℝ 1 endpoint t) (hδ : 0 < δ) :
    ContDiffAt ℝ 1 (package.regularizedRadius x endpoint δ) t := by
  let lower := package.toTotallyNormalCoordinatePackage
  have hinitial := package.initialStateCurve_contDiffAt hx hendpointMem hendpoint
  have hinitialMem := lower.initialState_mem_flowDomain hx hendpointMem
  have hposition := lower.flowPackage.stateDomain_fst_mem_chartTarget hinitialMem
  have henergyAt := (coordinateEnergy_contDiffAt p hposition).comp t hinitial
  have hpositive : coordinateEnergy I M p (package.initialStateCurve x endpoint t) + δ ≠ 0 := by
    have hnonneg := coordinateEnergy_nonneg p hposition
    have hnonneg' : 0 ≤ coordinateEnergy I M p
        (package.initialStateCurve x endpoint t) := by
      simpa only [initialStateCurve] using hnonneg
    linarith
  exact contDiffAt_const.mul ((henergyAt.add contDiffAt_const).sqrt hpositive)

lemma regularizedRadius_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {x : E} {endpoint : ℝ → E} {δ : ℝ} {s : Set ℝ}
    (hx : x ∈ ball package.center package.pairRadius)
    (hendpointMem : ∀ t ∈ s, endpoint t ∈ ball package.center package.pairRadius)
    (hendpoint : ContDiff ℝ 1 endpoint) (hδ : 0 < δ) :
    ContDiffOn ℝ 1 (package.regularizedRadius x endpoint δ) s := by
  intro t ht
  exact (package.regularizedRadius_contDiffAt hx (hendpointMem t ht)
    hendpoint.contDiffAt hδ).contDiffWithinAt

end Submission.NormalNeighborhood.TotallyNormalCoordinateC2Package

namespace Submission.NormalNeighborhood.TotallyNormalCoordinateC2Package

lemma regularizedRadius_displacement_le_pathELength
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {x : E} {endpoint : ℝ → E} {δ a b : ℝ}
    (hab : a < b)
    (hx : x ∈ ball package.center package.pairRadius)
    (hendpointMem : ∀ t ∈ Icc a b,
      endpoint t ∈ ball package.center package.pairRadius)
    (hendpoint : ContDiff ℝ 1 endpoint) (hδ : 0 < δ) :
    ‖package.regularizedRadius x endpoint δ b -
        package.regularizedRadius x endpoint δ a‖ₑ ≤
      Manifold.pathELength I
        (fun t => (extChartAt I p).symm (endpoint t)) a b := by
  let comparison := fun t => (extChartAt I p).symm (endpoint t)
  have htarget : ∀ t ∈ Icc a b, endpoint t ∈ (extChartAt I p).target := by
    intro t ht
    let lower := package.toTotallyNormalCoordinatePackage
    have hterminal := lower.terminalPosition hx (hendpointMem t ht)
    rw [← hterminal]
    exact (lower.radialState_mem_chart hx (hendpointMem t ht)
      ⟨lower.time, Ioo_subset_Icc_self lower.time_mem⟩).1
  have hcomparison : CMDiff[Icc a b] 1 comparison := by
    have hcomp : ContMDiffOn 𝓘(ℝ, E) I 1 (extChartAt I p).symm
        (extChartAt I p).target :=
      (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).of_le (by norm_num)
    have hendpointMDiff : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 endpoint (Icc a b) :=
      hendpoint.contDiffOn.contMDiffOn
    have := hcomp.comp hendpointMDiff htarget
    exact this.congr (fun _ _ => rfl)
  apply radial_displacement_le_pathELength hab.le
    (package.regularizedRadius_contDiffOn hx hendpointMem hendpoint hδ)
  intro t ht
  have hunique := (uniqueDiffOn_Icc hab).uniqueDiffWithinAt ht
  have hregularizedAt := package.regularizedRadius_contDiffAt hx
    (hendpointMem t ht) hendpoint.contDiffAt hδ
  rw [(hregularizedAt.differentiableAt (by norm_num)).derivWithin hunique]
  rw [mfderivWithin_chartPath_apply_one p ht (uniqueDiffOn_Icc hab)
    ((hendpoint.differentiable (by norm_num)) t).differentiableWithinAt htarget]
  rw [((hendpoint.differentiable (by norm_num)) t).derivWithin hunique]
  rw [enorm_modelToTangent_eq_coordMetric (htarget t ht)]
  rw [← ofReal_norm]
  simpa only [Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal
    (package.abs_deriv_regularizedRadius_le hx (hendpointMem t ht)
      hendpoint.contDiffAt hδ)

end Submission.NormalNeighborhood.TotallyNormalCoordinateC2Package

namespace Submission.NormalNeighborhood.TotallyNormalCoordinatePackage

lemma initialState_center_center
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p) :
    package.initialState package.center package.center = (package.center, 0) := by
  change package.endpointEquiv.symm (package.center, package.center) =
    (package.center, 0)
  rw [← package.map_centerState]
  exact package.endpointEquiv.left_inv package.centerState_mem_source

end Submission.NormalNeighborhood.TotallyNormalCoordinatePackage

namespace Submission.NormalNeighborhood.TotallyNormalCoordinateC2Package

lemma radialDistance_le_pathELength_of_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {endpoint : ℝ → E} {a b : ℝ}
    (hab : a < b)
    (hendpointMem : ∀ t ∈ Icc a b,
      endpoint t ∈ ball package.center package.pairRadius)
    (hendpoint : ContDiff ℝ 1 endpoint)
    (hstart : endpoint a = package.center) :
    ‖package.time * Real.sqrt (coordinateEnergy I M p
        (package.toTotallyNormalCoordinatePackage.initialState
          package.center (endpoint b)))‖ₑ ≤
      Manifold.pathELength I
        (fun t => (extChartAt I p).symm (endpoint t)) a b := by
  let lower := package.toTotallyNormalCoordinatePackage
  have hcenterMem : lower.center ∈ ball lower.center lower.pairRadius := by
    simpa only [mem_ball, dist_self] using lower.pairRadius_pos
  have hregularized : ∀ δ : ℝ, 0 < δ →
      ‖package.regularizedRadius lower.center endpoint δ b -
          package.regularizedRadius lower.center endpoint δ a‖ₑ ≤
        Manifold.pathELength I
          (fun t => (extChartAt I p).symm (endpoint t)) a b := by
    intro δ hδ
    exact package.regularizedRadius_displacement_le_pathELength hab hcenterMem
      hendpointMem hendpoint hδ
  have hcontinuous : ContinuousAt
      (fun δ : ℝ => ‖package.regularizedRadius lower.center endpoint δ b -
        package.regularizedRadius lower.center endpoint δ a‖ₑ) 0 := by
    apply ContinuousAt.enorm
    unfold regularizedRadius
    fun_prop
  have hlimit :
      ‖package.regularizedRadius lower.center endpoint 0 b -
          package.regularizedRadius lower.center endpoint 0 a‖ₑ ≤
        Manifold.pathELength I
          (fun t => (extChartAt I p).symm (endpoint t)) a b := by
    have htendsto : Filter.Tendsto
        (fun δ : ℝ => ‖package.regularizedRadius lower.center endpoint δ b -
          package.regularizedRadius lower.center endpoint δ a‖ₑ)
        (nhdsWithin 0 (Ioi 0))
        (𝓝 ‖package.regularizedRadius lower.center endpoint 0 b -
          package.regularizedRadius lower.center endpoint 0 a‖ₑ) :=
      hcontinuous.tendsto.mono_left inf_le_left
    apply le_of_tendsto htendsto
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hregularized δ hδ
  have hinitialStart : package.initialStateCurve lower.center endpoint a =
      (lower.center, 0) := by
    rw [initialStateCurve, hstart, lower.initialState_center_center]
  have henergyStart : coordinateEnergy I M p
      (package.initialStateCurve lower.center endpoint a) = 0 := by
    rw [hinitialStart]
    simp only [coordinateEnergy, map_zero]
  have hinitialEnd : package.initialStateCurve lower.center endpoint b =
      lower.initialState lower.center (endpoint b) := rfl
  simpa only [regularizedRadius, henergyStart, hinitialEnd, add_zero,
    Real.sqrt_zero, mul_zero, sub_zero]
    using hlimit

end Submission.NormalNeighborhood.TotallyNormalCoordinateC2Package

namespace Submission.NormalNeighborhood.TotallyNormalCoordinatePackage

noncomputable def radialPathBetween
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    (x y : E) (t : ℝ) : M :=
  (extChartAt I p).symm (package.radialState x y t).1

@[simp]
lemma radialPathBetween_start
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x y : E} (hx : x ∈ ball package.center package.pairRadius)
    (hy : y ∈ ball package.center package.pairRadius) :
    package.radialPathBetween x y 0 = (extChartAt I p).symm x := by
  have hzero : (0 : ℝ) ∈ Icc
      (0 - package.flowPackage.variation.ε)
      (0 + package.flowPackage.variation.ε) := by
    constructor <;> linarith [package.flowPackage.variation.ε_pos]
  have hinitial : package.radialState x y 0 = package.initialState x y := by
    rw [radialState, package.flowPackage.jointFlow_eq_flow]
    · exact package.flowPackage.flow_initial _ (package.initialState_mem_flowDomain hx hy)
    · exact ⟨package.initialState_mem_flowDomain hx hy, hzero⟩
  rw [radialPathBetween, hinitial, package.initialState_fst hx hy]

@[simp]
lemma radialPathBetween_end
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x y : E} (hx : x ∈ ball package.center package.pairRadius)
    (hy : y ∈ ball package.center package.pairRadius) :
    package.radialPathBetween x y package.time = (extChartAt I p).symm y := by
  rw [radialPathBetween, radialState, package.terminalPosition hx hy]

lemma radialPathBetween_contMDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x y : E} (hx : x ∈ ball package.center package.pairRadius)
    (hy : y ∈ ball package.center package.pairRadius) :
    CMDiff[Icc 0 package.time] 1 (package.radialPathBetween x y) := by
  let initial := package.initialState x y
  let coordinatePath : ℝ → E := fun t => (package.flowPackage.jointFlow (initial, t)).1
  have hinput : ContDiffOn ℝ 1 (fun t : ℝ => (initial, t)) (Icc 0 package.time) :=
    contDiffOn_const.prodMk contDiffOn_id
  have htime : Icc 0 package.time ⊆ Ioo
      (0 - package.flowPackage.variation.ε)
      (0 + package.flowPackage.variation.ε) := by
    intro t ht
    constructor
    · linarith [package.flowPackage.variation.ε_pos, ht.1]
    · exact ht.2.trans_lt package.time_mem.2
  have hmaps : ∀ t ∈ Icc 0 package.time,
      (initial, t) ∈ package.flowPackage.stateDomain ×ˢ Ioo
        (0 - package.flowPackage.variation.ε)
        (0 + package.flowPackage.variation.ε) := by
    intro t ht
    exact ⟨package.initialState_mem_flowDomain hx hy, htime ht⟩
  have hcoordinate : ContDiffOn ℝ 1 coordinatePath (Icc 0 package.time) :=
    (package.flowPackage.jointFlow_contDiffOn.comp hinput hmaps).fst
  have htarget : ∀ t ∈ Icc 0 package.time,
      coordinatePath t ∈ (extChartAt I p).target := by
    intro t ht
    exact (package.radialState_mem_chart hx hy
      ⟨t, Ioo_subset_Icc_self (htime ht)⟩).1
  have hchart : ContMDiffOn 𝓘(ℝ, E) I 1 (extChartAt I p).symm
      (extChartAt I p).target :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).of_le (by norm_num)
  have hresult := hchart.comp hcoordinate.contMDiffOn htarget
  apply hresult.congr
  intro t _
  rfl

lemma radialPositionBetween_hasDerivWithinAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x y : E} (hx : x ∈ ball package.center package.pairRadius)
    (hy : y ∈ ball package.center package.pairRadius)
    {t : ℝ} (ht : t ∈ Icc 0 package.time) :
    HasDerivWithinAt (fun s => (package.radialState x y s).1)
      (package.radialState x y t).2 (Icc 0 package.time) t := by
  have hsubset : Icc 0 package.time ⊆ Icc
      (0 - package.flowPackage.variation.ε)
      (0 + package.flowPackage.variation.ε) := by
    intro s hs
    constructor
    · have hneg : 0 - package.flowPackage.variation.ε < 0 := by
        linarith [package.flowPackage.variation.ε_pos]
      exact hneg.le.trans hs.1
    · exact hs.2.trans (le_of_lt package.time_mem.2)
  have horbit := (package.radialState_hasDerivWithinAt hx hy (hsubset ht)).mono hsubset
  have hposition := horbit.hasFDerivWithinAt.fst.hasDerivWithinAt
  convert hposition using 1
  rw [ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rfl

lemma radialPathBetween_speed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x y : E} (hx : x ∈ ball package.center package.pairRadius)
    (hy : y ∈ ball package.center package.pairRadius)
    {t : ℝ} (ht : t ∈ Icc 0 package.time) :
    ‖mfderiv[Icc 0 package.time] (package.radialPathBetween x y) t 1‖ₑ =
      ENNReal.ofReal (Real.sqrt
        (coordinateEnergy I M p (package.initialState x y))) := by
  let endpoint := fun s => (package.radialState x y s).1
  have hmem : ∀ s ∈ Icc 0 package.time,
      endpoint s ∈ (extChartAt I p).target := by
    intro s hs
    exact (package.radialState_mem_chart hx hy
      ⟨s, by
        constructor
        · have hneg : 0 - package.flowPackage.variation.ε < 0 := by
            linarith [package.flowPackage.variation.ε_pos]
          exact hneg.le.trans hs.1
        · exact hs.2.trans (le_of_lt package.time_mem.2)⟩).1
  have hposition := package.radialPositionBetween_hasDerivWithinAt hx hy ht
  have hunique := (uniqueDiffOn_Icc package.time_pos).uniqueDiffWithinAt ht
  change ‖mfderiv[Icc 0 package.time]
    (fun s => (extChartAt I p).symm (endpoint s)) t 1‖ₑ = _
  rw [mfderivWithin_chartPath_apply_one p ht (uniqueDiffOn_Icc package.time_pos)
    hposition.differentiableWithinAt hmem]
  rw [hposition.derivWithin hunique]
  rw [enorm_modelToTangent_eq_coordMetric (hmem t ht)]
  change ENNReal.ofReal (Real.sqrt
      (coordinateEnergy I M p (package.radialState x y t))) = _
  rw [package.radialState_energy_eq_initial hx hy
    ⟨by linarith [package.flowPackage.variation.ε_pos, ht.1],
      lt_of_le_of_lt ht.2 package.time_mem.2⟩]

lemma radialPathBetween_pathELength
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x y : E} (hx : x ∈ ball package.center package.pairRadius)
    (hy : y ∈ ball package.center package.pairRadius) :
    Manifold.pathELength I (package.radialPathBetween x y) 0 package.time =
      ENNReal.ofReal (package.time * Real.sqrt
        (coordinateEnergy I M p (package.initialState x y))) := by
  rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Icc
    (fun _ ht => package.radialPathBetween_speed hx hy ht)]
  rw [MeasureTheory.setLIntegral_const, Real.volume_Icc, sub_zero]
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  exact mul_comm _ _

lemma radialPathBetween_subinterval_pathELength
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x y : E} (hx : x ∈ ball package.center package.pairRadius)
    (hy : y ∈ ball package.center package.pairRadius)
    {s t : ℝ} (hs : s ∈ Icc 0 package.time) (ht : t ∈ Icc 0 package.time)
    (_hst : s ≤ t) :
    Manifold.pathELength I (package.radialPathBetween x y) s t =
      ENNReal.ofReal ((t - s) * Real.sqrt
        (coordinateEnergy I M p (package.initialState x y))) := by
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)]
  · rw [MeasureTheory.setLIntegral_const, Real.volume_Ioo]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    congr 1
    exact mul_comm _ _
  · have huFull : u ∈ Ioo 0 package.time := by
      exact ⟨hs.1.trans_lt hu.1, hu.2.trans_le ht.2⟩
    have hspeed := package.radialPathBetween_speed hx hy
      (Ioo_subset_Icc_self huFull)
    rw [mfderivWithin_of_mem_nhds (Icc_mem_nhds huFull.1 huFull.2)] at hspeed
    exact hspeed

lemma radialPathBetween_riemannianEDist_eq_of_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x y : E} (hx : x ∈ ball package.center package.pairRadius)
    (hy : y ∈ ball package.center package.pairRadius)
    (hglobal : Manifold.pathELength I (package.radialPathBetween x y) 0 package.time =
      Manifold.riemannianEDist I
        (package.radialPathBetween x y 0)
        (package.radialPathBetween x y package.time))
    {s t : ℝ} (hs : s ∈ Icc 0 package.time) (ht : t ∈ Icc 0 package.time)
    (hst : s ≤ t) :
    Manifold.riemannianEDist I
        (package.radialPathBetween x y s) (package.radialPathBetween x y t) =
      ENNReal.ofReal ((t - s) * Real.sqrt
        (coordinateEnergy I M p (package.initialState x y))) := by
  let path := package.radialPathBetween x y
  let length := fun a b => Manifold.pathELength I path a b
  let distance := fun a b => Manifold.riemannianEDist I (path a) (path b)
  have hsmooth := package.radialPathBetween_contMDiffOn hx hy
  have hsmooth0s : CMDiff[Icc 0 s] 1 path :=
    hsmooth.mono (Icc_subset_Icc le_rfl hs.2)
  have hsmoothst : CMDiff[Icc s t] 1 path :=
    hsmooth.mono (Icc_subset_Icc hs.1 ht.2)
  have hsmoothtT : CMDiff[Icc t package.time] 1 path :=
    hsmooth.mono (Icc_subset_Icc ht.1 le_rfl)
  have hdistance0s : distance 0 s ≤ length 0 s :=
    Manifold.riemannianEDist_le_pathELength hsmooth0s rfl rfl hs.1
  have hdistancest : distance s t ≤ length s t :=
    Manifold.riemannianEDist_le_pathELength hsmoothst rfl rfl hst
  have hdistancetT : distance t package.time ≤ length t package.time :=
    Manifold.riemannianEDist_le_pathELength hsmoothtT rfl rfl ht.2
  have hlength0s := package.radialPathBetween_subinterval_pathELength
    hx hy (show (0 : ℝ) ∈ Icc 0 package.time by
      exact ⟨le_rfl, package.time_pos.le⟩) hs hs.1
  have hlengthst := package.radialPathBetween_subinterval_pathELength
    hx hy hs ht hst
  have hlengthtT := package.radialPathBetween_subinterval_pathELength
    hx hy ht (show package.time ∈ Icc 0 package.time by
      exact ⟨package.time_pos.le, le_rfl⟩) ht.2
  have hlength0sFinite : length 0 s ≠ (⊤ : ENNReal) := by
    change Manifold.pathELength I (package.radialPathBetween x y) 0 s ≠ _
    rw [hlength0s]
    exact ENNReal.ofReal_ne_top
  have hlengthtTFinite : length t package.time ≠ (⊤ : ENNReal) := by
    change Manifold.pathELength I (package.radialPathBetween x y) t package.time ≠ _
    rw [hlengthtT]
    exact ENNReal.ofReal_ne_top
  have hdecomp : length 0 s + length s t + length t package.time =
      length 0 package.time := by
    calc
      length 0 s + length s t + length t package.time =
          length 0 t + length t package.time := by
            rw [Manifold.pathELength_add hs.1 hst]
      _ = length 0 package.time := Manifold.pathELength_add ht.1 ht.2
  have hsum : length 0 s + length s t + length t package.time ≤
      length 0 s + distance s t + length t package.time := by
    calc
      length 0 s + length s t + length t package.time =
          distance 0 package.time := by
            rw [hdecomp]
            exact hglobal
      _ ≤ distance 0 s + (distance s t + distance t package.time) := by
        calc
          distance 0 package.time ≤ distance 0 s + distance s package.time :=
            Manifold.riemannianEDist_triangle
          _ ≤ distance 0 s + (distance s t + distance t package.time) := by
            gcongr
            exact Manifold.riemannianEDist_triangle
      _ ≤ length 0 s + (distance s t + length t package.time) := by
        gcongr
      _ = length 0 s + distance s t + length t package.time := by
        rw [add_assoc]
  have hlengthLeDistance : length s t ≤ distance s t :=
    ENNReal.le_of_add_le_add_left hlength0sFinite
      (ENNReal.le_of_add_le_add_right hlengthtTFinite hsum)
  rw [← hlengthst]
  exact le_antisymm hdistancest hlengthLeDistance

lemma radialPathBetween_riemannianEDist_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x y : E} (hx : x ∈ ball package.center package.pairRadius)
    (hy : y ∈ ball package.center package.pairRadius)
    (hglobal : Manifold.pathELength I (package.radialPathBetween x y) 0 package.time =
      Manifold.riemannianEDist I
        (package.radialPathBetween x y 0)
        (package.radialPathBetween x y package.time))
    {s t : ℝ} (hs : s ∈ Icc 0 package.time) (ht : t ∈ Icc 0 package.time) :
    Manifold.riemannianEDist I
        (package.radialPathBetween x y s) (package.radialPathBetween x y t) =
      ENNReal.ofReal (|t - s| * Real.sqrt
        (coordinateEnergy I M p (package.initialState x y))) := by
  by_cases hst : s ≤ t
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using
      package.radialPathBetween_riemannianEDist_eq_of_le hx hy hglobal hs ht hst
  · have hts : t ≤ s := le_of_not_ge hst
    rw [Manifold.riemannianEDist_comm]
    have hreverse := package.radialPathBetween_riemannianEDist_eq_of_le
      hx hy hglobal ht hs hts
    rw [abs_of_nonpos (sub_nonpos.mpr hts)]
    simpa only [neg_sub] using hreverse

lemma exists_radialPathContainmentRadius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p) :
    ∃ innerRadius : ℝ, 0 < innerRadius ∧
      ball package.center innerRadius ⊆ ball package.center package.pairRadius ∧
      ∀ x ∈ ball package.center innerRadius,
        ∀ y ∈ ball package.center innerRadius,
          ∀ t ∈ Icc 0 package.time,
            (package.radialState x y t).1 ∈ ball package.center package.pairRadius := by
  let interval : Set ℝ := Icc
    (0 - package.flowPackage.variation.ε)
    (0 + package.flowPackage.variation.ε)
  let centerPath : Submission.DifferentiableFlow.IccPath
      (0 - package.flowPackage.variation.ε)
      (0 + package.flowPackage.variation.ε) (E × E) :=
    ContinuousMap.const _ (package.center, 0)
  let endpointPath : E × E → Submission.DifferentiableFlow.IccPath
      (0 - package.flowPackage.variation.ε)
      (0 + package.flowPackage.variation.ε) (E × E) := fun endpoints =>
    package.flowPackage.variation.selected
      (package.initialState endpoints.1 endpoints.2)
  have hinitial : ContDiffAt ℝ 1
      (fun endpoints : E × E => package.initialState endpoints.1 endpoints.2)
      (package.center, package.center) := by
    simpa only [initialState] using package.endpointEquiv_symm_contDiffAt_center
  have hselected : ContinuousAt package.flowPackage.variation.selected
      (package.center, 0) :=
    ((package.flowPackage.selected_contDiffOn _ package.flowPackage.state₀_mem).contDiffAt
      (package.flowPackage.stateDomain_open.mem_nhds package.flowPackage.state₀_mem)).continuousAt
  have hpath : ContinuousAt endpointPath (package.center, package.center) := by
    have hcomp := hselected.comp_of_eq hinitial.continuousAt
      package.initialState_center_center
    change ContinuousAt
      (fun endpoints : E × E => package.flowPackage.variation.selected
        (package.initialState endpoints.1 endpoints.2))
      (package.center, package.center)
    convert hcomp using 1
    all_goals try { apply _root_.TopologicalSpace.ext; ext set; simp only [isOpen_iff_mem_nhds] }
    all_goals rfl
  have hcenterPath : endpointPath (package.center, package.center) = centerPath := by
    apply ContinuousMap.ext
    intro t
    have hjoint := chartLocalFlow_zeroVelocity_jointFlow_eq I M p package.flowPackage
      package.flowPackage.state₀_mem t.2
    rw [package.flowPackage.jointFlow_eq_selected] at hjoint
    simpa only [endpointPath, package.initialState_center_center, centerPath,
      ContinuousMap.const_apply,
      Set.projIcc_of_mem (by linarith [package.flowPackage.variation.ε_pos]) t.2]
      using hjoint
  have hsmall : {endpoints | endpointPath endpoints ∈
      ball centerPath package.pairRadius} ∈ 𝓝 (package.center, package.center) := by
    apply hpath.preimage_mem_nhds
    rw [hcenterPath]
    exact ball_mem_nhds _ package.pairRadius_pos
  have hpairBall : ball (package.center, package.center) package.pairRadius ∈
      𝓝 (package.center, package.center) :=
    ball_mem_nhds _ package.pairRadius_pos
  obtain ⟨innerRadius, hinnerPos, hinner⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hsmall hpairBall)
  refine ⟨innerRadius, hinnerPos, ?_, ?_⟩
  · intro x hx
    have hxx : (x, package.center) ∈ ball
        (package.center, package.center) innerRadius := by
      rw [mem_ball, Prod.dist_eq, dist_self, max_lt_iff]
      exact ⟨by simpa only [mem_ball] using hx, hinnerPos⟩
    have := (hinner hxx).2
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at this
    exact this.1
  · intro x hx y hy t ht
    have hxy : (x, y) ∈ ball (package.center, package.center) innerRadius := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa only [mem_ball] using hx, by simpa only [mem_ball] using hy⟩
    have hpathBall := (hinner hxy).1
    change dist (endpointPath (x, y)) centerPath < package.pairRadius at hpathBall
    have htime : (t : ℝ) ∈ interval := by
      constructor
      · linarith [package.flowPackage.variation.ε_pos, ht.1]
      · exact ht.2.trans (le_of_lt package.time_mem.2)
    have hstate : package.radialState x y t = endpointPath (x, y) ⟨t, htime⟩ := by
      rw [radialState, package.flowPackage.jointFlow_eq_selected]
      simp only [endpointPath, Set.projIcc_of_mem
        (by linarith [package.flowPackage.variation.ε_pos]) htime]
    rw [mem_ball]
    calc
      dist (package.radialState x y t).1 package.center =
          dist (endpointPath (x, y) ⟨t, htime⟩).1 (centerPath ⟨t, htime⟩).1 := by
            rw [hstate]
            rfl
      _ ≤ dist (endpointPath (x, y) ⟨t, htime⟩) (centerPath ⟨t, htime⟩) := by
        rw [Prod.dist_eq]
        exact le_max_left _ _
      _ ≤ dist (endpointPath (x, y)) centerPath :=
        ContinuousMap.dist_apply_le_dist _
      _ < package.pairRadius := hpathBall

noncomputable def radialPath
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    (y : E) (t : ℝ) : M :=
  (extChartAt I p).symm (package.radialState package.center y t).1

lemma radialPosition_hasDerivWithinAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {y : E} (hy : y ∈ ball package.center package.pairRadius)
    {t : ℝ} (ht : t ∈ Icc 0 package.time) :
    HasDerivWithinAt (fun s => (package.radialState package.center y s).1)
      (package.radialState package.center y t).2 (Icc 0 package.time) t := by
  have hcenter : package.center ∈ ball package.center package.pairRadius := by
    simpa only [mem_ball, dist_self] using package.pairRadius_pos
  have hsubset : Icc 0 package.time ⊆ Icc
      (0 - package.flowPackage.variation.ε)
      (0 + package.flowPackage.variation.ε) := by
    intro s hs
    constructor
    · have hneg : 0 - package.flowPackage.variation.ε < 0 := by
        linarith [package.flowPackage.variation.ε_pos]
      exact hneg.le.trans hs.1
    · exact hs.2.trans (le_of_lt package.time_mem.2)
  have horbit := (package.radialState_hasDerivWithinAt hcenter hy (hsubset ht)).mono hsubset
  have hposition := horbit.hasFDerivWithinAt.fst.hasDerivWithinAt
  convert hposition using 1
  rw [ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rfl

lemma radialPath_speed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {y : E} (hy : y ∈ ball package.center package.pairRadius)
    {t : ℝ} (ht : t ∈ Icc 0 package.time) :
    ‖mfderiv[Icc 0 package.time] (package.radialPath y) t 1‖ₑ =
      ENNReal.ofReal (Real.sqrt
        (coordinateEnergy I M p (package.initialState package.center y))) := by
  have hcenter : package.center ∈ ball package.center package.pairRadius := by
    simpa only [mem_ball, dist_self] using package.pairRadius_pos
  let endpoint := fun s => (package.radialState package.center y s).1
  have hmem : ∀ s ∈ Icc 0 package.time,
      endpoint s ∈ (extChartAt I p).target := by
    intro s hs
    exact (package.radialState_mem_chart hcenter hy
      ⟨s, by
        constructor
        · have hneg : 0 - package.flowPackage.variation.ε < 0 := by
            linarith [package.flowPackage.variation.ε_pos]
          exact hneg.le.trans hs.1
        · exact hs.2.trans (le_of_lt package.time_mem.2)⟩).1
  have hposition := package.radialPosition_hasDerivWithinAt hy ht
  have hunique := (uniqueDiffOn_Icc package.time_pos).uniqueDiffWithinAt ht
  change ‖mfderiv[Icc 0 package.time]
    (fun s => (extChartAt I p).symm (endpoint s)) t 1‖ₑ = _
  rw [mfderivWithin_chartPath_apply_one p ht (uniqueDiffOn_Icc package.time_pos)
    hposition.differentiableWithinAt hmem]
  rw [hposition.derivWithin hunique]
  rw [enorm_modelToTangent_eq_coordMetric (hmem t ht)]
  change ENNReal.ofReal (Real.sqrt
      (coordinateEnergy I M p (package.radialState package.center y t))) = _
  rw [package.radialState_energy_eq_initial hcenter hy
    ⟨by linarith [package.flowPackage.variation.ε_pos, ht.1],
      lt_of_le_of_lt ht.2 package.time_mem.2⟩]

lemma radialPath_pathELength
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {y : E} (hy : y ∈ ball package.center package.pairRadius) :
    Manifold.pathELength I (package.radialPath y) 0 package.time =
      ENNReal.ofReal (package.time * Real.sqrt
        (coordinateEnergy I M p (package.initialState package.center y))) := by
  rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Icc
    (fun _ ht => package.radialPath_speed hy ht)]
  rw [MeasureTheory.setLIntegral_const, Real.volume_Icc, sub_zero]
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  exact mul_comm _ _

end Submission.NormalNeighborhood.TotallyNormalCoordinatePackage

namespace Submission.NormalNeighborhood

lemma radial_minimizes_within
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {endpoint : ℝ → E} {a b : ℝ}
    (hab : a < b)
    (hendpointMem : ∀ t ∈ Icc a b,
      endpoint t ∈ ball package.center package.pairRadius)
    (hendpoint : ContDiff ℝ 1 endpoint)
    (hstart : endpoint a = package.center) :
    Manifold.pathELength I
        (package.toTotallyNormalCoordinatePackage.radialPath (endpoint b))
        0 package.time ≤
      Manifold.pathELength I
        (fun t => (extChartAt I p).symm (endpoint t)) a b := by
  let lower := package.toTotallyNormalCoordinatePackage
  have hy := hendpointMem b ⟨hab.le, le_rfl⟩
  rw [lower.radialPath_pathELength hy]
  rw [← Real.enorm_of_nonneg
    (mul_nonneg package.time_pos.le (Real.sqrt_nonneg _))]
  exact package.radialDistance_le_pathELength_of_mem hab hendpointMem hendpoint hstart

lemma radial_minimizes_of_escape
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {y : E} {comparison : ℝ → M} {a b t : ℝ}
    (ht : t ∈ Icc a b)
    (hcomparison : CMDiff[Icc a b] 1 comparison)
    (hescape : Manifold.pathELength I
        (package.toTotallyNormalCoordinatePackage.radialPath y) 0 package.time ≤
      Manifold.riemannianEDist I (comparison a) (comparison t)) :
    Manifold.pathELength I
        (package.toTotallyNormalCoordinatePackage.radialPath y) 0 package.time ≤
      Manifold.pathELength I comparison a b :=
  pathELength_ge_of_riemannianEDist_le ht hcomparison hescape

theorem radial_minimizes_with_certificate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {innerRadius : ℝ} {escapeRadius : ℝ≥0∞}
    (hshort : ∀ y ∈ ball package.center innerRadius,
      Manifold.pathELength I
        (package.toTotallyNormalCoordinatePackage.radialPath y)
        0 package.time < escapeRadius)
    (houtside : ∀ q : M,
      extChartAt I p q ∉ ball package.center package.pairRadius →
        escapeRadius ≤ Manifold.riemannianEDist I p q)
    {y : E} (hy : y ∈ ball package.center innerRadius)
    {comparison : ℝ → M} {a b : ℝ}
    (hab : a < b) (hcomparison : CMDiff[Icc a b] 1 comparison)
    (hcomparisonStart : comparison a = p)
    (_hcomparisonEnd : comparison b = (extChartAt I p).symm y)
    (hcontained_or_leaves :
      (∃ endpoint : ℝ → E,
        ContDiff ℝ 1 endpoint ∧
        endpoint a = package.center ∧
        endpoint b = y ∧
        (∀ t ∈ Icc a b,
          endpoint t ∈ ball package.center package.pairRadius) ∧
        comparison = fun t => (extChartAt I p).symm (endpoint t)) ∨
      ∃ t ∈ Icc a b, extChartAt I p (comparison t) ∉
        ball package.center package.pairRadius) :
    Manifold.pathELength I
        (package.toTotallyNormalCoordinatePackage.radialPath y) 0 package.time ≤
      Manifold.pathELength I comparison a b := by
  rcases hcontained_or_leaves with hcontained | hleaves
  · rcases hcontained with ⟨endpoint, hendpoint, hstart, hend, hmem, rfl⟩
    have hwithin := radial_minimizes_within package hab hmem hendpoint hstart
    simpa only [hend] using hwithin
  · rcases hleaves with ⟨t, ht, hout⟩
    apply radial_minimizes_of_escape package ht hcomparison
    exact (hshort y hy).le.trans (by
      simpa only [hcomparisonStart] using houtside (comparison t) hout)

end Submission.NormalNeighborhood

namespace Submission.NormalNeighborhood.TotallyNormalCoordinatePackage

noncomputable def coordinateBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p) : Set M :=
  (chartAt H p).source ∩
    (extChartAt I p) ⁻¹' ball package.center package.pairRadius

lemma coordinateBall_mem_nhds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p) :
    package.coordinateBall ∈ 𝓝 p := by
  have hball : ball package.center package.pairRadius ∈ 𝓝 (extChartAt I p p) := by
    rw [← package.center_eq]
    exact ball_mem_nhds _ package.pairRadius_pos
  have hpreimage : (extChartAt I p) ⁻¹' ball package.center package.pairRadius ∈ 𝓝 p :=
    (continuousAt_extChartAt p).preimage_mem_nhds hball
  have hsource : (chartAt H p).source ∈ 𝓝 p := by
    rw [← extChartAt_source I p]
    exact extChartAt_source_mem_nhds p
  exact Filter.inter_mem hsource hpreimage

lemma exists_riemannianEscapeRadiusNNReal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RegularSpace M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p) :
    ∃ radius : ℝ≥0, 0 < radius ∧
      ∀ q : M, q ∉ package.coordinateBall →
        (radius : ℝ≥0∞) ≤ Manifold.riemannianEDist I p q := by
  letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) := by
    rcases (inferInstance : IsContMDiffRiemannianBundle I ∞ E
      (fun x : M => TangentSpace I x)).exists_contMDiff with ⟨g, hg, heq⟩
    exact ⟨g, hg.continuous, heq⟩
  obtain ⟨radius, hradius, hsubset⟩ :=
    setOf_riemannianEDist_lt_subset_nhds I package.coordinateBall_mem_nhds
  refine ⟨radius, hradius, ?_⟩
  intro q hq
  by_contra hnot
  have hlt : Manifold.riemannianEDist I p q < (radius : ℝ≥0∞) :=
    lt_of_not_ge hnot
  exact hq (hsubset hlt)

lemma exists_riemannianEscapeRadius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RegularSpace M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p) :
    ∃ radius : ℝ≥0∞, 0 < radius ∧
      ∀ q : M, q ∉ package.coordinateBall →
        radius ≤ Manifold.riemannianEDist I p q := by
  letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) := by
    rcases (inferInstance : IsContMDiffRiemannianBundle I ∞ E
      (fun x : M => TangentSpace I x)).exists_contMDiff with ⟨g, hg, heq⟩
    exact ⟨g, hg.continuous, heq⟩
  have hball : ball package.center package.pairRadius ∈ 𝓝 (extChartAt I p p) := by
    rw [← package.center_eq]
    exact ball_mem_nhds _ package.pairRadius_pos
  have hpreimage : (extChartAt I p) ⁻¹' ball package.center package.pairRadius ∈ 𝓝 p :=
    (continuousAt_extChartAt p).preimage_mem_nhds hball
  have hsource : (chartAt H p).source ∈ 𝓝 p := by
    rw [← extChartAt_source I p]
    exact extChartAt_source_mem_nhds p
  have hcoordinateBall : package.coordinateBall ∈ 𝓝 p :=
    Filter.inter_mem hsource hpreimage
  obtain ⟨radius, hradius, hsubset⟩ :=
    setOf_riemannianEDist_lt_subset_nhds' I hcoordinateBall
  refine ⟨radius, hradius, ?_⟩
  intro q hq
  by_contra hnot
  have hlt : Manifold.riemannianEDist I p q < radius := lt_of_not_ge hnot
  exact hq (hsubset hlt)

end Submission.NormalNeighborhood.TotallyNormalCoordinatePackage

namespace Submission.NormalNeighborhood.TotallyNormalCoordinateC2Package

lemma exists_uniformRadialEscapeData
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RegularSpace M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p) :
    ∃ innerRadius : ℝ, 0 < innerRadius ∧
      ball package.center innerRadius ⊆ ball package.center package.pairRadius ∧
      (∀ x ∈ ball package.center innerRadius,
        (x, 0) ∈ package.endpointEquiv.source) ∧
      ∃ escapeRadius : ENNReal, 0 < escapeRadius ∧
        (∀ x ∈ ball package.center innerRadius,
          Manifold.riemannianEDist I p ((extChartAt I p).symm x) < escapeRadius) ∧
        (∀ x ∈ ball package.center innerRadius,
          ∀ y ∈ ball package.center innerRadius,
            Manifold.pathELength I
              (package.toTotallyNormalCoordinatePackage.radialPathBetween x y)
              0 package.time < escapeRadius) ∧
        ∀ x ∈ ball package.center innerRadius, ∀ q : M,
          q ∉ package.toTotallyNormalCoordinatePackage.coordinateBall →
            escapeRadius ≤ Manifold.riemannianEDist I
              ((extChartAt I p).symm x) q := by
  letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) := by
    rcases (inferInstance : IsContMDiffRiemannianBundle I ∞ E
      (fun x : M => TangentSpace I x)).exists_contMDiff with ⟨g, hg, heq⟩
    exact ⟨g, hg.continuous, heq⟩
  let lower := package.toTotallyNormalCoordinatePackage
  obtain ⟨baseRadius, hbasePos, hbase⟩ := lower.exists_riemannianEscapeRadiusNNReal
  let escapeRadius : ENNReal := (baseRadius : ENNReal) / 2
  have hescapePos : 0 < escapeRadius := by
    exact ENNReal.half_pos (by simpa using hbasePos.ne')
  have hpairBall : ball lower.center lower.pairRadius ∈ 𝓝 lower.center :=
    ball_mem_nhds _ lower.pairRadius_pos
  have hzero : {x : E | (x, 0) ∈ lower.endpointEquiv.source} ∈ 𝓝 lower.center := by
    apply (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
    exact lower.endpointEquiv.open_source.mem_nhds lower.centerState_mem_source
  have hcloseManifold :
      {q : M | Manifold.riemannianEDist I p q < escapeRadius} ∈ 𝓝 p :=
    eventually_riemannianEDist_lt I p hescapePos
  have hclose :
      {x : E | Manifold.riemannianEDist I p ((extChartAt I p).symm x) <
        escapeRadius} ∈ 𝓝 lower.center := by
    rw [lower.center_eq]
    exact extChartAt_preimage_mem_nhds hcloseManifold
  have hsingle :
      (ball lower.center lower.pairRadius ∩
        {x : E | (x, 0) ∈ lower.endpointEquiv.source} ∩
        {x : E | Manifold.riemannianEDist I p ((extChartAt I p).symm x) <
          escapeRadius}) ∈ 𝓝 lower.center :=
    Filter.inter_mem (Filter.inter_mem hpairBall hzero) hclose
  obtain ⟨singleRadius, hsinglePos, hsingleSubset⟩ := Metric.mem_nhds_iff.mp hsingle
  have hcenterBall : lower.center ∈ ball lower.center lower.pairRadius := by
    simpa only [mem_ball, dist_self] using lower.pairRadius_pos
  have hinitial : ContDiffAt ℝ 1
      (fun endpoints : E × E => lower.initialState endpoints.1 endpoints.2)
      (lower.center, lower.center) := by
    have hpairMem : (lower.center, lower.center) ∈ lower.endpointEquiv.target :=
      lower.endpoints_mem_target hcenterBall hcenterBall
    have hinverse : ContDiffAt ℝ 1 lower.endpointEquiv.symm
        (lower.center, lower.center) :=
      ((package.endpointEquiv_symm_contDiffOn.of_le (by norm_num)
        (lower.center, lower.center) hpairMem).contDiffAt
          (lower.endpointEquiv.open_target.mem_nhds hpairMem))
    simpa only [TotallyNormalCoordinatePackage.initialState] using hinverse
  have hcenterTarget : lower.center ∈ (extChartAt I p).target := by
    rw [lower.center_eq]
    exact mem_extChartAt_target p
  have henergy : ContDiffAt ℝ 1
      (fun endpoints : E × E => coordinateEnergy I M p
        (lower.initialState endpoints.1 endpoints.2))
      (lower.center, lower.center) :=
    (coordinateEnergy_contDiffAt p (by
      rw [lower.initialState_center_center]
      exact hcenterTarget)).comp (lower.center, lower.center) hinitial
  let radialValue : E × E → ENNReal := fun endpoints => ENNReal.ofReal
    (lower.time * Real.sqrt
      (coordinateEnergy I M p (lower.initialState endpoints.1 endpoints.2)))
  have hradialContinuous : ContinuousAt radialValue (lower.center, lower.center) := by
    apply ENNReal.continuous_ofReal.continuousAt.comp
    exact continuousAt_const.mul
      (Real.continuous_sqrt.continuousAt.comp henergy.continuousAt)
  have hradialCenter : radialValue (lower.center, lower.center) = 0 := by
    simp only [radialValue, lower.initialState_center_center, coordinateEnergy,
      map_zero, Real.sqrt_zero, mul_zero, ENNReal.ofReal_zero]
  have hradialSmall : {endpoints | radialValue endpoints < escapeRadius} ∈
      𝓝 (lower.center, lower.center) := by
    exact hradialContinuous.preimage_mem_nhds
      (show Set.Iio escapeRadius ∈ 𝓝 (radialValue (lower.center, lower.center)) by
        rw [hradialCenter]
        exact Iio_mem_nhds hescapePos)
  obtain ⟨pairRadius, hpairPos, hpairSubset⟩ :=
    Metric.mem_nhds_iff.mp hradialSmall
  let innerRadius := min singleRadius pairRadius
  have hinnerPos : 0 < innerRadius := lt_min hsinglePos hpairPos
  have hsingleMem {x : E} (hx : x ∈ ball lower.center innerRadius) :
      x ∈ ball lower.center singleRadius := by
    rw [mem_ball] at hx ⊢
    exact hx.trans_le (min_le_left _ _)
  have hpairMem {x y : E}
      (hx : x ∈ ball lower.center innerRadius)
      (hy : y ∈ ball lower.center innerRadius) :
      (x, y) ∈ ball (lower.center, lower.center) pairRadius := by
    rw [mem_ball, Prod.dist_eq]
    exact max_lt
      ((show dist x lower.center < innerRadius by simpa only [mem_ball] using hx).trans_le
        (min_le_right _ _))
      ((show dist y lower.center < innerRadius by simpa only [mem_ball] using hy).trans_le
        (min_le_right _ _))
  refine ⟨innerRadius, hinnerPos, ?_, ?_, escapeRadius, hescapePos, ?_, ?_, ?_⟩
  · intro x hx
    exact (hsingleSubset (hsingleMem hx)).1.1
  · intro x hx
    exact (hsingleSubset (hsingleMem hx)).1.2
  · intro x hx
    exact (hsingleSubset (hsingleMem hx)).2
  · intro x hx y hy
    have hxPair := (hsingleSubset (hsingleMem hx)).1.1
    have hyPair := (hsingleSubset (hsingleMem hy)).1.1
    rw [lower.radialPathBetween_pathELength hxPair hyPair]
    have hvalue := hpairSubset (hpairMem hx hy)
    change radialValue (x, y) < escapeRadius at hvalue
    simpa only [radialValue] using hvalue
  · intro x hx q hq
    apply le_of_not_gt
    intro hxq
    have hxclose := (hsingleSubset (hsingleMem hx)).2
    have hsum : Manifold.riemannianEDist I p ((extChartAt I p).symm x) +
        Manifold.riemannianEDist I ((extChartAt I p).symm x) q <
          (baseRadius : ENNReal) := by
      calc
        _ < escapeRadius + escapeRadius := ENNReal.add_lt_add hxclose hxq
        _ = (baseRadius : ENNReal) := ENNReal.add_halves _
    exact (not_lt_of_ge (hbase q hq))
      ((Manifold.riemannianEDist_triangle (I := I)).trans_lt hsum)

lemma exists_radialEscapeData
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RegularSpace M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p) :
    ∃ innerRadius : ℝ, 0 < innerRadius ∧
      ball package.center innerRadius ⊆ ball package.center package.pairRadius ∧
      ∃ escapeRadius : ℝ≥0∞, 0 < escapeRadius ∧
        (∀ y ∈ ball package.center innerRadius,
          Manifold.pathELength I
            (package.toTotallyNormalCoordinatePackage.radialPath y)
            0 package.time < escapeRadius) ∧
        ∀ q : M, q ∉ package.toTotallyNormalCoordinatePackage.coordinateBall →
          escapeRadius ≤ Manifold.riemannianEDist I p q := by
  let lower := package.toTotallyNormalCoordinatePackage
  obtain ⟨escapeRadius, hescapePos, hescape⟩ := lower.exists_riemannianEscapeRadius
  have hcenterBall : lower.center ∈ ball lower.center lower.pairRadius := by
    simpa only [mem_ball, dist_self] using lower.pairRadius_pos
  have hinitial : ContDiffAt ℝ 1 (fun y : E => lower.initialState lower.center y)
      lower.center := by
    have hpair : ContDiffAt ℝ 1 (fun y : E => (lower.center, y)) lower.center :=
      contDiffAt_const.prodMk contDiffAt_id
    have hpairMem : (lower.center, lower.center) ∈ lower.endpointEquiv.target :=
      lower.endpoints_mem_target hcenterBall hcenterBall
    have hinverse : ContDiffAt ℝ 1 lower.endpointEquiv.symm
        (lower.center, lower.center) :=
      ((package.endpointEquiv_symm_contDiffOn.of_le (by norm_num)
        (lower.center, lower.center) hpairMem).contDiffAt
          (lower.endpointEquiv.open_target.mem_nhds hpairMem))
    exact hinverse.comp lower.center hpair
  have hcenterTarget : lower.center ∈ (extChartAt I p).target := by
    rw [lower.center_eq]
    exact mem_extChartAt_target p
  have henergy : ContDiffAt ℝ 1
      (fun y : E => coordinateEnergy I M p (lower.initialState lower.center y))
      lower.center :=
    (coordinateEnergy_contDiffAt p (by
      rw [lower.initialState_center_center]
      exact hcenterTarget)).comp lower.center hinitial
  let radialValue : E → ℝ≥0∞ := fun y => ENNReal.ofReal
    (lower.time * Real.sqrt
      (coordinateEnergy I M p (lower.initialState lower.center y)))
  have hradialContinuous : ContinuousAt radialValue lower.center := by
    apply ENNReal.continuous_ofReal.continuousAt.comp
    exact continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp henergy.continuousAt)
  have hradialCenter : radialValue lower.center = 0 := by
    simp only [radialValue, lower.initialState_center_center, coordinateEnergy,
      map_zero, Real.sqrt_zero, mul_zero, ENNReal.ofReal_zero]
  have hsmall : {y | radialValue y < escapeRadius} ∈ 𝓝 lower.center := by
    exact hradialContinuous.preimage_mem_nhds
      (show Set.Iio escapeRadius ∈ 𝓝 (radialValue lower.center) by
        rw [hradialCenter]
        exact Iio_mem_nhds hescapePos)
  have hintersection :
      ({y | radialValue y < escapeRadius} ∩ ball lower.center lower.pairRadius) ∈
        𝓝 lower.center :=
    Filter.inter_mem hsmall (ball_mem_nhds _ lower.pairRadius_pos)
  obtain ⟨innerRadius, hinnerPos, hinner⟩ := Metric.mem_nhds_iff.mp hintersection
  refine ⟨innerRadius, hinnerPos, ?_, escapeRadius, hescapePos, ?_, hescape⟩
  · intro y hy
    exact (hinner hy).2
  · intro y hy
    have hyPair := (hinner hy).2
    rw [lower.radialPath_pathELength hyPair]
    exact (hinner hy).1

end Submission.NormalNeighborhood.TotallyNormalCoordinateC2Package

namespace Submission.NormalNeighborhood

lemma radial_minimizes_of_leaving
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {innerRadius : ℝ} {escapeRadius : ℝ≥0∞}
    (hshort : ∀ y ∈ ball package.center innerRadius,
      Manifold.pathELength I
        (package.toTotallyNormalCoordinatePackage.radialPath y)
        0 package.time < escapeRadius)
    (houtside : ∀ q : M,
      q ∉ package.toTotallyNormalCoordinatePackage.coordinateBall →
        escapeRadius ≤ Manifold.riemannianEDist I p q)
    {y : E} (hy : y ∈ ball package.center innerRadius)
    {comparison : ℝ → M} {a b t : ℝ}
    (ht : t ∈ Icc a b) (hcomparison : CMDiff[Icc a b] 1 comparison)
    (hstart : comparison a = p)
    (hleaves : comparison t ∉
      package.toTotallyNormalCoordinatePackage.coordinateBall) :
    Manifold.pathELength I
        (package.toTotallyNormalCoordinatePackage.radialPath y) 0 package.time ≤
      Manifold.pathELength I comparison a b := by
  apply radial_minimizes_of_escape package ht hcomparison
  exact (hshort y hy).le.trans (by simpa only [hstart] using houtside (comparison t) hleaves)

end Submission.NormalNeighborhood

namespace Submission.NormalNeighborhood

lemma radial_displacement_le_pathELength_Ioo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M]
    [∀ x : M, ENorm (TangentSpace I x)]
    {comparison : ℝ → M} {radius : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hradius : ContDiffOn ℝ 1 radius (Icc a b))
    (hspeed : ∀ t ∈ Ioo a b,
      ‖derivWithin radius (Icc a b) t‖ₑ ≤
        ‖mfderiv[Icc a b] comparison t 1‖ₑ) :
    ‖radius b - radius a‖ₑ ≤ Manifold.pathELength I comparison a b := by
  calc
    ‖radius b - radius a‖ₑ ≤
        ∫⁻ t in Icc a b, ‖derivWithin radius (Icc a b) t‖ₑ :=
      enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hradius hab
    _ ≤ ∫⁻ t in Icc a b, ‖mfderiv[Icc a b] comparison t 1‖ₑ := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      apply setLIntegral_mono' measurableSet_Ioo
      intro t ht
      exact hspeed t ht
    _ = Manifold.pathELength I comparison a b :=
      (Manifold.pathELength_eq_lintegral_mfderivWithin_Icc).symm

end Submission.NormalNeighborhood

namespace Submission.NormalNeighborhood.TotallyNormalCoordinateC2Package

lemma regularizedRadius_contDiffOn_of_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {x : E} {endpoint : ℝ → E} {δ : ℝ} {s : Set ℝ}
    (hx : x ∈ ball package.center package.pairRadius)
    (hendpointMem : ∀ t ∈ s, endpoint t ∈ ball package.center package.pairRadius)
    (hendpoint : ContDiffOn ℝ 1 endpoint s) (hδ : 0 < δ) :
    ContDiffOn ℝ 1 (package.regularizedRadius x endpoint δ) s := by
  let lower := package.toTotallyNormalCoordinatePackage
  have hinitial : ContDiffOn ℝ 1 (package.initialStateCurve x endpoint) s :=
    package.initialStateCurve_contDiffOn hendpoint
      (fun t ht => lower.endpoints_mem_target hx (hendpointMem t ht))
  intro t ht
  have hinitialMem := lower.initialState_mem_flowDomain hx (hendpointMem t ht)
  have hposition := lower.flowPackage.stateDomain_fst_mem_chartTarget hinitialMem
  have henergy := (coordinateEnergy_contDiffAt p hposition).comp_contDiffWithinAt t
    (hinitial t ht)
  have hpositive : coordinateEnergy I M p (package.initialStateCurve x endpoint t) + δ ≠ 0 := by
    have hnonneg := coordinateEnergy_nonneg p hposition
    have hnonneg' : 0 ≤ coordinateEnergy I M p
        (package.initialStateCurve x endpoint t) := by
      simpa only [initialStateCurve] using hnonneg
    linarith
  exact contDiffWithinAt_const.mul ((henergy.add contDiffWithinAt_const).sqrt hpositive)

lemma regularizedRadius_displacement_le_pathELength_of_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {x : E} {endpoint : ℝ → E} {δ a b : ℝ}
    (hab : a < b)
    (hx : x ∈ ball package.center package.pairRadius)
    (hendpointMem : ∀ t ∈ Icc a b,
      endpoint t ∈ ball package.center package.pairRadius)
    (hendpoint : ContDiffOn ℝ 1 endpoint (Icc a b)) (hδ : 0 < δ) :
    ‖package.regularizedRadius x endpoint δ b -
        package.regularizedRadius x endpoint δ a‖ₑ ≤
      Manifold.pathELength I
        (fun t => (extChartAt I p).symm (endpoint t)) a b := by
  let comparison := fun t => (extChartAt I p).symm (endpoint t)
  have htarget : ∀ t ∈ Icc a b, endpoint t ∈ (extChartAt I p).target := by
    intro t ht
    let lower := package.toTotallyNormalCoordinatePackage
    have hterminal := lower.terminalPosition hx (hendpointMem t ht)
    rw [← hterminal]
    exact (lower.radialState_mem_chart hx (hendpointMem t ht)
      ⟨lower.time, Ioo_subset_Icc_self lower.time_mem⟩).1
  apply radial_displacement_le_pathELength_Ioo hab.le
    (package.regularizedRadius_contDiffOn_of_contDiffOn hx hendpointMem hendpoint hδ)
  intro t ht
  have htIcc : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hunique := (uniqueDiffOn_Icc hab).uniqueDiffWithinAt htIcc
  have hendpointAt : ContDiffAt ℝ 1 endpoint t :=
    (hendpoint t htIcc).contDiffAt (Icc_mem_nhds ht.1 ht.2)
  have hregularizedAt := package.regularizedRadius_contDiffAt hx
    (hendpointMem t htIcc) hendpointAt hδ
  rw [(hregularizedAt.differentiableAt (by norm_num)).derivWithin hunique]
  rw [mfderivWithin_chartPath_apply_one p htIcc (uniqueDiffOn_Icc hab)
    (hendpointAt.differentiableAt (by norm_num)).differentiableWithinAt htarget]
  rw [(hendpointAt.differentiableAt (by norm_num)).derivWithin hunique]
  rw [enorm_modelToTangent_eq_coordMetric (htarget t htIcc)]
  rw [← ofReal_norm]
  simpa only [Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal
    (package.abs_deriv_regularizedRadius_le hx (hendpointMem t htIcc)
      hendpointAt hδ)

end Submission.NormalNeighborhood.TotallyNormalCoordinateC2Package

namespace Submission.NormalNeighborhood.TotallyNormalCoordinateC2Package

lemma radialDistanceBetween_le_pathELength_of_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {x : E} {endpoint : ℝ → E} {a b : ℝ}
    (hab : a < b)
    (hx : x ∈ ball package.center package.pairRadius)
    (hzero : (x, 0) ∈ package.endpointEquiv.source)
    (hendpointMem : ∀ t ∈ Icc a b,
      endpoint t ∈ ball package.center package.pairRadius)
    (hendpoint : ContDiffOn ℝ 1 endpoint (Icc a b))
    (hstart : endpoint a = x) :
    ‖package.time * Real.sqrt (coordinateEnergy I M p
        (package.toTotallyNormalCoordinatePackage.initialState x (endpoint b)))‖ₑ ≤
      Manifold.pathELength I
        (fun t => (extChartAt I p).symm (endpoint t)) a b := by
  let lower := package.toTotallyNormalCoordinatePackage
  have hregularized : ∀ δ : ℝ, 0 < δ →
      ‖package.regularizedRadius x endpoint δ b -
          package.regularizedRadius x endpoint δ a‖ₑ ≤
        Manifold.pathELength I
          (fun t => (extChartAt I p).symm (endpoint t)) a b := by
    intro δ hδ
    exact package.regularizedRadius_displacement_le_pathELength_of_contDiffOn
      hab hx hendpointMem hendpoint hδ
  have hcontinuous : ContinuousAt
      (fun δ : ℝ => ‖package.regularizedRadius x endpoint δ b -
        package.regularizedRadius x endpoint δ a‖ₑ) 0 := by
    apply ContinuousAt.enorm
    unfold regularizedRadius
    fun_prop
  have hlimit :
      ‖package.regularizedRadius x endpoint 0 b -
          package.regularizedRadius x endpoint 0 a‖ₑ ≤
        Manifold.pathELength I
          (fun t => (extChartAt I p).symm (endpoint t)) a b := by
    have htendsto : Filter.Tendsto
        (fun δ : ℝ => ‖package.regularizedRadius x endpoint δ b -
          package.regularizedRadius x endpoint δ a‖ₑ)
        (nhdsWithin 0 (Ioi 0))
        (𝓝 ‖package.regularizedRadius x endpoint 0 b -
          package.regularizedRadius x endpoint 0 a‖ₑ) :=
      hcontinuous.tendsto.mono_left inf_le_left
    apply le_of_tendsto htendsto
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hregularized δ hδ
  have hinitialStart : package.initialStateCurve x endpoint a = (x, 0) := by
    rw [initialStateCurve, hstart, lower.initialState_self hx hzero]
  have henergyStart : coordinateEnergy I M p
      (package.initialStateCurve x endpoint a) = 0 := by
    rw [hinitialStart]
    simp only [coordinateEnergy, map_zero]
  have hinitialEnd : package.initialStateCurve x endpoint b =
      lower.initialState x (endpoint b) := rfl
  simpa only [regularizedRadius, henergyStart, hinitialEnd, add_zero,
    Real.sqrt_zero, mul_zero, sub_zero]
    using hlimit

lemma radialDistance_le_pathELength_of_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {endpoint : ℝ → E} {a b : ℝ}
    (hab : a < b)
    (hendpointMem : ∀ t ∈ Icc a b,
      endpoint t ∈ ball package.center package.pairRadius)
    (hendpoint : ContDiffOn ℝ 1 endpoint (Icc a b))
    (hstart : endpoint a = package.center) :
    ‖package.time * Real.sqrt (coordinateEnergy I M p
        (package.toTotallyNormalCoordinatePackage.initialState
          package.center (endpoint b)))‖ₑ ≤
      Manifold.pathELength I
        (fun t => (extChartAt I p).symm (endpoint t)) a b := by
  let lower := package.toTotallyNormalCoordinatePackage
  have hcenterMem : lower.center ∈ ball lower.center lower.pairRadius := by
    simpa only [mem_ball, dist_self] using lower.pairRadius_pos
  have hregularized : ∀ δ : ℝ, 0 < δ →
      ‖package.regularizedRadius lower.center endpoint δ b -
          package.regularizedRadius lower.center endpoint δ a‖ₑ ≤
        Manifold.pathELength I
          (fun t => (extChartAt I p).symm (endpoint t)) a b := by
    intro δ hδ
    exact package.regularizedRadius_displacement_le_pathELength_of_contDiffOn
      hab hcenterMem hendpointMem hendpoint hδ
  have hcontinuous : ContinuousAt
      (fun δ : ℝ => ‖package.regularizedRadius lower.center endpoint δ b -
        package.regularizedRadius lower.center endpoint δ a‖ₑ) 0 := by
    apply ContinuousAt.enorm
    unfold regularizedRadius
    fun_prop
  have hlimit :
      ‖package.regularizedRadius lower.center endpoint 0 b -
          package.regularizedRadius lower.center endpoint 0 a‖ₑ ≤
        Manifold.pathELength I
          (fun t => (extChartAt I p).symm (endpoint t)) a b := by
    have htendsto : Filter.Tendsto
        (fun δ : ℝ => ‖package.regularizedRadius lower.center endpoint δ b -
          package.regularizedRadius lower.center endpoint δ a‖ₑ)
        (nhdsWithin 0 (Ioi 0))
        (𝓝 ‖package.regularizedRadius lower.center endpoint 0 b -
          package.regularizedRadius lower.center endpoint 0 a‖ₑ) :=
      hcontinuous.tendsto.mono_left inf_le_left
    apply le_of_tendsto htendsto
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hregularized δ hδ
  have hinitialStart : package.initialStateCurve lower.center endpoint a =
      (lower.center, 0) := by
    rw [initialStateCurve, hstart, lower.initialState_center_center]
  have henergyStart : coordinateEnergy I M p
      (package.initialStateCurve lower.center endpoint a) = 0 := by
    rw [hinitialStart]
    simp only [coordinateEnergy, map_zero]
  have hinitialEnd : package.initialStateCurve lower.center endpoint b =
      lower.initialState lower.center (endpoint b) := rfl
  simpa only [regularizedRadius, henergyStart, hinitialEnd, add_zero,
    Real.sqrt_zero, mul_zero, sub_zero]
    using hlimit

end Submission.NormalNeighborhood.TotallyNormalCoordinateC2Package

namespace Submission.NormalNeighborhood

lemma radialBetween_minimizes_within_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {x : E} {endpoint : ℝ → E} {a b : ℝ}
    (hab : a < b)
    (hx : x ∈ ball package.center package.pairRadius)
    (hzero : (x, 0) ∈ package.endpointEquiv.source)
    (hendpointMem : ∀ t ∈ Icc a b,
      endpoint t ∈ ball package.center package.pairRadius)
    (hendpoint : ContDiffOn ℝ 1 endpoint (Icc a b))
    (hstart : endpoint a = x) :
    Manifold.pathELength I
        (package.toTotallyNormalCoordinatePackage.radialPathBetween x (endpoint b))
        0 package.time ≤
      Manifold.pathELength I
        (fun t => (extChartAt I p).symm (endpoint t)) a b := by
  let lower := package.toTotallyNormalCoordinatePackage
  have hy := hendpointMem b ⟨hab.le, le_rfl⟩
  rw [lower.radialPathBetween_pathELength hx hy]
  rw [← Real.enorm_of_nonneg
    (mul_nonneg package.time_pos.le (Real.sqrt_nonneg _))]
  exact package.radialDistanceBetween_le_pathELength_of_contDiffOn
    hab hx hzero hendpointMem hendpoint hstart

lemma radial_minimizes_within_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {endpoint : ℝ → E} {a b : ℝ}
    (hab : a < b)
    (hendpointMem : ∀ t ∈ Icc a b,
      endpoint t ∈ ball package.center package.pairRadius)
    (hendpoint : ContDiffOn ℝ 1 endpoint (Icc a b))
    (hstart : endpoint a = package.center) :
    Manifold.pathELength I
        (package.toTotallyNormalCoordinatePackage.radialPath (endpoint b))
        0 package.time ≤
      Manifold.pathELength I
        (fun t => (extChartAt I p).symm (endpoint t)) a b := by
  let lower := package.toTotallyNormalCoordinatePackage
  have hy := hendpointMem b ⟨hab.le, le_rfl⟩
  rw [lower.radialPath_pathELength hy]
  rw [← Real.enorm_of_nonneg
    (mul_nonneg package.time_pos.le (Real.sqrt_nonneg _))]
  exact package.radialDistance_le_pathELength_of_contDiffOn
    hab hendpointMem hendpoint hstart

end Submission.NormalNeighborhood

namespace Submission.NormalNeighborhood

theorem radial_minimizes
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {innerRadius : ℝ} {escapeRadius : ℝ≥0∞}
    (hinner : ball package.center innerRadius ⊆
      ball package.center package.pairRadius)
    (hshort : ∀ y ∈ ball package.center innerRadius,
      Manifold.pathELength I
        (package.toTotallyNormalCoordinatePackage.radialPath y)
        0 package.time < escapeRadius)
    (houtside : ∀ q : M,
      q ∉ package.toTotallyNormalCoordinatePackage.coordinateBall →
        escapeRadius ≤ Manifold.riemannianEDist I p q)
    {y : E} (hy : y ∈ ball package.center innerRadius)
    {comparison : ℝ → M} {a b : ℝ}
    (hab : a < b) (hcomparison : CMDiff[Icc a b] 1 comparison)
    (hcomparisonStart : comparison a = p)
    (hcomparisonEnd : comparison b = (extChartAt I p).symm y) :
    Manifold.pathELength I
        (package.toTotallyNormalCoordinatePackage.radialPath y) 0 package.time ≤
      Manifold.pathELength I comparison a b := by
  classical
  let lower := package.toTotallyNormalCoordinatePackage
  by_cases hcontained : ∀ t ∈ Icc a b, comparison t ∈ lower.coordinateBall
  · let endpoint : ℝ → E := fun t => extChartAt I p (comparison t)
    have hendpointMem : ∀ t ∈ Icc a b,
        endpoint t ∈ ball lower.center lower.pairRadius := by
      intro t ht
      exact (hcontained t ht).2
    have hendpoint : ContDiffOn ℝ 1 endpoint (Icc a b) := by
      have hchart : ContMDiffOn I 𝓘(ℝ, E) 1 (extChartAt I p)
          (chartAt H p).source :=
        (contMDiffOn_extChartAt (I := I) (n := ∞)).of_le (by norm_num)
      exact contMDiffOn_iff_contDiffOn.mp <|
        hchart.comp hcomparison (fun t ht => (hcontained t ht).1)
    have hendpointStart : endpoint a = lower.center := by
      dsimp only [endpoint]
      rw [hcomparisonStart]
      exact lower.center_eq.symm
    have hyPair := hinner hy
    have hyTarget : y ∈ (extChartAt I p).target := by
      have hterminal := lower.terminalPosition
        (show lower.center ∈ ball lower.center lower.pairRadius by
          simpa only [mem_ball, dist_self] using lower.pairRadius_pos) hyPair
      rw [← hterminal]
      exact (lower.radialState_mem_chart
        (show lower.center ∈ ball lower.center lower.pairRadius by
          simpa only [mem_ball, dist_self] using lower.pairRadius_pos)
        hyPair ⟨lower.time, Ioo_subset_Icc_self lower.time_mem⟩).1
    have hendpointEnd : endpoint b = y := by
      dsimp only [endpoint]
      rw [hcomparisonEnd, (extChartAt I p).right_inv hyTarget]
    have hwithin := radial_minimizes_within_contDiffOn package hab
      hendpointMem hendpoint hendpointStart
    rw [hendpointEnd] at hwithin
    exact hwithin.trans_eq <| Manifold.pathELength_congr fun t ht => by
      apply (extChartAt I p).left_inv
      rw [extChartAt_source I p]
      exact (hcontained t ht).1
  · push Not at hcontained
    obtain ⟨t, ht, hleaves⟩ := hcontained
    exact radial_minimizes_of_leaving package hshort houtside hy ht hcomparison
      hcomparisonStart hleaves

end Submission.NormalNeighborhood

namespace Submission.NormalNeighborhood

theorem radialBetween_minimizes
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {innerRadius : ℝ} {escapeRadius : ENNReal}
    (hinner : ball package.center innerRadius ⊆
      ball package.center package.pairRadius)
    (hzero : ∀ x ∈ ball package.center innerRadius,
      (x, 0) ∈ package.endpointEquiv.source)
    (hshort : ∀ x ∈ ball package.center innerRadius,
      ∀ y ∈ ball package.center innerRadius,
        Manifold.pathELength I
          (package.toTotallyNormalCoordinatePackage.radialPathBetween x y)
          0 package.time < escapeRadius)
    (houtside : ∀ x ∈ ball package.center innerRadius, ∀ q : M,
      q ∉ package.toTotallyNormalCoordinatePackage.coordinateBall →
        escapeRadius ≤ Manifold.riemannianEDist I
          ((extChartAt I p).symm x) q)
    {x y : E} (hx : x ∈ ball package.center innerRadius)
    (hy : y ∈ ball package.center innerRadius)
    {comparison : ℝ → M} {a b : ℝ}
    (hab : a < b) (hcomparison : CMDiff[Icc a b] 1 comparison)
    (hcomparisonStart : comparison a = (extChartAt I p).symm x)
    (hcomparisonEnd : comparison b = (extChartAt I p).symm y) :
    Manifold.pathELength I
        (package.toTotallyNormalCoordinatePackage.radialPathBetween x y)
        0 package.time ≤
      Manifold.pathELength I comparison a b := by
  classical
  let lower := package.toTotallyNormalCoordinatePackage
  have hxPair := hinner hx
  have hyPair := hinner hy
  by_cases hcontained : ∀ t ∈ Icc a b, comparison t ∈ lower.coordinateBall
  · let endpoint : ℝ → E := fun t => extChartAt I p (comparison t)
    have hendpointMem : ∀ t ∈ Icc a b,
        endpoint t ∈ ball lower.center lower.pairRadius := by
      intro t ht
      exact (hcontained t ht).2
    have hendpoint : ContDiffOn ℝ 1 endpoint (Icc a b) := by
      have hchart : ContMDiffOn I 𝓘(ℝ, E) 1 (extChartAt I p)
          (chartAt H p).source :=
        (contMDiffOn_extChartAt (I := I) (n := ∞)).of_le (by norm_num)
      exact contMDiffOn_iff_contDiffOn.mp <|
        hchart.comp hcomparison (fun t ht => (hcontained t ht).1)
    have hxTarget : x ∈ (extChartAt I p).target := by
      have hterminal := lower.terminalPosition hxPair hxPair
      rw [← hterminal]
      exact (lower.radialState_mem_chart hxPair hxPair
        ⟨lower.time, Ioo_subset_Icc_self lower.time_mem⟩).1
    have hyTarget : y ∈ (extChartAt I p).target := by
      have hterminal := lower.terminalPosition hxPair hyPair
      rw [← hterminal]
      exact (lower.radialState_mem_chart hxPair hyPair
        ⟨lower.time, Ioo_subset_Icc_self lower.time_mem⟩).1
    have hendpointStart : endpoint a = x := by
      dsimp only [endpoint]
      rw [hcomparisonStart, (extChartAt I p).right_inv hxTarget]
    have hendpointEnd : endpoint b = y := by
      dsimp only [endpoint]
      rw [hcomparisonEnd, (extChartAt I p).right_inv hyTarget]
    have hwithin := radialBetween_minimizes_within_contDiffOn package hab
      hxPair (hzero x hx) hendpointMem hendpoint hendpointStart
    rw [hendpointEnd] at hwithin
    exact hwithin.trans_eq <| Manifold.pathELength_congr fun t ht => by
      apply (extChartAt I p).left_inv
      rw [extChartAt_source I p]
      exact (hcontained t ht).1
  · push Not at hcontained
    obtain ⟨t, ht, hleaves⟩ := hcontained
    apply pathELength_ge_of_riemannianEDist_le ht hcomparison
    exact (hshort x hx y hy).le.trans (by
      simpa only [hcomparisonStart] using houtside x hx (comparison t) hleaves)

theorem exists_uniformRadialMinimizingBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RegularSpace M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p) :
    ∃ innerRadius : ℝ, 0 < innerRadius ∧
      ball package.center innerRadius ⊆ ball package.center package.pairRadius ∧
      ∀ x ∈ ball package.center innerRadius,
        ∀ y ∈ ball package.center innerRadius,
          ∀ comparison : ℝ → M, ∀ a b : ℝ, a < b →
            CMDiff[Icc a b] 1 comparison →
            comparison a = (extChartAt I p).symm x →
            comparison b = (extChartAt I p).symm y →
            Manifold.pathELength I
                (package.toTotallyNormalCoordinatePackage.radialPathBetween x y)
                0 package.time ≤
              Manifold.pathELength I comparison a b := by
  obtain ⟨innerRadius, hinnerPos, hinner, hzero, escapeRadius, _hescapePos,
    _hclose, hshort, houtside⟩ := package.exists_uniformRadialEscapeData
  refine ⟨innerRadius, hinnerPos, hinner, ?_⟩
  intro x hx y hy comparison a b hab hcomparison hstart hend
  exact radialBetween_minimizes package hinner hzero hshort houtside hx hy
    hab hcomparison hstart hend

theorem exists_uniformRadialSegmentPackage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RegularSpace M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p) :
    ∃ innerRadius : ℝ, 0 < innerRadius ∧
      ball package.center innerRadius ⊆ ball package.center package.pairRadius ∧
      ∀ x ∈ ball package.center innerRadius,
        ∀ y ∈ ball package.center innerRadius,
          CMDiff[Icc 0 package.time] 1
              (package.toTotallyNormalCoordinatePackage.radialPathBetween x y) ∧
          package.toTotallyNormalCoordinatePackage.radialPathBetween x y 0 =
              (extChartAt I p).symm x ∧
          package.toTotallyNormalCoordinatePackage.radialPathBetween x y package.time =
              (extChartAt I p).symm y ∧
          (∀ t ∈ Icc 0 package.time,
            package.toTotallyNormalCoordinatePackage.radialPathBetween x y t ∈
              package.toTotallyNormalCoordinatePackage.coordinateBall) ∧
          Manifold.pathELength I
              (package.toTotallyNormalCoordinatePackage.radialPathBetween x y)
              0 package.time =
            Manifold.riemannianEDist I
              ((extChartAt I p).symm x) ((extChartAt I p).symm y) := by
  let lower := package.toTotallyNormalCoordinatePackage
  obtain ⟨escapeInner, hescapeInnerPos, hescapeInner, hzero, escapeRadius,
    _hescapePos, _hclose, hshort, houtside⟩ := package.exists_uniformRadialEscapeData
  obtain ⟨containInner, hcontainInnerPos, hcontainInner, hcontained⟩ :=
    lower.exists_radialPathContainmentRadius
  let innerRadius := min escapeInner containInner
  have hinnerPos : 0 < innerRadius := lt_min hescapeInnerPos hcontainInnerPos
  have hescapeMem {z : E} (hz : z ∈ ball lower.center innerRadius) :
      z ∈ ball lower.center escapeInner := by
    rw [mem_ball] at hz ⊢
    exact hz.trans_le (min_le_left _ _)
  have hcontainMem {z : E} (hz : z ∈ ball lower.center innerRadius) :
      z ∈ ball lower.center containInner := by
    rw [mem_ball] at hz ⊢
    exact hz.trans_le (min_le_right _ _)
  refine ⟨innerRadius, hinnerPos, ?_, ?_⟩
  · intro z hz
    exact hescapeInner (hescapeMem hz)
  · intro x hx y hy
    have hxEscape := hescapeMem hx
    have hyEscape := hescapeMem hy
    have hxContain := hcontainMem hx
    have hyContain := hcontainMem hy
    have hxPair := hescapeInner hxEscape
    have hyPair := hescapeInner hyEscape
    have hsmooth := lower.radialPathBetween_contMDiffOn hxPair hyPair
    have hstart := lower.radialPathBetween_start hxPair hyPair
    have hend := lower.radialPathBetween_end hxPair hyPair
    have hpathContained : ∀ t ∈ Icc 0 lower.time,
        lower.radialPathBetween x y t ∈ lower.coordinateBall := by
      intro t ht
      have hposition := hcontained x hxContain y hyContain t ht
      have hstateTarget := (lower.radialState_mem_chart hxPair hyPair
        ⟨t, by
          constructor
          · linarith [lower.flowPackage.variation.ε_pos, ht.1]
          · exact ht.2.trans (le_of_lt lower.time_mem.2)⟩).1
      constructor
      · rw [← extChartAt_source I p]
        exact (extChartAt I p).map_target hstateTarget
      · change extChartAt I p (lower.radialPathBetween x y t) ∈
          ball lower.center lower.pairRadius
        unfold TotallyNormalCoordinatePackage.radialPathBetween
        simpa only [(extChartAt I p).right_inv hstateTarget] using hposition
    have hlengthLe : Manifold.pathELength I (lower.radialPathBetween x y)
        0 lower.time ≤ Manifold.riemannianEDist I
          ((extChartAt I p).symm x) ((extChartAt I p).symm y) := by
      apply le_of_forall_gt
      intro radius hradius
      obtain ⟨comparison, hcomparisonStart, hcomparisonEnd, hcomparison,
        hcomparisonLength⟩ := exists_lt_of_riemannianEDist_lt hradius
      exact (radialBetween_minimizes package hescapeInner hzero hshort houtside
        hxEscape hyEscape zero_lt_one hcomparison hcomparisonStart hcomparisonEnd).trans_lt
          hcomparisonLength
    have hdistanceLe : Manifold.riemannianEDist I
        ((extChartAt I p).symm x) ((extChartAt I p).symm y) ≤
        Manifold.pathELength I (lower.radialPathBetween x y) 0 lower.time :=
      Manifold.riemannianEDist_le_pathELength hsmooth hstart hend lower.time_pos.le
    exact ⟨hsmooth, hstart, hend, hpathContained,
      le_antisymm hlengthLe hdistanceLe⟩

noncomputable def radialDistance
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    (x : E) (endpoint : ℝ → E) (t : ℝ) : ℝ :=
  package.time * Real.sqrt
    (coordinateEnergy I M p (package.initialStateCurve x endpoint t))

set_option maxHeartbeats 2000000 in
lemma radialDistance_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {x : E} {endpoint : ℝ → E} {t : ℝ}
    (hx : x ∈ ball package.center package.pairRadius)
    (hendpointMem : endpoint t ∈ ball package.center package.pairRadius)
    (hendpoint : ContDiffAt ℝ 1 endpoint t)
    (henergy : 0 < coordinateEnergy I M p
      (package.initialStateCurve x endpoint t)) :
    HasDerivAt (radialDistance package x endpoint)
      (GeodesicODE.coordMetric I M p
        (package.toTotallyNormalCoordinatePackage.radialState x (endpoint t)
          package.time).1
        (package.toTotallyNormalCoordinatePackage.radialState x (endpoint t)
          package.time).2
        (deriv endpoint t) /
      Real.sqrt (coordinateEnergy I M p
        (package.initialStateCurve x endpoint t))) t := by
  let lower := package.toTotallyNormalCoordinatePackage
  let initial := package.initialStateCurve x endpoint
  have hinitialCont := package.initialStateCurve_contDiffAt hx hendpointMem hendpoint
  have hinitialDeriv : HasDerivAt initial (deriv initial t) t :=
    (hinitialCont.differentiableAt (by norm_num)).hasDerivAt
  have hinitialMem : initial t ∈ lower.flowPackage.stateDomain :=
    lower.initialState_mem_flowDomain hx hendpointMem
  have hstate : (initial t).1 ∈ (extChartAt I p).target :=
    lower.flowPackage.stateDomain_fst_mem_chartTarget hinitialMem
  have henergyDeriv :=
    (coordinateEnergy_hasFDerivAt p hstate).comp_hasDerivAt t hinitialDeriv
  have hdata := package.initialStateCurve_derivative_data hx hendpointMem hendpoint
  have henergyDerivative : fderiv ℝ (coordinateEnergy I M p) (initial t)
      (deriv initial t) =
      2 * GeodesicODE.coordMetric I M p (initial t).1 (initial t).2
        (deriv initial t).2 := by
    have hvertical : deriv initial t = (0, (deriv initial t).2) := by
      ext
      · exact hdata.1
      · rfl
    rw [hvertical]
    exact coordinateEnergy_fderiv_vertical p hstate _
  have henergy' : HasDerivAt
      (fun s => coordinateEnergy I M p (initial s))
      (2 * GeodesicODE.coordMetric I M p (initial t).1 (initial t).2
        (deriv initial t).2) t :=
    henergyDeriv.congr_deriv henergyDerivative
  have hnonzero : coordinateEnergy I M p (initial t) ≠ 0 := ne_of_gt henergy
  have hsqrt := Real.hasDerivAt_sqrt hnonzero |>.comp t henergy'
  have hscaled := hsqrt.const_mul package.time
  have hgauss := lower.gauss_radial_derivative hinitialMem hdata.1 hdata.2
  convert hscaled using 1
  all_goals try { apply _root_.AddCommGroup.ext; rfl }
  all_goals try { apply _root_.Module.ext; rfl }
  all_goals try { apply _root_.TopologicalSpace.ext; ext set; simp only [isOpen_iff_mem_nhds] }
  · funext s
    rfl
  · change
      GeodesicODE.coordMetric I M p
            (lower.flowPackage.jointFlow (initial t, lower.time)).1
            (lower.flowPackage.jointFlow (initial t, lower.time)).2
            (deriv endpoint t) /
          Real.sqrt (coordinateEnergy I M p (initial t)) =
        lower.time *
          (1 / (2 * Real.sqrt (coordinateEnergy I M p (initial t))) *
            (2 * GeodesicODE.coordMetric I M p (initial t).1 (initial t).2
              (deriv initial t).2))
    rw [← hgauss]
    have hsqrt : Real.sqrt (coordinateEnergy I M p (initial t)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 henergy)
    field_simp
    rfl

lemma local_triangle_gradient
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {x y z : E}
    (hx : x ∈ ball package.center package.pairRadius)
    (hy : y ∈ ball package.center package.pairRadius)
    (hz : z ∈ ball package.center package.pairRadius)
    (henergyXY : 0 < coordinateEnergy I M p (package.initialState x y))
    (henergyZY : 0 < coordinateEnergy I M p (package.initialState z y))
    (hmin : ∀ w : E, IsLocalMin
      (fun s : ℝ =>
        radialDistance package x (fun r => y + r • w) s +
        radialDistance package z (fun r => y + r • w) s) 0) :
    (Real.sqrt (coordinateEnergy I M p (package.initialState x y)))⁻¹ •
          (package.radialState x y package.time).2 +
        (Real.sqrt (coordinateEnergy I M p (package.initialState z y)))⁻¹ •
          (package.radialState z y package.time).2 = 0 := by
  let lower := package.toTotallyNormalCoordinatePackage
  let energyXY := coordinateEnergy I M p (lower.initialState x y)
  let energyZY := coordinateEnergy I M p (lower.initialState z y)
  let incomingXY := (Real.sqrt energyXY)⁻¹ • (lower.radialState x y lower.time).2
  let incomingZY := (Real.sqrt energyZY)⁻¹ • (lower.radialState z y lower.time).2
  let total := incomingXY + incomingZY
  have hyTarget : y ∈ (extChartAt I p).target := by
    rw [← lower.terminalPosition hx hy]
    exact (lower.radialState_mem_chart hx hy
      ⟨lower.time, Ioo_subset_Icc_self lower.time_mem⟩).1
  have horthogonal : ∀ w : E,
      GeodesicODE.coordMetric I M p y total w = 0 := by
    intro w
    let endpoint : ℝ → E := fun r => y + r • w
    have hendpoint : ContDiffAt ℝ 1 endpoint 0 := by
      exact contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    have hendpointZero : endpoint 0 = y := by simp [endpoint]
    have hendpointDeriv : deriv endpoint 0 = w := by
      have hline : HasDerivAt endpoint w (0 : ℝ) := by
        convert ((hasDerivAt_const (x := (0 : ℝ)) y).add
          ((hasDerivAt_id (0 : ℝ)).smul_const w)) using 1
        · funext r
          simp only [endpoint, Pi.add_apply, id_eq]
        · simp only [zero_add, one_smul]
      exact hline.deriv
    have henergyXY' : 0 < coordinateEnergy I M p
        (package.initialStateCurve x endpoint 0) := by
      change 0 < coordinateEnergy I M p (lower.initialState x (endpoint 0))
      rw [hendpointZero]
      exact henergyXY
    have henergyZY' : 0 < coordinateEnergy I M p
        (package.initialStateCurve z endpoint 0) := by
      change 0 < coordinateEnergy I M p (lower.initialState z (endpoint 0))
      rw [hendpointZero]
      exact henergyZY
    have hfirst := radialDistance_hasDerivAt package hx
      (hendpointZero ▸ hy) hendpoint henergyXY'
    have hsecond := radialDistance_hasDerivAt package hz
      (hendpointZero ▸ hy) hendpoint henergyZY'
    have hderiv := hfirst.add hsecond
    have hzero := (hmin w).hasDerivAt_eq_zero hderiv
    have hzero' :
      GeodesicODE.coordMetric I M p (lower.radialState x y lower.time).1
            (lower.radialState x y lower.time).2 w /
          Real.sqrt (coordinateEnergy I M p (lower.initialState x y)) +
        GeodesicODE.coordMetric I M p (lower.radialState z y lower.time).1
            (lower.radialState z y lower.time).2 w /
          Real.sqrt (coordinateEnergy I M p (lower.initialState z y)) = 0 := by
      simpa only [TotallyNormalCoordinateC2Package.initialStateCurve,
        hendpointZero, hendpointDeriv] using hzero
    have hxyPosition : (lower.radialState x y lower.time).1 = y := by
      simpa only [TotallyNormalCoordinatePackage.radialState] using
        lower.terminalPosition hx hy
    have hzyPosition : (lower.radialState z y lower.time).1 = y := by
      simpa only [TotallyNormalCoordinatePackage.radialState] using
        lower.terminalPosition hz hy
    rw [hxyPosition, hzyPosition] at hzero'
    change GeodesicODE.coordMetric I M p y total w = 0
    dsimp only [total, incomingXY, incomingZY, energyXY, energyZY]
    rw [map_add, map_smul, map_smul]
    change
      (Real.sqrt (coordinateEnergy I M p (lower.initialState x y)))⁻¹ *
            GeodesicODE.coordMetric I M p y (lower.radialState x y lower.time).2 w +
          (Real.sqrt (coordinateEnergy I M p (lower.initialState z y)))⁻¹ *
            GeodesicODE.coordMetric I M p y (lower.radialState z y lower.time).2 w = 0
    rw [inv_mul_eq_div, inv_mul_eq_div]
    exact hzero'
  by_contra htotal
  have hpos := GeodesicODE.coordMetric_pos I M p hyTarget htotal
  exact (ne_of_gt hpos) (horthogonal total)

lemma riemannianEDist_eq_ofReal_radialDistance
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {x y : E}
    (hx : x ∈ ball package.center package.pairRadius)
    (hy : y ∈ ball package.center package.pairRadius)
    (hlength : Manifold.pathELength I
        (package.toTotallyNormalCoordinatePackage.radialPathBetween x y)
        0 package.time =
      Manifold.riemannianEDist I ((extChartAt I p).symm x) ((extChartAt I p).symm y)) :
    Manifold.riemannianEDist I ((extChartAt I p).symm x) ((extChartAt I p).symm y) =
      ENNReal.ofReal (radialDistance package x (fun _ => y) 0) := by
  rw [← hlength,
    package.toTotallyNormalCoordinatePackage.radialPathBetween_pathELength hx hy]
  rfl

lemma local_triangle_isLocalMin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RegularSpace M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p)
    {innerRadius : ℝ}
    (hinner : ball package.center innerRadius ⊆
      ball package.center package.pairRadius)
    (hsegments : ∀ x ∈ ball package.center innerRadius,
      ∀ y ∈ ball package.center innerRadius,
        CMDiff[Icc 0 package.time] 1
            (package.toTotallyNormalCoordinatePackage.radialPathBetween x y) ∧
        package.toTotallyNormalCoordinatePackage.radialPathBetween x y 0 =
            (extChartAt I p).symm x ∧
        package.toTotallyNormalCoordinatePackage.radialPathBetween x y package.time =
            (extChartAt I p).symm y ∧
        (∀ t ∈ Icc 0 package.time,
          package.toTotallyNormalCoordinatePackage.radialPathBetween x y t ∈
            package.toTotallyNormalCoordinatePackage.coordinateBall) ∧
        Manifold.pathELength I
            (package.toTotallyNormalCoordinatePackage.radialPathBetween x y)
            0 package.time =
          Manifold.riemannianEDist I
            ((extChartAt I p).symm x) ((extChartAt I p).symm y))
    {x y z : E} (hx : x ∈ ball package.center innerRadius)
    (hy : y ∈ ball package.center innerRadius)
    (hz : z ∈ ball package.center innerRadius)
    (htriangle : Manifold.riemannianEDist I
        ((extChartAt I p).symm x) ((extChartAt I p).symm z) =
      Manifold.riemannianEDist I
          ((extChartAt I p).symm x) ((extChartAt I p).symm y) +
        Manifold.riemannianEDist I
          ((extChartAt I p).symm y) ((extChartAt I p).symm z)) :
    ∀ w : E, IsLocalMin
      (fun s : ℝ =>
        radialDistance package x (fun r => y + r • w) s +
        radialDistance package z (fun r => y + r • w) s) 0 := by
  intro w
  let endpoint : ℝ → E := fun r => y + r • w
  have hendpoint : ContinuousAt endpoint 0 := by
    fun_prop
  have heventually : ∀ᶠ s in 𝓝 (0 : ℝ),
      endpoint s ∈ ball package.center innerRadius := by
    apply hendpoint
    simpa only [endpoint, zero_smul, add_zero] using
      isOpen_ball.mem_nhds hy
  show ∀ᶠ s in 𝓝 (0 : ℝ),
    radialDistance package x endpoint 0 +
        radialDistance package z endpoint 0 ≤
      radialDistance package x endpoint s +
        radialDistance package z endpoint s
  filter_upwards [heventually] with s hs
  have hxPair := hinner hx
  have hyPair := hinner hy
  have hzPair := hinner hz
  have hsPair := hinner hs
  have hxy := riemannianEDist_eq_ofReal_radialDistance package hxPair hyPair
    (hsegments x hx y hy).2.2.2.2
  have hzy := riemannianEDist_eq_ofReal_radialDistance package hzPair hyPair
    (hsegments z hz y hy).2.2.2.2
  have hxs := riemannianEDist_eq_ofReal_radialDistance package hxPair hsPair
    (hsegments x hx (endpoint s) hs).2.2.2.2
  have hzs := riemannianEDist_eq_ofReal_radialDistance package hzPair hsPair
    (hsegments z hz (endpoint s) hs).2.2.2.2
  have hnonneg (a : E) (curve : ℝ → E) (r : ℝ) :
      0 ≤ radialDistance package a curve r := by
    unfold radialDistance
    exact mul_nonneg package.time_pos.le (Real.sqrt_nonneg _)
  apply (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (hnonneg x endpoint s) (hnonneg z endpoint s))).mp
  rw [ENNReal.ofReal_add
      (hnonneg x endpoint 0) (hnonneg z endpoint 0),
    ENNReal.ofReal_add
      (hnonneg x endpoint s) (hnonneg z endpoint s)]
  have hendpointZero : endpoint 0 = y := by simp [endpoint]
  rw [show radialDistance package x endpoint 0 =
      radialDistance package x (fun _ => y) 0 by
        simp only [radialDistance,
          TotallyNormalCoordinateC2Package.initialStateCurve, hendpointZero],
    show radialDistance package z endpoint 0 =
      radialDistance package z (fun _ => y) 0 by
        simp only [radialDistance,
          TotallyNormalCoordinateC2Package.initialStateCurve, hendpointZero],
    show radialDistance package x endpoint s =
      radialDistance package x (fun _ => endpoint s) 0 by
        rfl,
    show radialDistance package z endpoint s =
      radialDistance package z (fun _ => endpoint s) 0 by
        rfl,
    ← hxy, ← hzy, ← hxs, ← hzs]
  calc
    Manifold.riemannianEDist I ((extChartAt I p).symm x) ((extChartAt I p).symm y) +
        Manifold.riemannianEDist I ((extChartAt I p).symm z) ((extChartAt I p).symm y) =
      Manifold.riemannianEDist I ((extChartAt I p).symm x) ((extChartAt I p).symm z) := by
        rw [Manifold.riemannianEDist_comm (x := (extChartAt I p).symm z)
          (y := (extChartAt I p).symm y)]
        exact htriangle.symm
    _ ≤ Manifold.riemannianEDist I
          ((extChartAt I p).symm x) ((extChartAt I p).symm (endpoint s)) +
        Manifold.riemannianEDist I
          ((extChartAt I p).symm (endpoint s)) ((extChartAt I p).symm z) :=
      Manifold.riemannianEDist_triangle
    _ = Manifold.riemannianEDist I
          ((extChartAt I p).symm x) ((extChartAt I p).symm (endpoint s)) +
        Manifold.riemannianEDist I
          ((extChartAt I p).symm z) ((extChartAt I p).symm (endpoint s)) := by
      congr 1
      exact Manifold.riemannianEDist_comm

lemma radialEnergy_pos_of_ne
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x y : E} (hx : x ∈ ball package.center package.pairRadius)
    (hy : y ∈ ball package.center package.pairRadius) (hne : x ≠ y) :
    0 < coordinateEnergy I M p (package.initialState x y) := by
  let initial := package.initialState x y
  have hinitialMem := package.initialState_mem_flowDomain hx hy
  have hposition : initial.1 ∈ (extChartAt I p).target :=
    package.flowPackage.stateDomain_fst_mem_chartTarget hinitialMem
  have hnonneg := coordinateEnergy_nonneg p hposition
  apply hnonneg.lt_of_ne
  intro hzero
  have hvelocity : initial.2 = 0 := by
    by_contra hvelocity
    apply (ne_of_gt (GeodesicODE.coordMetric_pos I M p hposition hvelocity))
    simpa only [coordinateEnergy] using hzero.symm
  have hinitial : initial = (x, 0) := by
    ext
    · exact package.initialState_fst hx hy
    · exact hvelocity
  change initial ∈ package.flowPackage.stateDomain at hinitialMem
  have hconstant := chartLocalFlow_zeroVelocity_jointFlow_eq I M p package.flowPackage
    (hinitial ▸ hinitialMem) (Ioo_subset_Icc_self package.time_mem)
  have hterminal := package.terminalPosition hx hy
  apply hne
  calc
    x = (package.flowPackage.jointFlow ((x, 0), package.time)).1 := by
      rw [hconstant]
    _ = y := by
      rw [← hinitial]
      exact hterminal

theorem local_triangleEquality_rigidity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RegularSpace M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p) :
    ∃ innerRadius : ℝ, 0 < innerRadius ∧
      ball package.center innerRadius ⊆ ball package.center package.pairRadius ∧
      ∀ x ∈ ball package.center innerRadius,
        ∀ y ∈ ball package.center innerRadius,
          ∀ z ∈ ball package.center innerRadius,
            x ≠ y → z ≠ y →
            Manifold.riemannianEDist I
                ((extChartAt I p).symm x) ((extChartAt I p).symm z) =
              Manifold.riemannianEDist I
                  ((extChartAt I p).symm x) ((extChartAt I p).symm y) +
                Manifold.riemannianEDist I
                  ((extChartAt I p).symm y) ((extChartAt I p).symm z) →
            (Real.sqrt (coordinateEnergy I M p (package.initialState x y)))⁻¹ •
                  (package.radialState x y package.time).2 +
                (Real.sqrt (coordinateEnergy I M p (package.initialState z y)))⁻¹ •
                  (package.radialState z y package.time).2 = 0 := by
  obtain ⟨innerRadius, hinnerPos, hinner, hsegments⟩ :=
    Submission.NormalNeighborhood.exists_uniformRadialSegmentPackage package
  refine ⟨innerRadius, hinnerPos, hinner, ?_⟩
  intro x hx y hy z hz hxy hzy htriangle
  have henergyXY := radialEnergy_pos_of_ne
    package.toTotallyNormalCoordinatePackage (hinner hx) (hinner hy) hxy
  have henergyZY := radialEnergy_pos_of_ne
    package.toTotallyNormalCoordinatePackage (hinner hz) (hinner hy) hzy
  exact local_triangle_gradient package (hinner hx) (hinner hy) (hinner hz)
    henergyXY henergyZY
      (local_triangle_isLocalMin package hinner hsegments hx hy hz htriangle)


lemma radialOrbit_reverse_initial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p)
    {x y : M} (hx : x ∈ package.neighborhood) (hy : y ∈ package.neighborhood)
    (hsource : GeodesicFlow.fiberScale I (-1)
        (package.radialOrbit x y
          package.coordinatePackage.toTotallyNormalCoordinatePackage.time) ∈
      package.endpointEquiv.source) :
    GeodesicFlow.fiberScale I (-1)
        (package.radialOrbit x y
          package.coordinatePackage.toTotallyNormalCoordinatePackage.time) =
      package.initialState y x := by
  let coordinatePackage := package.coordinatePackage.toTotallyNormalCoordinatePackage
  let ε := package.intrinsicFlowPackage.coordinatePackage.variation.ε
  let time := coordinatePackage.time
  let orbit := package.radialOrbit x y
  let shifted : ℝ → TangentBundle I M := orbit ∘ (· + time)
  let reversed : ℝ → TangentBundle I M :=
    GeodesicFlow.fiberScale I (-1) ∘ shifted ∘ (· * (-1))
  let left := time - ε
  have hεeq : coordinatePackage.flowPackage.variation.ε = ε := by
    simpa only [ε, coordinatePackage,
      TotallyNormalManifoldC2Package.intrinsicFlowPackage] using
      coordinatePackage.intrinsicFlowPackage_epsilon.symm
  have htimeEq : time = ε / 2 := by
    calc
      time = coordinatePackage.flowPackage.variation.ε / 2 := coordinatePackage.time_eq
      _ = ε / 2 := by rw [hεeq]
  have hε : 0 < ε := package.intrinsicFlowPackage.coordinatePackage.variation.ε_pos
  have htimePos : 0 < time := by rw [htimeEq]; linarith
  have hleft : left < 0 := by
    dsimp only [left]
    rw [htimeEq]
    linarith
  have htimeLt : time < ε := by
    rw [htimeEq]
    linarith
  have horbit : IsMIntegralCurveOn orbit (GeodesicODE.geodesicSpray I M)
      (Ioo (0 - ε) (0 + ε)) := by
    simpa only [orbit, ε] using package.radialOrbit_isMIntegralCurveOn hx hy
  have hshifted : IsMIntegralCurveOn shifted (GeodesicODE.geodesicSpray I M)
      {t | t + time ∈ Ioo (0 - ε) (0 + ε)} := by
    simpa only [shifted] using horbit.comp_add time
  have hreversed : IsMIntegralCurveOn reversed (GeodesicODE.geodesicSpray I M)
      {t | t * (-1) ∈ {u | u + time ∈ Ioo (0 - ε) (0 + ε)}} := by
    simpa only [reversed] using
      GeodesicFlow.orbit_timeRescale I M (-1) hshifted
  have hreversed' : IsMIntegralCurveOn reversed (GeodesicODE.geodesicSpray I M)
      (Ioo left ε) := by
    apply hreversed.mono
    intro t ht
    rcases ht with ⟨htl, htr⟩
    change t * (-1) + time ∈ Ioo (0 - ε) (0 + ε)
    simp only [mul_neg, mul_one]
    dsimp only [left] at htl
    constructor <;> linarith
  have hreversedZero : reversed 0 = GeodesicFlow.fiberScale I (-1) (orbit time) := by
    simp [reversed, shifted]
  have hsource' : reversed 0 ∈ package.endpointEquiv.source := by
    rw [hreversedZero]
    exact hsource
  have hflow : IsMIntegralCurveOn
      (package.intrinsicFlowPackage.flow (reversed 0))
      (GeodesicODE.geodesicSpray I M) (Ioo left ε) :=
    (package.intrinsicFlowPackage.flow_isMIntegralCurveOn
      (package.source_subset_stateDomain hsource')).mono (by
        intro t ht
        rcases ht with ⟨htl, htr⟩
        change t ∈ Ioo (0 - ε) (0 + ε)
        dsimp only [left] at htl
        constructor <;> linarith)
  have hflowZero : package.intrinsicFlowPackage.flow (reversed 0) 0 = reversed 0 :=
    package.intrinsicFlowPackage.flow_initial (package.source_subset_stateDomain hsource')
  have hagree := GeodesicFlow.localOrbit_unique I M
    (a := left) (b := ε) (t₀ := 0)
    ⟨hleft, hε⟩ hreversed' hflow hflowZero.symm
  have hzeroMem : (0 : ℝ) ∈ Ioo left ε := ⟨hleft, hε⟩
  have htimeMem : time ∈ Ioo left ε := by
    constructor
    · dsimp only [left]
      linarith
    · exact htimeLt
  have hreversedStart : (reversed 0).1 = y := by
    rw [hreversedZero]
    exact package.radialOrbit_end hx hy
  have hreversedEnd : (reversed time).1 = x := by
    change (GeodesicFlow.fiberScale I (-1) (orbit (time * (-1) + time))).1 = x
    simp only [mul_neg, mul_one, neg_add_cancel, orbit,
      GeodesicFlow.fiberScale]
    exact package.radialOrbit_start hx hy
  have hflowStart : (package.intrinsicFlowPackage.flow (reversed 0) 0).1 = y := by
    rw [← hagree hzeroMem]
    exact hreversedStart
  have hflowEnd : (package.intrinsicFlowPackage.flow (reversed 0) time).1 = x := by
    rw [← hagree htimeMem]
    exact hreversedEnd
  have hendpoints := package.endpointEquiv_eq_flowEndpoints hsource'
  rw [hflowStart, hflowEnd] at hendpoints
  have hinitial := package.initialState_unique hy hx hsource' hendpoints
  rw [hreversedZero] at hinitial
  exact hinitial

lemma coordinateState_mem_zeroTangentChartTarget
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} {coordinate : E × E}
    (hcoordinate : coordinate.1 ∈ (extChartAt I p).target) :
    coordinate ∈ (extChartAt I.tangent (zeroTangentState I p)).target :=
  coordinate_mem_zeroState_tangentTarget hcoordinate

theorem TotallyNormalManifoldC2Package.initialState_coordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p)
    {x y : M} (hx : x ∈ package.neighborhood) (hy : y ∈ package.neighborhood) :
    extChartAt I.tangent (zeroTangentState I p) (package.initialState x y) =
      package.coordinatePackage.toTotallyNormalCoordinatePackage.initialState
        (extChartAt I p x) (extChartAt I p y) := by
  let coordinatePackage := package.coordinatePackage.toTotallyNormalCoordinatePackage
  let coordinateInitial := coordinatePackage.initialState
    (extChartAt I p x) (extChartAt I p y)
  have hxBall : extChartAt I p x ∈
      ball coordinatePackage.center coordinatePackage.pairRadius := hx.2
  have hyBall : extChartAt I p y ∈
      ball coordinatePackage.center coordinatePackage.pairRadius := hy.2
  have hcoordinateSource : coordinateInitial ∈ coordinatePackage.endpointEquiv.source :=
    coordinatePackage.initialState_mem_source hxBall hyBall
  have hcoordinatePosition : coordinateInitial.1 ∈ (extChartAt I p).target :=
    coordinatePackage.flowPackage.stateDomain_fst_mem_chartTarget
      (coordinatePackage.source_subset_flowDomain hcoordinateSource)
  have hcoordinateTangent : coordinateInitial ∈
      (extChartAt I.tangent (zeroTangentState I p)).target :=
    coordinateState_mem_zeroTangentChartTarget hcoordinatePosition
  exact (extChartAt I.tangent (zeroTangentState I p)).right_inv hcoordinateTangent

noncomputable def reverseCoordinateState
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    (x y : E) : E × E :=
  GeodesicFlow.modelFiberScale (-1) (package.radialState x y package.time)

lemma exists_reverseSourceRadius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p) :
    ∃ radius : ℝ, 0 < radius ∧
      ball package.center radius ⊆ ball package.center package.pairRadius ∧
      ∀ x ∈ ball package.center radius, ∀ y ∈ ball package.center radius,
        reverseCoordinateState package x y ∈ package.endpointEquiv.source := by
  let initial : E × E → E × E := fun endpoints =>
    package.initialState endpoints.1 endpoints.2
  let terminal : E × E → E × E := fun endpoints =>
    package.flowPackage.jointFlow (initial endpoints, package.time)
  have hinitial : ContDiffAt ℝ 1 initial (package.center, package.center) := by
    convert package.endpointEquiv_symm_contDiffAt_center using 1
    funext endpoints
    simp only [initial, TotallyNormalCoordinatePackage.initialState, Prod.eta]
  have hcenterInitial : initial (package.center, package.center) =
      (package.center, 0) := package.initialState_center_center
  have hjoint : ContDiffAt ℝ 1 package.flowPackage.jointFlow
      ((package.center, 0), package.time) := by
    have hmem : ((package.center, 0), package.time) ∈
        package.flowPackage.stateDomain ×ˢ Ioo
          (0 - package.flowPackage.variation.ε)
          (0 + package.flowPackage.variation.ε) :=
      ⟨package.flowPackage.state₀_mem, package.time_mem⟩
    exact (package.flowPackage.jointFlow_contDiffOn _ hmem).contDiffAt
      ((package.flowPackage.stateDomain_open.prod isOpen_Ioo).mem_nhds hmem)
  have hterminal : ContinuousAt terminal (package.center, package.center) := by
    have hpair : ContDiffAt ℝ 1 (fun endpoints : E × E =>
        (initial endpoints, package.time)) (package.center, package.center) :=
      hinitial.prodMk contDiffAt_const
    have hjoint' : ContDiffAt ℝ 1 package.flowPackage.jointFlow
        (initial (package.center, package.center), package.time) := by
      rw [hcenterInitial]
      exact hjoint
    have hcomp := hjoint'.comp (package.center, package.center) hpair
    change ContinuousAt terminal (package.center, package.center)
    exact hcomp.continuousAt
  have hcenterTerminal : terminal (package.center, package.center) =
      (package.center, 0) := by
    dsimp only [terminal]
    rw [hcenterInitial]
    exact chartLocalFlow_zeroVelocity_jointFlow_eq I M p package.flowPackage
      package.flowPackage.state₀_mem (Ioo_subset_Icc_self package.time_mem)
  have hreverse : ContinuousAt
      (fun endpoints : E × E => GeodesicFlow.modelFiberScale (-1) (terminal endpoints))
      (package.center, package.center) :=
    (GeodesicFlow.modelFiberScale (-1)).continuous.continuousAt.comp hterminal
  have hcenterReverse : GeodesicFlow.modelFiberScale (-1)
      (terminal (package.center, package.center)) = (package.center, 0) := by
    rw [hcenterTerminal]
    simp
  have hsourceNhd : {endpoints | GeodesicFlow.modelFiberScale (-1)
      (terminal endpoints) ∈ package.endpointEquiv.source} ∈
      𝓝 (package.center, package.center) := by
    apply hreverse.preimage_mem_nhds
    rw [hcenterReverse]
    exact package.endpointEquiv.open_source.mem_nhds package.centerState_mem_source
  have hpairNhd : ball (package.center, package.center) package.pairRadius ∈
      𝓝 (package.center, package.center) :=
    ball_mem_nhds _ package.pairRadius_pos
  obtain ⟨radius, hradius, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hsourceNhd hpairNhd)
  refine ⟨radius, hradius, ?_, ?_⟩
  · intro x hx
    have hxx : (x, package.center) ∈ ball
        (package.center, package.center) radius := by
      rw [mem_ball, Prod.dist_eq, dist_self, max_lt_iff]
      exact ⟨by simpa only [mem_ball] using hx, hradius⟩
    have := (hball hxx).2
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at this
    exact this.1
  · intro x hx y hy
    have hxy : (x, y) ∈ ball (package.center, package.center) radius := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa only [mem_ball] using hx, by simpa only [mem_ball] using hy⟩
    have := (hball hxy).1
    change GeodesicFlow.modelFiberScale (-1)
      (package.flowPackage.jointFlow
        (package.initialState x y, package.time)) ∈ package.endpointEquiv.source at this
    exact this


lemma radialOrbit_coordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p)
    {x y : M} (hx : x ∈ package.neighborhood) (hy : y ∈ package.neighborhood)
    {time : ℝ} (htime : time ∈ Icc
      (0 - package.intrinsicFlowPackage.coordinatePackage.variation.ε)
      (0 + package.intrinsicFlowPackage.coordinatePackage.variation.ε)) :
    extChartAt I.tangent (zeroTangentState I p) (package.radialOrbit x y time) =
      package.coordinatePackage.toTotallyNormalCoordinatePackage.radialState
        (extChartAt I p x) (extChartAt I p y) time := by
  let lower := package.coordinatePackage.toTotallyNormalCoordinatePackage
  have horbit := package.intrinsicFlowPackage.flow_inCoordinates
    (package.initialState_mem_stateDomain hx hy) htime
  rw [package.initialState_coordinates hx hy] at horbit
  have hjoint : package.intrinsicFlowPackage.coordinatePackage.jointFlow =
      lower.flowPackage.jointFlow := lower.intrinsicFlowPackage_jointFlow
  rw [hjoint] at horbit
  exact horbit

lemma fiberScale_radialOrbit_coordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p)
    {x y : M} (hx : x ∈ package.neighborhood) (hy : y ∈ package.neighborhood)
    (scale : ℝ) {time : ℝ} (htime : time ∈ Icc
      (0 - package.intrinsicFlowPackage.coordinatePackage.variation.ε)
      (0 + package.intrinsicFlowPackage.coordinatePackage.variation.ε)) :
    extChartAt I.tangent (zeroTangentState I p)
        (GeodesicFlow.fiberScale I scale (package.radialOrbit x y time)) =
      GeodesicFlow.modelFiberScale scale
        (package.coordinatePackage.toTotallyNormalCoordinatePackage.radialState
          (extChartAt I p x) (extChartAt I p y) time) := by
  have horbit := radialOrbit_coordinates package hx hy htime
  have horbitSource : package.radialOrbit x y time ∈
      (extChartAt I.tangent (zeroTangentState I p)).source := by
    simpa only [TotallyNormalManifoldC2Package.radialOrbit] using
      package.intrinsicFlowPackage.flow_mem_chartSource
        (package.initialState_mem_stateDomain hx hy) htime
  have hcoordinateTarget :
      extChartAt I.tangent (zeroTangentState I p) (package.radialOrbit x y time) ∈
        (extChartAt I.tangent (zeroTangentState I p)).target :=
    (extChartAt I.tangent (zeroTangentState I p)).map_source horbitSource
  have hscale := GeodesicFlow.writtenInExtChartAt_fiberScale I scale
    (zeroTangentState I p) hcoordinateTarget
  change extChartAt I.tangent
      (GeodesicFlow.fiberScale I scale (zeroTangentState I p))
      (GeodesicFlow.fiberScale I scale
        ((extChartAt I.tangent (zeroTangentState I p)).symm
          (extChartAt I.tangent (zeroTangentState I p) (package.radialOrbit x y time)))) =
    GeodesicFlow.modelFiberScale scale
      (extChartAt I.tangent (zeroTangentState I p) (package.radialOrbit x y time)) at hscale
  rw [(extChartAt I.tangent (zeroTangentState I p)).left_inv horbitSource] at hscale
  have hzeroScale : GeodesicFlow.fiberScale I scale (zeroTangentState I p) =
      zeroTangentState I p := by
    change (⟨p, scale • (0 : TangentSpace I p)⟩ : TangentBundle I M) = ⟨p, 0⟩
    congr 1
    exact smul_zero scale
  rw [hzeroScale] at hscale
  exact hscale.trans (congrArg (GeodesicFlow.modelFiberScale scale) horbit)


theorem TotallyNormalManifoldC2Package.coordinateState_mem_endpointSource
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p)
    {coordinate : E × E}
    (hcoordinateTarget : coordinate ∈
      (extChartAt I.tangent (zeroTangentState I p)).target)
    (hcoordinateSource : coordinate ∈
      package.coordinatePackage.toTotallyNormalCoordinatePackage.endpointEquiv.source)
    (hendpointTarget :
      package.coordinatePackage.toTotallyNormalCoordinatePackage.endpointEquiv coordinate ∈
        (extChartAt I p).target ×ˢ (extChartAt I p).target) :
    (extChartAt I.tangent (zeroTangentState I p)).symm coordinate ∈
      package.endpointEquiv.source := by
  let lower := package.coordinatePackage.toTotallyNormalCoordinatePackage
  let tangentChart := extChartOpenPartialHomeomorph I.tangent (zeroTangentState I p)
  let baseChart := extChartOpenPartialHomeomorph I p
  rw [package.endpointEquiv_eq]
  change tangentChart.symm coordinate ∈
    ((tangentChart.trans lower.endpointEquiv).trans (baseChart.prod baseChart).symm).source
  rw [OpenPartialHomeomorph.trans_source]
  constructor
  · rw [OpenPartialHomeomorph.trans_source]
    constructor
    · exact tangentChart.map_target hcoordinateTarget
    · change tangentChart (tangentChart.symm coordinate) ∈
        lower.endpointEquiv.source
      rw [tangentChart.right_inv hcoordinateTarget]
      exact hcoordinateSource
  · change ((tangentChart.trans lower.endpointEquiv) (tangentChart.symm coordinate)) ∈
      (baseChart.prod baseChart).symm.source
    rw [OpenPartialHomeomorph.symm_source]
    change lower.endpointEquiv (tangentChart (tangentChart.symm coordinate)) ∈
      (extChartAt I p).target ×ˢ (extChartAt I p).target
    rw [tangentChart.right_inv hcoordinateTarget]
    exact hendpointTarget

lemma pairBall_subset_chartTarget
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x : E} (hx : x ∈ ball package.center package.pairRadius) :
    x ∈ (extChartAt I p).target := by
  have hterminal := package.terminalPosition hx hx
  rw [← hterminal]
  exact (package.radialState_mem_chart hx hx
    ⟨package.time, Ioo_subset_Icc_self package.time_mem⟩).1

lemma exists_stateMapSourceRadius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    (stateMap : E × E → E × E)
    (hstateMap : ContinuousAt stateMap (package.center, package.center))
    (hstateCenter : stateMap (package.center, package.center) = (package.center, 0)) :
    ∃ radius : ℝ, 0 < radius ∧
      ball package.center radius ⊆ ball package.center package.pairRadius ∧
      ∀ x ∈ ball package.center radius, ∀ y ∈ ball package.center radius,
        stateMap (x, y) ∈ package.endpointEquiv.source ∧
        package.endpointEquiv (stateMap (x, y)) ∈
          ball package.center package.pairRadius ×ˢ
            ball package.center package.pairRadius := by
  have hendpoint : ContinuousAt package.endpointEquiv (package.center, 0) :=
    ((package.endpointEquiv_contDiffOn (package.center, 0)
      package.centerState_mem_source).contDiffAt
        (package.endpointEquiv.open_source.mem_nhds package.centerState_mem_source)).continuousAt
  have hendpointState : ContinuousAt (package.endpointEquiv ∘ stateMap)
      (package.center, package.center) := by
    exact hendpoint.comp_of_eq hstateMap hstateCenter
  have hsourceNhd : {endpoints | stateMap endpoints ∈ package.endpointEquiv.source} ∈
      𝓝 (package.center, package.center) :=
    hstateMap.preimage_mem_nhds
      (package.endpointEquiv.open_source.mem_nhds (hstateCenter ▸ package.centerState_mem_source))
  have htargetNhd : {endpoints | package.endpointEquiv (stateMap endpoints) ∈
      ball package.center package.pairRadius ×ˢ
        ball package.center package.pairRadius} ∈
      𝓝 (package.center, package.center) := by
    apply hendpointState.preimage_mem_nhds
    have hcenterEndpoint : package.endpointEquiv (stateMap
        (package.center, package.center)) = (package.center, package.center) := by
      rw [hstateCenter, package.map_centerState]
    change ball package.center package.pairRadius ×ˢ
      ball package.center package.pairRadius ∈
        𝓝 (package.endpointEquiv (stateMap (package.center, package.center)))
    rw [hcenterEndpoint]
    exact (isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_self package.pairRadius_pos, mem_ball_self package.pairRadius_pos⟩
  have hpairNhd : ball (package.center, package.center) package.pairRadius ∈
      𝓝 (package.center, package.center) :=
    ball_mem_nhds _ package.pairRadius_pos
  obtain ⟨radius, hradius, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem hsourceNhd htargetNhd) hpairNhd)
  refine ⟨radius, hradius, ?_, ?_⟩
  · intro x hx
    have hxx : (x, package.center) ∈ ball
        (package.center, package.center) radius := by
      rw [mem_ball, Prod.dist_eq, dist_self, max_lt_iff]
      exact ⟨by simpa only [mem_ball] using hx, hradius⟩
    have := (hball hxx).2
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at this
    exact this.1
  · intro x hx y hy
    have hxy : (x, y) ∈ ball (package.center, package.center) radius := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa only [mem_ball] using hx, by simpa only [mem_ball] using hy⟩
    exact (hball hxy).1

lemma exists_scaledInitialSourceRadius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p) (scale : ℝ) :
    ∃ radius : ℝ, 0 < radius ∧
      ball package.center radius ⊆ ball package.center package.pairRadius ∧
      ∀ x ∈ ball package.center radius, ∀ y ∈ ball package.center radius,
        GeodesicFlow.modelFiberScale scale (package.initialState x y) ∈
            package.endpointEquiv.source ∧
          package.endpointEquiv
              (GeodesicFlow.modelFiberScale scale (package.initialState x y)) ∈
            ball package.center package.pairRadius ×ˢ
              ball package.center package.pairRadius := by
  let stateMap : E × E → E × E := fun endpoints =>
    GeodesicFlow.modelFiberScale scale
      (package.initialState endpoints.1 endpoints.2)
  have hinitialDiff : ContDiffAt ℝ 1 (fun endpoints : E × E =>
      package.initialState endpoints.1 endpoints.2)
      (package.center, package.center) := by
    simpa only [TotallyNormalCoordinatePackage.initialState] using
      package.endpointEquiv_symm_contDiffAt_center
  have hinitial : ContinuousAt (fun endpoints : E × E =>
      package.initialState endpoints.1 endpoints.2)
      (package.center, package.center) := hinitialDiff.continuousAt
  have hstateMap : ContinuousAt stateMap (package.center, package.center) :=
    (GeodesicFlow.modelFiberScale scale).continuous.continuousAt.comp hinitial
  have hstateCenter : stateMap (package.center, package.center) =
      (package.center, 0) := by
    simp only [stateMap, package.initialState_center_center,
      GeodesicFlow.modelFiberScale_apply, smul_zero]
  simpa only [stateMap] using
    exists_stateMapSourceRadius package stateMap hstateMap hstateCenter

lemma coordinatePoint_mem_neighborhood
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p)
    {x : E} (hx : x ∈ ball package.coordinatePackage.center
      package.coordinatePackage.pairRadius) :
    (extChartAt I p).symm x ∈ package.neighborhood := by
  let lower := package.coordinatePackage.toTotallyNormalCoordinatePackage
  have htarget := pairBall_subset_chartTarget lower hx
  constructor
  · rw [← extChartAt_source I p]
    exact (extChartAt I p).map_target htarget
  · change extChartAt I p ((extChartAt I p).symm x) ∈
      ball lower.center lower.pairRadius
    rw [(extChartAt I p).right_inv htarget]
    exact hx

lemma radialState_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x y : E} (hx : x ∈ ball package.center package.pairRadius)
    (hy : y ∈ ball package.center package.pairRadius) :
    package.radialState x y 0 = package.initialState x y := by
  rw [TotallyNormalCoordinatePackage.radialState,
    package.flowPackage.jointFlow_eq_flow]
  · exact package.flowPackage.flow_initial _ (package.initialState_mem_flowDomain hx hy)
  · exact ⟨package.initialState_mem_flowDomain hx hy,
      Ioo_subset_Icc_self (by
        constructor <;> linarith [package.flowPackage.variation.ε_pos])⟩

lemma radialOrbit_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p)
    {x y : M} (hx : x ∈ package.neighborhood) (hy : y ∈ package.neighborhood) :
    package.radialOrbit x y 0 = package.initialState x y := by
  exact package.intrinsicFlowPackage.flow_initial
    (package.initialState_mem_stateDomain hx hy)

lemma exists_scaledInitialManifoldSourceRadius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p) (scale : ℝ) :
    ∃ radius : ℝ, 0 < radius ∧
      ball package.coordinatePackage.center radius ⊆
        ball package.coordinatePackage.center package.coordinatePackage.pairRadius ∧
      ∀ x ∈ ball package.coordinatePackage.center radius,
        ∀ y ∈ ball package.coordinatePackage.center radius,
          GeodesicFlow.fiberScale I scale
              (package.initialState ((extChartAt I p).symm x) ((extChartAt I p).symm y)) ∈
            package.endpointEquiv.source := by
  let lower := package.coordinatePackage.toTotallyNormalCoordinatePackage
  obtain ⟨radius, hradius, hinner, hscaled⟩ :=
    exists_scaledInitialSourceRadius lower scale
  refine ⟨radius, hradius, hinner, ?_⟩
  intro x hx y hy
  have hxPair := hinner hx
  have hyPair := hinner hy
  have hX := coordinatePoint_mem_neighborhood package hxPair
  have hY := coordinatePoint_mem_neighborhood package hyPair
  let coordinate := GeodesicFlow.modelFiberScale scale (lower.initialState x y)
  have hcoordinateSource := (hscaled x hx y hy).1
  have hcoordinateEndpoints := (hscaled x hx y hy).2
  have hxTarget := pairBall_subset_chartTarget lower hxPair
  have hyTarget := pairBall_subset_chartTarget lower hyPair
  have hcoordinatePosition : coordinate.1 ∈ (extChartAt I p).target := by
    change (lower.initialState x y).1 ∈ (extChartAt I p).target
    rw [lower.initialState_fst hxPair hyPair]
    exact hxTarget
  have hcoordinateTarget := coordinateState_mem_zeroTangentChartTarget hcoordinatePosition
  have hendpointTarget : lower.endpointEquiv coordinate ∈
      (extChartAt I p).target ×ˢ (extChartAt I p).target :=
    ⟨pairBall_subset_chartTarget lower hcoordinateEndpoints.1,
      pairBall_subset_chartTarget lower hcoordinateEndpoints.2⟩
  have hinverseSource := package.coordinateState_mem_endpointSource
    hcoordinateTarget hcoordinateSource hendpointTarget
  have hzero : (0 : ℝ) ∈ Icc
      (0 - package.intrinsicFlowPackage.coordinatePackage.variation.ε)
      (0 + package.intrinsicFlowPackage.coordinatePackage.variation.ε) := by
    constructor <;>
      linarith [package.intrinsicFlowPackage.coordinatePackage.variation.ε_pos]
  have hscaledCoordinate := fiberScale_radialOrbit_coordinates package hX hY scale hzero
  rw [radialOrbit_zero package hX hY,
    (extChartAt I p).right_inv hxTarget,
    (extChartAt I p).right_inv hyTarget,
    radialState_zero lower hxPair hyPair] at hscaledCoordinate
  have hactualSource : GeodesicFlow.fiberScale I scale
      (package.initialState ((extChartAt I p).symm x) ((extChartAt I p).symm y)) ∈
      (extChartAt I.tangent (zeroTangentState I p)).source := by
    have hbase : (GeodesicFlow.fiberScale I scale
        (package.initialState ((extChartAt I p).symm x) ((extChartAt I p).symm y))).1 =
        (extChartAt I p).symm x := package.initialState_fst hX hY
    rw [extChartAt_source]
    apply (TangentBundle.mem_chart_source_iff _ _).2
    rw [hbase]
    simpa only [zeroTangentState, extChartAt_source] using
      (extChartAt I p).map_target hxTarget
  have hactualEq : GeodesicFlow.fiberScale I scale
      (package.initialState ((extChartAt I p).symm x) ((extChartAt I p).symm y)) =
      (extChartAt I.tangent (zeroTangentState I p)).symm coordinate := by
    apply (extChartAt I.tangent (zeroTangentState I p)).injOn hactualSource
      ((extChartAt I.tangent (zeroTangentState I p)).map_target hcoordinateTarget)
    rw [(extChartAt I.tangent (zeroTangentState I p)).right_inv hcoordinateTarget]
    exact hscaledCoordinate
  rw [hactualEq]
  exact hinverseSource


set_option maxHeartbeats 10000000 in
lemma eqOn_Icc_of_closed_midpoint
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {f g : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (ha : f a = g a) (hb : f b = g b)
    (hmid : ∀ {s t : ℝ}, s ∈ Icc a b → t ∈ Icc a b →
      f s = g s → f t = g t →
      f ((s + t) / 2) = g ((s + t) / 2)) :
    EqOn f g (Icc a b) := by
  let S : Set ℝ := Icc a b ∩ {t | f t = g t}
  have hSclosed : IsClosed S := by
    have hpair : ContinuousOn (fun t => (f t, g t)) (Icc a b) := hf.prodMk hg
    have hpreimage := hpair.preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
    have heq : (fun t => (f t, g t)) ⁻¹' diagonal M = {t | f t = g t} := by
      ext t
      simp only [mem_preimage, mem_diagonal_iff, mem_setOf_eq]
    simpa only [S, heq] using hpreimage
  have haS : a ∈ S := ⟨⟨le_rfl, hab⟩, ha⟩
  have hbS : b ∈ S := ⟨⟨hab, le_rfl⟩, hb⟩
  intro x hx
  let L : Set ℝ := S ∩ Iic x
  let R : Set ℝ := S ∩ Ici x
  have hLnonempty : L.Nonempty := ⟨a, haS, hx.1⟩
  have hRnonempty : R.Nonempty := ⟨b, hbS, hx.2⟩
  have hLbounded : BddAbove L := ⟨x, fun _ h => h.2⟩
  have hRbounded : BddBelow R := ⟨x, fun _ h => h.2⟩
  let left := sSup L
  let right := sInf R
  have hleftL : left ∈ L := by
    exact (hSclosed.inter isClosed_Iic).csSup_mem hLnonempty hLbounded
  have hrightR : right ∈ R := by
    exact (hSclosed.inter isClosed_Ici).csInf_mem hRnonempty hRbounded
  have hleftS : left ∈ S := hleftL.1
  have hrightS : right ∈ S := hrightR.1
  have hleftLe : left ≤ x := hleftL.2
  have hleRight : x ≤ right := hrightR.2
  by_cases heq : left = right
  · have hxleft : x = left := le_antisymm (heq ▸ hleRight) hleftLe
    exact hxleft ▸ hleftS.2
  have hlr : left < right := lt_of_le_of_ne (hleftLe.trans hleRight) heq
  let midpoint := (left + right) / 2
  have hmidIcc : midpoint ∈ Icc a b := by
    rcases hleftS.1 with ⟨hleftLower, hleftUpper⟩
    rcases hrightS.1 with ⟨hrightLower, hrightUpper⟩
    constructor <;> dsimp only [midpoint] <;> linarith
  have hmidS : midpoint ∈ S := ⟨hmidIcc,
    hmid hleftS.1 hrightS.1 hleftS.2 hrightS.2⟩
  by_cases hmidLe : midpoint ≤ x
  · have hmidL : midpoint ∈ L := ⟨hmidS, hmidLe⟩
    have hmidLeLeft := le_csSup hLbounded hmidL
    have hleftLtMid : left < midpoint := by
      dsimp only [midpoint]
      linarith
    exact False.elim ((not_lt_of_ge hmidLeLeft) hleftLtMid)
  · have hxLtMid : x < midpoint := lt_of_not_ge hmidLe
    have hmidR : midpoint ∈ R := ⟨hmidS, hxLtMid.le⟩
    have hrightLeMid := csInf_le hRbounded hmidR
    have hmidLtRight : midpoint < right := by
      dsimp only [midpoint]
      linarith
    exact False.elim ((not_lt_of_ge hrightLeMid) hmidLtRight)

theorem local_triangle_midpoint_rigidity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RegularSpace M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p) :
    ∃ innerRadius : ℝ, 0 < innerRadius ∧
      ball package.coordinatePackage.center innerRadius ⊆
        ball package.coordinatePackage.center package.coordinatePackage.pairRadius ∧
      ∀ x ∈ ball package.coordinatePackage.center innerRadius,
        ∀ y ∈ ball package.coordinatePackage.center innerRadius,
          ∀ z ∈ ball package.coordinatePackage.center innerRadius,
            x ≠ y → z ≠ y →
            Manifold.riemannianEDist I
                ((extChartAt I p).symm x) ((extChartAt I p).symm z) =
              Manifold.riemannianEDist I
                  ((extChartAt I p).symm x) ((extChartAt I p).symm y) +
                Manifold.riemannianEDist I
                  ((extChartAt I p).symm y) ((extChartAt I p).symm z) →
            Manifold.riemannianEDist I
                ((extChartAt I p).symm x) ((extChartAt I p).symm y) =
              Manifold.riemannianEDist I
                ((extChartAt I p).symm y) ((extChartAt I p).symm z) →
            (package.radialOrbit ((extChartAt I p).symm x) ((extChartAt I p).symm z)
                (package.coordinatePackage.toTotallyNormalCoordinatePackage.time / 2)).1 =
              (extChartAt I p).symm y := by
  let coordinatePackage := package.coordinatePackage
  let lower := coordinatePackage.toTotallyNormalCoordinatePackage
  obtain ⟨rigidityRadius, hrigidityRadius, hrigidityInner, hrigidity⟩ :=
    local_triangleEquality_rigidity coordinatePackage
  obtain ⟨segmentRadius, hsegmentRadius, hsegmentInner, hsegments⟩ :=
    exists_uniformRadialSegmentPackage coordinatePackage
  obtain ⟨scaledRadius, hscaledRadius, hscaledInner, hscaled⟩ :=
    exists_scaledInitialManifoldSourceRadius package 2
  let innerRadius := min rigidityRadius (min segmentRadius scaledRadius)
  refine ⟨innerRadius, lt_min hrigidityRadius (lt_min hsegmentRadius hscaledRadius), ?_, ?_⟩
  · intro u hu
    apply hrigidityInner
    exact mem_ball.mpr ((mem_ball.mp hu).trans_le (min_le_left _ _))
  intro x hx y hy z hz hxy hzy htriangle hequal
  have hxRigidity : x ∈ ball coordinatePackage.center rigidityRadius :=
    mem_ball.mpr ((mem_ball.mp hx).trans_le (min_le_left _ _))
  have hyRigidity : y ∈ ball coordinatePackage.center rigidityRadius :=
    mem_ball.mpr ((mem_ball.mp hy).trans_le (min_le_left _ _))
  have hzRigidity : z ∈ ball coordinatePackage.center rigidityRadius :=
    mem_ball.mpr ((mem_ball.mp hz).trans_le (min_le_left _ _))
  have hxSegment : x ∈ ball coordinatePackage.center segmentRadius :=
    mem_ball.mpr ((mem_ball.mp hx).trans_le
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hySegment : y ∈ ball coordinatePackage.center segmentRadius :=
    mem_ball.mpr ((mem_ball.mp hy).trans_le
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hzSegment : z ∈ ball coordinatePackage.center segmentRadius :=
    mem_ball.mpr ((mem_ball.mp hz).trans_le
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hxScaled : x ∈ ball coordinatePackage.center scaledRadius :=
    mem_ball.mpr ((mem_ball.mp hx).trans_le
      (min_le_right _ _ |>.trans (min_le_right _ _)))
  have hyScaled : y ∈ ball coordinatePackage.center scaledRadius :=
    mem_ball.mpr ((mem_ball.mp hy).trans_le
      (min_le_right _ _ |>.trans (min_le_right _ _)))
  have hxPair := hrigidityInner hxRigidity
  have hyPair := hrigidityInner hyRigidity
  have hzPair := hrigidityInner hzRigidity
  let X := (extChartAt I p).symm x
  let Y := (extChartAt I p).symm y
  let Z := (extChartAt I p).symm z
  have hX : X ∈ package.neighborhood := coordinatePoint_mem_neighborhood package hxPair
  have hY : Y ∈ package.neighborhood := coordinatePoint_mem_neighborhood package hyPair
  have hZ : Z ∈ package.neighborhood := coordinatePoint_mem_neighborhood package hzPair
  have hxTarget := pairBall_subset_chartTarget lower hxPair
  have hyTarget := pairBall_subset_chartTarget lower hyPair
  have hzTarget := pairBall_subset_chartTarget lower hzPair
  have hchartX : extChartAt I p X = x := (extChartAt I p).right_inv hxTarget
  have hchartY : extChartAt I p Y = y := (extChartAt I p).right_inv hyTarget
  have hchartZ : extChartAt I p Z = z := (extChartAt I p).right_inv hzTarget
  have hrigid := hrigidity x hxRigidity y hyRigidity z hzRigidity hxy hzy htriangle
  have hdistanceXY := riemannianEDist_eq_ofReal_radialDistance coordinatePackage
    (hsegmentInner hxSegment) (hsegmentInner hySegment)
    (hsegments x hxSegment y hySegment).2.2.2.2
  have hdistanceZY := riemannianEDist_eq_ofReal_radialDistance coordinatePackage
    (hsegmentInner hzSegment) (hsegmentInner hySegment)
    (hsegments z hzSegment y hySegment).2.2.2.2
  have hofReal : ENNReal.ofReal (radialDistance coordinatePackage x (fun _ => y) 0) =
      ENNReal.ofReal (radialDistance coordinatePackage z (fun _ => y) 0) := by
    rw [← hdistanceXY, ← hdistanceZY]
    exact hequal.trans Manifold.riemannianEDist_comm
  have hradialDistance : radialDistance coordinatePackage x (fun _ => y) 0 =
      radialDistance coordinatePackage z (fun _ => y) 0 :=
    (ENNReal.ofReal_eq_ofReal_iff
      (mul_nonneg lower.time_pos.le (Real.sqrt_nonneg _))
      (mul_nonneg lower.time_pos.le (Real.sqrt_nonneg _))).mp hofReal
  have hsqrt : Real.sqrt (coordinateEnergy I M p (coordinatePackage.initialState x y)) =
      Real.sqrt (coordinateEnergy I M p (coordinatePackage.initialState z y)) := by
    change coordinatePackage.time *
        Real.sqrt (coordinateEnergy I M p (coordinatePackage.initialState x y)) =
      coordinatePackage.time *
        Real.sqrt (coordinateEnergy I M p (coordinatePackage.initialState z y)) at hradialDistance
    exact mul_left_cancel₀ coordinatePackage.time_pos.ne' hradialDistance
  rw [hsqrt] at hrigid
  have hsqrtPos : 0 < Real.sqrt
      (coordinateEnergy I M p (coordinatePackage.initialState z y)) :=
    by
      simpa only [lower, coordinatePackage] using
        Real.sqrt_pos.2 (radialEnergy_pos_of_ne lower hzPair hyPair hzy)
  have hvelocitySum :
      (coordinatePackage.radialState x y coordinatePackage.time).2 +
        (coordinatePackage.radialState z y coordinatePackage.time).2 = 0 := by
    have hscaled := congrArg
      (fun velocity : E =>
        Real.sqrt (coordinateEnergy I M p (coordinatePackage.initialState z y)) • velocity)
      hrigid
    simpa only [smul_add, smul_zero, smul_smul,
      mul_inv_cancel₀ hsqrtPos.ne', one_smul] using hscaled
  let ε := package.intrinsicFlowPackage.coordinatePackage.variation.ε
  let T := coordinatePackage.time
  have hεPos : 0 < ε := package.intrinsicFlowPackage.coordinatePackage.variation.ε_pos
  have hεeq : lower.flowPackage.variation.ε = ε := by
    simpa only [ε, lower, coordinatePackage,
      TotallyNormalManifoldC2Package.intrinsicFlowPackage] using
      lower.intrinsicFlowPackage_epsilon.symm
  have hT : T = ε / 2 := by
    calc
      T = lower.flowPackage.variation.ε / 2 := lower.time_eq
      _ = ε / 2 := by rw [hεeq]
  have hTPos : 0 < T := by rw [hT]; linarith
  have hTMem : T ∈ Icc (0 - ε) (0 + ε) := by
    rw [hT]
    constructor <;> linarith
  have hterminalXY : (coordinatePackage.radialState x y T).1 = y := by
    simpa only [T, TotallyNormalCoordinatePackage.radialState] using
      coordinatePackage.terminalPosition hxPair hyPair
  have hterminalZY : (coordinatePackage.radialState z y T).1 = y := by
    simpa only [T, TotallyNormalCoordinatePackage.radialState] using
      coordinatePackage.terminalPosition hzPair hyPair
  have hmodelState :
      GeodesicFlow.modelFiberScale 2 (coordinatePackage.radialState x y T) =
        GeodesicFlow.modelFiberScale (-2) (coordinatePackage.radialState z y T) := by
    rw [GeodesicFlow.modelFiberScale_apply, GeodesicFlow.modelFiberScale_apply]
    apply Prod.ext
    · rw [hterminalXY, hterminalZY]
    · have hneg := eq_neg_of_add_eq_zero_left hvelocitySum
      rw [hneg]
      module
  let forward : ℝ → TangentBundle I M :=
    GeodesicFlow.fiberScale I 2 ∘ package.radialOrbit X Y ∘ (· * 2)
  let shiftedZY : ℝ → TangentBundle I M := package.radialOrbit Z Y ∘ (· + T)
  let rightCentered : ℝ → TangentBundle I M :=
    GeodesicFlow.fiberScale I (-2) ∘ shiftedZY ∘ (· * (-2))
  let rightAbs : ℝ → TangentBundle I M := rightCentered ∘ (· + (-T / 2))
  have hforwardIntegral : IsMIntegralCurveOn forward (GeodesicODE.geodesicSpray I M)
      (Ioo (-T) T) := by
    have hrescaled := GeodesicFlow.orbit_timeRescale I M 2
      (package.radialOrbit_isMIntegralCurveOn hX hY)
    apply hrescaled.mono
    intro t ht
    change t * 2 ∈ Ioo (0 - ε) (0 + ε)
    constructor <;> nlinarith [ht.1, ht.2, hT]
  have hrightIntegral : IsMIntegralCurveOn rightAbs (GeodesicODE.geodesicSpray I M)
      (Ioo 0 (2 * T)) := by
    have hshifted := (package.radialOrbit_isMIntegralCurveOn hZ hY).comp_add T
    have hrescaled := GeodesicFlow.orbit_timeRescale I M (-2) hshifted
    have habsolute := hrescaled.comp_add (-T / 2)
    have hmono : Ioo 0 (2 * T) ⊆
        {t | t + -T / 2 ∈
          {u | u * -2 ∈ {v | v + T ∈ Ioo (0 - ε) (0 + ε)}}} := by
      intro t ht
      change (t + -T / 2) * -2 + T ∈ Ioo (0 - ε) (0 + ε)
      constructor <;> nlinarith [ht.1, ht.2, hT]
    simpa only [rightAbs, rightCentered, shiftedZY] using
      habsolute.mono hmono
  have hforwardMidCoordinate :=
    fiberScale_radialOrbit_coordinates package hX hY 2 hTMem
  have hrightMidCoordinate :=
    fiberScale_radialOrbit_coordinates package hZ hY (-2) hTMem
  have hforwardMidSource : forward (T / 2) ∈
      (extChartAt I.tangent (zeroTangentState I p)).source := by
    rw [extChartAt_source]
    apply (TangentBundle.mem_chart_source_iff _ _).2
    change (package.radialOrbit X Y ((T / 2) * 2)).1 ∈ (chartAt H p).source
    rw [show T / 2 * 2 = T by ring, package.radialOrbit_end hX hY]
    exact hY.1
  have hrightMidSource : rightAbs (T / 2) ∈
      (extChartAt I.tangent (zeroTangentState I p)).source := by
    rw [extChartAt_source]
    apply (TangentBundle.mem_chart_source_iff _ _).2
    change (package.radialOrbit Z Y (((T / 2 + (-T / 2)) * -2) + T)).1 ∈
      (chartAt H p).source
    rw [show (T / 2 + (-T / 2)) * -2 + T = T by ring,
      package.radialOrbit_end hZ hY]
    exact hY.1
  have hmidState : forward (T / 2) = rightAbs (T / 2) := by
    apply (extChartAt I.tangent (zeroTangentState I p)).injOn
      hforwardMidSource hrightMidSource
    change extChartAt I.tangent (zeroTangentState I p)
        (GeodesicFlow.fiberScale I 2 (package.radialOrbit X Y ((T / 2) * 2))) =
      extChartAt I.tangent (zeroTangentState I p)
        (GeodesicFlow.fiberScale I (-2)
          (package.radialOrbit Z Y (((T / 2 + (-T / 2)) * -2) + T)))
    rw [show T / 2 * 2 = T by ring,
      show (T / 2 + (-T / 2)) * -2 + T = T by ring,
      hforwardMidCoordinate, hrightMidCoordinate, hchartX, hchartY, hchartZ]
    exact hmodelState
  have hagreeForwardRight := GeodesicFlow.localOrbit_unique I M
    (a := 0) (b := T) (t₀ := T / 2)
    (by constructor <;> linarith)
    (hforwardIntegral.mono (by
      intro t ht
      exact ⟨(neg_lt_zero.mpr hTPos).trans ht.1, ht.2⟩))
    (hrightIntegral.mono (by
      intro t ht
      exact ⟨ht.1, by nlinarith [ht.2, hTPos]⟩)) hmidState
  let scaledInitial := GeodesicFlow.fiberScale I 2 (package.initialState X Y)
  have hscaledSource : scaledInitial ∈ package.endpointEquiv.source := by
    exact hscaled x hxScaled y hyScaled
  let candidate : ℝ → TangentBundle I M := package.intrinsicFlowPackage.flow scaledInitial
  have hcandidateIntegral : IsMIntegralCurveOn candidate
      (GeodesicODE.geodesicSpray I M) (Ioo (0 - ε) (0 + ε)) :=
    package.intrinsicFlowPackage.flow_isMIntegralCurveOn
      (package.source_subset_stateDomain hscaledSource)
  have hforwardZero : forward 0 = scaledInitial := by
    simp only [forward, Function.comp_apply, zero_mul, scaledInitial,
      radialOrbit_zero package hX hY]
  have hagreeForwardCandidate := GeodesicFlow.localOrbit_unique I M
    (a := -T) (b := T) (t₀ := 0)
    (by constructor <;> linarith)
    hforwardIntegral
    (hcandidateIntegral.mono (by
      intro t ht
      constructor <;> nlinarith [ht.1, ht.2, hT, hεPos]))
    (hforwardZero.trans
      (package.intrinsicFlowPackage.flow_initial
        (package.source_subset_stateDomain hscaledSource)).symm)
  have hagreeCandidateRight : Set.EqOn candidate rightAbs (Ioo 0 T) := by
    intro t ht
    rw [← hagreeForwardRight ht]
    exact (hagreeForwardCandidate
      ⟨(neg_lt_zero.mpr hTPos).trans ht.1, ht.2⟩).symm
  letI : T2Space (TangentBundle I M) :=
    GeodesicFlow.totalSpace_t2Space (fun x : M => TangentSpace I x)
  have hcandidateAtT : candidate T = rightAbs T := by
    have hcandidateContinuous : ContinuousAt candidate T :=
      (hcandidateIntegral.isMIntegralCurveAt
        (Ioo_mem_nhds (by rw [hT]; linarith) (by rw [hT]; linarith))).continuousAt
    have hrightContinuous : ContinuousAt rightAbs T :=
      (hrightIntegral.isMIntegralCurveAt
        (Ioo_mem_nhds hTPos (by linarith))).continuousAt
    exact tendsto_nhds_unique' (nhdsLT_neBot T)
      ((hcandidateContinuous.mono_left inf_le_left).congr'
        (hagreeCandidateRight.eventuallyEq_of_mem (Ioo_mem_nhdsLT hTPos)))
      (hrightContinuous.mono_left inf_le_left)
  have hrightEnd : (rightAbs T).1 = Z := by
    change (GeodesicFlow.fiberScale I (-2)
      (package.radialOrbit Z Y (((T + (-T / 2)) * -2) + T))).1 = Z
    rw [show (T + (-T / 2)) * -2 + T = 0 by ring]
    exact package.radialOrbit_start hZ hY
  have hcandidateStart : (candidate 0).1 = X := by
    change (package.intrinsicFlowPackage.flow scaledInitial 0).1 = X
    rw [package.intrinsicFlowPackage.flow_initial
      (package.source_subset_stateDomain hscaledSource)]
    simpa only [scaledInitial, GeodesicFlow.fiberScale] using
      package.initialState_fst hX hY
  have hcandidateEnd : (candidate T).1 = Z := by
    rw [hcandidateAtT]
    exact hrightEnd
  have hendpoints := package.endpointEquiv_eq_flowEndpoints hscaledSource
  change package.endpointEquiv scaledInitial = ((candidate 0).1, (candidate T).1) at hendpoints
  rw [hcandidateStart, hcandidateEnd] at hendpoints
  have hinitial : scaledInitial = package.initialState X Z :=
    package.initialState_unique hX hZ hscaledSource hendpoints
  have hmidMem : T / 2 ∈ Ioo (-T) T := by
    constructor <;> linarith
  have hforwardMidBase : (forward (T / 2)).1 = Y := by
    change (GeodesicFlow.fiberScale I 2
      (package.radialOrbit X Y ((T / 2) * 2))).1 = Y
    rw [show T / 2 * 2 = T by ring]
    exact package.radialOrbit_end hX hY
  change (package.radialOrbit X Z (T / 2)).1 = Y
  rw [TotallyNormalManifoldC2Package.radialOrbit, ← hinitial]
  change (candidate (T / 2)).1 = Y
  rw [← hagreeForwardCandidate hmidMem]
  exact hforwardMidBase

lemma radialSquaredDistance_strictConvex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x y : E} (_hx : x ∈ ball package.center package.pairRadius)
    (_hy : y ∈ ball package.center package.pairRadius)
    (henergy : 0 < coordinateEnergy I M p (package.initialState x y)) :
    StrictConvexOn ℝ (Icc 0 package.time) (fun t =>
      (Real.sqrt (coordinateEnergy I M p (package.initialState x y))) ^ 2 * t ^ 2) := by
  let speed := Real.sqrt (coordinateEnergy I M p (package.initialState x y))
  let squaredDistance : ℝ → ℝ := fun t => speed ^ 2 * t ^ 2
  have hspeed : 0 < speed := Real.sqrt_pos.2 henergy
  have hfirst (t : ℝ) : HasDerivAt squaredDistance (2 * speed ^ 2 * t) t := by
    dsimp only [squaredDistance]
    simpa [squaredDistance, id_eq, mul_assoc, mul_comm, mul_left_comm] using
      ((hasDerivAt_id t).pow 2).const_mul (speed ^ 2)
  have hfirstEq : deriv squaredDistance = fun t => (2 * speed ^ 2) * t := by
    funext t
    exact (hfirst t).deriv
  have hsecond (t : ℝ) : HasDerivAt (fun t => (2 * speed ^ 2) * t)
      (2 * speed ^ 2) t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (2 * speed ^ 2)
  change StrictConvexOn ℝ (Icc 0 package.time) squaredDistance
  apply strictConvexOn_of_deriv2_pos' (convex_Icc _ _)
  · fun_prop
  · intro t _
    rw [Function.iterate_succ_apply, hfirstEq, Function.iterate_one, (hsecond t).deriv]
    positivity

theorem stronglyConvex_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RegularSpace M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalCoordinateC2Package I M p) :
    ∃ innerRadius : ℝ, 0 < innerRadius ∧
      ball package.center innerRadius ⊆ ball package.center package.pairRadius ∧
      ∀ x ∈ ball package.center innerRadius,
        ∀ y ∈ ball package.center innerRadius,
          CMDiff[Icc 0 package.time] 1
              (package.toTotallyNormalCoordinatePackage.radialPathBetween x y) ∧
          package.toTotallyNormalCoordinatePackage.radialPathBetween x y 0 =
              (extChartAt I p).symm x ∧
          package.toTotallyNormalCoordinatePackage.radialPathBetween x y package.time =
              (extChartAt I p).symm y ∧
          (∀ t ∈ Icc 0 package.time,
            package.toTotallyNormalCoordinatePackage.radialPathBetween x y t ∈
              package.toTotallyNormalCoordinatePackage.coordinateBall) ∧
          Manifold.pathELength I
              (package.toTotallyNormalCoordinatePackage.radialPathBetween x y)
              0 package.time =
            Manifold.riemannianEDist I
              ((extChartAt I p).symm x) ((extChartAt I p).symm y) ∧
          ∀ s ∈ Icc 0 package.time, ∀ t ∈ Icc 0 package.time,
            Manifold.riemannianEDist I
                (package.toTotallyNormalCoordinatePackage.radialPathBetween x y s)
                (package.toTotallyNormalCoordinatePackage.radialPathBetween x y t) =
              ENNReal.ofReal (|t - s| * Real.sqrt
                (coordinateEnergy I M p
                  (package.toTotallyNormalCoordinatePackage.initialState x y))) := by
  let lower := package.toTotallyNormalCoordinatePackage
  obtain ⟨innerRadius, hinnerPos, hinner, hsegments⟩ :=
    Submission.NormalNeighborhood.exists_uniformRadialSegmentPackage package
  refine ⟨innerRadius, hinnerPos, hinner, ?_⟩
  intro x hx y hy
  obtain ⟨hsmooth, hstart, hend, hcontained, hlength⟩ := hsegments x hx y hy
  have hglobal : Manifold.pathELength I (lower.radialPathBetween x y) 0 lower.time =
      Manifold.riemannianEDist I
        (lower.radialPathBetween x y 0) (lower.radialPathBetween x y lower.time) := by
    rw [hstart, hend]
    exact hlength
  exact ⟨hsmooth, hstart, hend, hcontained, hlength, fun s hs t ht =>
    lower.radialPathBetween_riemannianEDist_eq (hinner hx) (hinner hy)
      hglobal hs ht⟩

theorem projectedOrbit_isGeodesic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {p : M} (package : TotallyNormalCoordinatePackage I M p)
    {x y : E} (hx : x ∈ ball package.center package.pairRadius)
    (hy : y ∈ ball package.center package.pairRadius)
    (hglobal : Manifold.pathELength I (package.radialPathBetween x y) 0 package.time =
      Manifold.riemannianEDist I
        (package.radialPathBetween x y 0)
        (package.radialPathBetween x y package.time)) :
    ∃ c : NNReal, ∀ t₀ ∈ Ioo 0 package.time, ∃ δ > (0 : ℝ),
      ∀ s t : ℝ,
        s ∈ Ioo (max 0 (t₀ - δ)) (min package.time (t₀ + δ)) →
        t ∈ Ioo (max 0 (t₀ - δ)) (min package.time (t₀ + δ)) →
        edist (package.radialPathBetween x y s) (package.radialPathBetween x y t) =
          (c : ENNReal) * ENNReal.ofReal |t - s| := by
  let speed : NNReal := ⟨Real.sqrt
    (coordinateEnergy I M p (package.initialState x y)), Real.sqrt_nonneg _⟩
  refine ⟨speed, ?_⟩
  intro t₀ _
  refine ⟨1, zero_lt_one, ?_⟩
  intro s t hs ht
  have hsIcc : s ∈ Icc 0 package.time := by
    constructor
    · exact (le_max_left _ _).trans hs.1.le
    · exact hs.2.le.trans (min_le_left _ _)
  have htIcc : t ∈ Icc 0 package.time := by
    constructor
    · exact (le_max_left _ _).trans ht.1.le
    · exact ht.2.le.trans (min_le_left _ _)
  rw [IsRiemannianManifold.out (I := I)
    (package.radialPathBetween x y s) (package.radialPathBetween x y t)]
  rw [package.radialPathBetween_riemannianEDist_eq hx hy hglobal hsIcc htIcc]
  rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.coe_nnreal_eq]
  change ENNReal.ofReal |t - s| * ENNReal.ofReal
      (Real.sqrt (coordinateEnergy I M p (package.initialState x y))) =
    ENNReal.ofReal (Real.sqrt
      (coordinateEnergy I M p (package.initialState x y))) * ENNReal.ofReal |t - s|
  exact mul_comm _ _

set_option maxHeartbeats 4000000 in
lemma exists_uniformRadialSubsegmentSourceRadius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p) :
    ∃ radius : ℝ, 0 < radius ∧
      ball package.coordinatePackage.center radius ⊆
        ball package.coordinatePackage.center package.coordinatePackage.pairRadius ∧
      ∀ x ∈ ball package.coordinatePackage.center radius,
        ∀ y ∈ ball package.coordinatePackage.center radius,
          ∀ s ∈ Icc 0 package.coordinatePackage.time,
            ∀ t ∈ Icc 0 package.coordinatePackage.time,
              GeodesicFlow.fiberScale I
                  ((t - s) / package.coordinatePackage.time)
                  (package.radialOrbit ((extChartAt I p).symm x)
                    ((extChartAt I p).symm y) s) ∈
                package.endpointEquiv.source := by
  let lower := package.coordinatePackage.toTotallyNormalCoordinatePackage
  let centerPair : E × E := (lower.center, lower.center)
  let timeSquare : Set (ℝ × ℝ) := Icc 0 lower.time ×ˢ Icc 0 lower.time
  let stateAt : ((E × E) × (ℝ × ℝ)) → E × E := fun data =>
    lower.radialState data.1.1 data.1.2 data.2.1
  let scale : ((E × E) × (ℝ × ℝ)) → ℝ := fun data =>
    (data.2.2 - data.2.1) / lower.time
  let subsegmentState : ((E × E) × (ℝ × ℝ)) → E × E := fun data =>
    GeodesicFlow.modelFiberScale (scale data) (stateAt data)
  have htimeInterior {u : ℝ} (hu : u ∈ Icc 0 lower.time) :
      u ∈ Ioo (0 - lower.flowPackage.variation.ε)
        (0 + lower.flowPackage.variation.ε) := by
    constructor
    · linarith [hu.1, lower.flowPackage.variation.ε_pos]
    · exact hu.2.trans_lt lower.time_mem.2
  have hinitial : ContinuousAt (fun endpoints : E × E =>
      lower.initialState endpoints.1 endpoints.2) centerPair := by
    simpa only [centerPair, TotallyNormalCoordinatePackage.initialState, Prod.eta] using
      lower.endpointEquiv_symm_contDiffAt_center.continuousAt
  have hsubsegmentContinuous : ∀ times ∈ timeSquare,
      ContinuousAt subsegmentState (centerPair, times) := by
    intro times htimes
    have hjoint : ContinuousAt lower.flowPackage.jointFlow
        ((lower.center, 0), times.1) := by
      have hmem : ((lower.center, 0), times.1) ∈
          lower.flowPackage.stateDomain ×ˢ Ioo
            (0 - lower.flowPackage.variation.ε)
            (0 + lower.flowPackage.variation.ε) :=
        ⟨lower.flowPackage.state₀_mem, htimeInterior htimes.1⟩
      exact ((lower.flowPackage.jointFlow_contDiffOn _ hmem).contDiffAt
        ((lower.flowPackage.stateDomain_open.prod isOpen_Ioo).mem_nhds hmem)).continuousAt
    have hinput : ContinuousAt (fun data : (E × E) × (ℝ × ℝ) =>
        (lower.initialState data.1.1 data.1.2, data.2.1))
        (centerPair, times) := by
      have hinitialComp : ContinuousAt (fun data : (E × E) × (ℝ × ℝ) =>
          lower.initialState data.1.1 data.1.2) (centerPair, times) := by
        change ContinuousAt ((fun endpoints : E × E =>
          lower.initialState endpoints.1 endpoints.2) ∘
            fun data : (E × E) × (ℝ × ℝ) => data.1) (centerPair, times)
        exact hinitial.comp_of_eq
          (f := fun data : (E × E) × (ℝ × ℝ) => data.1)
          continuousAt_fst rfl
      exact hinitialComp.prodMk continuousAt_snd.fst
    have hcenterInitial : lower.initialState lower.center lower.center =
        (lower.center, 0) := lower.initialState_center_center
    have hstate : ContinuousAt stateAt (centerPair, times) := by
      change ContinuousAt (fun data : (E × E) × (ℝ × ℝ) =>
        lower.flowPackage.jointFlow
          (lower.initialState data.1.1 data.1.2, data.2.1)) (centerPair, times)
      have hjoint' : ContinuousAt lower.flowPackage.jointFlow
          (lower.initialState lower.center lower.center, times.1) := by
        rw [hcenterInitial]
        exact hjoint
      change ContinuousAt (lower.flowPackage.jointFlow ∘
        fun data : (E × E) × (ℝ × ℝ) =>
          (lower.initialState data.1.1 data.1.2, data.2.1)) (centerPair, times)
      exact hjoint'.comp_of_eq
        (f := fun data : (E × E) × (ℝ × ℝ) =>
          (lower.initialState data.1.1 data.1.2, data.2.1))
        hinput rfl
    have hscale : ContinuousAt scale (centerPair, times) := by
      fun_prop
    change ContinuousAt (fun data : (E × E) × (ℝ × ℝ) =>
      ((stateAt data).1, scale data • (stateAt data).2)) (centerPair, times)
    exact hstate.fst.prodMk (hscale.smul hstate.snd)
  have hsubsegmentCenter : ∀ times ∈ timeSquare,
      subsegmentState (centerPair, times) = (lower.center, 0) := by
    intro times htimes
    have hzero := chartLocalFlow_zeroVelocity_jointFlow_eq I M p lower.flowPackage
      lower.flowPackage.state₀_mem (Ioo_subset_Icc_self (htimeInterior htimes.1))
    simp only [subsegmentState, stateAt, centerPair, lower.initialState_center_center,
      TotallyNormalCoordinatePackage.radialState, hzero,
      GeodesicFlow.modelFiberScale_apply, smul_zero]
  have hpreimage : subsegmentState ⁻¹' lower.endpointEquiv.source ∈
      𝓝ˢ ({centerPair} ×ˢ timeSquare) := by
    rw [mem_nhdsSet_iff_forall]
    rintro ⟨endpoints, times⟩ ⟨hcenter, htimes⟩
    simp only [mem_singleton_iff] at hcenter
    subst endpoints
    apply (hsubsegmentContinuous times htimes).preimage_mem_nhds
    rw [hsubsegmentCenter times htimes]
    exact lower.endpointEquiv.open_source.mem_nhds lower.centerState_mem_source
  have htimeCompact : IsCompact timeSquare := isCompact_Icc.prod isCompact_Icc
  rw [isCompact_singleton.nhdsSet_prod_eq htimeCompact] at hpreimage
  rcases Filter.mem_prod_iff.mp hpreimage with
    ⟨endpointSet, hendpointSet, timeSet, htimeSet, hproduct⟩
  have hendpointNhd : endpointSet ∈ 𝓝 centerPair := by
    simpa only [nhdsSet_singleton] using hendpointSet
  obtain ⟨radius, hradius, hball⟩ := Metric.mem_nhds_iff.mp hendpointNhd
  let finalRadius := min radius lower.pairRadius
  have hfinalRadius : 0 < finalRadius := lt_min hradius lower.pairRadius_pos
  refine ⟨finalRadius, hfinalRadius, ?_, ?_⟩
  · intro x hx
    rw [mem_ball] at hx ⊢
    exact hx.trans_le (min_le_right _ _)
  intro x hx y hy s hs t ht
  have hxRadius : x ∈ ball lower.center radius := by
    rw [mem_ball] at hx ⊢
    exact hx.trans_le (min_le_left _ _)
  have hyRadius : y ∈ ball lower.center radius := by
    rw [mem_ball] at hy ⊢
    exact hy.trans_le (min_le_left _ _)
  have hxyBall : (x, y) ∈ ball centerPair radius := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa only [centerPair, mem_ball] using hxRadius,
      by simpa only [centerPair, mem_ball] using hyRadius⟩
  have htimesMem : (s, t) ∈ timeSquare := ⟨hs, ht⟩
  have htimeSetMem : (s, t) ∈ timeSet :=
    mem_of_mem_nhds ((mem_nhdsSet_iff_forall.mp htimeSet) (s, t) htimesMem)
  have hcoordinateSource : subsegmentState ((x, y), (s, t)) ∈
      lower.endpointEquiv.source := hproduct ⟨hball hxyBall, htimeSetMem⟩
  have hxPair : x ∈ ball lower.center lower.pairRadius := by
    rw [mem_ball] at hx ⊢
    exact hx.trans_le (min_le_right _ _)
  have hyPair : y ∈ ball lower.center lower.pairRadius := by
    rw [mem_ball] at hy ⊢
    exact hy.trans_le (min_le_right _ _)
  let X := (extChartAt I p).symm x
  let Y := (extChartAt I p).symm y
  have hX := coordinatePoint_mem_neighborhood package hxPair
  have hY := coordinatePoint_mem_neighborhood package hyPair
  let ratio := (t - s) / lower.time
  let coordinate := GeodesicFlow.modelFiberScale ratio (lower.radialState x y s)
  have hcoordinateEq : subsegmentState ((x, y), (s, t)) = coordinate := rfl
  rw [hcoordinateEq] at hcoordinateSource
  have hsInterior := htimeInterior hs
  have hsClosed : s ∈ Icc
      (0 - package.intrinsicFlowPackage.coordinatePackage.variation.ε)
      (0 + package.intrinsicFlowPackage.coordinatePackage.variation.ε) := by
    change s ∈ Icc (0 - lower.intrinsicFlowPackage.coordinatePackage.variation.ε)
      (0 + lower.intrinsicFlowPackage.coordinatePackage.variation.ε)
    rw [lower.intrinsicFlowPackage_epsilon]
    exact Ioo_subset_Icc_self hsInterior
  have hposition : coordinate.1 ∈ (extChartAt I p).target := by
    change (lower.radialState x y s).1 ∈ (extChartAt I p).target
    exact (lower.radialState_mem_chart hxPair hyPair
      ⟨s, Ioo_subset_Icc_self hsInterior⟩).1
  have hcoordinateTarget := coordinateState_mem_zeroTangentChartTarget hposition
  have hendpointTarget : lower.endpointEquiv coordinate ∈
      (extChartAt I p).target ×ˢ (extChartAt I p).target := by
    rw [lower.endpointEquiv_apply]
    change coordinate.1 ∈ (extChartAt I p).target ∧
      (lower.flowPackage.jointFlow (coordinate, lower.flowPackage.variation.ε / 2)).1 ∈
        (extChartAt I p).target
    refine ⟨hposition, ?_⟩
    rw [lower.flowPackage.jointFlow_eq_selected]
    exact (lower.flowPackage.selected_mem_chart coordinate
      (lower.source_subset_flowDomain hcoordinateSource) _).1
  have hinverseSource := package.coordinateState_mem_endpointSource
    hcoordinateTarget hcoordinateSource hendpointTarget
  have hscaledCoordinate := fiberScale_radialOrbit_coordinates package hX hY ratio hsClosed
  have hactualSource : GeodesicFlow.fiberScale I ratio
      (package.radialOrbit X Y s) ∈
      (extChartAt I.tangent (zeroTangentState I p)).source := by
    have horbitSource := package.intrinsicFlowPackage.flow_mem_chartSource
      (package.initialState_mem_stateDomain hX hY) hsClosed
    have hbaseSource : (package.radialOrbit X Y s).1 ∈ (chartAt H p).source :=
      (TangentBundle.mem_chart_source_iff _ _).1 (by
        simpa only [TotallyNormalManifoldC2Package.radialOrbit, extChartAt_source] using
          horbitSource)
    rw [extChartAt_source]
    apply (TangentBundle.mem_chart_source_iff _ _).2
    change (package.radialOrbit X Y s).1 ∈ (chartAt H p).source
    exact hbaseSource
  have hactualEq : GeodesicFlow.fiberScale I ratio
      (package.radialOrbit X Y s) =
      (extChartAt I.tangent (zeroTangentState I p)).symm coordinate := by
    apply (extChartAt I.tangent (zeroTangentState I p)).injOn hactualSource
      ((extChartAt I.tangent (zeroTangentState I p)).map_target hcoordinateTarget)
    rw [(extChartAt I.tangent (zeroTangentState I p)).right_inv hcoordinateTarget]
    have hxTarget := pairBall_subset_chartTarget lower hxPair
    have hyTarget := pairBall_subset_chartTarget lower hyPair
    rw [(extChartAt I p).right_inv hxTarget,
      (extChartAt I p).right_inv hyTarget] at hscaledCoordinate
    exact hscaledCoordinate
  change GeodesicFlow.fiberScale I ratio (package.radialOrbit X Y s) ∈
    package.endpointEquiv.source
  rw [hactualEq]
  exact hinverseSource

lemma radialOrbit_fst_eq_radialPathBetween
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p)
    {x y : M} (hx : x ∈ package.neighborhood) (hy : y ∈ package.neighborhood)
    {time : ℝ} (htime : time ∈ Icc
      (0 - package.intrinsicFlowPackage.coordinatePackage.variation.ε)
      (0 + package.intrinsicFlowPackage.coordinatePackage.variation.ε)) :
    (package.radialOrbit x y time).1 =
      package.coordinatePackage.toTotallyNormalCoordinatePackage.radialPathBetween
        (extChartAt I p x) (extChartAt I p y) time := by
  let lower := package.coordinatePackage.toTotallyNormalCoordinatePackage
  have hcoordinate := congrArg Prod.fst (radialOrbit_coordinates package hx hy htime)
  have hcoordinate' : extChartAt I p (package.radialOrbit x y time).1 =
      (lower.radialState (extChartAt I p x) (extChartAt I p y) time).1 := by
    simpa only [GeodesicODE.extChartAt_tangent_apply, zeroTangentState, lower] using
      hcoordinate
  have htangentSource := package.intrinsicFlowPackage.flow_mem_chartSource
    (package.initialState_mem_stateDomain hx hy) htime
  have hbaseSource : (package.radialOrbit x y time).1 ∈ (extChartAt I p).source := by
    rw [extChartAt_source]
    exact (TangentBundle.mem_chart_source_iff _ _).1 (by
      simpa only [TotallyNormalManifoldC2Package.radialOrbit, extChartAt_source] using
        htangentSource)
  calc
    (package.radialOrbit x y time).1 =
        (extChartAt I p).symm (extChartAt I p (package.radialOrbit x y time).1) :=
      ((extChartAt I p).left_inv hbaseSource).symm
    _ = (extChartAt I p).symm
        (lower.radialState (extChartAt I p x) (extChartAt I p y) time).1 := by
      rw [hcoordinate']
    _ = lower.radialPathBetween (extChartAt I p x) (extChartAt I p y) time := rfl

set_option maxHeartbeats 4000000 in
theorem exists_uniformRadialSubsegmentMidpoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RegularSpace M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p) :
    ∃ radius : ℝ, 0 < radius ∧
      ball package.coordinatePackage.center radius ⊆
        ball package.coordinatePackage.center package.coordinatePackage.pairRadius ∧
      ∀ x ∈ ball package.coordinatePackage.center radius,
        ∀ y ∈ ball package.coordinatePackage.center radius,
          ∀ s ∈ Icc 0 package.coordinatePackage.time,
            ∀ t ∈ Icc 0 package.coordinatePackage.time, s ≤ t →
              (package.radialOrbit
                  (package.radialOrbit ((extChartAt I p).symm x)
                    ((extChartAt I p).symm y) s).1
                  (package.radialOrbit ((extChartAt I p).symm x)
                    ((extChartAt I p).symm y) t).1
                  (package.coordinatePackage.time / 2)).1 =
                (package.radialOrbit ((extChartAt I p).symm x)
                  ((extChartAt I p).symm y) ((s + t) / 2)).1 := by
  let lower := package.coordinatePackage.toTotallyNormalCoordinatePackage
  obtain ⟨sourceRadius, hsourceRadius, hsourceInner, hsource⟩ :=
    exists_uniformRadialSubsegmentSourceRadius package
  obtain ⟨segmentRadius, hsegmentRadius, hsegmentInner, hsegments⟩ :=
    exists_uniformRadialSegmentPackage package.coordinatePackage
  let radius := min sourceRadius segmentRadius
  refine ⟨radius, lt_min hsourceRadius hsegmentRadius, ?_, ?_⟩
  · intro z hz
    apply hsourceInner
    rw [mem_ball] at hz ⊢
    exact hz.trans_le (min_le_left _ _)
  intro x hx y hy s hs t ht hst
  have hxSource : x ∈ ball lower.center sourceRadius := by
    rw [mem_ball] at hx ⊢
    exact hx.trans_le (min_le_left _ _)
  have hySource : y ∈ ball lower.center sourceRadius := by
    rw [mem_ball] at hy ⊢
    exact hy.trans_le (min_le_left _ _)
  have hxSegment : x ∈ ball lower.center segmentRadius := by
    rw [mem_ball] at hx ⊢
    exact hx.trans_le (min_le_right _ _)
  have hySegment : y ∈ ball lower.center segmentRadius := by
    rw [mem_ball] at hy ⊢
    exact hy.trans_le (min_le_right _ _)
  have hxPair := hsegmentInner hxSegment
  have hyPair := hsegmentInner hySegment
  let X := (extChartAt I p).symm x
  let Y := (extChartAt I p).symm y
  let orbit := package.radialOrbit X Y
  have hX := coordinatePoint_mem_neighborhood package hxPair
  have hY := coordinatePoint_mem_neighborhood package hyPair
  let ε := package.intrinsicFlowPackage.coordinatePackage.variation.ε
  let T := lower.time
  have hεPos : 0 < ε := package.intrinsicFlowPackage.coordinatePackage.variation.ε_pos
  have hεeq : lower.flowPackage.variation.ε = ε := by
    simpa only [ε, lower, TotallyNormalManifoldC2Package.intrinsicFlowPackage] using
      lower.intrinsicFlowPackage_epsilon.symm
  have hT : T = ε / 2 := by
    calc
      T = lower.flowPackage.variation.ε / 2 := lower.time_eq
      _ = ε / 2 := by rw [hεeq]
  have htimeClosed {u : ℝ} (hu : u ∈ Icc 0 T) :
      u ∈ Icc (0 - ε) (0 + ε) := by
    constructor <;> nlinarith [hu.1, hu.2, hT, hεPos]
  have horbitMem {u : ℝ} (hu : u ∈ Icc 0 T) :
      (orbit u).1 ∈ package.neighborhood := by
    have heq := radialOrbit_fst_eq_radialPathBetween package hX hY (htimeClosed hu)
    have hxTarget := pairBall_subset_chartTarget lower hxPair
    have hyTarget := pairBall_subset_chartTarget lower hyPair
    rw [(extChartAt I p).right_inv hxTarget,
      (extChartAt I p).right_inv hyTarget] at heq
    change (orbit u).1 ∈ lower.coordinateBall
    rw [heq]
    exact (hsegments x hxSegment y hySegment).2.2.2.1 u hu
  have hsMem := horbitMem hs
  have htMem := horbitMem ht
  let ratio := (t - s) / T
  let candidateInitial := GeodesicFlow.fiberScale I ratio (orbit s)
  have hcandidateSource : candidateInitial ∈ package.endpointEquiv.source := by
    exact hsource x hxSource y hySource s hs t ht
  let shifted : ℝ → TangentBundle I M := orbit ∘ (· + s)
  let candidate : ℝ → TangentBundle I M :=
    GeodesicFlow.fiberScale I ratio ∘ shifted ∘ (· * ratio)
  have hratioNonneg : 0 ≤ ratio := by
    dsimp only [ratio]
    exact div_nonneg (sub_nonneg.mpr hst) lower.time_pos.le
  have hratioLe : ratio ≤ 1 := by
    dsimp only [ratio, T]
    apply (div_le_one lower.time_pos).2
    linarith [hs.1, ht.2]
  have hTnonzero : T ≠ 0 := by
    dsimp only [T]
    exact lower.time_pos.ne'
  have horbitIntegral := package.radialOrbit_isMIntegralCurveOn hX hY
  have hshifted := horbitIntegral.comp_add s
  have hcandidateIntegralRaw := GeodesicFlow.orbit_timeRescale I M ratio hshifted
  have hcandidateIntegral : IsMIntegralCurveOn candidate
      (GeodesicODE.geodesicSpray I M) (Ioo (-T) (2 * T)) := by
    apply hcandidateIntegralRaw.mono
    intro u hu
    change u * ratio + s ∈ Ioo (0 - ε) (0 + ε)
    by_cases hratioZero : ratio = 0
    · rw [hratioZero, mul_zero, zero_add]
      constructor <;> nlinarith [hs.1, hs.2, hT, hεPos]
    have hratioPos : 0 < ratio := lt_of_le_of_ne hratioNonneg (Ne.symm hratioZero)
    constructor
    · have hlower : -T < u * ratio + s := by
        calc
          -T ≤ (-T) * ratio + s := by
            nlinarith [hs.1, hratioLe, lower.time_pos]
          _ < u * ratio + s := by
            simpa only [add_comm] using
              add_lt_add_right (mul_lt_mul_of_pos_right hu.1 hratioPos) s
      nlinarith [hlower, hT]
    · have hupper : u * ratio + s < 2 * T := by
        calc
          u * ratio + s < (2 * T) * ratio + s := by
            simpa only [add_comm] using
              add_lt_add_right (mul_lt_mul_of_pos_right hu.2 hratioPos) s
          _ ≤ 2 * T := by
            have hrewrite : (2 * T) * ratio + s = 2 * (t - s) + s := by
              dsimp only [ratio]
              field_simp [hTnonzero]
            rw [hrewrite]
            linarith [hs.1, ht.2]
      nlinarith [hupper, hT]
  have hcandidateZero : candidate 0 = candidateInitial := by
    simp only [candidate, shifted, Function.comp_apply, zero_mul, zero_add,
      candidateInitial]
  let flowCandidate : ℝ → TangentBundle I M :=
    package.intrinsicFlowPackage.flow candidateInitial
  have hflowIntegral : IsMIntegralCurveOn flowCandidate
      (GeodesicODE.geodesicSpray I M) (Ioo (-T) (2 * T)) := by
    exact (package.intrinsicFlowPackage.flow_isMIntegralCurveOn
      (package.source_subset_stateDomain hcandidateSource)).mono (by
        intro u hu
        change u ∈ Ioo (0 - ε) (0 + ε)
        constructor <;> nlinarith [hu.1, hu.2, hT, hεPos])
  have hagree := GeodesicFlow.localOrbit_unique I M
    (a := -T) (b := 2 * T) (t₀ := 0)
    (by constructor <;> linarith [lower.time_pos])
    hcandidateIntegral hflowIntegral
    (hcandidateZero.trans (package.intrinsicFlowPackage.flow_initial
      (package.source_subset_stateDomain hcandidateSource)).symm)
  have hTmem : T ∈ Ioo (-T) (2 * T) := by
    constructor <;> linarith [lower.time_pos]
  have hhalfMem : T / 2 ∈ Ioo (-T) (2 * T) := by
    constructor <;> linarith [lower.time_pos]
  have hcandidateEnd : (flowCandidate T).1 = (orbit t).1 := by
    rw [← hagree hTmem]
    change (GeodesicFlow.fiberScale I ratio (orbit (T * ratio + s))).1 = _
    have htime : T * ratio + s = t := by
      dsimp only [ratio]
      field_simp [hTnonzero]
      ring
    rw [htime]
    rfl
  have hcandidateStart : (flowCandidate 0).1 = (orbit s).1 := by
    change (package.intrinsicFlowPackage.flow candidateInitial 0).1 = (orbit s).1
    rw [package.intrinsicFlowPackage.flow_initial
      (package.source_subset_stateDomain hcandidateSource)]
    rfl
  have hendpoints := package.endpointEquiv_eq_flowEndpoints hcandidateSource
  change package.endpointEquiv candidateInitial =
    ((flowCandidate 0).1, (flowCandidate T).1) at hendpoints
  rw [hcandidateStart, hcandidateEnd] at hendpoints
  have hinitial : candidateInitial =
      package.initialState (orbit s).1 (orbit t).1 :=
    package.initialState_unique hsMem htMem hcandidateSource hendpoints
  change (package.intrinsicFlowPackage.flow
      (package.initialState (orbit s).1 (orbit t).1) (T / 2)).1 =
    (orbit ((s + t) / 2)).1
  rw [← hinitial]
  change (flowCandidate (T / 2)).1 = _
  rw [← hagree hhalfMem]
  change (GeodesicFlow.fiberScale I ratio
      (orbit ((T / 2) * ratio + s))).1 = _
  have hmidtime : (T / 2) * ratio + s = (s + t) / 2 := by
    dsimp only [ratio]
    field_simp [hTnonzero]
    ring
  rw [hmidtime]
  rfl

set_option maxHeartbeats 6000000 in
theorem metricGeodesic_local_radial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RegularSpace M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {p : M} (package : TotallyNormalManifoldC2Package I M p) :
    ∃ radius : ℝ, 0 < radius ∧
      ball package.coordinatePackage.center radius ⊆
        ball package.coordinatePackage.center package.coordinatePackage.pairRadius ∧
      ∀ (γ : ℝ → M) (a b speed : ℝ), a < b → 0 < speed →
        (∀ t ∈ Icc a b,
          γ t ∈ (extChartAt I p).source ∧
            extChartAt I p (γ t) ∈ ball package.coordinatePackage.center radius) →
        (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
          Manifold.riemannianEDist I (γ s) (γ t) =
            ENNReal.ofReal (|t - s| * speed)) →
        ∀ t ∈ Icc a b,
          γ t = (package.radialOrbit (γ a) (γ b)
            (package.coordinatePackage.time * (t - a) / (b - a))).1 := by
  let lower := package.coordinatePackage.toTotallyNormalCoordinatePackage
  obtain ⟨midpointRadius, hmidpointRadius, hmidpointInner, hmidpoint⟩ :=
    local_triangle_midpoint_rigidity package
  obtain ⟨subsegmentRadius, hsubsegmentRadius, hsubsegmentInner, hsubsegment⟩ :=
    exists_uniformRadialSubsegmentMidpoint package
  let radius := min midpointRadius subsegmentRadius
  refine ⟨radius, lt_min hmidpointRadius hsubsegmentRadius, ?_, ?_⟩
  · intro x hx
    apply hmidpointInner
    rw [mem_ball] at hx ⊢
    exact hx.trans_le (min_le_left _ _)
  intro γ a b speed hab hspeed hlocal hdist
  have hmidpointMem {t : ℝ} (ht : t ∈ Icc a b) :
      extChartAt I p (γ t) ∈ ball package.coordinatePackage.center midpointRadius := by
    have hmem := (hlocal t ht).2
    rw [mem_ball] at hmem ⊢
    exact hmem.trans_le (min_le_left _ _)
  have hsubsegmentMem {t : ℝ} (ht : t ∈ Icc a b) :
      extChartAt I p (γ t) ∈ ball package.coordinatePackage.center subsegmentRadius := by
    have hmem := (hlocal t ht).2
    rw [mem_ball] at hmem ⊢
    exact hmem.trans_le (min_le_right _ _)
  let T := lower.time
  let parameter : ℝ → ℝ := fun t => T * (t - a) / (b - a)
  have hparameterMem {t : ℝ} (ht : t ∈ Icc a b) : parameter t ∈ Icc 0 T := by
    have hdenom : 0 < b - a := sub_pos.mpr hab
    constructor
    · exact div_nonneg (mul_nonneg lower.time_pos.le (sub_nonneg.mpr ht.1)) hdenom.le
    · apply (div_le_iff₀ hdenom).2
      nlinarith [lower.time_pos, ht.2]
  let x := extChartAt I p (γ a)
  let y := extChartAt I p (γ b)
  have haIcc : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hbIcc : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hxSubsegment : x ∈ ball package.coordinatePackage.center subsegmentRadius :=
    hsubsegmentMem haIcc
  have hySubsegment : y ∈ ball package.coordinatePackage.center subsegmentRadius :=
    hsubsegmentMem hbIcc
  have hxa : (extChartAt I p).symm x = γ a :=
    (extChartAt I p).left_inv (hlocal a haIcc).1
  have hyb : (extChartAt I p).symm y = γ b :=
    (extChartAt I p).left_inv (hlocal b hbIcc).1
  let orbit := package.radialOrbit ((extChartAt I p).symm x) ((extChartAt I p).symm y)
  let η : ℝ → M := fun t => (orbit (parameter t)).1
  have hparameterA : parameter a = 0 := by
    simp [parameter]
  have hparameterB : parameter b = T := by
    dsimp only [parameter, T]
    exact mul_div_cancel_right₀ lower.time (sub_ne_zero.mpr hab.ne')
  have hηa : η a = γ a := by
    change (orbit (parameter a)).1 = γ a
    rw [hparameterA]
    change (package.radialOrbit ((extChartAt I p).symm x)
      ((extChartAt I p).symm y) 0).1 = γ a
    rw [package.radialOrbit_start
      (coordinatePoint_mem_neighborhood package
        (hsubsegmentInner hxSubsegment))
      (coordinatePoint_mem_neighborhood package
        (hsubsegmentInner hySubsegment)), hxa]
  have hηb : η b = γ b := by
    change (orbit (parameter b)).1 = γ b
    rw [hparameterB]
    change (package.radialOrbit ((extChartAt I p).symm x)
      ((extChartAt I p).symm y) T).1 = γ b
    rw [package.radialOrbit_end
      (coordinatePoint_mem_neighborhood package
        (hsubsegmentInner hxSubsegment))
      (coordinatePoint_mem_neighborhood package
        (hsubsegmentInner hySubsegment)), hyb]
  let speedNN : NNReal := ⟨speed, hspeed.le⟩
  have hγLipschitz : LipschitzOnWith speedNN γ (Icc a b) := by
    intro s hs t ht
    rw [IsRiemannianManifold.out (I := I), hdist s hs t ht,
      edist_dist, Real.dist_eq, ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.coe_nnreal_eq]
    change ENNReal.ofReal |t - s| * ENNReal.ofReal speed ≤
      ENNReal.ofReal speed * ENNReal.ofReal |s - t|
    rw [abs_sub_comm]
    exact le_of_eq (mul_comm _ _)
  have hγContinuous : ContinuousOn γ (Icc a b) := hγLipschitz.continuousOn
  have hηContinuous : ContinuousOn η (Icc a b) := by
    have horbitIntegral := package.radialOrbit_isMIntegralCurveOn
      (coordinatePoint_mem_neighborhood package (hsubsegmentInner hxSubsegment))
      (coordinatePoint_mem_neighborhood package (hsubsegmentInner hySubsegment))
    have hparameterContinuous : ContinuousOn parameter (Icc a b) := by
      fun_prop
    have hparameterMaps : MapsTo parameter (Icc a b)
        (Ioo (0 - package.intrinsicFlowPackage.coordinatePackage.variation.ε)
          (0 + package.intrinsicFlowPackage.coordinatePackage.variation.ε)) := by
      intro t ht
      have hmem := hparameterMem ht
      constructor
      · linarith [hmem.1,
          package.intrinsicFlowPackage.coordinatePackage.variation.ε_pos]
      · exact hmem.2.trans_lt (by
          dsimp only [T]
          have hε := lower.intrinsicFlowPackage_epsilon
          change lower.time < 0 +
            lower.intrinsicFlowPackage.coordinatePackage.variation.ε
          rw [hε, lower.time_eq]
          linarith [lower.flowPackage.variation.ε_pos])
    have hstateContinuous := horbitIntegral.continuousOn.comp
      hparameterContinuous hparameterMaps
    exact (FiberBundle.continuous_proj E
      (fun q : M => TangentSpace I q)).continuousOn.comp hstateContinuous
        (fun _ _ => Set.mem_univ _)
  have hEq : EqOn γ η (Icc a b) := by
    apply eqOn_Icc_of_closed_midpoint hab.le hγContinuous hηContinuous
      hηa.symm hηb.symm
    intro s t hs ht hγs hγt
    by_cases hst : s = t
    · subst t
      simpa using hγs
    have hordered : ∀ {s t : ℝ}, s ∈ Icc a b → t ∈ Icc a b →
        γ s = η s → γ t = η t → s < t →
        γ ((s + t) / 2) = η ((s + t) / 2) := by
      intro s t hs ht hγs hγt horder
      let midpoint := (s + t) / 2
      have hmidIcc : midpoint ∈ Icc a b := by
        dsimp only [midpoint]
        constructor <;> linarith [hs.1, ht.2, horder]
      have hsMid : s < midpoint := by dsimp only [midpoint]; linarith
      have hmidT : midpoint < t := by dsimp only [midpoint]; linarith
      have htriangle : Manifold.riemannianEDist I (γ s) (γ t) =
          Manifold.riemannianEDist I (γ s) (γ midpoint) +
            Manifold.riemannianEDist I (γ midpoint) (γ t) := by
        rw [hdist s hs t ht, hdist s hs midpoint hmidIcc,
          hdist midpoint hmidIcc t ht,
          ← ENNReal.ofReal_add
            (mul_nonneg (abs_nonneg _) hspeed.le)
            (mul_nonneg (abs_nonneg _) hspeed.le)]
        congr 1
        rw [abs_of_pos (sub_pos.mpr horder), abs_of_pos (sub_pos.mpr hsMid),
          abs_of_pos (sub_pos.mpr hmidT)]
        dsimp only [midpoint]
        ring
      have hequal : Manifold.riemannianEDist I (γ s) (γ midpoint) =
          Manifold.riemannianEDist I (γ midpoint) (γ t) := by
        rw [hdist s hs midpoint hmidIcc, hdist midpoint hmidIcc t ht]
        congr 1
        rw [abs_of_pos (sub_pos.mpr hsMid), abs_of_pos (sub_pos.mpr hmidT)]
        dsimp only [midpoint]
        ring
      have hsNe : extChartAt I p (γ s) ≠ extChartAt I p (γ midpoint) := by
        intro heqChart
        have heqPoint := (extChartAt I p).injOn (hlocal s hs).1
          (hlocal midpoint hmidIcc).1 heqChart
        have hpositive : 0 < Manifold.riemannianEDist I (γ s) (γ midpoint) := by
          rw [hdist s hs midpoint hmidIcc, ENNReal.ofReal_pos]
          exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt hsMid))) hspeed
        rw [heqPoint, Manifold.riemannianEDist_self] at hpositive
        exact (lt_irrefl 0 hpositive)
      have htNe : extChartAt I p (γ t) ≠ extChartAt I p (γ midpoint) := by
        intro heqChart
        have heqPoint := (extChartAt I p).injOn (hlocal t ht).1
          (hlocal midpoint hmidIcc).1 heqChart
        have hpositive : 0 < Manifold.riemannianEDist I (γ t) (γ midpoint) := by
          rw [Manifold.riemannianEDist_comm,
            hdist midpoint hmidIcc t ht, ENNReal.ofReal_pos]
          exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt hmidT))) hspeed
        rw [heqPoint, Manifold.riemannianEDist_self] at hpositive
        exact (lt_irrefl 0 hpositive)
      have htriangle' := htriangle
      have hequal' := hequal
      rw [← (extChartAt I p).left_inv (hlocal s hs).1,
        ← (extChartAt I p).left_inv (hlocal midpoint hmidIcc).1,
        ← (extChartAt I p).left_inv (hlocal t ht).1] at htriangle' hequal'
      have hselectedGamma := hmidpoint
        (extChartAt I p (γ s)) (hmidpointMem hs)
        (extChartAt I p (γ midpoint)) (hmidpointMem hmidIcc)
        (extChartAt I p (γ t)) (hmidpointMem ht)
        hsNe htNe htriangle' hequal'
      rw [(extChartAt I p).left_inv (hlocal s hs).1,
        (extChartAt I p).left_inv (hlocal midpoint hmidIcc).1,
        (extChartAt I p).left_inv (hlocal t ht).1] at hselectedGamma
      have hparameterOrder : parameter s ≤ parameter t := by
        dsimp only [parameter]
        have hdenom : 0 < b - a := sub_pos.mpr hab
        apply (div_le_div_iff_of_pos_right hdenom).2
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right horder.le a)
          lower.time_pos.le
      have hsub := hsubsegment x hxSubsegment y hySubsegment
        (parameter s) (hparameterMem hs) (parameter t) (hparameterMem ht) hparameterOrder
      have hparameterMid : parameter midpoint =
          (parameter s + parameter t) / 2 := by
        dsimp only [parameter, midpoint]
        field_simp [sub_ne_zero.mpr hab.ne']
        ring
      change γ midpoint = η midpoint
      calc
        γ midpoint = (package.radialOrbit (γ s) (γ t) (T / 2)).1 :=
          hselectedGamma.symm
        _ = (package.radialOrbit (η s) (η t) (T / 2)).1 := by rw [← hγs, ← hγt]
        _ = (orbit ((parameter s + parameter t) / 2)).1 := hsub
        _ = η midpoint := by
          change (orbit ((parameter s + parameter t) / 2)).1 =
            (orbit (parameter midpoint)).1
          rw [hparameterMid]
    rcases lt_or_gt_of_ne hst with horder | horder
    · exact hordered hs ht hγs hγt horder
    · simpa only [add_comm] using hordered ht hs hγt hγs horder
  intro t ht
  rw [← hxa, ← hyb]
  exact hEq ht

theorem TotallyNormalManifoldC2Package.endpointEquiv_zeroTangentState
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {p : M} (package : TotallyNormalManifoldC2Package I M p) :
    package.endpointEquiv (zeroTangentState I p) = (p, p) := by
  let lower := package.coordinatePackage.toTotallyNormalCoordinatePackage
  rw [package.endpointEquiv_eq]
  unfold totallyNormalManifoldEquivCore
  change ((extChartAt I p).symm
      (lower.endpointEquiv
        (extChartAt I.tangent (zeroTangentState I p) (zeroTangentState I p))).1,
    (extChartAt I p).symm
      (lower.endpointEquiv
        (extChartAt I.tangent (zeroTangentState I p) (zeroTangentState I p))).2) =
    (p, p)
  rw [GeodesicODE.extChartAt_tangent_self, lower.zeroState_coordinates,
    lower.map_centerState]
  change ((extChartAt I p).symm lower.center,
    (extChartAt I p).symm lower.center) = (p, p)
  rw [lower.center_eq, (extChartAt I p).left_inv (mem_extChartAt_source p)]



end Submission.NormalNeighborhood
