-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/SingletonFiber.lean, DifferentialGeometry/Topology/ThreeManifold/LocalOrientationNaturality.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CollapseFundamentalClass.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildTerminalDistance.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildComparisonCompactSupport.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildLengthComparison.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildComparison.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeMaps
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Submission.DG.Topology.ThreeManifold.LocalOrientation
import Submission.DG.Topology.Homology.SimplexDegreeNaturality
import Submission.DG.Tensor.LinearAlgebra.Orientation
import Submission.DG.Topology.Homology.LocalGerm
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.CoreSurvivorLift
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.EventRetainedMaps
import Submission.DG.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
import Submission.DG.Topology.Manifold.OpenEmbedding
import Submission.DG.Geometry.Metric.RestrictionDistance
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapDistance
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalRegionConvexity
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.CollapseDegreeInputs
import Submission.DG.Geometry.Metric.DistancePullback
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.Comparison
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalMetricCompactComparison
import Submission.DG.Analysis.Estimates.UniformScaling
import Submission.DG.Geometry.Metric.CurveVariation.Restriction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/SingletonFiber.lean ======
section


namespace DifferentialGeometry.Topology

open Set

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

theorem integralSingularHomologyMap_eq_of_relativeHomologyMap_eq
    (n : ℕ) (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : MapsTo f A B)
    (a : integralSingularHomology n X) (b : integralSingularHomology n Y)
    (μ : integralRelativeHomology n A) (ν : integralRelativeHomology n B)
    (ha : integralAbsoluteToRelative n A a = μ)
    (hb : integralAbsoluteToRelative n B b = ν)
    (hlocal : integralRelativeHomologyMap n f hf μ = ν)
    (hinj : Function.Injective (integralAbsoluteToRelative n B)) :
    integralSingularHomologyMap n f a = b := by
  apply hinj
  have hnat := LinearMap.congr_fun (integralAbsoluteToRelative_natural n f hf) a
  simpa only [LinearMap.comp_apply, ha, hb, hlocal] using hnat

theorem integralSingularHomologyMap_eq_of_singleton_fiber
    (n : ℕ) (f : C(X, Y)) {x : X} {y : Y} (hf : f ⁻¹' {y} = {x})
    (a : integralSingularHomology n X) (b : integralSingularHomology n Y)
    (μ : integralRelativeHomology n ({x}ᶜ : Set X))
    (ν : integralRelativeHomology n ({y}ᶜ : Set Y))
    (ha : integralAbsoluteToRelative n ({x}ᶜ : Set X) a = μ)
    (hb : integralAbsoluteToRelative n ({y}ᶜ : Set Y) b = ν)
    (hlocal : integralRelativeHomologyMap n f
      (show MapsTo f ({x}ᶜ) ({y}ᶜ) from fun _ hz hzy => hz (hf ▸ hzy)) μ = ν)
    (hinj : Function.Injective (integralAbsoluteToRelative n ({y}ᶜ : Set Y))) :
    integralSingularHomologyMap n f a = b :=
  integralSingularHomologyMap_eq_of_relativeHomologyMap_eq n f
    (show MapsTo f ({x}ᶜ) ({y}ᶜ) from fun _ hz hzy => hz (hf ▸ hzy))
    a b μ ν ha hb hlocal hinj

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Homology/SingletonFiber.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/LocalOrientationNaturality.lean ======
section


noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology Pointwise

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology
open Convexity.StdSimplex (coordinateSet coordinateHomeomorph coordinateEquiv)

universe u
variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace ThreeSpace M] [ChartedSpace ThreeSpace N]
  [IsManifold ThreeModel ∞ M] [IsManifold ThreeModel ∞ N]

private theorem exists_tetrahedron_radius_mem {U : Set ThreeSpace} (hU : IsOpen U)
    {y : ThreeSpace} (hy : y ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ q : Convexity.StdSimplex ℝ (Fin 4),
      y + r • positiveTetrahedron q ∈ U := by
  have h := eventually_singleton_add_smul_subset
    (𝕜 := ℝ) (x := y) (s := range positiveTetrahedron)
    ((isCompact_range positiveTetrahedron.continuous).isBounded)
    (hU.mem_nhds hy)
  obtain ⟨ε, hε, hεmem⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro q
  have hsubset := hεmem (ε / 2) (by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      using half_lt_self hε)
  apply hsubset
  exact Set.add_mem_add (mem_singleton y)
    (Set.smul_mem_smul_set (mem_range_self q))


theorem exists_orientedChartSimplex_chart_source_subset (o : TangentOrientationSection M)
    (x : M) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ S : OrientedChartSimplex o x, S.chart.source ⊆ U := by
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp hU
  obtain ⟨S⟩ := exists_orientedChartSimplex o x
  let e := S.chart.restrOpen V hV
  have hx : x ∈ e.source := ⟨S.center_mem, hxV⟩
  obtain ⟨r, hr, hins⟩ := exists_tetrahedron_radius_mem e.open_target (e.map_source hx)
  refine ⟨{
    chart := e
    center_mem := hx
    differentiableAt := S.differentiableAt
    derivative_bijective := S.derivative_bijective
    positive := S.positive
    radius := r
    radius_pos := hr
    simplex_inside := hins }, ?_⟩
  exact fun _ hy => hVU hy.2

theorem exists_orientedChartSimplex_range_subset (o : TangentOrientationSection M)
    (x : M) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ S : OrientedChartSimplex o x, range S.simplex ⊆ U := by
  obtain ⟨S, hS⟩ := exists_orientedChartSimplex_chart_source_subset o x hU
  refine ⟨S, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact hS (S.chart.map_target (S.simplex_inside q))

theorem orientedChartSimplex_partial_map
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    {n : ℕ∞ω} (Φ : PartialDiffeomorph ThreeModel ThreeModel M N n) (hn : n ≠ 0)
    (x : M) (hx : x ∈ Φ.source)
    (hebij : Function.Bijective (mfderiv ThreeModel ThreeModel Φ x))
    (hpos : PreservesTangentOrientationAt oM oN Φ x hebij)
    (S : OrientedChartSimplex oM x) (hS : ∀ q, S.simplex q ∈ Φ.source) :
    ∃ S' : OrientedChartSimplex oN (Φ x),
      ∀ q, S'.simplex q = Φ (S.simplex q) := by
  let e := Φ.toOpenPartialHomeomorph
  let chart : OpenPartialHomeomorph N ThreeSpace := e.symm.trans S.chart
  have hchart : MDifferentiableAt ThreeModel ThreeModel chart (Φ x) := by
    have hinv : MDifferentiableAt ThreeModel ThreeModel e.symm (Φ x) := by
      exact Φ.symm.mdifferentiableAt hn (e.map_source hx)
    exact S.differentiableAt.comp_of_eq (Φ x) hinv (e.left_inv hx)
  have hcomp : mfderiv ThreeModel ThreeModel S.chart x =
      (mfderiv ThreeModel ThreeModel chart (Φ x)).comp
        (mfderiv ThreeModel ThreeModel Φ x) := by
    have h := mfderiv_comp x hchart (Φ.mdifferentiableAt hn hx)
    have hfun : (fun z : M => chart (Φ z)) =ᶠ[𝓝 x] S.chart := by
      filter_upwards [Φ.open_source.mem_nhds hx] with z hz
      change S.chart (e.symm (e z)) = S.chart z
      rw [e.left_inv hz]
    change mfderiv ThreeModel ThreeModel (fun z : M => chart (Φ z)) x = _ at h
    rw [hfun.mfderiv_eq] at h
    exact h
  have hbij : Function.Bijective (mfderiv ThreeModel ThreeModel chart (Φ x)) := by
    apply (Function.Bijective.of_comp_iff _ hebij).mp
    change Function.Bijective ((mfderiv ThreeModel ThreeModel chart (Φ x)).comp
      (mfderiv ThreeModel ThreeModel Φ x))
    rw [← hcomp]
    exact S.derivative_bijective
  have hpositive : Orientation.map (Fin 3)
      (LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel chart (Φ x)).toLinearMap hbij)
      (oN.orientation (Φ x)) = standardThreeOrientation := by
    unfold PreservesTangentOrientationAt at hpos
    have hlinear :
        (LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel Φ x).toLinearMap
          hebij).trans
          (LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel chart (Φ x)).toLinearMap hbij) =
        LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel S.chart x).toLinearMap
          S.derivative_bijective := by
      ext v
      exact (DFunLike.congr_fun hcomp v).symm
    let a := LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel Φ x).toLinearMap
      hebij
    let b := LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel chart (Φ x)).toLinearMap hbij
    exact (congrArg (Orientation.map (Fin 3) b) hpos.symm).trans
      ((DifferentialGeometry.orientation_map_trans a b (oM.orientation x)).symm.trans
        ((congrArg (fun f => Orientation.map (Fin 3) f (oM.orientation x)) hlinear).trans
          S.positive))
  have hcenter : Φ x ∈ chart.source := by
    refine ⟨e.map_source hx, ?_⟩
    change e.symm (e x) ∈ S.chart.source
    simpa only [e.left_inv hx] using S.center_mem
  let S' : OrientedChartSimplex oN (Φ x) := {
    chart := chart
    center_mem := hcenter
    differentiableAt := hchart
    derivative_bijective := hbij
    positive := hpositive
    radius := S.radius
    radius_pos := S.radius_pos
    simplex_inside := by
      intro q
      change S.chart (e.symm (e x)) + S.radius • positiveTetrahedron q ∈
        S.chart.target ∩ S.chart.symm ⁻¹' e.source
      rw [e.left_inv hx]
      exact ⟨S.simplex_inside q, hS q⟩ }
  refine ⟨S', ?_⟩
  intro q
  change e (S.chart.symm (S.chart (e.symm (e x)) + S.radius • positiveTetrahedron q)) =
    e (S.chart.symm (S.chart x + S.radius • positiveTetrahedron q))
  rw [e.left_inv hx]

private theorem simplex_face_ne (o : TangentOrientationSection M) (x : M)
    (S : OrientedChartSimplex o x) (i : Fin 4) (q : coordinateSet ℝ (Fin 3)) :
    S.simplex ((coordinateHomeomorph ℝ _).symm
      (SimplexDegree.orientedSimplexFace i q)) ≠ x := by
  intro heq
  let t := (coordinateHomeomorph ℝ _).symm (SimplexDegree.orientedSimplexFace i q)
  have he := congrArg S.chart heq
  change S.chart (S.chart.symm
    (S.chart x + S.radius • positiveTetrahedron t)) = S.chart x at he
  rw [S.chart.right_inv (S.simplex_inside t)] at he
  have hs : S.radius • positiveTetrahedron t = 0 := by
    have h := congrArg (fun y : ThreeSpace => y - S.chart x) he
    simpa only [add_sub_cancel_left, sub_self] using h
  apply SimplexDegree.standardTetrahedronSimplex_face_ne_zero.{u} i q
  exact congrArg ULift.up ((smul_eq_zero.mp hs).resolve_left (ne_of_gt S.radius_pos))

set_option backward.isDefEq.respectTransparency false in
theorem OrientedChartSimplex.localClass_natural_openPartialHomeomorph
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (e : OpenPartialHomeomorph M N) (x : M) (hx : x ∈ e.source)
    (S : OrientedChartSimplex oM x) (S' : OrientedChartSimplex oN (e x))
    (hS : ∀ q, S.simplex q ∈ e.source)
    (hmap : ∀ q, S'.simplex q = e (S.simplex q)) :
    let _ : T1Space M := ChartedSpace.t1Space ThreeSpace M
    let _ : T1Space N := ChartedSpace.t1Space ThreeSpace N
    (integralLocalHomologyOpenPartialHomeomorphIso 3 e x hx).hom.hom S.localClass =
      S'.localClass := by
  let _ : T1Space M := ChartedSpace.t1Space ThreeSpace M
  let _ : T1Space N := ChartedSpace.t1Space ThreeSpace N
  let σ := S.simplex.comp
    ⟨(coordinateHomeomorph ℝ _).symm, (coordinateHomeomorph ℝ _).symm.continuous⟩
  let σ' := S'.simplex.comp
    ⟨(coordinateHomeomorph ℝ _).symm, (coordinateHomeomorph ℝ _).symm.continuous⟩
  have hsource : ∀ q, σ q ∈ e.source := fun q => hS _
  have h := SimplexDegree.integralLocalHomologyOpenPartialHomeomorphIso_simplexLocalClass
    e x hx σ hsource (simplex_face_ne oM x S)
  have hmap' : (⟨fun q => e (σ q),
      e.continuousOn.comp_continuous σ.continuous hsource⟩ :
        C(coordinateSet ℝ (Fin 4), N)) = σ' :=
    ContinuousMap.ext fun q => (hmap _).symm
  simp only [hmap'] at h
  have hσ : σ.comp ⟨coordinateEquiv ℝ _, (coordinateHomeomorph ℝ _).continuous⟩ =
      S.simplex := by
    ext q
    rfl
  have hσ' : σ'.comp ⟨coordinateEquiv ℝ _, (coordinateHomeomorph ℝ _).continuous⟩ =
      S'.simplex := by
    ext q
    rfl
  unfold SimplexDegree.simplexLocalClass SimplexDegree.integralSimplexChain at h
  simp only [hσ, hσ'] at h
  exact h

theorem localOrientationClass_natural_partialDiffeomorph
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    {n : ℕ∞ω} (Φ : PartialDiffeomorph ThreeModel ThreeModel M N n) (hn : n ≠ 0)
    (x : M) (hx : x ∈ Φ.source)
    (hpos : PreservesTangentOrientationAt oM oN Φ x
      ((Φ.isLocalDiffeomorphAt ThreeModel ThreeModel n hx).mfderivToContinuousLinearEquiv hn).bijective) :
    let _ : T1Space M := ChartedSpace.t1Space ThreeSpace M
    let _ : T1Space N := ChartedSpace.t1Space ThreeSpace N
    (integralLocalHomologyOpenPartialHomeomorphIso 3
      Φ.toOpenPartialHomeomorph x hx).hom.hom (localOrientationClass oM x) =
      localOrientationClass oN (Φ x) := by
  let _ : T1Space M := ChartedSpace.t1Space ThreeSpace M
  let _ : T1Space N := ChartedSpace.t1Space ThreeSpace N
  obtain ⟨S, hS⟩ := exists_orientedChartSimplex_range_subset oM x
    (Φ.open_source.mem_nhds hx)
  have hsrc : ∀ q, S.simplex q ∈ Φ.source := fun q => hS ⟨q, rfl⟩
  obtain ⟨S', hmap⟩ := orientedChartSimplex_partial_map oM oN Φ hn x hx _ hpos S hsrc
  rw [← localOrientationClass_spec oM x S,
    ← localOrientationClass_spec oN (Φ x) S']
  exact OrientedChartSimplex.localClass_natural_openPartialHomeomorph
    oM oN Φ.toOpenPartialHomeomorph x hx S S' hsrc hmap

theorem localOrientationClass_natural_of_isLocalDiffeomorphAt
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    {n : ℕ∞ω} (hn : n ≠ 0) (f : C(M, N)) (x : M)
    (hloc : IsLocalDiffeomorphAt ThreeModel ThreeModel n f x)
    (hf : MapsTo f ({x}ᶜ : Set M) ({f x}ᶜ : Set N))
    (hpos : PreservesTangentOrientationAt oM oN f x
      (hloc.mfderivToContinuousLinearEquiv hn).bijective) :
    integralRelativeHomologyMap 3 f hf (localOrientationClass oM x) =
      localOrientationClass oN (f x) := by
  let _ : T1Space M := ChartedSpace.t1Space ThreeSpace M
  let _ : T1Space N := ChartedSpace.t1Space ThreeSpace N
  have hebij := (hloc.mfderivToContinuousLinearEquiv hn).bijective
  obtain ⟨Φ, hx, hfe⟩ := hloc
  have hex : f x = Φ x := hfe hx
  have hnear : (f : M → N) =ᶠ[𝓝 x] Φ :=
    Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hx) hfe
  have hder : mfderiv ThreeModel ThreeModel f x =
      mfderiv ThreeModel ThreeModel Φ x := hnear.mfderiv_eq
  have hΦbij : Function.Bijective (mfderiv ThreeModel ThreeModel Φ x) := by
    rw [← hder]
    exact hebij
  have hΦpos : PreservesTangentOrientationAt oM oN Φ x hΦbij := by
    unfold PreservesTangentOrientationAt at hpos ⊢
    have htransport (y : N) (hy : f x = y)
        (D : TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel y)
        (hD : D = mfderiv ThreeModel ThreeModel f x) (hDbij : Function.Bijective D) :
        Orientation.map (Fin 3) (LinearEquiv.ofBijective D.toLinearMap hDbij)
          (oM.orientation x) = oN.orientation y := by
      subst y
      subst D
      exact hpos
    exact htransport (Φ x) hex (mfderiv ThreeModel ThreeModel Φ x) hder.symm hΦbij
  have hnat := localOrientationClass_natural_partialDiffeomorph
    oM oN Φ hn x hx hΦpos
  have hmap := integralRelativeHomologyMap_eq_of_eqOn_openPartialHomeomorph
    3 f Φ.toOpenPartialHomeomorph x Φ.source Φ.open_source hx (Subset.refl _) hfe
    (show MapsTo f ({x}ᶜ : Set M) ({Φ x}ᶜ : Set N) by simpa only [← hex] using hf)
  have hclass := (LinearMap.congr_fun hmap (localOrientationClass oM x)).trans hnat
  have htransfer (y : N) (hxy : f x = y)
      (hfy : MapsTo f ({x}ᶜ : Set M) ({y}ᶜ : Set N))
      (hc : integralRelativeHomologyMap 3 f hfy (localOrientationClass oM x) =
        localOrientationClass oN y) :
      integralRelativeHomologyMap 3 f hf (localOrientationClass oM x) =
        localOrientationClass oN (f x) := by
    subst y
    exact hc
  exact htransfer (Φ x) hex _ hclass

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/LocalOrientationNaturality.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CollapseFundamentalClass.lean ======
section


section

attribute [local instance]
  DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.SmoothCutCapTransition.coreCharts
  DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.SmoothCutCapTransition.coreSmooth

noncomputable section

open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.GeometricCutoffRecord.ComparisonSupport

universe u

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  {G : GeometricCutoffRecord H i parameters}
  {c : ConnectedComponents (H.stage i.succ).Carrier} (K : G.ComparisonSupport c)

theorem rfs_whole_parent_map_isLocalDiffeomorphAt_childCore
    (x : G.transition.ChildCore c) (hx : (𝓡∂ 3).IsInteriorPoint x.1) :
    IsLocalDiffeomorphAt ThreeModel ThreeModel ∞ K.canonicalWholeParentMap
      (G.transition.childCoreIntoParent c x) := by
  let : ChartedSpace (EuclideanHalfSpace 3) (H.event i).old := (H.event i).oldCharts
  let : IsManifold (𝓡∂ 3) ∞ (H.event i).old := (H.event i).oldSmooth
  obtain ⟨U, hxU, σ, hσ, hσval, hσout⟩ := K.exists_smooth_survivor_lift x hx
  let f : U → (G.Child c).Carrier := fun y => K.canonicalWholeParentMap y.1
  let a : (H.event i).old → (H.stage i.castSucc).Carrier := fun z => z.1.1
  have ha : ContMDiff (𝓡∂ 3) ThreeModel ∞ a := (H.event i).old_induced.contMDiff
  have hout : (fun y : U => (f y).1) = (H.event i).oldOutput ∘ σ :=
    (funext hσout).symm
  have hf : ContMDiff ThreeModel ThreeModel ∞ f := by
    apply (ContMDiff.subtypeVal_comp_iff ((H.stage i.succ).componentOpen c) f).mp
    change ContMDiff ThreeModel ThreeModel ∞ (fun y : U => (f y).1)
    rw [hout]
    exact (H.event i).contMDiff_oldOutput.comp hσ
  have hσinj : ∀ y, Function.Injective (mfderiv ThreeModel (𝓡∂ 3) σ y) := by
    intro y v w hvw
    have hfun : a ∘ σ = (fun z : U => z.1.1) := funext hσval
    have hchain := mfderiv_comp y (ha.mdifferentiable (by simp) _) (hσ.mdifferentiable (by simp) y)
    rw [hfun] at hchain
    have hval : mfderiv ThreeModel ThreeModel (fun z : U => z.1.1) y =
        ContinuousLinearMap.id ℝ ThreeSpace := by
      have hh := mfderiv_comp y
        ((contMDiff_subtype_val (I := ThreeModel) (n := ∞)
          (U := (H.stage i.castSucc).componentOpen (G.transition.childParent c))).mdifferentiable (by simp) _)
        ((contMDiff_subtype_val (I := ThreeModel) (n := ∞) (U := U)).mdifferentiable (by simp) y)
      ext v
      have hv := DFunLike.congr_fun hh v
      exact hv.trans ((mfderiv_subtype_val_apply (I := ThreeModel)
        (M := (H.stage i.castSucc).Carrier)
        ((H.stage i.castSucc).componentOpen (G.transition.childParent c)) y.1
        (mfderiv ThreeModel ThreeModel (Subtype.val : U → (G.Parent c).Carrier) y v)).trans
        (mfderiv_subtype_val_apply (I := ThreeModel) (M := (G.Parent c).Carrier) U y v))
    rw [hval] at hchain
    have heq := congrArg (mfderiv (𝓡∂ 3) ThreeModel a (σ y)) hvw
    change ((mfderiv (𝓡∂ 3) ThreeModel a (σ y)).comp
      (mfderiv ThreeModel (𝓡∂ 3) σ y)) v =
      ((mfderiv (𝓡∂ 3) ThreeModel a (σ y)).comp
        (mfderiv ThreeModel (𝓡∂ 3) σ y)) w at heq
    rw [← hchain] at heq
    exact heq
  have hinj : ∀ y, Function.Injective (mfderiv ThreeModel ThreeModel f y) := by
    intro y v w hvw
    have hchain := mfderiv_comp y
      ((H.event i).contMDiff_oldOutput.mdifferentiable (by simp) (σ y))
      (hσ.mdifferentiable (by simp) y)
    have hproj := mfderiv_comp y
      ((contMDiff_subtype_val (I := ThreeModel) (n := ∞)
        (U := (H.stage i.succ).componentOpen c)).mdifferentiable (by simp) (f y))
      (hf.mdifferentiable (by simp) y)
    rw [← hout] at hchain
    have hcomp := hproj.symm.trans hchain
    apply hσinj y
    apply ((H.event i).oldOutput_mfderiv_bijective (σ y)).injective
    have hV := DFunLike.congr_fun hcomp v
    have hW := DFunLike.congr_fun hcomp w
    have hv1 := mfderiv_subtype_val_apply (I := ThreeModel) (M := (H.stage i.succ).Carrier)
      ((H.stage i.succ).componentOpen c) (f y) (mfderiv ThreeModel ThreeModel f y v)
    have hw1 := mfderiv_subtype_val_apply (I := ThreeModel) (M := (H.stage i.succ).Carrier)
      ((H.stage i.succ).componentOpen c) (f y) (mfderiv ThreeModel ThreeModel f y w)
    exact hV.symm.trans (hv1.trans (hvw.trans (hw1.symm.trans hW)))
  have hlocal : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
      f hf hinj rfl
  exact DifferentialGeometry.isLocalDiffeomorphAt_of_comp
    (f := (Subtype.val : U → (G.Parent c).Carrier))
    (g := K.canonicalWholeParentMap) (x := ⟨G.transition.childCoreIntoParent c x, hxU⟩)
    (hlocal ⟨_, hxU⟩)
    (DifferentialGeometry.isLocalDiffeomorph_subtype_val (I := ThreeModel) (U := U) ⟨_, hxU⟩)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.GeometricCutoffRecord.ComparisonSupport

end

end

section

attribute [local instance]
  DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.SmoothCutCapTransition.coreCharts
  DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.SmoothCutCapTransition.coreSmooth

noncomputable section

open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.GeometricCutoffRecord.ComparisonSupport

universe u

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  {G : GeometricCutoffRecord H i parameters}
  {c : ConnectedComponents (H.stage i.succ).Carrier} (K : G.ComparisonSupport c)

theorem rfs_whole_parent_map_preservesTangentOrientationAt_childCore
    (x : G.transition.ChildCore c) (hx : (𝓡∂ 3).IsInteriorPoint x.1) :
    ∃ hf : Function.Bijective (mfderiv ThreeModel ThreeModel K.canonicalWholeParentMap
      (G.transition.childCoreIntoParent c x)),
      PreservesTangentOrientationAt (G.Parent c).orientation (G.Child c).orientation
        K.canonicalWholeParentMap (G.transition.childCoreIntoParent c x) hf := by
  let : ChartedSpace (EuclideanHalfSpace 3) (H.event i).old := (H.event i).oldCharts
  let : IsManifold (𝓡∂ 3) ∞ (H.event i).old := (H.event i).oldSmooth
  obtain ⟨U, hxU, σ, hσ, hσval, hσout⟩ := K.exists_smooth_survivor_lift x hx
  let z : U := ⟨G.transition.childCoreIntoParent c x, hxU⟩
  let α : U → G.transition.trace.tubes.core := fun y => (σ y).1
  have hα : ContMDiff ThreeModel (𝓡∂ 3) ∞ α :=
    (H.event i).contMDiff_oldInclusion.comp hσ
  have hαz : α z = x.1 := Subtype.ext (hσval z)
  let a : G.transition.trace.tubes.core → (H.stage i.castSucc).Carrier := Subtype.val
  let j := G.transition.trace.capping.coreInclusion
  let F := K.canonicalWholeParentMap
  have hF : MDifferentiableAt ThreeModel ThreeModel F z.1 :=
    (K.rfs_whole_parent_map_isLocalDiffeomorphAt_childCore x hx).mdifferentiableAt (by simp)
  have hsrc : a ∘ α = (fun y : U => y.1.1) := funext hσval
  have hleft := mfderiv_comp z
    (G.transition.core_induced.contMDiff.mdifferentiable (by simp) (α z))
    (hα.mdifferentiable (by simp) z)
  have hsrcdiff := mfderiv_comp z
    ((contMDiff_subtype_val (I := ThreeModel) (n := ∞)
      (U := (H.stage i.castSucc).componentOpen (G.transition.childParent c))).mdifferentiable (by simp) z.1)
    ((contMDiff_subtype_val (I := ThreeModel) (n := ∞) (U := U)).mdifferentiable (by simp) z)
  have hsource (v : ThreeSpace) :
      mfderiv (𝓡∂ 3) ThreeModel a x.1 (mfderiv ThreeModel (𝓡∂ 3) α z v) = v := by
    have hv := DFunLike.congr_fun hleft v
    rw [hαz] at hv
    have hsid := DFunLike.congr_fun hsrcdiff v
    have hv1 := mfderiv_subtype_val_apply (I := ThreeModel) (M := (H.stage i.castSucc).Carrier)
      ((H.stage i.castSucc).componentOpen (G.transition.childParent c)) z.1
      (mfderiv ThreeModel ThreeModel (Subtype.val : U → (G.Parent c).Carrier) z v)
    have hv2 := mfderiv_subtype_val_apply (I := ThreeModel) (M := (G.Parent c).Carrier) U z v
    have hfun : (fun y : U => (↑(α y) : (H.stage i.castSucc).Carrier)) = (fun y : U => y.1.1) := hsrc
    have hsame := congrArg (fun q : U → (H.stage i.castSucc).Carrier =>
      mfderiv ThreeModel ThreeModel q z v) hfun
    exact hv.symm.trans (hsame.trans (hsid.trans (hv1.trans hv2)))
  have heq : (fun y : U => G.transition.presentation (j (α y))) =
      (fun y : U => (Sum.inl (F y.1).1 : (H.stage i.succ).Carrier ⊕ (H.event i).discarded.Carrier)) := by
    funext y
    rw [G.transition.presentation_eq, (H.event i).oldOutput_eq, hσout]
  have hj := mfderiv_comp z
    (G.transition.core_inclusion_smooth.contMDiff.mdifferentiable (by simp) (α z))
    (hα.mdifferentiable (by simp) z)
  have hp := mfderiv_comp z
    (G.transition.presentation.contMDiff.mdifferentiable (by simp) (j (α z)))
    ((G.transition.core_inclusion_smooth.contMDiff.comp hα).mdifferentiable (by simp) z)
  have hFu : MDifferentiableAt ThreeModel ThreeModel (fun y : U => F y.1) z :=
    hF.comp z ((contMDiff_subtype_val (I := ThreeModel) (n := ∞) (U := U)).mdifferentiable (by simp) z)
  have hFV := mfderiv_comp z
    ((contMDiff_subtype_val (I := ThreeModel) (n := ∞)
      (U := (H.stage i.succ).componentOpen c)).mdifferentiable (by simp) (F z.1)) hFu
  have hUF := mfderiv_comp z hF
    ((contMDiff_subtype_val (I := ThreeModel) (n := ∞) (U := U)).mdifferentiable (by simp) z)
  have hsum := mfderiv_comp z
    (hasMFDerivAt_inl (I := ThreeModel) (M := (H.stage i.succ).Carrier)
      (M' := (H.event i).discarded.Carrier) (p := Sum.inl (F z.1).1)).mdifferentiableAt
    (((contMDiff_subtype_val (I := ThreeModel) (n := ∞)
      (U := (H.stage i.succ).componentOpen c)).mdifferentiable (by simp) (F z.1)).comp z hFu)
  have hout (v : ThreeSpace) :
      mfderiv ThreeModel ThreeModel F z.1 v =
        mfderiv ThreeModel ThreeModel G.transition.presentation (j x.1)
          (mfderiv (𝓡∂ 3) ThreeModel j x.1 (mfderiv ThreeModel (𝓡∂ 3) α z v)) := by
    have hpv := DFunLike.congr_fun hp v
    have hjv := DFunLike.congr_fun hj v
    have hsame := congrArg (fun q : U → (H.stage i.succ).Carrier ⊕ (H.event i).discarded.Carrier =>
      mfderiv ThreeModel ThreeModel q z v) heq
    have hsv := DFunLike.congr_fun hsum v
    have hfv := DFunLike.congr_fun hFV v
    have huv := DFunLike.congr_fun hUF v
    rw [mfderiv_sumInl (p := Sum.inl (F z.1).1)] at hsv
    change mfderiv ThreeModel ThreeModel
      (G.transition.presentation ∘ G.transition.trace.capping.coreInclusion ∘ α) z v =
      mfderiv ThreeModel ThreeModel G.transition.presentation (j (α z))
        (mfderiv ThreeModel ThreeModel (j ∘ α) z v) at hpv
    change mfderiv ThreeModel ThreeModel (j ∘ α) z v =
      mfderiv (𝓡∂ 3) ThreeModel j (α z) (mfderiv ThreeModel (𝓡∂ 3) α z v) at hjv
    change mfderiv ThreeModel ThreeModel
      (Sum.inl ∘ Subtype.val ∘ fun y : U => F y.1) z v =
      mfderiv ThreeModel ThreeModel (Subtype.val ∘ fun y : U => F y.1) z v at hsv
    rw [hjv, hαz] at hpv
    have hv1 := mfderiv_subtype_val_apply (I := ThreeModel) (M := (H.stage i.succ).Carrier)
      ((H.stage i.succ).componentOpen c) (F z.1)
      (mfderiv ThreeModel ThreeModel (fun y : U => F y.1) z v)
    have hv2 := mfderiv_subtype_val_apply (I := ThreeModel) (M := (G.Parent c).Carrier) U z v
    exact (huv.trans (congrArg (mfderiv ThreeModel ThreeModel F z.1) hv2)).symm.trans
      (hv1.symm.trans (hfv.symm.trans (hsv.symm.trans (hsame.symm.trans hpv))))
  obtain ⟨hi, hjbij, hpos⟩ := G.transition.core_positive x.1 hx
  obtain ⟨hpbij, hppos⟩ := G.transition.presentation_positive (j x.1)
  let A := LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) ThreeModel a x.1).toLinearMap hi
  let B := LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) ThreeModel j x.1).toLinearMap hjbij
  let C := LinearEquiv.ofBijective
    (mfderiv ThreeModel ThreeModel G.transition.presentation (j x.1)).toLinearMap hpbij
  have hαinv (v : ThreeSpace) : mfderiv ThreeModel (𝓡∂ 3) α z v = A.symm v := by
    apply A.injective
    exact (hsource v).trans (A.apply_symm_apply v).symm
  have hf : Function.Bijective (mfderiv ThreeModel ThreeModel F z.1) := by
    have he : (fun v : ThreeSpace => mfderiv ThreeModel ThreeModel F z.1 v) =
        (fun v : ThreeSpace => C (B (A.symm v))) := by
      funext v
      exact (hout v).trans (congrArg (fun w => C (B w)) (hαinv v))
    change Function.Bijective (fun v : ThreeSpace => mfderiv ThreeModel ThreeModel F z.1 v)
    rw [he]
    exact C.bijective.comp (B.bijective.comp A.symm.bijective)
  refine ⟨hf, ?_⟩
  unfold PreservesTangentOrientationAt
  have hlin : LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel F z.1).toLinearMap hf =
      (A.symm.trans B).trans C := by
    ext v
    exact (hout v).trans (congrArg (fun w => C (B w)) (hαinv v))
  have hq : G.transition.presentation (j x.1) = Sum.inl (F z.1).1 := by
    rw [G.transition.presentation_eq, G.transition.childCoreInclusionFun_eq]
    exact congrArg (fun q : (G.Child c).Carrier => Sum.inl q.1)
      (K.rfs_whole_parent_map_childCore x).symm
  have hor := congrArg (Orientation.map (Fin 3) C) hpos
  have hor' : Orientation.map (Fin 3) ((A.symm.trans B).trans C)
      ((H.stage i.castSucc).orientation.orientation x.1.1) =
      Orientation.map (Fin 3) C ((H.event i).capped.orientation.orientation (j x.1)) :=
    (DifferentialGeometry.orientation_map_trans (A.symm.trans B) C
      ((H.stage i.castSucc).orientation.orientation x.1.1)).trans hor
  rw [hq] at hppos
  change Orientation.map (Fin 3) _ ((H.stage i.castSucc).orientation.orientation x.1.1) =
    (H.stage i.succ).orientation.orientation (F z.1).1
  rw [hlin]
  exact hor'.trans hppos

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.GeometricCutoffRecord.ComparisonSupport

end

end

section

noncomputable section

open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.GeometricCutoffRecord.ComparisonSupport

universe u

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  {G : GeometricCutoffRecord H i parameters}
  {c : ConnectedComponents (H.stage i.succ).Carrier} (K : G.ComparisonSupport c)

theorem rfs_whole_parent_map_fundamentalClass :
    integralHomologyMap 3 K.canonicalWholeParentMap
      (fundamentalClass (G.Parent c).orientation) =
      fundamentalClass (G.Child c).orientation := by
  let : ConnectedSpace (G.Child c).Carrier := (H.stage i.succ).component_connected c
  obtain ⟨x, hx, hfiber⟩ := K.exists_rfs_whole_parent_map_singleton_fiber
  let p := G.transition.childCoreIntoParent c x
  have heq : K.canonicalWholeParentMap p = G.transition.childCoreInclusion c x :=
    K.rfs_whole_parent_map_childCore x
  have hmaps : MapsTo K.canonicalWholeParentMap ({p}ᶜ)
      ({K.canonicalWholeParentMap p}ᶜ) := by
    intro z hz hzy
    apply hz
    have hzpre : z ∈ K.canonicalWholeParentMap ⁻¹' {G.transition.childCoreInclusion c x} := by
      exact hzy.trans heq
    rw [hfiber] at hzpre
    exact hzpre
  obtain ⟨_, hpos⟩ := K.rfs_whole_parent_map_preservesTangentOrientationAt_childCore x hx
  have hlocal := localOrientationClass_natural_of_isLocalDiffeomorphAt
    (G.Parent c).orientation (G.Child c).orientation (n := ∞) (by simp)
    K.canonicalWholeParentMap p
    (K.rfs_whole_parent_map_isLocalDiffeomorphAt_childCore x hx) hmaps hpos
  exact DifferentialGeometry.Topology.integralSingularHomologyMap_eq_of_relativeHomologyMap_eq
    3 K.canonicalWholeParentMap hmaps
    (fundamentalClass (G.Parent c).orientation) (fundamentalClass (G.Child c).orientation)
    (localOrientationClass (G.Parent c).orientation p)
    (localOrientationClass (G.Child c).orientation (K.canonicalWholeParentMap p))
    (fundamentalClass_local (G.Parent c).orientation p)
    (fundamentalClass_local (G.Child c).orientation (K.canonicalWholeParentMap p))
    hlocal (by
      intro a b hab
      obtain ⟨m, rfl⟩ := (fundamentalClass_generator (G.Child c).orientation).surjective a
      obtain ⟨n, rfl⟩ := (fundamentalClass_generator (G.Child c).orientation).surjective b
      change (absoluteToRelative (G.Child c).Carrier
        ({K.canonicalWholeParentMap p}ᶜ) 3).hom (m • fundamentalClass (G.Child c).orientation) =
        (absoluteToRelative (G.Child c).Carrier
          ({K.canonicalWholeParentMap p}ᶜ) 3).hom (n • fundamentalClass (G.Child c).orientation) at hab
      rw [map_zsmul, map_zsmul] at hab
      have hmn : m = n := (localOrientationClass_generator (G.Child c).orientation
        (K.canonicalWholeParentMap p)).injective (by
          simpa only [fundamentalClass_local] using hab)
      rw [hmn])


theorem rfs_whole_parent_map_orientedDegree :
    let : ConnectedSpace (G.Child c).Carrier := (H.stage i.succ).component_connected c
    orientedDegree (G.Parent c).orientation (G.Child c).orientation
      K.canonicalWholeParentMap = 1 := by
  let : ConnectedSpace (G.Child c).Carrier := (H.stage i.succ).component_connected c
  apply (orientedDegree_eq_iff (G.Parent c).orientation (G.Child c).orientation
    K.canonicalWholeParentMap 1).mpr
  simpa only [one_smul] using K.rfs_whole_parent_map_fundamentalClass

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.GeometricCutoffRecord.ComparisonSupport

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CollapseFundamentalClass.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildTerminalDistance.lean ======
section


attribute [local instance]
  DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.SmoothCutCapTransition.coreCharts
  DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.SmoothCutCapTransition.coreSmooth

noncomputable section

open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.GeometricCutoffRecord.ComparisonSupport

universe u

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  {G : GeometricCutoffRecord H i parameters}
  {c : ConnectedComponents (H.stage i.succ).Carrier} (K : G.ComparisonSupport c)

private theorem rfs_whole_parent_map_staticNeckPoint_of_nonneg (b : G.ChildBoundary c)
    (z : neckCentralDomain (G.static b.1).delta) (hz : 0 ≤ z.1.1.2) :
    K.canonicalWholeParentMap (G.staticNeckPoint c b z.1) = K.localCollapse b z := by
  obtain ⟨x, hx⟩ := G.staticNeckPoint_mem_childCore_range c b z.1 hz
  rw [← hx, K.rfs_whole_parent_map_childCore]
  apply Subtype.ext
  rw [K.localCollapse_eq b z, (G.static b.1).witness.collapse_retained z hz]
  let w : neckRetainedCollar (G.static b.1).delta := ⟨z.1.1, hz, z.2.2⟩
  have hpoint : ((G.static b.1).retainedPoint w).1 = x.1 := by
    apply Subtype.ext
    rw [(G.static b.1).retained_point_eq w z.1.2]
    exact congrArg Subtype.val hx.symm
  have hpres := (G.static b.1).retained_eq w
  rw [hpoint] at hpres
  exact (Sum.inl.inj ((G.transition.childCoreInclusionFun_eq c x).symm.trans hpres))

private theorem rfs_whole_parent_map_staticNeckPoint_of_level_le (b : G.ChildBoundary c)
    (z : neckCentralDomain (G.static b.1).delta) (hz : K.level b ≤ z.1.1.2) :
    K.canonicalWholeParentMap (G.staticNeckPoint c b z.1) = K.localCollapse b z := by
  by_cases h0 : 0 ≤ z.1.1.2
  · exact K.rfs_whole_parent_map_staticNeckPoint_of_nonneg b z h0
  · let w : Sphere 2 × ↑(Icc (K.level b) 0) := ⟨z.1.1.1, z.1.1.2, hz, (not_le.mp h0).le⟩
    have harg : K.collarParameter b w = z := by
      apply Subtype.ext
      apply Subtype.ext
      rw [K.collarParameter_eq]
    have hpoint : K.collar b w = G.staticNeckPoint c b z.1 := by
      apply Subtype.ext
      rw [K.collar_eq, harg]
      rfl
    rw [← hpoint, K.rfs_whole_parent_map_collar, harg]

private theorem exists_nhds_staticNeckPoint_eq_localCollapse (b : G.ChildBoundary c)
    (z : neckCentralDomain (G.static b.1).delta) (hz : K.level b < z.1.1.2)
    {U : Set (neckCentralDomain (G.static b.1).delta)} (hU : U ∈ 𝓝 z) :
    ∃ V ∈ 𝓝 (G.staticNeckPoint c b z.1), ∀ y ∈ V,
      ∃ w ∈ U, G.staticNeckPoint c b w.1 = y ∧
        K.canonicalWholeParentMap y = K.localCollapse b w := by
  obtain ⟨O, Φ, hO, -, -⟩ := G.exists_diffeomorph_range_staticNeck c b
  have hopen : _root_.Topology.IsOpenEmbedding (G.staticNeckPoint c b) :=
    ⟨(G.staticNeckPoint_isSmoothEmbedding c b).isEmbedding, hO ▸ O.isOpen⟩
  have hcentral : IsOpen (neckCentralDomain (G.static b.1).delta) :=
    (isOpen_lt continuous_const continuous_subtype_val.snd).inter
      (isOpen_lt continuous_subtype_val.snd continuous_const)
  have hopen' : _root_.Topology.IsOpenEmbedding
      (fun w : neckCentralDomain (G.static b.1).delta => G.staticNeckPoint c b w.1) :=
    hopen.comp hcentral.isOpenEmbedding_subtypeVal
  let S : Set (neckCentralDomain (G.static b.1).delta) := {w | K.level b < w.1.1.2}
  have hS : IsOpen S :=
    isOpen_lt continuous_const (continuous_subtype_val.comp continuous_subtype_val).snd
  refine ⟨(fun w : neckCentralDomain (G.static b.1).delta => G.staticNeckPoint c b w.1) ''
      (U ∩ S), hopen'.isOpenMap.image_mem_nhds (Filter.inter_mem hU (hS.mem_nhds hz)), ?_⟩
  rintro y ⟨w, hw, rfl⟩
  exact ⟨w, hw.1, rfl, K.rfs_whole_parent_map_staticNeckPoint_of_level_le b w hw.2.le⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.GeometricCutoffRecord.ComparisonSupport

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.GeometricCutoffRecord.ComparisonSupport

universe u

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  {G : GeometricCutoffRecord H i parameters}
  {c : ConnectedComponents (H.stage i.succ).Carrier} (K : G.ComparisonSupport c)

private theorem localCollapse_eq_tip_of_le (b : G.ChildBoundary c)
    (w : Sphere 2 × ↑(Icc (K.level b) 0))
    (hw : (w.2 : ℝ) ≤ (G.static b.1).witness.tipCoordinate) :
    K.localCollapse b (K.collarParameter b w) = K.tip b := by
  apply Subtype.ext
  rw [K.localCollapse_eq, K.tip_eq]
  congr 1
  apply (G.static b.1).witness.collapse_tip
  have heq := congrArg Prod.snd (K.collarParameter_eq b w)
  exact heq ▸ hw

private theorem collar_level_mem_exterior (b : G.ChildBoundary c) (y : Sphere 2) :
    K.collar b (y, ⟨K.level b, le_rfl, (K.level_negative b).le⟩) ∈
      (K.exterior.exterior (K.boundaryLabel b)).region := by
  have hb : K.collar b (y, ⟨K.level b, le_rfl, (K.level_negative b).le⟩) ∈
      (Subtype.val : K.support.region → (G.Parent c).Carrier) ''
        range (K.support.sphere (K.boundaryLabel b)) := by
    rw [K.boundary_eq b]
    exact mem_range_self y
  rw [← K.exterior.intersection] at hb
  exact hb.1

private theorem collar_level_notMem_core (b : G.ChildBoundary c) (y : Sphere 2) :
    K.collar b (y, ⟨K.level b, le_rfl, (K.level_negative b).le⟩) ∉
      range (G.transition.childCoreIntoParent c) := by
  intro hx
  have hi : K.collar b (y, ⟨K.level b, le_rfl, (K.level_negative b).le⟩) ∈
      range (K.collar b) ∩ range (G.transition.childCoreIntoParent c) :=
    ⟨mem_range_self _, hx⟩
  rw [K.collar_core_intersection] at hi
  obtain ⟨y', hy'⟩ := hi
  have hcoord := congrArg (fun w : Sphere 2 × ↑(Icc (K.level b) 0) => (w.2 : ℝ))
    (K.collar_injective b hy')
  exact (ne_of_lt (K.level_negative b)) hcoord.symm

private theorem rfs_whole_parent_map_eventually_eq_tip_at_collar_level
    (b : G.ChildBoundary c) (y : Sphere 2) :
    ∀ᶠ x in 𝓝 (K.collar b (y, ⟨K.level b, le_rfl, (K.level_negative b).le⟩)),
      K.canonicalWholeParentMap x = K.tip b := by
  classical
  let : Fintype K.support.Boundary := K.support.finiteBoundary
  let upper : Set (Sphere 2 × ↑(Icc (K.level b) 0)) :=
    {w | (G.static b.1).witness.tipCoordinate ≤ (w.2 : ℝ)}
  have hupper : IsClosed (K.collar b '' upper) := by
    apply (K.collar_isClosedEmbedding b).isClosedMap
    exact isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
  let bad : Set (G.Parent c).Carrier :=
    range (G.transition.childCoreIntoParent c) ∪
      ((⋃ d : {d : G.ChildBoundary c // d ≠ b}, range (K.collar d.1)) ∪
        ((⋃ e : {e : K.support.Boundary // e ≠ K.boundaryLabel b},
          (K.exterior.exterior e.1).region) ∪ K.collar b '' upper))
  have hbad : IsClosed bad :=
    (isClosed_range_childCoreIntoParentFun (G := G) (c := c)).union
      ((isClosed_iUnion_of_finite fun d : {d : G.ChildBoundary c // d ≠ b} =>
        (K.collar_isClosedEmbedding d.1).isClosed_range).union
        ((isClosed_iUnion_of_finite fun e : {e : K.support.Boundary // e ≠ K.boundaryLabel b} =>
          (K.exterior.exterior e.1).compact.isClosed).union
          hupper))
  have hnot : K.collar b (y, ⟨K.level b, le_rfl, (K.level_negative b).le⟩) ∉ bad := by
    rintro (hcore | hcollar | hext | hu)
    · exact K.collar_level_notMem_core b y hcore
    · obtain ⟨d, hd⟩ := mem_iUnion.mp hcollar
      exact disjoint_left.mp (K.collar_disjoint (Ne.symm d.2)) (mem_range_self _) hd
    · obtain ⟨e, he⟩ := mem_iUnion.mp hext
      exact disjoint_left.mp (K.exterior.disjoint (Ne.symm e.2))
        (K.collar_level_mem_exterior b y) he
    · obtain ⟨w, hw, heq⟩ := hu
      have hw' := K.collar_injective b heq
      have hcoord := congrArg (fun w : Sphere 2 × ↑(Icc (K.level b) 0) => (w.2 : ℝ)) hw'
      have hle : (G.static b.1).witness.tipCoordinate ≤ K.level b := by
        change (G.static b.1).witness.tipCoordinate ≤ (w.2 : ℝ) at hw
        change (w.2 : ℝ) = K.level b at hcoord
        exact hcoord ▸ hw
      exact (not_le.mpr (K.level_below_tip b)) hle
  filter_upwards [hbad.isOpen_compl.mem_nhds hnot] with x hx
  have hxcore : x ∉ range (G.transition.childCoreIntoParent c) :=
    fun h => hx (Or.inl h)
  have hxc : ∀ d : {d : G.ChildBoundary c // d ≠ b}, x ∉ range (K.collar d.1) :=
    fun d h => hx (Or.inr (Or.inl (mem_iUnion.mpr ⟨d, h⟩)))
  have hxe : ∀ e : {e : K.support.Boundary // e ≠ K.boundaryLabel b},
      x ∉ (K.exterior.exterior e.1).region :=
    fun e h => hx (Or.inr (Or.inr (Or.inl (mem_iUnion.mpr ⟨e, h⟩))))
  have hxu : x ∉ K.collar b '' upper :=
    fun h => hx (Or.inr (Or.inr (Or.inr h)))
  have hcover : x ∈ K.support.region ∪ ⋃ e, (K.exterior.exterior e).region := by
    rw [K.exterior.cover]
    trivial
  rcases hcover with hsupport | hext
  · rw [K.support_eq] at hsupport
    rcases hsupport with hcore | hcollar
    · exact (hxcore hcore).elim
    · obtain ⟨d, w, hw⟩ := mem_iUnion.mp hcollar
      have hdb : d = b := by
        by_contra hne
        exact hxc ⟨d, hne⟩ ⟨w, hw⟩
      subst d
      rw [← hw, K.rfs_whole_parent_map_collar]
      apply K.localCollapse_eq_tip_of_le
      exact (not_le.mp (fun hu => hxu ⟨w, hu, hw⟩)).le
  · obtain ⟨e, he⟩ := mem_iUnion.mp hext
    have heb : e = K.boundaryLabel b := by
      by_contra hne
      exact hxe ⟨e, hne⟩ he
    apply K.rfs_whole_parent_map_eq_tip_of_mem_exterior b
    rwa [heb] at he

private theorem rfs_whole_parent_map_eventually_eq_tip_of_mem_exterior
    (b : G.ChildBoundary c) {x : (G.Parent c).Carrier}
    (hx : x ∈ (K.exterior.exterior (K.boundaryLabel b)).region) :
    ∀ᶠ y in 𝓝 x, K.canonicalWholeParentMap y = K.tip b := by
  by_cases hxR : x ∈ K.support.region
  · have hboundary : x ∈ (Subtype.val : K.support.region → (G.Parent c).Carrier) ''
        range (K.support.sphere (K.boundaryLabel b)) := by
      rw [← K.exterior.intersection]
      exact ⟨hx, hxR⟩
    rw [K.boundary_eq b] at hboundary
    obtain ⟨y, rfl⟩ := hboundary
    exact K.rfs_whole_parent_map_eventually_eq_tip_at_collar_level b y
  · obtain ⟨U, hU, heq⟩ := K.rfs_whole_parent_map_locallyConstant_of_notMem hxR
    filter_upwards [hU] with y hy
    exact (heq y hy).trans (K.rfs_whole_parent_map_eq_tip_of_mem_exterior b hx)

private theorem rfs_whole_parent_map_locallyConstant_of_mem_exterior
    (b : G.ChildBoundary c) {x : (G.Parent c).Carrier}
    (hx : x ∈ (K.exterior.exterior (K.boundaryLabel b)).region) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, K.canonicalWholeParentMap y = K.canonicalWholeParentMap x := by
  refine ⟨{y | K.canonicalWholeParentMap y = K.tip b},
    K.rfs_whole_parent_map_eventually_eq_tip_of_mem_exterior b hx, ?_⟩
  intro y hy
  exact hy.trans (K.rfs_whole_parent_map_eq_tip_of_mem_exterior b hx).symm

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.GeometricCutoffRecord.ComparisonSupport

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.GeometricCutoffRecord

universe u

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  {G : GeometricCutoffRecord H i parameters}
  {c : ConnectedComponents (H.stage i.succ).Carrier}

namespace ComparisonSupport

variable (K : G.ComparisonSupport c)

private theorem localCollapse_edist_le (b : G.ChildBoundary c)
    (y z : neckCentralDomain (G.static b.1).delta) :
    riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
        (K.localCollapse b y) (K.localCollapse b z) ≤
      riemannianEDistOf (G.static b.1).witness.metric
        ((G.static b.1).witness.collapse y) ((G.static b.1).witness.collapse z) := by
  rw [(H.stage i.succ).edistOf_componentMetric]
  rw [K.localCollapse_eq b y, K.localCollapse_eq b z]
  exact G.inclusion_edist_le c b _ _

end ComparisonSupport

theorem local_terminal_edist_comparison_iff_local_terminal_distance_control
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c) :
    G.LocalTerminalEDistComparison Kc ↔
      ∀ c, (Kc c).LocalTerminalDistanceControl (Kc c).canonicalWholeParentMap := by
  constructor
  · intro h c
    exact ComparisonSupport.localTerminalDistanceControl_of_localTerminalEDistComparison Kc h
  · intro h c x hx
    obtain ⟨U, hU, hterm, hdist⟩ := h c x hx
    refine ⟨U, hU, hterm, fun y hy z hz hy' hz' => ?_⟩
    rw [(H.stage i.succ).edistOf_componentMetric]
    exact hdist y hy z hz hy' hz'

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.GeometricCutoffRecord

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.GeometricCutoffRecord.ComparisonSupport

universe u

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  {G : GeometricCutoffRecord H i parameters}
  {c : ConnectedComponents (H.stage i.succ).Carrier} (K : G.ComparisonSupport c)

private theorem mem_interior_childCore_range_or_collar (x : (G.Parent c).Carrier)
    (hx : x ∈ K.support.region) :
    (∃ y : G.transition.ChildCore c, (𝓡∂ 3).IsInteriorPoint y.1 ∧
      G.transition.childCoreIntoParent c y = x) ∨
    ∃ b : G.ChildBoundary c, ∃ w : Sphere 2 × Icc (K.level b) 0, K.collar b w = x := by
  rw [K.support_eq] at hx
  rcases hx with ⟨y, rfl⟩ | hx
  · by_cases hy : (𝓡∂ 3).IsInteriorPoint y.1
    · exact Or.inl ⟨y, hy, rfl⟩
    · obtain ⟨b, v, hv⟩ := G.exists_childCore_boundary_sphere_of_not_interior c y hy
      refine Or.inr ⟨b, (v, ⟨0, (K.level_negative b).le, le_rfl⟩), ?_⟩
      apply Subtype.ext
      rw [K.collar_eq]
      have harg : K.collarParameter b (v, ⟨0, (K.level_negative b).le, le_rfl⟩) =
          G.collarParameter c b (v, ⟨0, (G.comparisonLevel_negative c b).le, le_rfl⟩) := by
        apply Subtype.ext
        apply Subtype.ext
        rw [K.collarParameter_eq, G.collarParameter_apply]
      rw [harg]
      have hzero := G.collarChartFun_zero_eq_boundarySphere c b v
      exact hzero.trans (congrArg (fun z : G.transition.trace.tubes.core => z.1) hv)
  · obtain ⟨b, w, hw⟩ := Set.mem_iUnion.mp hx
    exact Or.inr ⟨b, w, hw⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.GeometricCutoffRecord.ComparisonSupport

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.GeometricCutoffRecord.ComparisonSupport
universe u
variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  {G : GeometricCutoffRecord H i parameters}
  {c : ConnectedComponents (H.stage i.succ).Carrier} (K : G.ComparisonSupport c)

private theorem exists_terminal_smooth_survivor_lift (x : G.transition.ChildCore c)
    (hx : (𝓡∂ 3).IsInteriorPoint x.1) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (H.event i).old := (H.event i).oldCharts
    ∃ U : TopologicalSpace.Opens (H.event i).incoming.terminalRegularOpen,
      (H.event i).oldTerminal ⟨x.1, childCore_subset_old x⟩ ∈ U ∧
      ∃ σ : U → (H.event i).old,
        ContMDiff ThreeModel (𝓡∂ 3) ∞ σ ∧
        (∀ y, (H.event i).oldTerminal (σ y) = y.1) ∧
        ∀ y, ∃ z : (G.Parent c).Carrier, z.1 = y.1.1 ∧
          (H.event i).oldOutput (σ y) = (K.canonicalWholeParentMap z).1 := by
  classical
  let : ChartedSpace (EuclideanHalfSpace 3) (H.event i).old := (H.event i).oldCharts
  let : IsManifold (𝓡∂ 3) ∞ (H.event i).old := (H.event i).oldSmooth
  obtain ⟨V, hxV, σ, hσ, hσval, hσout⟩ := K.exists_smooth_survivor_lift x hx
  let W : Set (H.stage i.castSucc).Carrier := Subtype.val '' (V : Set (G.Parent c).Carrier)
  have hWopen : IsOpen W := ((H.stage i.castSucc).componentOpen
    (G.transition.childParent c)).isOpen.isOpenMap_subtype_val _ V.isOpen
  let U : TopologicalSpace.Opens (H.event i).incoming.terminalRegularOpen :=
    ⟨Subtype.val ⁻¹' W, hWopen.preimage continuous_subtype_val⟩
  have hxU : (H.event i).oldTerminal ⟨x.1, childCore_subset_old x⟩ ∈ U := by
    change ((H.event i).oldTerminal ⟨x.1, childCore_subset_old x⟩).1 ∈ W
    rw [(H.event i).oldTerminal_eq]
    exact ⟨G.transition.childCoreIntoParent c x, hxV, rfl⟩
  have hρ : ∀ y : U, ∃ z : V, z.1.1 = y.1.1 := by
    intro y
    obtain ⟨z, hz, hzy⟩ := y.2
    exact ⟨⟨z, hz⟩, hzy⟩
  choose ρ hρval using hρ
  have hρcomp : ((fun z : V => z.1.1) ∘ ρ) = (fun y : U => y.1.1) := funext hρval
  have hρsmooth : ContMDiff ThreeModel ThreeModel ∞ ρ := by
    intro y
    apply (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (P := ContDiffWithinAtProp ThreeModel ThreeModel ∞) ρ univ y).mp
    apply (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (P := ContDiffWithinAtProp ThreeModel ThreeModel ∞)
      (Subtype.val ∘ ρ) univ y).mp
    have hbase : ContMDiff ThreeModel ThreeModel ∞ (fun y : U => y.1.1) :=
      (contMDiff_subtype_val (U := (H.event i).incoming.terminalRegularOpen)).comp
        (contMDiff_subtype_val (U := U))
    have hbase' : ContMDiff ThreeModel ThreeModel ∞ ((fun z : V => z.1.1) ∘ ρ) :=
      hρcomp ▸ hbase
    exact hbase' y
  refine ⟨U, hxU, σ ∘ ρ, hσ.comp hρsmooth, ?_, ?_⟩
  · intro y
    apply Subtype.ext
    exact ((H.event i).oldTerminal_eq (σ (ρ y))).trans ((hσval (ρ y)).trans (hρval y))
  · intro y
    exact ⟨(ρ y).1, hρval y, hσout (ρ y)⟩

private theorem terminal_lift_inner_eq
    (U : TopologicalSpace.Opens (H.event i).incoming.terminalRegularOpen)
    (σ : U → (H.event i).old)
    (hσ : letI : ChartedSpace (EuclideanHalfSpace 3) (H.event i).old := (H.event i).oldCharts
      ContMDiff ThreeModel (𝓡∂ 3) ∞ σ)
    (hterm : ∀ y, (H.event i).oldTerminal (σ y) = y.1)
    (y : U) (v w : TangentSpace ThreeModel y) :
    (H.event i).outputMetric.inner ((H.event i).oldOutput (σ y))
        (mfderiv ThreeModel ThreeModel ((H.event i).oldOutput ∘ σ) y v)
        (mfderiv ThreeModel ThreeModel ((H.event i).oldOutput ∘ σ) y w) =
      ((H.event i).terminal.metric.restrictOpen U).inner y v w := by
  let : ChartedSpace (EuclideanHalfSpace 3) (H.event i).old := (H.event i).oldCharts
  change (H.event i).outputMetric.inner ((H.event i).oldOutput (σ y))
    (mfderiv ThreeModel ThreeModel ((H.event i).oldOutput ∘ σ) y v)
    (mfderiv ThreeModel ThreeModel ((H.event i).oldOutput ∘ σ) y w) = _
  have hO := mfderiv_comp y ((H.event i).contMDiff_oldOutput.mdifferentiableAt (by simp))
    (hσ.mdifferentiableAt (by simp))
  have hT := mfderiv_comp y
    ((H.event i).oldTerminal_isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp))
    (hσ.mdifferentiableAt (by simp))
  have hfT : ((H.event i).oldTerminal ∘ σ) = Subtype.val := funext hterm
  rw [hfT, DifferentialGeometry.mfderiv_subtype_val] at hT
  have hv : mfderiv (𝓡∂ 3) ThreeModel (H.event i).oldTerminal (σ y)
      (mfderiv ThreeModel (𝓡∂ 3) σ y v) = v := by
    exact (congrArg (fun A : ThreeSpace →L[ℝ] ThreeSpace => A v) hT).symm
  have hw : mfderiv (𝓡∂ 3) ThreeModel (H.event i).oldTerminal (σ y)
      (mfderiv ThreeModel (𝓡∂ 3) σ y w) = w := by
    exact (congrArg (fun A : ThreeSpace →L[ℝ] ThreeSpace => A w) hT).symm
  rw [hO]
  change (H.event i).outputMetric.inner ((H.event i).oldOutput (σ y))
      (mfderiv (𝓡∂ 3) ThreeModel (H.event i).oldOutput (σ y)
        (mfderiv ThreeModel (𝓡∂ 3) σ y v))
      (mfderiv (𝓡∂ 3) ThreeModel (H.event i).oldOutput (σ y)
        (mfderiv ThreeModel (𝓡∂ 3) σ y w)) = _
  rw [← (H.event i).old_metric_eq, hv, hw, hterm]
  rfl

private theorem terminal_lift_edist_le
    (U : TopologicalSpace.Opens (H.event i).incoming.terminalRegularOpen)
    (σ : U → (H.event i).old)
    (hσ : letI : ChartedSpace (EuclideanHalfSpace 3) (H.event i).old := (H.event i).oldCharts
      ContMDiff ThreeModel (𝓡∂ 3) ∞ σ)
    (hterm : ∀ y, (H.event i).oldTerminal (σ y) = y.1)
    (y z : U) :
    riemannianEDistOf (H.event i).outputMetric ((H.event i).oldOutput (σ y))
        ((H.event i).oldOutput (σ z)) ≤
      riemannianEDistOf ((H.event i).terminal.metric.restrictOpen U) y z := by
  let : ChartedSpace (EuclideanHalfSpace 3) (H.event i).old := (H.event i).oldCharts
  let f : U → (H.stage i.succ).Carrier := (H.event i).oldOutput ∘ σ
  have hf : ContMDiff ThreeModel ThreeModel ∞ f := (H.event i).contMDiff_oldOutput.comp hσ
  have hpres := terminal_lift_inner_eq (H := H) (i := i) U σ hσ hterm
  have hinj : ∀ y, Function.Injective (mfderiv ThreeModel ThreeModel f y) := by
    intro y v w hvw
    have hzero : mfderiv ThreeModel ThreeModel f y (v - w) = 0 := by
      rw [map_sub, hvw, sub_self]
    have heq := hpres y (v - w) (v - w)
    change (H.event i).outputMetric.inner (f y)
      (mfderiv ThreeModel ThreeModel f y (v - w))
      (mfderiv ThreeModel ThreeModel f y (v - w)) = _ at heq
    rw [hzero, map_zero] at heq
    by_contra hne
    exact (ne_of_gt (((H.event i).terminal.metric.restrictOpen U).pos y (v - w)
      (sub_ne_zero.mpr hne))) heq.symm
  have hlocal : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv f hf hinj rfl
  have hdist := DifferentialGeometry.Geometry.Metric.edistOf_le_of_quad_of_localDiffeomorph
    ((H.event i).terminal.metric.restrictOpen U) (H.event i).outputMetric f hlocal
    (c := 1) (by norm_num) (fun y v => (hpres y v v).le.trans_eq (one_mul _).symm) y z
  change riemannianEDistOf (H.event i).outputMetric (f y) (f z) ≤ _
  simpa only [Real.sqrt_one, ENNReal.ofReal_one, one_mul] using hdist

private theorem exists_nhds_terminal_edist_le_of_core_interior (x : G.transition.ChildCore c)
    (hx : (𝓡∂ 3).IsInteriorPoint x.1) :
    ∃ W ∈ 𝓝 (G.transition.childCoreIntoParent c x),
      (∀ y ∈ W, y.1 ∈ (H.event i).incoming.terminalRegularRegion) ∧
      ∀ y ∈ W, ∀ z ∈ W,
        ∀ hy : y.1 ∈ (H.event i).incoming.terminalRegularRegion,
        ∀ hz : z.1 ∈ (H.event i).incoming.terminalRegularRegion,
        riemannianEDistOf (H.event i).outputMetric
            (K.canonicalWholeParentMap y).1 (K.canonicalWholeParentMap z).1 ≤
          riemannianEDistOf (H.event i).terminal.metric ⟨y.1, hy⟩ ⟨z.1, hz⟩ := by
  classical
  let : ChartedSpace (EuclideanHalfSpace 3) (H.event i).old := (H.event i).oldCharts
  let : IsManifold (𝓡∂ 3) ∞ (H.event i).old := (H.event i).oldSmooth
  obtain ⟨U, hxU, σ, hσ, hterm, hout⟩ := K.exists_terminal_smooth_survivor_lift x hx
  let p := (H.event i).oldTerminal ⟨x.1, childCore_subset_old x⟩
  obtain ⟨V, hV, hdist⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_mem_nhds_riemannianEDistOf_restrictOpen_eq
      (H.event i).terminal.metric U ⟨p, hxU⟩
  obtain ⟨O, hOV, hOopen, hpO⟩ := mem_nhds_iff.mp
    (Filter.inter_mem hV (U.isOpen.mem_nhds hxU))
  let A : Set (H.stage i.castSucc).Carrier := Subtype.val '' O
  have hAopen : IsOpen A :=
    (H.event i).incoming.terminalRegularOpen.isOpen.isOpenMap_subtype_val _ hOopen
  let W : Set (G.Parent c).Carrier := Subtype.val ⁻¹' A
  have hWopen : IsOpen W := hAopen.preimage continuous_subtype_val
  have hpval : p.1 = (G.transition.childCoreIntoParent c x).1 := (H.event i).oldTerminal_eq _
  have hxW : G.transition.childCoreIntoParent c x ∈ W := ⟨p, hpO, hpval⟩
  refine ⟨W, hWopen.mem_nhds hxW, ?_, ?_⟩
  · intro y hy
    obtain ⟨q, _, hqy⟩ := hy
    exact hqy ▸ q.2
  · intro y hy z hz hy' hz'
    obtain ⟨q, hqO, hqy⟩ := hy
    obtain ⟨r, hrO, hrz⟩ := hz
    have hqU := (hOV hqO).2
    have hrU := (hOV hrO).2
    obtain ⟨y', hy'val, hy'out⟩ := hout ⟨q, hqU⟩
    obtain ⟨z', hz'val, hz'out⟩ := hout ⟨r, hrU⟩
    have hyy : y' = y := Subtype.ext (hy'val.trans hqy)
    have hzz : z' = z := Subtype.ext (hz'val.trans hrz)
    rw [hyy] at hy'out
    rw [hzz] at hz'out
    have hb := terminal_lift_edist_le U σ hσ hterm ⟨q, hqU⟩ ⟨r, hrU⟩
    rw [hy'out, hz'out, hdist ⟨q, hqU⟩ ⟨r, hrU⟩ (hOV hqO).1 (hOV hrO).1] at hb
    have hqq : q = ⟨y.1, hy'⟩ := Subtype.ext hqy
    have hrr : r = ⟨z.1, hz'⟩ := Subtype.ext hrz
    simpa only [hqq, hrr] using hb

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.GeometricCutoffRecord.ComparisonSupport

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.GeometricCutoffRecord.ComparisonSupport

universe u

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  {G : GeometricCutoffRecord H i parameters}
  {c : ConnectedComponents (H.stage i.succ).Carrier} (K : G.ComparisonSupport c)

private theorem exists_nhds_terminal_edist_le_of_level_lt (b : G.ChildBoundary c)
    (p : neckCentralDomain (G.static b.1).delta) (hp : K.level b < p.1.1.2) :
    ∃ U ∈ 𝓝 (G.staticNeckPoint c b p.1),
      (∀ y ∈ U, y.1 ∈ (H.event i).incoming.terminalRegularRegion) ∧
      ∀ y ∈ U, ∀ z ∈ U,
        ∀ hy : y.1 ∈ (H.event i).incoming.terminalRegularRegion,
        ∀ hz : z.1 ∈ (H.event i).incoming.terminalRegularRegion,
        riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
            (K.canonicalWholeParentMap y) (K.canonicalWholeParentMap z) ≤
          riemannianEDistOf (H.event i).terminal.metric ⟨y.1, hy⟩ ⟨z.1, hz⟩ := by
  obtain ⟨V, hV, hdist⟩ :=
    (G.static b.1).witness.exists_mem_nhds_collapse_riemannianEDistOf_le p
  obtain ⟨U, hU, hmap⟩ := K.exists_nhds_staticNeckPoint_eq_localCollapse b p hp hV
  refine ⟨U, hU, ?_, ?_⟩
  · intro y hy
    obtain ⟨q, _, hq, _⟩ := hmap y hy
    rw [← hq]
    exact ((G.static b.1).neck.chart q.1).2
  · intro y hy z hz hy' hz'
    obtain ⟨q, hqV, hqy, hqmap⟩ := hmap y hy
    obtain ⟨r, hrV, hrz, hrmap⟩ := hmap z hz
    rw [hqmap, hrmap]
    have hq : (G.static b.1).neck.chart q.1 = ⟨y.1, hy'⟩ :=
      Subtype.ext (congrArg (fun a : (G.Parent c).Carrier => a.1) hqy)
    have hr : (G.static b.1).neck.chart r.1 = ⟨z.1, hz'⟩ :=
      Subtype.ext (congrArg (fun a : (G.Parent c).Carrier => a.1) hrz)
    exact (K.localCollapse_edist_le b q r).trans (by simpa only [hq, hr] using hdist q hqV r hrV)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.GeometricCutoffRecord.ComparisonSupport

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.GeometricCutoffRecord.ComparisonSupport

universe u

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  {G : GeometricCutoffRecord H i parameters}
  {c : ConnectedComponents (H.stage i.succ).Carrier} (K : G.ComparisonSupport c)

private theorem exists_nhds_terminal_edist_le_at_collar_level (b : G.ChildBoundary c) (p : Sphere 2) :
    ∃ U ∈ 𝓝 (K.collar b (p, ⟨K.level b, le_rfl, (K.level_negative b).le⟩)),
      (∀ y ∈ U, y.1 ∈ (H.event i).incoming.terminalRegularRegion) ∧
      ∀ y ∈ U, ∀ z ∈ U,
        ∀ hy : y.1 ∈ (H.event i).incoming.terminalRegularRegion,
        ∀ hz : z.1 ∈ (H.event i).incoming.terminalRegularRegion,
        riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
            (K.canonicalWholeParentMap y) (K.canonicalWholeParentMap z) ≤
          riemannianEDistOf (H.event i).terminal.metric ⟨y.1, hy⟩ ⟨z.1, hz⟩ := by
  let x := K.collar b (p, ⟨K.level b, le_rfl, (K.level_negative b).le⟩)
  have hboundary : x ∈ (Subtype.val : K.support.region → (G.Parent c).Carrier) ''
      Set.range (K.support.sphere (K.boundaryLabel b)) := by
    rw [K.boundary_eq]
    exact Set.mem_range_self p
  have hboth : x ∈ (K.exterior.exterior (K.boundaryLabel b)).region ∩ K.support.region := by
    rwa [K.exterior.intersection]
  have hterminal := K.support_terminal x hboth.2
  obtain ⟨V, hV, hconst⟩ := K.rfs_whole_parent_map_locallyConstant_of_mem_exterior b hboth.1
  let W := {y : (G.Parent c).Carrier | y.1 ∈ (H.event i).incoming.terminalRegularRegion}
  have hW : W ∈ 𝓝 x :=
    ((H.event i).incoming.terminalRegularRegion_isOpen.preimage continuous_subtype_val).mem_nhds
      hterminal
  refine ⟨V ∩ W, Filter.inter_mem hV hW, fun _ hy => hy.2, ?_⟩
  intro y hy z hz hy' hz'
  rw [hconst y hy.1, hconst z hz.1, riemannianEDistOf_self]
  exact bot_le

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.GeometricCutoffRecord.ComparisonSupport

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.GeometricCutoffRecord.ComparisonSupport

universe u

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  {G : GeometricCutoffRecord H i parameters}
  {c : ConnectedComponents (H.stage i.succ).Carrier} (K : G.ComparisonSupport c)

private theorem exists_nhds_terminal_edist_le_on_collar (b : G.ChildBoundary c)
    (p : Sphere 2 × Icc (K.level b) 0) :
    ∃ U ∈ 𝓝 (K.collar b p),
      (∀ y ∈ U, y.1 ∈ (H.event i).incoming.terminalRegularRegion) ∧
      ∀ y ∈ U, ∀ z ∈ U,
        ∀ hy : y.1 ∈ (H.event i).incoming.terminalRegularRegion,
        ∀ hz : z.1 ∈ (H.event i).incoming.terminalRegularRegion,
        riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
            (K.canonicalWholeParentMap y) (K.canonicalWholeParentMap z) ≤
          riemannianEDistOf (H.event i).terminal.metric ⟨y.1, hy⟩ ⟨z.1, hz⟩ := by
  rcases lt_or_eq_of_le p.2.2.1 with hp | hp
  · have hpoint : G.staticNeckPoint c b (K.collarParameter b p).1 = K.collar b p := by
      apply Subtype.ext
      exact (K.collar_eq b p).symm
    have hcoord : K.level b < (K.collarParameter b p).1.1.2 := by
      rw [K.collarParameter_eq]
      exact hp
    exact hpoint ▸ K.exists_nhds_terminal_edist_le_of_level_lt b (K.collarParameter b p) hcoord
  · have hp' : p = (p.1, ⟨K.level b, le_rfl, (K.level_negative b).le⟩) :=
      Prod.ext rfl (Subtype.ext hp.symm)
    rw [hp']
    exact K.exists_nhds_terminal_edist_le_at_collar_level b p.1

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.GeometricCutoffRecord.ComparisonSupport

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.GeometricCutoffRecord

universe u

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)

theorem ComparisonSupport.rfs_whole_parent_map_localTerminalDistanceControl
    {c : ConnectedComponents (H.stage i.succ).Carrier} (K : G.ComparisonSupport c) :
    K.LocalTerminalDistanceControl K.canonicalWholeParentMap := by
  intro x hx
  obtain (⟨y, hy, rfl⟩ | ⟨b, p, rfl⟩) := K.mem_interior_childCore_range_or_collar x hx
  · exact K.exists_nhds_terminal_edist_le_of_core_interior y hy
  · obtain ⟨U, hU, hterm, hdist⟩ := K.exists_nhds_terminal_edist_le_on_collar b p
    refine ⟨U, hU, hterm, fun z hz w hw hz' hw' => ?_⟩
    have h := hdist z hz w hw hz' hw'
    rwa [(H.stage i.succ).edistOf_componentMetric] at h

theorem local_terminal_edist_comparison
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c) :
    G.LocalTerminalEDistComparison Kc :=
  (local_terminal_edist_comparison_iff_local_terminal_distance_control (G := G) Kc).mpr
    fun c => ComparisonSupport.rfs_whole_parent_map_localTerminalDistanceControl G (Kc c)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.GeometricCutoffRecord
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildTerminalDistance.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildComparisonCompactSupport.lean ======
section


set_option autoImplicit false

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)

theorem exists_compact_neighborhood_comparison_supports
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c) :
    ∃ K : Set (H.event i).incoming.terminalRegularOpen, IsCompact K ∧
      ∀ c (x : (G.Parent c).Carrier) (hx : x ∈ (Kc c).support.region),
        (⟨x.1, (Kc c).support_terminal x hx⟩ :
          (H.event i).incoming.terminalRegularOpen) ∈ interior K := by
  let : SecondCountableTopology (H.stage i.castSucc).Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace (H.stage i.castSucc).Carrier
  let : LocallyCompactSpace (H.event i).incoming.terminalRegularOpen :=
    ChartedSpace.locallyCompactSpace ThreeSpace (H.event i).incoming.terminalRegularOpen
  let : LocallyConnectedSpace (H.stage i.succ).Carrier :=
    ChartedSpace.locallyConnectedSpace ThreeSpace (H.stage i.succ).Carrier
  let S : ConnectedComponents (H.stage i.succ).Carrier →
      Set (H.event i).incoming.terminalRegularOpen := fun c =>
    (fun x : (Kc c).support.region =>
      (⟨x.1.1, (Kc c).support_terminal x.1 x.2⟩ :
        (H.event i).incoming.terminalRegularOpen)) '' univ
  have hcompact : ∀ c, IsCompact (S c) := by
    intro c
    let : CompactSpace (Kc c).support.region :=
      isCompact_iff_compactSpace.mp (Kc c).support.compact
    let f : (Kc c).support.region → (H.event i).incoming.terminalRegularOpen :=
      fun x => ⟨x.1.1, (Kc c).support_terminal x.1 x.2⟩
    have hf : Continuous f := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.comp continuous_subtype_val
    exact isCompact_univ.image hf
  obtain ⟨K, hK, hSK, _⟩ := exists_compact_between (isCompact_iUnion hcompact)
    isOpen_univ (subset_univ _)
  refine ⟨K, hK, ?_⟩
  intro c x hx
  exact hSK (mem_iUnion.mpr ⟨c, ⟨⟨x, hx⟩, mem_univ _, rfl⟩⟩)

theorem exists_comparison_support_neighborhood_quad_bound
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d ∈ Ico (H.time i.castSucc) (H.time i.succ),
      ∀ c (x : (G.Parent c).Carrier), x ∈ (Kc c).support.region →
        ∃ U ∈ 𝓝 x,
          (∀ y ∈ U, y.1 ∈ (H.event i).incoming.terminalRegularRegion) ∧
          ∀ t ∈ Ioo d (H.time i.succ), ∀ y ∈ U,
            ∀ hy : y.1 ∈ (H.event i).incoming.terminalRegularRegion,
            ∀ v : TangentSpace ThreeModel
                (⟨y.1, hy⟩ : (H.event i).incoming.terminalRegularOpen),
              (H.event i).terminal.metric.inner ⟨y.1, hy⟩ v v ≤ (1 + ε) *
                (((H.event i).incoming.flow.base.metric t).restrictOpen
                  (H.event i).incoming.terminalRegularOpen).inner ⟨y.1, hy⟩ v v := by
  obtain ⟨K, hK, hsupport⟩ := G.exists_compact_neighborhood_comparison_supports Kc
  obtain ⟨d, hd, hbound⟩ := (H.event i).terminal.exists_compact_quad_bound hK hε
  refine ⟨d, hd, ?_⟩
  intro c x hx
  let U : Set (G.Parent c).Carrier :=
    Subtype.val ⁻¹' (Subtype.val '' interior K)
  have hU : IsOpen U :=
    ((H.event i).incoming.terminalRegularRegion_isOpen.isOpenMap_subtype_val
      (interior K) isOpen_interior).preimage continuous_subtype_val
  have hxU : x ∈ U := ⟨⟨x.1, (Kc c).support_terminal x hx⟩, hsupport c x hx, rfl⟩
  refine ⟨U, hU.mem_nhds hxU, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, _, hz⟩ := hy
    exact hz ▸ z.2
  · intro t ht y hy hy' v
    obtain ⟨z, hzK, hz⟩ := hy
    have hyK : (⟨y.1, hy'⟩ : (H.event i).incoming.terminalRegularOpen) ∈ K := by
      have hyz : (⟨y.1, hy'⟩ : (H.event i).incoming.terminalRegularOpen) = z :=
        Subtype.ext hz.symm
      exact hyz ▸ interior_subset hzK
    exact hbound t ht ⟨y.1, hy'⟩ hyK v

theorem exists_compact_comparison_support_quad_modulus
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c) :
    ∃ K : Set (H.event i).incoming.terminalRegularOpen, IsCompact K ∧
      (∀ c (x : (G.Parent c).Carrier) (hx : x ∈ (Kc c).support.region),
        (⟨x.1, (Kc c).support_terminal x hx⟩ :
          (H.event i).incoming.terminalRegularOpen) ∈ interior K) ∧
      ∃ d ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
        (∀ t ∈ Ioo d (H.time i.succ), 1 ≤ ell t) ∧
        Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
        ∀ t ∈ Ioo d (H.time i.succ), ∀ x ∈ K, ∀ v : TangentSpace ThreeModel x,
          (H.event i).terminal.metric.inner x v v ≤ (ell t) ^ 2 *
            (((H.event i).incoming.flow.base.metric t).restrictOpen
              (H.event i).incoming.terminalRegularOpen).inner x v v := by
  obtain ⟨K, hK, hsupport⟩ := G.exists_compact_neighborhood_comparison_supports Kc
  obtain ⟨d, hd, ell, hell, htend, hbound⟩ :=
    DifferentialGeometry.Analysis.exists_scaling_of_uniform_quad_bound
      (α := Σ x : K, TangentSpace ThreeModel x.1)
      (P := fun _ a => (H.event i).terminal.metric.inner a.1.1 a.2 a.2)
      (Q := fun t a => (((H.event i).incoming.flow.base.metric t).restrictOpen
        (H.event i).incoming.terminalRegularOpen).inner a.1.1 a.2 a.2)
      (s₀ := H.time i.castSucc) (T := H.time i.succ)
      (fun t a => DifferentialGeometry.metric_inner_self_nonneg _ a.1.1 a.2)
      (fun ε hε => by
        obtain ⟨d, hd, hbound⟩ := (H.event i).terminal.exists_compact_relative_quad_bound hK hε
        refine ⟨(d + H.time i.succ) / 2, ⟨?_, ?_⟩, ?_⟩
        · linarith [hd.1, hd.2]
        · linarith [hd.2]
        · intro t ht a
          rw [abs_sub_comm]
          exact hbound t ⟨by linarith [hd.2, ht.1], ht.2⟩ a.1.1 a.1.2 a.2)
  exact ⟨K, hK, hsupport, d, ⟨hd.1.le, hd.2⟩, ell, hell, htend,
    fun t ht x hx v => hbound t ht ⟨⟨x, hx⟩, v⟩⟩

theorem exists_comparison_support_neighborhood_quad_modulus
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c) :
    ∃ d ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
      (∀ t ∈ Ioo d (H.time i.succ), 1 ≤ ell t) ∧
      Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
      ∀ c (x : (G.Parent c).Carrier), x ∈ (Kc c).support.region →
        ∃ U ∈ 𝓝 x,
          (∀ y ∈ U, y.1 ∈ (H.event i).incoming.terminalRegularRegion) ∧
          ∀ t ∈ Ioo d (H.time i.succ), ∀ y ∈ U,
            ∀ hy : y.1 ∈ (H.event i).incoming.terminalRegularRegion,
            ∀ v : TangentSpace ThreeModel
                (⟨y.1, hy⟩ : (H.event i).incoming.terminalRegularOpen),
              (H.event i).terminal.metric.inner ⟨y.1, hy⟩ v v ≤ (ell t) ^ 2 *
                (((H.event i).incoming.flow.base.metric t).restrictOpen
                  (H.event i).incoming.terminalRegularOpen).inner ⟨y.1, hy⟩ v v := by
  obtain ⟨K, hK, hsupport, d, hd, ell, hell, htend, hbound⟩ :=
    G.exists_compact_comparison_support_quad_modulus Kc
  refine ⟨d, hd, ell, hell, htend, ?_⟩
  intro c x hx
  let U : Set (G.Parent c).Carrier :=
    Subtype.val ⁻¹' (Subtype.val '' interior K)
  have hU : IsOpen U :=
    ((H.event i).incoming.terminalRegularRegion_isOpen.isOpenMap_subtype_val
      (interior K) isOpen_interior).preimage continuous_subtype_val
  have hxU : x ∈ U := ⟨⟨x.1, (Kc c).support_terminal x hx⟩, hsupport c x hx, rfl⟩
  refine ⟨U, hU.mem_nhds hxU, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, _, hz⟩ := hy
    exact hz ▸ z.2
  · intro t ht y hy hy' v
    obtain ⟨z, hzK, hz⟩ := hy
    have hyK : (⟨y.1, hy'⟩ : (H.event i).incoming.terminalRegularOpen) ∈ K := by
      have hyz : (⟨y.1, hy'⟩ : (H.event i).incoming.terminalRegularOpen) = z :=
        Subtype.ext hz.symm
      exact hyz ▸ interior_subset hzK
    exact hbound t ht ⟨y.1, hy'⟩ hyK v

end GeometricCutoffRecord

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildComparisonCompactSupport.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildLengthComparison.lean ======
section


noncomputable section
open Set Bundle Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)

private theorem local_length_comparison_of_local_terminal_edist_comparison
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    (hcollapse : G.LocalTerminalEDistComparison Kc) :
    G.LocalLengthComparison Kc := by
  obtain ⟨K, hK, hsupport, d, hd, ell, hell, htend, hquad⟩ :=
    G.exists_compact_comparison_support_quad_modulus Kc
  refine ⟨d, hd, ell, hell, htend, ?_⟩
  intro c s hs x hx
  obtain ⟨V, hV, hterm, hcollapseV⟩ := hcollapse c x hx
  let U : Set (G.Parent c).Carrier :=
    Subtype.val ⁻¹' (Subtype.val '' interior K)
  have hU : IsOpen U :=
    ((H.event i).incoming.terminalRegularRegion_isOpen.isOpenMap_subtype_val
      (interior K) isOpen_interior).preimage continuous_subtype_val
  have hxU : x ∈ U := ⟨⟨x.1, (Kc c).support_terminal x hx⟩, hsupport c x hx, rfl⟩
  refine ⟨U ∩ V, Filter.inter_mem (hU.mem_nhds hxU) hV, ?_⟩
  intro a b γ hab hγ hmap hfin
  let γT : ℝ → (H.event i).incoming.terminalRegularOpen := fun t =>
    ⟨(γ (projIcc a b hab t)).1,
      hterm (γ (projIcc a b hab t)) (hmap (projIcc a b hab t).property).2⟩
  have hγT : Continuous γT := by
    apply Continuous.subtype_mk
    exact ((continuous_subtype_val.comp_continuousOn hγ).domRestrict).comp
      continuous_projIcc
  have hγeq (t : ℝ) (ht : t ∈ Icc a b) : (γT t).1 = (γ t).1 := by
    simp only [γT, projIcc_of_mem, ht]
  have hγK : MapsTo γT (Icc a b) (interior K) := by
    intro t ht
    obtain ⟨z, hz, heq⟩ := (hmap ht).1
    have heq' : γT t = z := Subtype.ext ((hγeq t ht).trans heq.symm)
    exact heq' ▸ hz
  have hlength : riemannianCurveLength
      ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
      (fun t => (Kc c).canonicalWholeParentMap (γ t)) a b ≤
        riemannianCurveLength (H.event i).terminal.metric γT a b := by
    unfold riemannianCurveLength
    apply iSup_le
    intro p
    refine (Finset.sum_le_sum fun j hj => ?_).trans
      (le_iSup (f := fun q : ℕ × {v : ℕ → ℝ // Monotone v ∧ ∀ j, v j ∈ Icc a b} =>
        ∑ j ∈ Finset.range q.1,
          riemannianEDistOf (H.event i).terminal.metric
            (γT (q.2.1 (j + 1))) (γT (q.2.1 j))) p)
    have ht₁ := p.2.2.2 (j + 1)
    have ht₀ := p.2.2.2 j
    have hb := hcollapseV (γ (p.2.1 (j + 1))) (hmap ht₁).2
      (γ (p.2.1 j)) (hmap ht₀).2
      (hterm _ (hmap ht₁).2) (hterm _ (hmap ht₀).2)
    convert hb using 1
    congr 1 <;> apply Subtype.ext <;>
      simp only [γT, projIcc_of_mem, ht₀, ht₁]
  have hmetric : riemannianCurveLength (H.event i).terminal.metric γT a b ≤
      ENNReal.ofReal (ell s) * riemannianCurveLength
        (((H.event i).incoming.flow.base.metric s).restrictOpen
          (H.event i).incoming.terminalRegularOpen) γT a b := by
    have hb := DifferentialGeometry.Geometry.riemannianCurveVariation_le_of_quad_on
      (((H.event i).incoming.flow.base.metric s).restrictOpen
        (H.event i).incoming.terminalRegularOpen) (H.event i).terminal.metric
      (⟨interior K, isOpen_interior⟩ : TopologicalSpace.Opens
        (H.event i).incoming.terminalRegularOpen)
      (c := (ell s) ^ 2) (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (hell s hs)))
      (fun y hy v => hquad s hs y (interior_subset hy) v)
      hγT.continuousOn hγK
    simpa only [riemannianCurveLength, DifferentialGeometry.Geometry.riemannianCurveVariation,
      Real.sqrt_sq (zero_le_one.trans (hell s hs))] using hb
  have hincoming : riemannianCurveLength
      (((H.event i).incoming.flow.base.metric s).restrictOpen
        (H.event i).incoming.terminalRegularOpen) γT a b =
      riemannianCurveLength ((H.stage i.castSucc).componentMetric
        ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) γ a b := by
    change DifferentialGeometry.Geometry.riemannianCurveVariation
      (((H.event i).incoming.flow.base.metric s).restrictOpen
        (H.event i).incoming.terminalRegularOpen) γT a b =
      DifferentialGeometry.Geometry.riemannianCurveVariation ((H.stage i.castSucc).componentMetric
        ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) γ a b
    rw [DifferentialGeometry.Geometry.riemannianCurveVariation_restrictOpen _ _ _ _ _ hγT.continuousOn]
    have hcongr := DifferentialGeometry.Geometry.riemannianCurveVariation_congr ((H.event i).incoming.flow.base.metric s)
      (show EqOn (Subtype.val ∘ γT) (Subtype.val ∘ γ) (Icc a b) from hγeq)
    rw [hcongr]
    unfold DifferentialGeometry.Geometry.riemannianCurveVariation
    simp only [OrientedThreeStage.edistOf_componentMetric]
    rfl
  exact hlength.trans (by simpa only [hincoming] using hmetric)


theorem local_length_comparison
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c) :
    G.LocalLengthComparison Kc :=
  G.local_length_comparison_of_local_terminal_edist_comparison Kc
    (G.local_terminal_edist_comparison Kc)

theorem child_comparison_metric
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c) :
    ∃ f : (c : ConnectedComponents (H.stage i.succ).Carrier) →
        C((G.Parent c).Carrier, (G.Child c).Carrier),
      (∀ c, f c = (Kc c).canonicalWholeParentMap) ∧
      ∃ s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
        (∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) ∧
        Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
        ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x y : (G.Parent c).Carrier,
          riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
            (f c x) (f c y) ≤ ENNReal.ofReal (ell s) *
            riemannianEDistOf ((H.stage i.castSucc).componentMetric
              ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) x y :=
  G.rfs_child_comparison_metric_of_local_length_comparison Kc (G.local_length_comparison Kc)

end GeometricCutoffRecord

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildLengthComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildComparison.lean ======
section


noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
    (G : GeometricCutoffRecord H i parameters)

namespace ComparisonSupport

variable {G} {c : ConnectedComponents (H.stage i.succ).Carrier} (K : G.ComparisonSupport c)

theorem rfs_collapse_degree :
    K.LocalTerminalLengthControl K.canonicalWholeParentMap ∧
    (∀ x ∉ K.support.region, ∃ U ∈ 𝓝 x, ∀ y ∈ U,
      K.canonicalWholeParentMap y = K.canonicalWholeParentMap x) ∧
    (∀ x : G.transition.ChildCore c,
      K.canonicalWholeParentMap (G.transition.childCoreIntoParent c x) =
        G.transition.childCoreInclusion c x) ∧
    integralHomologyMap 3 K.canonicalWholeParentMap (fundamentalClass (G.Parent c).orientation) =
      fundamentalClass (G.Child c).orientation ∧
    Function.Surjective K.canonicalWholeParentMap := by
  exact ⟨K.rfs_whole_parent_map_localTerminalLengthControl_of_localTerminalDistanceControl
    (rfs_whole_parent_map_localTerminalDistanceControl G K),
    fun _ hx => K.rfs_whole_parent_map_locallyConstant_of_notMem hx,
    K.rfs_whole_parent_map_childCore, K.rfs_whole_parent_map_fundamentalClass,
    K.rfs_whole_parent_map_surjective_of_cover K.rfs_collapse_cover⟩


end ComparisonSupport

theorem rfs_child_comparison
    (hSC : ∀ p : ConnectedComponents (H.stage i.castSucc).Carrier,
      SimplyConnectedSpace ((H.stage i.castSucc).component p).Carrier) :
    ∃ f : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      C((G.Parent c).Carrier, (G.Child c).Carrier),
    (∀ c, ∃ K : G.ComparisonSupport c, f c = K.canonicalWholeParentMap) ∧
    (∀ c, integralHomologyMap 3 (f c) (fundamentalClass (G.Parent c).orientation) =
      fundamentalClass (G.Child c).orientation) ∧
    ∃ s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
      (∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) ∧
      Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
      ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x y : (G.Parent c).Carrier,
        riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
          (f c x) (f c y) ≤ ENNReal.ofReal (ell s) *
            riemannianEDistOf ((H.stage i.castSucc).componentMetric
              ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) x y := by
  let Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c :=
    fun c => by
      letI := hSC (G.transition.childParent c)
      exact Classical.choice (G.rfs_comparison_support c)
  exact G.rfs_child_comparison_of_local_length_comparison Kc
    (fun c => (Kc c).rfs_whole_parent_map_fundamentalClass)
    (G.local_length_comparison Kc)


end GeometricCutoffRecord

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildComparison.lean ======
