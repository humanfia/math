import Submission.RoundedWedge
import Submission.SurfaceExteriorLocal

noncomputable section


open LeanEval.Geometry
open scoped Manifold ContDiff Topology

namespace Submission

open Set
open ComplexCoordinateDisk

/-- An ambient local homeomorphism whose forward and inverse maps are genuinely C¹ for the
realification of the complex surface atlas. This is the differentiable datum that was absent from
the earlier order-zero half-space interface. -/
structure AmbientRealC1OpenPartialHomeomorph
    (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] where
  toOpenPartialHomeomorph : OpenPartialHomeomorph X (ℝ × ℝ)
  contMDiffOn_toFun : ContMDiffOn
    (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ (ℝ × ℝ)) 1
    toOpenPartialHomeomorph toOpenPartialHomeomorph.source
  contMDiffOn_invFun : ContMDiffOn
    (modelWithCornersSelf ℝ (ℝ × ℝ)) (modelWithCornersSelf ℝ ℂ) 1
    toOpenPartialHomeomorph.symm toOpenPartialHomeomorph.target

namespace AmbientRealC1OpenPartialHomeomorph

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Compose a real-C¹ atlas chart with a plane C¹ local diffeomorphism. -/
noncomputable def ofChartTrans
    (c : OpenPartialHomeomorph X ℂ)
    (hc : ContMDiffOn (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) 1
      c c.source)
    (hcInv : ContMDiffOn (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) 1
      c.symm c.target)
    (g : OpenPartialHomeomorph ℂ (ℝ × ℝ))
    (hg : ContDiffOn ℝ 1 g g.source)
    (hgInv : ContDiffOn ℝ 1 g.symm g.target) :
    AmbientRealC1OpenPartialHomeomorph X where
  toOpenPartialHomeomorph := c.trans g
  contMDiffOn_toFun := by
    have hc' := hc.mono
      (show (c.trans g).source ⊆ c.source by
        rw [OpenPartialHomeomorph.trans_source]
        exact inter_subset_left)
    have hcomp := hg.contMDiffOn.comp
      (s := (c.trans g).source) (t := g.source) hc' (by
        intro x hx
        rw [OpenPartialHomeomorph.trans_source] at hx
        exact hx.2)
    simpa only [OpenPartialHomeomorph.coe_trans] using hcomp
  contMDiffOn_invFun := by
    have hgInv' := hgInv.contMDiffOn.mono
      (show (c.trans g).target ⊆ g.target by
        rw [OpenPartialHomeomorph.trans_target]
        exact inter_subset_left)
    have hcomp := hcInv.comp
      (s := (c.trans g).target) (t := c.target) hgInv' (by
        intro y hy
        rw [OpenPartialHomeomorph.trans_target] at hy
        exact hy.2)
    simpa only [OpenPartialHomeomorph.coe_trans_symm] using hcomp

/-- Restricting the source of a C¹ partial homeomorphism preserves C¹ regularity in both
directions. -/
noncomputable def restrOpen (e : AmbientRealC1OpenPartialHomeomorph X)
    (s : Set X) (hs : IsOpen s) : AmbientRealC1OpenPartialHomeomorph X where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.restrOpen s hs
  contMDiffOn_toFun := by
    simpa only [OpenPartialHomeomorph.coe_restrOpen,
      OpenPartialHomeomorph.restrOpen_source] using
        e.contMDiffOn_toFun.mono
          (show e.toOpenPartialHomeomorph.source ∩ s ⊆
            e.toOpenPartialHomeomorph.source from inter_subset_left)
  contMDiffOn_invFun := by
    apply e.contMDiffOn_invFun.mono
    intro y hy
    let f := e.toOpenPartialHomeomorph.restrOpen s hs
    have hx : f.symm y ∈ e.toOpenPartialHomeomorph.source := by
      have hx' := f.mapsTo_symm hy
      rw [OpenPartialHomeomorph.restrOpen_source] at hx'
      exact hx'.1
    have hy' : e.toOpenPartialHomeomorph (f.symm y) ∈
        e.toOpenPartialHomeomorph.target :=
      e.toOpenPartialHomeomorph.map_source hx
    change f (f.symm y) ∈ e.toOpenPartialHomeomorph.target at hy'
    rw [f.right_inv hy] at hy'
    exact hy'

/-- Compose an ambient real-C¹ chart with a C¹ local diffeomorphism of the coordinate plane. -/
noncomputable def transPlane (e : AmbientRealC1OpenPartialHomeomorph X)
    (g : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (hg : ContDiffOn ℝ 1 g g.source)
    (hgInv : ContDiffOn ℝ 1 g.symm g.target) :
    AmbientRealC1OpenPartialHomeomorph X where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.trans g
  contMDiffOn_toFun := by
    have he' := e.contMDiffOn_toFun.mono
      (show (e.toOpenPartialHomeomorph.trans g).source ⊆
          e.toOpenPartialHomeomorph.source by
        rw [OpenPartialHomeomorph.trans_source]
        exact inter_subset_left)
    have hcomp := hg.contMDiffOn.comp
      (s := (e.toOpenPartialHomeomorph.trans g).source) (t := g.source) he' (by
        intro x hx
        rw [OpenPartialHomeomorph.trans_source] at hx
        exact hx.2)
    simpa only [OpenPartialHomeomorph.coe_trans] using hcomp
  contMDiffOn_invFun := by
    have hgInv' := hgInv.contMDiffOn.mono
      (show (e.toOpenPartialHomeomorph.trans g).target ⊆ g.target by
        rw [OpenPartialHomeomorph.trans_target]
        exact inter_subset_left)
    have hcomp := e.contMDiffOn_invFun.comp
      (s := (e.toOpenPartialHomeomorph.trans g).target)
      (t := e.toOpenPartialHomeomorph.target) hgInv' (by
        intro y hy
        rw [OpenPartialHomeomorph.trans_target] at hy
        exact hy.2)
    simpa only [OpenPartialHomeomorph.coe_trans_symm] using hcomp

/-- Coordinate-plane composition restricted to the common C¹ locus of a local
homeomorphism and its inverse. -/
noncomputable def transPlaneRestrContDiff
    (e : AmbientRealC1OpenPartialHomeomorph X)
    (g : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) :
    AmbientRealC1OpenPartialHomeomorph X :=
  e.transPlane (g.restrContDiff ℝ 1 (by norm_num))
    (g.contDiffOn_restrContDiff_source ℝ (by norm_num))
    (g.contDiffOn_restrContDiff_target ℝ (by norm_num))

/-- A chart-to-coordinate composition whose plane component is restricted to the open locus on
which both it and its inverse are C¹. -/
noncomputable def ofChartTransRestrContDiff
    (c : OpenPartialHomeomorph X ℂ)
    (hc : ContMDiffOn (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) 1
      c c.source)
    (hcInv : ContMDiffOn (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) 1
      c.symm c.target)
    (g : OpenPartialHomeomorph ℂ (ℝ × ℝ)) :
    AmbientRealC1OpenPartialHomeomorph X :=
  ofChartTrans c hc hcInv (g.restrContDiff ℝ 1 (by norm_num))
    (g.contDiffOn_restrContDiff_source ℝ (by norm_num))
    (g.contDiffOn_restrContDiff_target ℝ (by norm_num))

end AmbientRealC1OpenPartialHomeomorph

/-- Transporting a local set model through an ambient chart. -/
theorem OpenPartialHomeomorph.isImage_trans_of_preimage
    {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (c : OpenPartialHomeomorph A B) (g : OpenPartialHomeomorph B C)
    {s : Set A} {u : Set C}
    (h : g.IsImage (c.symm ⁻¹' s) u) : (c.trans g).IsImage s u := by
  intro x hx
  rw [OpenPartialHomeomorph.trans_source] at hx
  have hi := h hx.2
  change g (c x) ∈ u ↔ c.symm (c x) ∈ s at hi
  rw [c.left_inv hx.1] at hi
  simpa only [OpenPartialHomeomorph.trans_apply] using hi

/-- The rounded-wedge inverse-function chart restricted to the open locus on which both
directions are C¹. -/
noncomputable def c1LocalRoundedWedgeChart {δ : ℝ} {q : ℝ × ℝ}
    (hδ : 0 < δ) (hq : roundedWedgeDefining δ q = 0) :
    OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
  (localRoundedWedgeChart hδ hq).restrContDiff ℝ 1 (by norm_num)

theorem mem_c1LocalRoundedWedgeChart_source {δ : ℝ} {q : ℝ × ℝ}
    (hδ : 0 < δ) (hq : roundedWedgeDefining δ q = 0) :
    q ∈ (c1LocalRoundedWedgeChart hδ hq).source := by
  let g := localRoundedWedgeChart hδ hq
  have hqg : q ∈ g.source := mem_localRoundedWedgeChart_source hδ hq
  have hfun : (g : (ℝ × ℝ) → ℝ × ℝ) = roundedWedgeChartMap δ := by
    funext z
    exact localRoundedWedgeChart_apply hδ hq (z := z)
  have hcontMap : ContDiffAt ℝ 1 (roundedWedgeChartMap δ) q :=
    (contDiff_roundedWedgeChartMap δ).of_le (by norm_num) |>.contDiffAt
  have hcont : ContDiffAt ℝ 1 g q := by
    rw [hfun]
    exact hcontMap
  have hderivMap : HasFDerivAt (roundedWedgeChartMap δ)
      (roundedWedgeDifferentialEquiv hδ hq :
        (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q := by
    change HasFDerivAt (roundedWedgeChartMap δ) (roundedWedgeDifferential δ q) q
    exact hasFDerivAt_roundedWedgeChartMap δ q
  have hderiv : HasFDerivAt g
      (roundedWedgeDifferentialEquiv hδ hq :
        (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q := by
    rw [hfun]
    exact hderivMap
  have hqback : g.symm (g q) = q := g.left_inv hqg
  have hcontBack : ContDiffAt ℝ 1 g (g.symm (g q)) := by
    rw [hqback]
    exact hcont
  have hderivBack : HasFDerivAt g
      (roundedWedgeDifferentialEquiv hδ hq :
        (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (g.symm (g q)) := by
    rw [hqback]
    exact hderiv
  have hinv : ContDiffAt ℝ 1 g.symm (g q) :=
    g.contDiffAt_symm (g.map_source hqg) hderivBack hcontBack
  rw [c1LocalRoundedWedgeChart,
    OpenPartialHomeomorph.restrContDiff_source]
  exact ⟨hqg, hcont, hinv⟩

theorem c1LocalRoundedWedgeChart_isImage {δ : ℝ} {q : ℝ × ℝ}
    (hδ : 0 < δ) (hq : roundedWedgeDefining δ q = 0) :
    (c1LocalRoundedWedgeChart hδ hq).IsImage
      (coordinateRoundedWedge δ) coordinateHalfPlane := by
  intro z hz
  apply localRoundedWedgeChart_isImage hδ hq
  rw [c1LocalRoundedWedgeChart,
    OpenPartialHomeomorph.restrContDiff_source] at hz
  exact hz.1

namespace ComplexCoordinateDisk

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The transverse two-circle inverse-function chart, restricted to the open locus where both
coordinate directions are C¹. -/
noncomputable def c1LocalDoubleBoundaryChart [IsManifold mℂ 1 X]
    (D T E : ComplexCoordinateDisk X) (t : ℝ)
    (ht : t ∈ D.transitionDomain T)
    (hregular :
      (fderivWithin ℝ (D.squaredRadialTransition T)
        (D.transitionDomain T) t).det ≠ 0) :
    OpenPartialHomeomorph ℂ (ℝ × ℝ) :=
  (D.localDoubleBoundaryChart T E t ht hregular).restrContDiff ℝ 1 (by norm_num)

theorem mem_c1LocalDoubleBoundaryChart_source [IsManifold mℂ 1 X]
    (D T E : ComplexCoordinateDisk X) (t : ℝ)
    (ht : t ∈ D.transitionDomain T)
    (hregular :
      (fderivWithin ℝ (D.squaredRadialTransition T)
        (D.transitionDomain T) t).det ≠ 0) :
    _root_.circleMap (D.chart D.center) D.radius t ∈
      (D.c1LocalDoubleBoundaryChart T E t ht hregular).source := by
  let z := _root_.circleMap (D.chart D.center) D.radius t
  let g := D.localDoubleBoundaryChart T E t ht hregular
  have hz : z ∈ g.source :=
    D.mem_localDoubleBoundaryChart_source T E t ht hregular
  have hzDomain : z ∈ D.chartTransitionDomain T := ht
  have hcontMap : ContDiffAt ℝ 1 (D.doubleDefiningMap T E) z :=
    D.contDiffAt_doubleDefiningMap T E hzDomain
  have hfun : (g : ℂ → ℝ × ℝ) = D.doubleDefiningMap T E := by
    funext w
    exact D.localDoubleBoundaryChart_apply T E t ht hregular w
  have hcont : ContDiffAt ℝ 1 g z := by
    rw [hfun]
    exact hcontMap
  have hderivMap : HasFDerivAt (D.doubleDefiningMap T E)
      (D.doubleDefiningEquiv T E t ht hregular : ℂ →L[ℝ] ℝ × ℝ) z := by
    change HasFDerivAt (D.doubleDefiningMap T E)
      (D.doubleDefiningDifferential T E z) z
    exact D.hasFDerivAt_doubleDefiningMap T E hzDomain
  have hderiv : HasFDerivAt g
      (D.doubleDefiningEquiv T E t ht hregular : ℂ →L[ℝ] ℝ × ℝ) z := by
    rw [hfun]
    exact hderivMap
  have hzback : g.symm (g z) = z := g.left_inv hz
  have hcontBack : ContDiffAt ℝ 1 g (g.symm (g z)) := by
    rw [hzback]
    exact hcont
  have hderivBack : HasFDerivAt g
      (D.doubleDefiningEquiv T E t ht hregular : ℂ →L[ℝ] ℝ × ℝ)
      (g.symm (g z)) := by
    rw [hzback]
    exact hderiv
  have hinv : ContDiffAt ℝ 1 g.symm (g z) :=
    g.contDiffAt_symm (g.map_source hz) hderivBack hcontBack
  rw [c1LocalDoubleBoundaryChart,
    OpenPartialHomeomorph.restrContDiff_source]
  exact ⟨hz, hcont, hinv⟩

theorem c1LocalDoubleBoundaryChart_isImage_union [IsManifold mℂ 1 X]
    (D T E : ComplexCoordinateDisk X) (hc : E.center = T.center) (t : ℝ)
    (ht : t ∈ D.transitionDomain T)
    (hregular :
      (fderivWithin ℝ (D.squaredRadialTransition T)
        (D.transitionDomain T) t).det ≠ 0) :
    (D.c1LocalDoubleBoundaryChart T E t ht hregular).IsImage
      (D.chart.symm ⁻¹' (D.carrier ∪ E.carrier)) coordinateWedge := by
  intro z hz
  apply D.localDoubleBoundaryChart_isImage_union T E hc t ht hregular
  rw [c1LocalDoubleBoundaryChart,
    OpenPartialHomeomorph.restrContDiff_source] at hz
  exact hz.1

/-- The genuinely real-C¹ transverse double-boundary chart on the ambient complex surface. -/
noncomputable def ambientC1DoubleBoundaryChart [IsManifold mℂ 1 X]
    (D T E : ComplexCoordinateDisk X) (t : ℝ)
    (ht : t ∈ D.transitionDomain T)
    (hregular :
      (fderivWithin ℝ (D.squaredRadialTransition T)
        (D.transitionDomain T) t).det ≠ 0) :
    AmbientRealC1OpenPartialHomeomorph X := by
  letI : IsManifold (modelWithCornersSelf ℝ ℂ) 1 X :=
    complex_c1_manifold_is_real_c1
  exact AmbientRealC1OpenPartialHomeomorph.ofChartTransRestrContDiff
    D.chart contMDiffOn_chart contMDiffOn_chart_symm
      (D.localDoubleBoundaryChart T E t ht hregular)

theorem ambientC1DoubleBoundaryChart_isImage_union [IsManifold mℂ 1 X]
    (D T E : ComplexCoordinateDisk X) (hc : E.center = T.center) (t : ℝ)
    (ht : t ∈ D.transitionDomain T)
    (hregular :
      (fderivWithin ℝ (D.squaredRadialTransition T)
        (D.transitionDomain T) t).det ≠ 0) :
    (D.ambientC1DoubleBoundaryChart T E t ht hregular).toOpenPartialHomeomorph.IsImage
      (D.carrier ∪ E.carrier) coordinateWedge := by
  change (D.chart.trans (D.c1LocalDoubleBoundaryChart T E t ht hregular)).IsImage
    (D.carrier ∪ E.carrier) coordinateWedge
  exact Submission.OpenPartialHomeomorph.isImage_trans_of_preimage D.chart
    (D.c1LocalDoubleBoundaryChart T E t ht hregular)
      (D.c1LocalDoubleBoundaryChart_isImage_union T E hc t ht hregular)

theorem circleMap_mem_ambientC1DoubleBoundaryChart_source [IsManifold mℂ 1 X]
    (D T E : ComplexCoordinateDisk X) (t : ℝ)
    (ht : t ∈ D.transitionDomain T)
    (hregular :
      (fderivWithin ℝ (D.squaredRadialTransition T)
        (D.transitionDomain T) t).det ≠ 0) :
    D.circleMap t ∈
      (D.ambientC1DoubleBoundaryChart T E t ht hregular).toOpenPartialHomeomorph.source := by
  change D.circleMap t ∈
    (D.chart.trans (D.c1LocalDoubleBoundaryChart T E t ht hregular)).source
  rw [OpenPartialHomeomorph.trans_source]
  have hzTarget : _root_.circleMap (D.chart D.center) D.radius t ∈ D.chart.target :=
    D.sphere_subset_target
      (_root_.circleMap_mem_sphere _ D.radius_pos.le t)
  refine ⟨D.chart.map_target hzTarget, ?_⟩
  unfold circleMap
  change D.chart (D.chart.symm
    (_root_.circleMap (D.chart D.center) D.radius t)) ∈
      (D.c1LocalDoubleBoundaryChart T E t ht hregular).source
  rw [D.chart.right_inv hzTarget]
  exact D.mem_c1LocalDoubleBoundaryChart_source T E t ht hregular

/-- The single-circle inverse-function chart restricted to the open locus where both coordinate
directions are C¹. -/
noncomputable def c1LocalSingleBoundaryChart
    (D : ComplexCoordinateDisk X) (t : ℝ) :
    OpenPartialHomeomorph ℂ (ℝ × ℝ) :=
  (D.localSingleBoundaryChart t).restrContDiff ℝ 1 (by norm_num)

theorem mem_c1LocalSingleBoundaryChart_source
    (D : ComplexCoordinateDisk X) (t : ℝ) :
    _root_.circleMap (D.chart D.center) D.radius t ∈
      (D.c1LocalSingleBoundaryChart t).source := by
  let z := _root_.circleMap (D.chart D.center) D.radius t
  let g := D.localSingleBoundaryChart t
  have hzg : z ∈ g.source := D.mem_localSingleBoundaryChart_source t
  have hfun : (g : ℂ → ℝ × ℝ) = D.singleBoundaryMap t := by
    funext w
    exact D.localSingleBoundaryChart_apply t w
  have hcontMap : ContDiffAt ℝ 1 (D.singleBoundaryMap t) z :=
    (D.contDiff_singleBoundaryMap t).contDiffAt
  have hcont : ContDiffAt ℝ 1 g z := by
    rw [hfun]
    exact hcontMap
  have hderivMap : HasFDerivAt (D.singleBoundaryMap t)
      (D.singleBoundaryEquiv t : ℂ →L[ℝ] ℝ × ℝ) z := by
    change HasFDerivAt (D.singleBoundaryMap t)
      (D.singleBoundaryDifferential t z) z
    exact D.hasFDerivAt_singleBoundaryMap t z
  have hderiv : HasFDerivAt g
      (D.singleBoundaryEquiv t : ℂ →L[ℝ] ℝ × ℝ) z := by
    rw [hfun]
    exact hderivMap
  have hzback : g.symm (g z) = z := g.left_inv hzg
  have hcontBack : ContDiffAt ℝ 1 g (g.symm (g z)) := by
    rw [hzback]
    exact hcont
  have hderivBack : HasFDerivAt g
      (D.singleBoundaryEquiv t : ℂ →L[ℝ] ℝ × ℝ) (g.symm (g z)) := by
    rw [hzback]
    exact hderiv
  have hinv : ContDiffAt ℝ 1 g.symm (g z) :=
    g.contDiffAt_symm (g.map_source hzg) hderivBack hcontBack
  rw [c1LocalSingleBoundaryChart,
    OpenPartialHomeomorph.restrContDiff_source]
  exact ⟨hzg, hcont, hinv⟩

theorem c1LocalSingleBoundaryChart_isImage_carrier
    (D : ComplexCoordinateDisk X) (t : ℝ) :
    (D.c1LocalSingleBoundaryChart t).IsImage
      (D.chart.symm ⁻¹' D.carrier) coordinateHalfPlane := by
  intro z hz
  apply D.localSingleBoundaryChart_isImage_carrier t
  rw [c1LocalSingleBoundaryChart,
    OpenPartialHomeomorph.restrContDiff_source] at hz
  exact hz.1

/-- The genuinely real-C¹ single-circle boundary chart on the ambient complex surface. -/
noncomputable def ambientC1SingleBoundaryChart [IsManifold mℂ 1 X]
    (D : ComplexCoordinateDisk X) (t : ℝ) :
    AmbientRealC1OpenPartialHomeomorph X := by
  letI : IsManifold (modelWithCornersSelf ℝ ℂ) 1 X :=
    complex_c1_manifold_is_real_c1
  exact AmbientRealC1OpenPartialHomeomorph.ofChartTransRestrContDiff
    D.chart contMDiffOn_chart contMDiffOn_chart_symm
      (D.localSingleBoundaryChart t)

theorem ambientC1SingleBoundaryChart_isImage_carrier [IsManifold mℂ 1 X]
    (D : ComplexCoordinateDisk X) (t : ℝ) :
    (D.ambientC1SingleBoundaryChart t).toOpenPartialHomeomorph.IsImage
      D.carrier coordinateHalfPlane := by
  change (D.chart.trans (D.c1LocalSingleBoundaryChart t)).IsImage
    D.carrier coordinateHalfPlane
  exact Submission.OpenPartialHomeomorph.isImage_trans_of_preimage D.chart
    (D.c1LocalSingleBoundaryChart t)
      (D.c1LocalSingleBoundaryChart_isImage_carrier t)

theorem circleMap_mem_ambientC1SingleBoundaryChart_source [IsManifold mℂ 1 X]
    (D : ComplexCoordinateDisk X) (t : ℝ) :
    D.circleMap t ∈
      (D.ambientC1SingleBoundaryChart t).toOpenPartialHomeomorph.source := by
  change D.circleMap t ∈ (D.chart.trans (D.c1LocalSingleBoundaryChart t)).source
  rw [OpenPartialHomeomorph.trans_source]
  have hzTarget : _root_.circleMap (D.chart D.center) D.radius t ∈ D.chart.target :=
    D.sphere_subset_target
      (_root_.circleMap_mem_sphere _ D.radius_pos.le t)
  refine ⟨D.chart.map_target hzTarget, ?_⟩
  unfold circleMap
  change D.chart (D.chart.symm
    (_root_.circleMap (D.chart D.center) D.radius t)) ∈
      (D.c1LocalSingleBoundaryChart t).source
  rw [D.chart.right_inv hzTarget]
  exact D.mem_c1LocalSingleBoundaryChart_source t

end ComplexCoordinateDisk

namespace ComplexCoordinateDisk.RegularizedFamily

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {n : ℕ} {D Dplus : Fin n → ComplexCoordinateDisk X}

/-- The real-C¹ ambient chart at a raw frontier point lying on exactly one active circle. -/
theorem exists_ambientC1_singleBoundaryChart
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    {p : X} (hp : p ∈ frontier (coordinateDiskFamilyCarrier R.chosen))
    {i : Fin n} (hactive : R.activeBoundaryIndices p = {i}) :
    ∃ e : AmbientRealC1OpenPartialHomeomorph X,
      p ∈ e.toOpenPartialHomeomorph.source ∧
        e.toOpenPartialHomeomorph.IsImage
          (coordinateDiskFamilyCarrier R.chosen) coordinateHalfPlane := by
  have hi : i ∈ R.activeBoundaryIndices p := by
    rw [hactive]
    simp
  have hpBoundary : p ∈ (R.chosen i).boundaryCarrier :=
    (R.mem_activeBoundaryIndices p i).mp hi
  obtain ⟨t, _htPeriod, htp⟩ :=
    (R.chosen i).boundaryCarrier_subset_circleMap_image_Icc hpBoundary
  let e0 := (R.chosen i).ambientC1SingleBoundaryChart t
  have hpE0 : p ∈ e0.toOpenPartialHomeomorph.source := by
    rw [← htp]
    exact (R.chosen i).circleMap_mem_ambientC1SingleBoundaryChart_source t
  let o := R.inactiveAvoidanceNeighborhood p
  have ho : IsOpen o := R.isOpen_inactiveAvoidanceNeighborhood p
  have hpo : p ∈ o :=
    R.mem_inactiveAvoidanceNeighborhood_of_mem_frontier hp
  let e := e0.restrOpen o ho
  have himage0 : e0.toOpenPartialHomeomorph.IsImage
      (R.chosen i).carrier coordinateHalfPlane :=
    (R.chosen i).ambientC1SingleBoundaryChart_isImage_carrier t
  have himage : e.toOpenPartialHomeomorph.IsImage
      (coordinateDiskFamilyCarrier R.chosen) coordinateHalfPlane := by
    apply isImage_restrOpen_of_local_iff e0.toOpenPartialHomeomorph himage0 o ho
    intro q hqo
    exact (R.mem_familyCarrier_iff_mem_singleton_of_mem_inactiveAvoidance
      hactive hqo).symm
  have hpE : p ∈ e.toOpenPartialHomeomorph.source := by
    change p ∈ (e0.toOpenPartialHomeomorph.restrOpen o ho).source
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hpE0, hpo⟩
  exact ⟨e, hpE, himage⟩

/-- The double-boundary chart used for rounding, strengthened with the fact that the crossing
point is the vertex of the coordinate wedge. -/
theorem exists_ambient_doubleBoundaryChart_zero_of_lt
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    {p : X} (hp : p ∈ frontier (coordinateDiskFamilyCarrier R.chosen))
    {i j : Fin n} (hi : i ∈ R.activeBoundaryIndices p)
    (hj : j ∈ R.activeBoundaryIndices p) (hij : i < j) :
    ∃ e : AmbientRealC1OpenPartialHomeomorph X,
      p ∈ e.toOpenPartialHomeomorph.source ∧
        e.toOpenPartialHomeomorph p = (0, 0) ∧
        e.toOpenPartialHomeomorph.IsImage
          (coordinateDiskFamilyCarrier R.chosen) coordinateWedge := by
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
  let e0 := (R.chosen i).ambientC1DoubleBoundaryChart
    (Dplus j) (R.chosen j) t htDomain hregular
  have hpE0 : p ∈ e0.toOpenPartialHomeomorph.source := by
    rw [← htp]
    exact (R.chosen i).circleMap_mem_ambientC1DoubleBoundaryChart_source
      (Dplus j) (R.chosen j) t htDomain hregular
  let o := R.inactiveAvoidanceNeighborhood p
  have ho : IsOpen o := R.isOpen_inactiveAvoidanceNeighborhood p
  have hpo : p ∈ o :=
    R.mem_inactiveAvoidanceNeighborhood_of_mem_frontier hp
  let e := e0.restrOpen o ho
  have himage0 : e0.toOpenPartialHomeomorph.IsImage
      ((R.chosen i).carrier ∪ (R.chosen j).carrier) coordinateWedge :=
    (R.chosen i).ambientC1DoubleBoundaryChart_isImage_union
      (Dplus j) (R.chosen j) hc t htDomain hregular
  have himage : e.toOpenPartialHomeomorph.IsImage
      (coordinateDiskFamilyCarrier R.chosen) coordinateWedge := by
    apply isImage_restrOpen_of_local_iff e0.toOpenPartialHomeomorph himage0 o ho
    intro q hqo
    exact (R.mem_familyCarrier_iff_mem_pair_of_mem_inactiveAvoidance
      hi hj hij.ne hqo).symm
  have hpE : p ∈ e.toOpenPartialHomeomorph.source := by
    change p ∈ (e0.toOpenPartialHomeomorph.restrOpen o ho).source
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hpE0, hpo⟩
  have hzTarget :
      _root_.circleMap ((R.chosen i).chart (R.chosen i).center)
          (R.chosen i).radius t ∈ (R.chosen i).chart.target :=
    (R.chosen i).sphere_subset_target
      (_root_.circleMap_mem_sphere _ (R.chosen i).radius_pos.le t)
  have hchart : (R.chosen i).chart ((R.chosen i).circleMap t) =
      _root_.circleMap ((R.chosen i).chart (R.chosen i).center)
        (R.chosen i).radius t := by
    unfold ComplexCoordinateDisk.circleMap
    exact (R.chosen i).chart.right_inv hzTarget
  have he0 : e.toOpenPartialHomeomorph p = (0, 0) := by
    change e0.toOpenPartialHomeomorph p = (0, 0)
    rw [← htp]
    change (R.chosen i).localDoubleBoundaryChart
        (Dplus j) (R.chosen j) t htDomain hregular
          ((R.chosen i).chart ((R.chosen i).circleMap t)) = (0, 0)
    rw [(R.chosen i).localDoubleBoundaryChart_apply, hchart]
    apply Prod.ext
    · change radialDefining
        ((R.chosen i).chart (R.chosen i).center) (R.chosen i).radius
          (_root_.circleMap ((R.chosen i).chart (R.chosen i).center)
            (R.chosen i).radius t) = 0
      exact radialDefining_circleMap _ (R.chosen i).radius_pos.le t
    · change (R.chosen i).transitionRadialDefining (Dplus j) (R.chosen j)
        (_root_.circleMap ((R.chosen i).chart (R.chosen i).center)
          (R.chosen i).radius t) = 0
      rw [(R.chosen i).transitionRadialDefining_circleMap]
      exact sub_eq_zero.mpr hvalue
  exact ⟨e, hpE, he0, himage⟩

theorem exists_ambient_doubleBoundaryChart_zero
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    {p : X} (hp : p ∈ frontier (coordinateDiskFamilyCarrier R.chosen))
    {i j : Fin n} (hi : i ∈ R.activeBoundaryIndices p)
    (hj : j ∈ R.activeBoundaryIndices p) (hij : i ≠ j) :
    ∃ e : AmbientRealC1OpenPartialHomeomorph X,
      p ∈ e.toOpenPartialHomeomorph.source ∧
        e.toOpenPartialHomeomorph p = (0, 0) ∧
        e.toOpenPartialHomeomorph.IsImage
          (coordinateDiskFamilyCarrier R.chosen) coordinateWedge := by
  rcases lt_or_gt_of_ne hij with hijlt | hjilt
  · exact R.exists_ambient_doubleBoundaryChart_zero_of_lt hcenter hp hi hj hijlt
  · exact R.exists_ambient_doubleBoundaryChart_zero_of_lt hcenter hp hj hi hjilt

/-- Frontier points at which exactly two selected coordinate circles are active. These are the
only points where the raw carrier has a re-entrant corner. -/
noncomputable def exposedDoublePoints
    (R : RegularizedFamily D Dplus) : Set X :=
  {p | p ∈ frontier (coordinateDiskFamilyCarrier R.chosen) ∧
    (R.activeBoundaryIndices p).card = 2}

theorem exposedDoublePoints_subset_oldDoublePoints
    (R : RegularizedFamily D Dplus) :
    R.exposedDoublePoints ⊆ oldDoublePoints R.chosen := by
  classical
  intro p hp
  obtain ⟨i, j, hij, hpair⟩ := Finset.card_eq_two.mp hp.2
  have hi : i ∈ R.activeBoundaryIndices p := by simp [hpair]
  have hj : j ∈ R.activeBoundaryIndices p := by simp [hpair]
  have hpI : p ∈ (R.chosen i).boundaryCarrier :=
    (R.mem_activeBoundaryIndices p i).mp hi
  have hpJ : p ∈ (R.chosen j).boundaryCarrier :=
    (R.mem_activeBoundaryIndices p j).mp hj
  rcases lt_or_gt_of_ne hij with hijlt | hjilt
  · exact Set.mem_iUnion_of_mem
      (⟨(i, j), hijlt⟩ : {ij : Fin n × Fin n // ij.1 < ij.2}) ⟨hpI, hpJ⟩
  · exact Set.mem_iUnion_of_mem
      (⟨(j, i), hjilt⟩ : {ij : Fin n × Fin n // ij.1 < ij.2}) ⟨hpJ, hpI⟩

theorem exposedDoublePoints_finite [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center) :
    R.exposedDoublePoints.Finite :=
  (oldDoublePoints_finite R.chosen fun _i _j hij =>
    R.boundaryIntersection_finite hcenter hij).subset
      R.exposedDoublePoints_subset_oldDoublePoints

/-- Every exposed point lies in the open union of the original buffer disks.  The regularized
circle through it has the same center as its buffer and a strictly smaller radius. -/
theorem exposedDoublePoint_mem_bufferOpenCarrier
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    (p : R.exposedDoublePoints) :
    p.1 ∈ coordinateDiskFamilyOpenCarrier Dplus := by
  have hpRaw : p.1 ∈ coordinateDiskFamilyCarrier R.chosen :=
    (coordinateDiskFamilyCarrier_isCompact R.chosen).isClosed.frontier_subset p.2.1
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hpRaw
  apply Set.mem_iUnion_of_mem i
  exact (R.chosen i).carrier_subset_openCarrier_of_center_eq (Dplus i)
    (R.chosen_center_eq_buffer hcenter i) (R.outer_radius_lt i) hi

/-- Pairwise disjoint open neighborhoods of all exposed double points, shrunk inside the open
union of the original buffer disks. -/
noncomputable def roundingNeighborhoods [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center) : X → Set X :=
  fun p =>
    Classical.choose (R.exposedDoublePoints_finite hcenter).t2_separation p ∩
      coordinateDiskFamilyOpenCarrier Dplus

theorem mem_roundingNeighborhoods [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    (p : R.exposedDoublePoints) :
    p.1 ∈ R.roundingNeighborhoods hcenter p.1 :=
  ⟨(Classical.choose_spec
      (R.exposedDoublePoints_finite hcenter).t2_separation).1 p |>.1,
    R.exposedDoublePoint_mem_bufferOpenCarrier hcenter p⟩

theorem isOpen_roundingNeighborhoods [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center) (p : X) :
    IsOpen (R.roundingNeighborhoods hcenter p) :=
  ((Classical.choose_spec
      (R.exposedDoublePoints_finite hcenter).t2_separation).1 p |>.2).inter
    (coordinateDiskFamilyOpenCarrier_isOpen Dplus)

theorem pairwiseDisjoint_roundingNeighborhoods
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center) :
    R.exposedDoublePoints.PairwiseDisjoint (R.roundingNeighborhoods hcenter) :=
  fun _p hp _q hq hpq =>
    ((Classical.choose_spec
      (R.exposedDoublePoints_finite hcenter).t2_separation).2 hp hq hpq).mono
        Set.inter_subset_left Set.inter_subset_left

theorem roundingNeighborhoods_subset_bufferOpenCarrier
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center) (p : X) :
    R.roundingNeighborhoods hcenter p ⊆
      coordinateDiskFamilyOpenCarrier Dplus :=
  Set.inter_subset_right

/-- Chosen ambient signed-defining-function coordinates at an exposed corner. -/
structure ExposedCornerChart [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (p : R.exposedDoublePoints) where
  toAmbientRealC1OpenPartialHomeomorph : AmbientRealC1OpenPartialHomeomorph X
  mem_source : p.1 ∈
    toAmbientRealC1OpenPartialHomeomorph.toOpenPartialHomeomorph.source
  map_eq_zero :
    toAmbientRealC1OpenPartialHomeomorph.toOpenPartialHomeomorph p.1 = (0, 0)
  isImage : toAmbientRealC1OpenPartialHomeomorph.toOpenPartialHomeomorph.IsImage
    (coordinateDiskFamilyCarrier R.chosen) coordinateWedge

abbrev ExposedCornerChart.toOpenPartialHomeomorph
    [T2Space X] [IsManifold mℂ 1 X]
    {R : RegularizedFamily D Dplus} {p : R.exposedDoublePoints}
    (c : ExposedCornerChart R p) : OpenPartialHomeomorph X (ℝ × ℝ) :=
  c.toAmbientRealC1OpenPartialHomeomorph.toOpenPartialHomeomorph

theorem nonempty_exposedCornerChart [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    (p : R.exposedDoublePoints) : Nonempty (ExposedCornerChart R p) := by
  classical
  obtain ⟨i, j, hij, hpair⟩ := Finset.card_eq_two.mp p.2.2
  have hi : i ∈ R.activeBoundaryIndices p.1 := by simp [hpair]
  have hj : j ∈ R.activeBoundaryIndices p.1 := by simp [hpair]
  obtain ⟨e, hp, he, himage⟩ :=
    R.exists_ambient_doubleBoundaryChart_zero hcenter p.2.1 hi hj hij
  exact ⟨⟨e, hp, he, himage⟩⟩

/-- A chosen corner chart, restricted to its member of the pairwise-disjoint neighborhood
family. -/
noncomputable def separatedExposedCornerChart
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    (p : R.exposedDoublePoints) : ExposedCornerChart R p := by
  let c := Classical.choice (R.nonempty_exposedCornerChart hcenter p)
  let e := c.toAmbientRealC1OpenPartialHomeomorph.restrOpen
    (R.roundingNeighborhoods hcenter p.1)
    (R.isOpen_roundingNeighborhoods hcenter p.1)
  refine ⟨e, ?_, ?_, ?_⟩
  · change p.1 ∈
      (c.toOpenPartialHomeomorph.restrOpen
        (R.roundingNeighborhoods hcenter p.1)
        (R.isOpen_roundingNeighborhoods hcenter p.1)).source
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨c.mem_source, R.mem_roundingNeighborhoods hcenter p⟩
  · exact c.map_eq_zero
  · intro q hq
    change q ∈
      (c.toOpenPartialHomeomorph.restrOpen
        (R.roundingNeighborhoods hcenter p.1)
        (R.isOpen_roundingNeighborhoods hcenter p.1)).source at hq
    rw [OpenPartialHomeomorph.restrOpen_source] at hq
    change c.toOpenPartialHomeomorph q ∈ coordinateWedge ↔
      q ∈ coordinateDiskFamilyCarrier R.chosen
    exact c.isImage hq.1

end ComplexCoordinateDisk.RegularizedFamily

namespace RoundingPatch

/-- A positive coordinate square can be fitted into the target of a corner chart centered at
the origin. -/
theorem exists_positive_square_subset_target
    {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X (ℝ × ℝ)) {p : X}
    (hp : p ∈ e.source) (he : e p = (0, 0)) :
    ∃ δ : ℝ, 0 < δ ∧
      (Icc (0 : ℝ) δ ×ˢ Icc (0 : ℝ) δ) ⊆ e.target := by
  have hzero : (0, 0) ∈ e.target := by
    rw [← he]
    exact e.map_source hp
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (e.open_target.mem_nhds hzero)
  refine ⟨r / 2, by linarith, ?_⟩
  intro q hq
  apply hball
  rw [Metric.mem_ball, Prod.dist_eq]
  simp only [Real.dist_0_eq_abs, abs_of_nonneg hq.1.1,
    abs_of_nonneg hq.2.1]
  exact max_lt (hq.1.2.trans_lt (by linarith))
    (hq.2.2.trans_lt (by linarith))

end RoundingPatch

namespace ComplexCoordinateDisk.RegularizedFamily

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {n : ℕ} {D Dplus : Fin n → ComplexCoordinateDisk X}

theorem separatedExposedCornerChart_source_subset
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    (p : R.exposedDoublePoints) :
    (R.separatedExposedCornerChart hcenter p).toOpenPartialHomeomorph.source ⊆
      R.roundingNeighborhoods hcenter p.1 := by
  intro q hq
  simp only [separatedExposedCornerChart,
    AmbientRealC1OpenPartialHomeomorph.restrOpen] at hq
  exact hq.2

/-- The radius of the compact positive-square rounding patch at an exposed corner. -/
noncomputable def roundingDelta
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    (p : R.exposedDoublePoints) : ℝ :=
  Classical.choose (RoundingPatch.exists_positive_square_subset_target
    (R.separatedExposedCornerChart hcenter p).toOpenPartialHomeomorph
    (R.separatedExposedCornerChart hcenter p).mem_source
    (R.separatedExposedCornerChart hcenter p).map_eq_zero)

theorem roundingDelta_pos
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    (p : R.exposedDoublePoints) :
    0 < R.roundingDelta hcenter p :=
  (Classical.choose_spec (RoundingPatch.exists_positive_square_subset_target
    (R.separatedExposedCornerChart hcenter p).toOpenPartialHomeomorph
    (R.separatedExposedCornerChart hcenter p).mem_source
    (R.separatedExposedCornerChart hcenter p).map_eq_zero)).1

theorem roundingSquare_subset_target
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    (p : R.exposedDoublePoints) :
    (Icc (0 : ℝ) (R.roundingDelta hcenter p) ×ˢ
      Icc (0 : ℝ) (R.roundingDelta hcenter p)) ⊆
        (R.separatedExposedCornerChart hcenter p).toOpenPartialHomeomorph.target :=
  (Classical.choose_spec (RoundingPatch.exists_positive_square_subset_target
    (R.separatedExposedCornerChart hcenter p).toOpenPartialHomeomorph
    (R.separatedExposedCornerChart hcenter p).mem_source
    (R.separatedExposedCornerChart hcenter p).map_eq_zero)).2

/-- The compact add-only bulge in the ambient surface at one exposed double point. -/
noncomputable def cornerRoundingBulge
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    (p : R.exposedDoublePoints) : Set X :=
  (R.separatedExposedCornerChart hcenter p).toOpenPartialHomeomorph.symm ''
    coordinateRoundingBulge (R.roundingDelta hcenter p)

theorem coordinateRoundingBulge_subset_target
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    (p : R.exposedDoublePoints) :
    coordinateRoundingBulge (R.roundingDelta hcenter p) ⊆
      (R.separatedExposedCornerChart hcenter p).toOpenPartialHomeomorph.target :=
  inter_subset_left.trans (R.roundingSquare_subset_target hcenter p)

theorem cornerRoundingBulge_subset_roundingNeighborhood
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    (p : R.exposedDoublePoints) :
    R.cornerRoundingBulge hcenter p ⊆ R.roundingNeighborhoods hcenter p.1 := by
  rintro q ⟨z, hz, rfl⟩
  apply R.separatedExposedCornerChart_source_subset hcenter p
  exact (R.separatedExposedCornerChart hcenter p).toOpenPartialHomeomorph.mapsTo_symm
    (R.coordinateRoundingBulge_subset_target hcenter p hz)

theorem cornerRoundingBulge_subset_chart_source
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    (p : R.exposedDoublePoints) :
    R.cornerRoundingBulge hcenter p ⊆
      (R.separatedExposedCornerChart hcenter p).toOpenPartialHomeomorph.source := by
  rintro q ⟨z, hz, rfl⟩
  exact (R.separatedExposedCornerChart hcenter p).toOpenPartialHomeomorph.mapsTo_symm
    (R.coordinateRoundingBulge_subset_target hcenter p hz)

theorem corner_mem_cornerRoundingBulge
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    (p : R.exposedDoublePoints) :
    p.1 ∈ R.cornerRoundingBulge hcenter p := by
  let e := (R.separatedExposedCornerChart hcenter p).toOpenPartialHomeomorph
  have hzeroSquare : (0, 0) ∈
      Icc (0 : ℝ) (R.roundingDelta hcenter p) ×ˢ
        Icc (0 : ℝ) (R.roundingDelta hcenter p) := by
    simp only [Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨le_rfl, (R.roundingDelta_pos hcenter p).le⟩,
      ⟨le_rfl, (R.roundingDelta_pos hcenter p).le⟩⟩
  have hzeroBulge : (0, 0) ∈
      coordinateRoundingBulge (R.roundingDelta hcenter p) :=
    ⟨hzeroSquare, coordinateWedge_subset_coordinateRoundedWedge _ (Or.inl le_rfl)⟩
  refine ⟨(0, 0), hzeroBulge, ?_⟩
  rw [← (R.separatedExposedCornerChart hcenter p).map_eq_zero]
  exact e.left_inv (R.separatedExposedCornerChart hcenter p).mem_source

theorem isCompact_cornerRoundingBulge
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    (p : R.exposedDoublePoints) :
    IsCompact (R.cornerRoundingBulge hcenter p) := by
  exact (isCompact_coordinateRoundingBulge _).image_of_continuousOn
    ((R.separatedExposedCornerChart hcenter p).toOpenPartialHomeomorph.continuousOn_symm.mono
      (R.coordinateRoundingBulge_subset_target hcenter p))

theorem isConnected_cornerRoundingBulge
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    (p : R.exposedDoublePoints) :
    IsConnected (R.cornerRoundingBulge hcenter p) := by
  exact (isConnected_coordinateRoundingBulge (R.roundingDelta_pos hcenter p)).image _
    ((R.separatedExposedCornerChart hcenter p).toOpenPartialHomeomorph.continuousOn_symm.mono
      (R.coordinateRoundingBulge_subset_target hcenter p))

/-- The raw finite-disk carrier with all exposed double corners rounded by disjoint compact
add-only bulges. -/
noncomputable def roundedCarrier
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center) : Set X :=
  coordinateDiskFamilyCarrier R.chosen ∪
    ⋃ p : R.exposedDoublePoints, R.cornerRoundingBulge hcenter p

/-- The finite union of all compact corner bulges. -/
noncomputable def allCornerRoundingBulges
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center) : Set X :=
  ⋃ p : R.exposedDoublePoints, R.cornerRoundingBulge hcenter p

theorem roundedCarrier_eq_carrier_union_allCornerRoundingBulges
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center) :
    R.roundedCarrier hcenter = coordinateDiskFamilyCarrier R.chosen ∪
      R.allCornerRoundingBulges hcenter :=
  rfl

theorem isCompact_allCornerRoundingBulges
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center) :
    IsCompact (R.allCornerRoundingBulges hcenter) := by
  let _ : Finite R.exposedDoublePoints :=
    R.exposedDoublePoints_finite hcenter
  exact isCompact_iUnion fun p => R.isCompact_cornerRoundingBulge hcenter p

theorem carrier_subset_roundedCarrier
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center) :
    coordinateDiskFamilyCarrier R.chosen ⊆ R.roundedCarrier hcenter :=
  subset_union_left

theorem roundedCarrier_subset_carrier_union_roundingNeighborhoods
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center) :
    R.roundedCarrier hcenter ⊆ coordinateDiskFamilyCarrier R.chosen ∪
      ⋃ p : R.exposedDoublePoints, R.roundingNeighborhoods hcenter p.1 := by
  apply union_subset_union_right
  exact iUnion_mono fun p => R.cornerRoundingBulge_subset_roundingNeighborhood hcenter p

/-- The raw regularized carrier lies in the open union of its buffer disks. -/
theorem carrier_subset_bufferOpenCarrier
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center) :
    coordinateDiskFamilyCarrier R.chosen ⊆
      coordinateDiskFamilyOpenCarrier Dplus := by
  intro q hq
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
  exact Set.mem_iUnion_of_mem i
    ((R.chosen i).carrier_subset_openCarrier_of_center_eq (Dplus i)
      (R.chosen_center_eq_buffer hcenter i) (R.outer_radius_lt i) hi)

/-- Rounding stays inside the finite buffered chart union. -/
theorem roundedCarrier_subset_bufferOpenCarrier
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center) :
    R.roundedCarrier hcenter ⊆ coordinateDiskFamilyOpenCarrier Dplus := by
  refine (R.roundedCarrier_subset_carrier_union_roundingNeighborhoods hcenter).trans ?_
  apply Set.union_subset (R.carrier_subset_bufferOpenCarrier hcenter)
  intro q hq
  obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hq
  exact R.roundingNeighborhoods_subset_bufferOpenCarrier hcenter p hp

theorem roundedCarrier_subset_bufferCarrier
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center) :
    R.roundedCarrier hcenter ⊆ coordinateDiskFamilyCarrier Dplus :=
  (R.roundedCarrier_subset_bufferOpenCarrier hcenter).trans
    (coordinateDiskFamilyOpenCarrier_subset Dplus)

theorem isCompact_roundedCarrier
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center) :
    IsCompact (R.roundedCarrier hcenter) := by
  let _ : Finite R.exposedDoublePoints :=
    R.exposedDoublePoints_finite hcenter
  exact (coordinateDiskFamilyCarrier_isCompact R.chosen).union
    (isCompact_iUnion fun p => R.isCompact_cornerRoundingBulge hcenter p)

theorem isConnected_roundedCarrier
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    (hconnected : IsConnected (coordinateDiskFamilyCarrier R.chosen)) :
    IsConnected (R.roundedCarrier hcenter) := by
  let s : Option R.exposedDoublePoints → Set X
    | none => coordinateDiskFamilyCarrier R.chosen
    | some p => R.cornerRoundingBulge hcenter p
  have hs : ∀ i, IsConnected (s i) := by
    intro i
    cases i with
    | none => exact hconnected
    | some p => exact R.isConnected_cornerRoundingBulge hcenter p
  have hraw : ∀ p : R.exposedDoublePoints,
      p.1 ∈ coordinateDiskFamilyCarrier R.chosen := by
    intro p
    exact (coordinateDiskFamilyCarrier_isCompact R.chosen).isClosed.frontier_subset p.2.1
  have hnoneSome : ∀ p : R.exposedDoublePoints,
      (s none ∩ s (some p)).Nonempty := by
    intro p
    exact ⟨p.1, hraw p, R.corner_mem_cornerRoundingBulge hcenter p⟩
  have hsomeNone : ∀ p : R.exposedDoublePoints,
      (s (some p) ∩ s none).Nonempty := by
    intro p
    exact ⟨p.1, R.corner_mem_cornerRoundingBulge hcenter p, hraw p⟩
  have hgraph : ∀ i j, Relation.ReflTransGen
      (fun i j : Option R.exposedDoublePoints => (s i ∩ s j).Nonempty) i j := by
    intro i j
    cases i with
    | none =>
        cases j with
        | none => exact Relation.ReflTransGen.refl
        | some p => exact Relation.ReflTransGen.single (hnoneSome p)
    | some p =>
        cases j with
        | none => exact Relation.ReflTransGen.single (hsomeNone p)
        | some q =>
            have hpnone : Relation.ReflTransGen
                (fun i j : Option R.exposedDoublePoints =>
                  (s i ∩ s j).Nonempty) (some p) none :=
              Relation.ReflTransGen.single (hsomeNone p)
            exact hpnone.tail (hnoneSome q)
  have hall : IsConnected (⋃ i, s i) :=
    IsConnected.iUnion_of_reflTransGen hs hgraph
  have heq : (⋃ i, s i) = R.roundedCarrier hcenter := by
    apply Subset.antisymm
    · intro q hq
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
      cases i with
      | none => exact Or.inl hi
      | some p => exact Or.inr (Set.mem_iUnion_of_mem p hi)
    · intro q hq
      rcases hq with hq | hq
      · exact Set.mem_iUnion_of_mem none hq
      · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hq
        exact Set.mem_iUnion_of_mem (some p) hp
  rw [heq] at hall
  exact hall

theorem mem_cornerRoundingBulge_iff_chart_mem
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    (p : R.exposedDoublePoints) {q : X}
    (hq : q ∈
      (R.separatedExposedCornerChart hcenter p).toOpenPartialHomeomorph.source) :
    q ∈ R.cornerRoundingBulge hcenter p ↔
      (R.separatedExposedCornerChart hcenter p).toOpenPartialHomeomorph q ∈
        coordinateRoundingBulge (R.roundingDelta hcenter p) := by
  let e := (R.separatedExposedCornerChart hcenter p).toOpenPartialHomeomorph
  constructor
  · rintro ⟨z, hz, hzeq⟩
    have hztarget : z ∈ e.target :=
      R.coordinateRoundingBulge_subset_target hcenter p hz
    rw [← hzeq, e.right_inv hztarget]
    exact hz
  · intro hz
    refine ⟨e q, hz, ?_⟩
    exact e.left_inv hq

theorem not_mem_cornerRoundingBulge_of_ne
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    {p r : R.exposedDoublePoints} (hpr : p ≠ r) {q : X}
    (hq : q ∈
      (R.separatedExposedCornerChart hcenter p).toOpenPartialHomeomorph.source) :
    q ∉ R.cornerRoundingBulge hcenter r := by
  intro hqr
  have hqP : q ∈ R.roundingNeighborhoods hcenter p.1 :=
    R.separatedExposedCornerChart_source_subset hcenter p hq
  have hqR : q ∈ R.roundingNeighborhoods hcenter r.1 :=
    R.cornerRoundingBulge_subset_roundingNeighborhood hcenter r hqr
  have hcoe : p.1 ≠ r.1 := by
    intro h
    exact hpr (Subtype.ext h)
  exact Set.disjoint_left.mp
    (R.pairwiseDisjoint_roundingNeighborhoods hcenter p.2 r.2 hcoe) hqP hqR

/-- On the whole source of a separated corner chart, all other rounding patches disappear and
the global rounded carrier is exactly the smooth rounded wedge. -/
theorem separatedExposedCornerChart_isImage_roundedCarrier
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    (p : R.exposedDoublePoints) :
    (R.separatedExposedCornerChart hcenter p).toOpenPartialHomeomorph.IsImage
      (R.roundedCarrier hcenter)
      (coordinateRoundedWedge (R.roundingDelta hcenter p)) := by
  intro q hq
  let e := (R.separatedExposedCornerChart hcenter p).toOpenPartialHomeomorph
  have hraw : e q ∈ coordinateWedge ↔
      q ∈ coordinateDiskFamilyCarrier R.chosen :=
    (R.separatedExposedCornerChart hcenter p).isImage hq
  have hown : q ∈ R.cornerRoundingBulge hcenter p ↔
      e q ∈ coordinateRoundingBulge (R.roundingDelta hcenter p) :=
    R.mem_cornerRoundingBulge_iff_chart_mem hcenter p hq
  rw [← coordinateWedge_union_coordinateRoundingBulge
    (R.roundingDelta_pos hcenter p)]
  constructor
  · intro hz
    rcases hz with hz | hz
    · exact Or.inl (hraw.mp hz)
    · exact Or.inr (Set.mem_iUnion_of_mem p (hown.mpr hz))
  · intro hz
    rcases hz with hz | hz
    · exact Or.inl (hraw.mpr hz)
    · obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hz
      by_cases hrp : r = p
      · subst r
        exact Or.inr (hown.mp hr)
      · have hnot : q ∉ R.cornerRoundingBulge hcenter r :=
          R.not_mem_cornerRoundingBulge_of_ne hcenter
            (p := p) (r := r) (Ne.symm hrp) hq
        exact (hnot hr).elim

/-- At every frontier point covered by a separated corner patch, composition with the smooth
regular-level chart gives an ambient half-plane chart for the globally rounded carrier. -/
theorem exists_roundedCornerHalfPlaneChart
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    (p : R.exposedDoublePoints) {q : X}
    (hqSource : q ∈
      (R.separatedExposedCornerChart hcenter p).toOpenPartialHomeomorph.source)
    (hqFrontier : q ∈ frontier (R.roundedCarrier hcenter)) :
    ∃ f : AmbientRealC1OpenPartialHomeomorph X,
      q ∈ f.toOpenPartialHomeomorph.source ∧
        f.toOpenPartialHomeomorph.IsImage
          (R.roundedCarrier hcenter) coordinateHalfPlane := by
  let c :=
    (R.separatedExposedCornerChart hcenter p).toAmbientRealC1OpenPartialHomeomorph
  let e := c.toOpenPartialHomeomorph
  have heImage := R.separatedExposedCornerChart_isImage_roundedCarrier hcenter p
  have heqFrontier : e q ∈
      frontier (coordinateRoundedWedge (R.roundingDelta hcenter p)) :=
    (heImage.frontier.apply_mem_iff hqSource).mpr hqFrontier
  have hzero : roundedWedgeDefining (R.roundingDelta hcenter p) (e q) = 0 :=
    roundedWedgeDefining_eq_zero_of_mem_frontier heqFrontier
  let l := c1LocalRoundedWedgeChart (R.roundingDelta_pos hcenter p) hzero
  have heqSource : e q ∈ l.source :=
    mem_c1LocalRoundedWedgeChart_source (R.roundingDelta_pos hcenter p) hzero
  let f := c.transPlaneRestrContDiff
    (localRoundedWedgeChart (R.roundingDelta_pos hcenter p) hzero)
  refine ⟨f, ?_, ?_⟩
  · change q ∈ (e.trans l).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hqSource, heqSource⟩
  · intro z hz
    change z ∈ (e.trans l).source at hz
    rw [OpenPartialHomeomorph.trans_source] at hz
    change l (e z) ∈ coordinateHalfPlane ↔ z ∈ R.roundedCarrier hcenter
    exact (c1LocalRoundedWedgeChart_isImage
      (R.roundingDelta_pos hcenter p) hzero hz.2).trans
        (heImage hz.1)

/-- Away from all corner-chart sources the compact bulge union is closed and absent. Hence the
rounded carrier agrees locally with the raw carrier, and a raw single-circle inverse-function
chart remains a half-plane chart. -/
theorem exists_roundedSingleHalfPlaneChart_of_no_corner_source
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    {q : X} (hqFrontier : q ∈ frontier (R.roundedCarrier hcenter))
    (hno : ¬ ∃ p : R.exposedDoublePoints,
      q ∈ (R.separatedExposedCornerChart hcenter p).toOpenPartialHomeomorph.source) :
    ∃ f : AmbientRealC1OpenPartialHomeomorph X,
      q ∈ f.toOpenPartialHomeomorph.source ∧
        f.toOpenPartialHomeomorph.IsImage
          (R.roundedCarrier hcenter) coordinateHalfPlane := by
  have hqRounded : q ∈ R.roundedCarrier hcenter :=
    (R.isCompact_roundedCarrier hcenter).isClosed.frontier_subset hqFrontier
  have hqNotBulges : q ∉ R.allCornerRoundingBulges hcenter := by
    intro hq
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hq
    apply hno
    exact ⟨p, R.cornerRoundingBulge_subset_chart_source hcenter p hp⟩
  have hqRaw : q ∈ coordinateDiskFamilyCarrier R.chosen := by
    rw [R.roundedCarrier_eq_carrier_union_allCornerRoundingBulges hcenter] at hqRounded
    exact hqRounded.resolve_right hqNotBulges
  have hqNotInteriorRaw : q ∉ interior (coordinateDiskFamilyCarrier R.chosen) := by
    intro hqInterior
    have hqInteriorRounded : q ∈ interior (R.roundedCarrier hcenter) :=
      interior_mono (R.carrier_subset_roundedCarrier hcenter) hqInterior
    exact ((mem_frontier_iff_notMem_interior hqRounded).mp hqFrontier)
      hqInteriorRounded
  have hqRawFrontier : q ∈ frontier (coordinateDiskFamilyCarrier R.chosen) :=
    (mem_frontier_iff_notMem_interior hqRaw).mpr hqNotInteriorRaw
  have hactiveNonempty : (R.activeBoundaryIndices q).Nonempty :=
    R.activeBoundaryIndices_nonempty_of_mem_frontier hqRawFrontier
  have hcardPos : 0 < (R.activeBoundaryIndices q).card :=
    Finset.card_pos.mpr hactiveNonempty
  have hcardLe : (R.activeBoundaryIndices q).card ≤ 2 :=
    R.card_activeBoundaryIndices_le_two q
  have hcardNeTwo : (R.activeBoundaryIndices q).card ≠ 2 := by
    intro hcard
    let p : R.exposedDoublePoints := ⟨q, hqRawFrontier, hcard⟩
    apply hno
    exact ⟨p, (R.separatedExposedCornerChart hcenter p).mem_source⟩
  have hcard : (R.activeBoundaryIndices q).card = 1 := by omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  obtain ⟨e, hqe, heImage⟩ :=
    R.exists_ambientC1_singleBoundaryChart hqRawFrontier hi
  let B := R.allCornerRoundingBulges hcenter
  have hBclosed : IsClosed B := (R.isCompact_allCornerRoundingBulges hcenter).isClosed
  let f := e.restrOpen Bᶜ hBclosed.isOpen_compl
  refine ⟨f, ?_, ?_⟩
  · change q ∈ (e.toOpenPartialHomeomorph.restrOpen Bᶜ hBclosed.isOpen_compl).source
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hqe, hqNotBulges⟩
  · apply isImage_restrOpen_of_local_iff
      e.toOpenPartialHomeomorph heImage Bᶜ hBclosed.isOpen_compl
    intro z hz
    constructor
    · exact fun hraw => R.carrier_subset_roundedCarrier hcenter hraw
    · intro hrounded
      rw [R.roundedCarrier_eq_carrier_union_allCornerRoundingBulges hcenter] at hrounded
      exact hrounded.resolve_right hz

/-- Every point of the rounded frontier has an ambient half-plane chart. Corner points use the
smooth rounded defining function; all remaining points retain a single-circle chart after
removing the closed finite bulge union. -/
theorem exists_roundedHalfPlaneChart
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    {q : X} (hq : q ∈ frontier (R.roundedCarrier hcenter)) :
    ∃ f : AmbientRealC1OpenPartialHomeomorph X,
      q ∈ f.toOpenPartialHomeomorph.source ∧
        f.toOpenPartialHomeomorph.IsImage
          (R.roundedCarrier hcenter) coordinateHalfPlane := by
  by_cases hcorner : ∃ p : R.exposedDoublePoints,
      q ∈ (R.separatedExposedCornerChart hcenter p).toOpenPartialHomeomorph.source
  · obtain ⟨p, hp⟩ := hcorner
    exact R.exists_roundedCornerHalfPlaneChart hcenter p hp hq
  · exact R.exists_roundedSingleHalfPlaneChart_of_no_corner_source
      hcenter hq hcorner

theorem closure_interior_coordinateHalfPlane_for_rounding :
    closure (interior coordinateHalfPlane) = coordinateHalfPlane := by
  have hhalf : coordinateHalfPlane =
      Set.Ici (0 : ℝ) ×ˢ (univ : Set ℝ) := by
    ext z
    simp only [coordinateHalfPlane, Set.mem_ofPred_eq, Set.mem_prod,
      Set.mem_Ici, Set.mem_univ, and_true]
  rw [hhalf, interior_prod_eq, interior_Ici, interior_univ,
    closure_prod_eq, closure_Ioi, closure_univ]

theorem closure_interior_roundedCarrier
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center) :
    closure (interior (R.roundedCarrier hcenter)) = R.roundedCarrier hcenter := by
  apply Subset.antisymm
  · exact closure_minimal interior_subset (R.isCompact_roundedCarrier hcenter).isClosed
  · intro q hq
    by_cases hqInterior : q ∈ interior (R.roundedCarrier hcenter)
    · exact subset_closure hqInterior
    · have hqFrontier : q ∈ frontier (R.roundedCarrier hcenter) :=
        (mem_frontier_iff_notMem_interior hq).mpr hqInterior
      obtain ⟨e, hqe, heImage⟩ := R.exists_roundedHalfPlaneChart hcenter hqFrontier
      apply (heImage.interior.closure.apply_mem_iff hqe).mp
      rw [closure_interior_coordinateHalfPlane_for_rounding]
      exact (heImage hqe).mpr hq

end ComplexCoordinateDisk.RegularizedFamily

/-- A compact connected regular-closed surface carrier equipped at every frontier point with an
ambient half-plane chart. For `roundedRegularizedCompactSurface` below, the corner charts are
the explicit C¹ inverse-function charts built from `roundedWedgeDefining`; single-circle points
retain the signed radial inverse-function charts. -/
structure AmbientC1CompactSurface (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] where
  carrier : Set X
  isCompact_carrier : IsCompact carrier
  isConnected_carrier : IsConnected carrier
  closure_interior_carrier : closure (interior carrier) = carrier
  exists_ambient_halfPlane_model : ∀ {p : X}, p ∈ frontier carrier →
    ∃ e : AmbientRealC1OpenPartialHomeomorph X,
      p ∈ e.toOpenPartialHomeomorph.source ∧
        e.toOpenPartialHomeomorph.IsImage carrier coordinateHalfPlane

namespace RegularizedCompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

/-- Add-only simultaneous C¹ rounding of all exposed re-entrant corners of a regularized compact
surface. -/
noncomputable def roundedAmbientC1Surface (K : RegularizedCompactSurface X) :
    AmbientC1CompactSurface X where
  carrier := K.regularized.roundedCarrier K.center_eq
  isCompact_carrier := K.regularized.isCompact_roundedCarrier K.center_eq
  isConnected_carrier := K.regularized.isConnected_roundedCarrier
    K.center_eq K.carrier_connected
  closure_interior_carrier :=
    K.regularized.closure_interior_roundedCarrier K.center_eq
  exists_ambient_halfPlane_model :=
    K.regularized.exists_roundedHalfPlaneChart K.center_eq

theorem carrier_subset_roundedAmbientC1Surface
    (K : RegularizedCompactSurface X) :
    K.carrier ⊆ K.roundedAmbientC1Surface.carrier :=
  K.regularized.carrier_subset_roundedCarrier K.center_eq

/-- The rounded surface remains inside the finite family of buffered coordinate disks selected
before regularization. -/
theorem roundedAmbientC1Surface_carrier_subset_bufferCarrier
    (K : RegularizedCompactSurface X) :
    K.roundedAmbientC1Surface.carrier ⊆
      coordinateDiskFamilyCarrier K.Dplus :=
  K.regularized.roundedCarrier_subset_bufferCarrier K.center_eq

end RegularizedCompactSurface

end Submission
