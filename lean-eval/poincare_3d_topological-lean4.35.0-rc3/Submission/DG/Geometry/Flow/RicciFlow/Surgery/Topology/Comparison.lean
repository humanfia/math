-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ExteriorRegion.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ComparisonDefs.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SupportRegion.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SupportRegionNeck.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ComparisonSupportRegion.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/Comparison.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.SphericalRegion
import Submission.DG.Topology.Connected.CoverBySides
import Submission.DG.Topology.SphereSeparation.NormalChartHalves
import Submission.DG.Topology.Manifold.InteriorImage
import Submission.DG.Topology.VanKampen.SmoothSphereSeparation
import Submission.DG.Topology.SphereSeparation.HalfSpaceClosure
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ChildParent
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.StaticNeckChildCore
import Submission.DG.Topology.Manifold.PartialDiffeomorphTrans
import Submission.DG.Topology.Manifold.SmoothEmbeddingOpenTarget
import Submission.DG.Topology.Manifold.SmoothEmbeddingComposition
import Submission.DG.Topology.Manifold.OpenEmbedding
import Submission.DG.Topology.Manifold.ImmersionDifferential
import Submission.DG.Topology.Manifold.ImmersionImageNhds
import Submission.DG.Topology.Manifold.OpenSubtypeDiffeomorph
import Submission.DG.Topology.Manifold.ChartPartialDiffeomorph
import Submission.DG.Topology.Manifold.EuclideanBoundaryCoordinates
import Submission.DG.Topology.Manifold.ConnectedInterior
import Submission.DG.Topology.Manifold.SmoothBoundaryAtlas
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.Homology
import Submission.DG.Topology.SphereSeparation.SideClosureDisjoint

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ExteriorRegion.lean ======
section


noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

noncomputable def SmoothSphericalRegion.interiorImage (P : OrientedThreeStage.{u})
    (C : SmoothSphericalRegion P) : Set P.Carrier :=
  letI := C.charts
  letI := C.smooth
  (Subtype.val : C.region → P.Carrier) '' (𝓡∂ 3).interior C.region

theorem SmoothSphericalRegion.region_eq_interiorImage_union_spheres {P : OrientedThreeStage.{u}}
    (C : SmoothSphericalRegion P) :
    C.region = C.interiorImage ∪ (⋃ b, Set.range (fun y : Sphere 2 => (C.sphere b y).1)) :=
  letI := C.charts
  letI := C.smooth
  let h := ModelWithCorners.interior_union_boundary_eq_univ (I := (𝓡∂ 3)) (M := C.region)
  let himg : (Subtype.val : C.region → P.Carrier) '' (𝓡∂ 3).interior C.region ∪
      (⋃ b, (Subtype.val : C.region → P.Carrier) '' Set.range (C.sphere b)) = C.region := by
    simpa only [Set.image_univ, Subtype.range_coe, Set.image_union, C.boundary_eq,
      Set.image_iUnion] using
      congrArg (fun s : Set C.region => (Subtype.val : C.region → P.Carrier) '' s) h
  have hgoal : (Subtype.val : C.region → P.Carrier) '' (𝓡∂ 3).interior C.region ∪
      (⋃ b, (Subtype.val : C.region → P.Carrier) '' Set.range (C.sphere b)) =
      C.interiorImage ∪ (⋃ b, Set.range (fun y : Sphere 2 => (C.sphere b y).1)) := by
    rw [SmoothSphericalRegion.interiorImage]
    congr 1
    exact Set.iUnion_congr fun b =>
      (Set.range_comp (Subtype.val : C.region → P.Carrier) (⇑(C.sphere b))).symm
  himg.symm.trans hgoal

theorem SmoothSphericalRegion.interiorImage_subset_region {P : OrientedThreeStage.{u}}
    (C : SmoothSphericalRegion P) : C.interiorImage ⊆ C.region :=
  letI := C.charts
  letI := C.smooth
  fun x hx => by
    obtain ⟨p, -, rfl⟩ := hx
    exact p.2

theorem SmoothSphericalRegion.isOpen_interiorImage {P : OrientedThreeStage.{u}}
    (C : SmoothSphericalRegion P) : IsOpen C.interiorImage :=
  letI := C.charts
  letI := C.smooth
  by
    have h := DifferentialGeometry.Topology.Manifold.isOpen_image_interior_of_isImmersion
      (I := (𝓡∂ 3)) (J := ThreeModel) C.induced.isImmersion (by rfl)
    simpa only [SmoothSphericalRegion.interiorImage] using h

theorem SmoothSphericalRegion.interiorImage_subset_interior {P : OrientedThreeStage.{u}}
    (C : SmoothSphericalRegion P) : C.interiorImage ⊆ interior C.region :=
  interior_maximal C.interiorImage_subset_region C.isOpen_interiorImage

theorem SmoothSphericalRegion.closure_interiorImage_eq_region {P : OrientedThreeStage.{u}}
    (C : SmoothSphericalRegion P) : closure C.interiorImage = C.region :=
  letI := C.charts
  letI := C.smooth
  by
    have h := DifferentialGeometry.Topology.Manifold.closure_image_interior_eq_closure_range
      (I := (𝓡∂ 3)) (M := C.region)
    rw [SmoothSphericalRegion.interiorImage]
    exact h.trans C.compact.isClosed.closure_eq

theorem SmoothSphericalRegion.frontier_subset_spheres {P : OrientedThreeStage.{u}}
    (C : SmoothSphericalRegion P) :
    frontier C.region ⊆ ⋃ b, Set.range (fun y : Sphere 2 => (C.sphere b y).1) :=
  letI := C.charts
  letI := C.smooth
  fun x hx => by
    have hxR : x ∈ C.region := by
      have h1 : x ∈ closure C.region := hx.1
      rwa [C.compact.isClosed.closure_eq] at h1
    have h2 : x ∈ C.interiorImage ∪
        ⋃ b, Set.range (fun y : Sphere 2 => (C.sphere b y).1) := by
      rw [← C.region_eq_interiorImage_union_spheres]
      exact hxR
    rcases h2 with h | h
    · exact absurd (C.interiorImage_subset_interior h) hx.2
    · exact h

structure SphericalSide {P : OrientedThreeStage.{u}} (C : SmoothSphericalRegion P)
    (b : C.Boundary) where
  outer : Set P.Carrier
  inner : Set P.Carrier
  isOpen_outer : IsOpen outer
  isOpen_inner : IsOpen inner
  isConnected_outer : IsConnected outer
  isConnected_inner : IsConnected inner
  disjoint_outer_inner : Disjoint outer inner
  disjoint_outer_region : Disjoint outer C.region
  union_eq_compl : outer ∪ inner = (Set.range (fun y : Sphere 2 => (C.sphere b y).1))ᶜ
  closure_outer : closure outer = outer ∪ Set.range (fun y : Sphere 2 => (C.sphere b y).1)
  closure_inner : closure inner = inner ∪ Set.range (fun y : Sphere 2 => (C.sphere b y).1)
  interiorImage_subset_inner : C.interiorImage ⊆ inner

namespace SphericalSide

variable {P : OrientedThreeStage.{u}} {C : SmoothSphericalRegion P} {b : C.Boundary}

theorem outer_subset_compl (d : SphericalSide C b) :
    d.outer ⊆ (Set.range (fun y : Sphere 2 => (C.sphere b y).1))ᶜ :=
  fun _ hx => d.union_eq_compl ▸ Set.mem_union_left _ hx

theorem inner_subset_compl (d : SphericalSide C b) :
    d.inner ⊆ (Set.range (fun y : Sphere 2 => (C.sphere b y).1))ᶜ :=
  fun _ hx => d.union_eq_compl ▸ Set.mem_union_right _ hx

theorem disjoint_outer_range (d : SphericalSide C b) :
    Disjoint d.outer (Set.range (fun y : Sphere 2 => (C.sphere b y).1)) :=
  Set.disjoint_left.mpr fun _ hx hy => d.outer_subset_compl hx hy

theorem disjoint_inner_range (d : SphericalSide C b) :
    Disjoint d.inner (Set.range (fun y : Sphere 2 => (C.sphere b y).1)) :=
  Set.disjoint_left.mpr fun _ hx hy => d.inner_subset_compl hx hy

theorem exists_nhds_inter_compl_region_subset (d : SphericalSide C b) (y : Sphere 2) :
    ∃ U ∈ 𝓝 (C.sphere b y).1, U ∩ C.regionᶜ ⊆ d.outer := by
  classical
  let finBdry : Fintype C.Boundary := C.finiteBoundary
  let e : Sphere 2 → P.Carrier := fun y => (C.sphere b y).1
  let other : Set P.Carrier := ⋃ d' : {d' : C.Boundary // d' ≠ b},
    Set.range (fun y : Sphere 2 => (C.sphere d'.1 y).1)
  have hclosed : IsClosed other := by
    refine isClosed_iUnion_of_finite fun d' : {d' : C.Boundary // d' ≠ b} => ?_
    exact DifferentialGeometry.Topology.SphereSeparation.isClosed_range_sphereTwo_of_isSmoothEmbedding
      (C.sphere_smooth d'.1)
  have hyO : e y ∈ otherᶜ := by
    intro hmem
    obtain ⟨d', hd'⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨y', hy'⟩ := hd'
    exact Set.disjoint_left.mp (C.sphere_disjoint d'.2) ⟨y', rfl⟩
      ⟨y, Subtype.ext hy'.symm⟩
  obtain ⟨c, hcpos, hcneg, hcO⟩ :=
    DifferentialGeometry.Topology.SphereSeparation.exists_normalChart_connectedHalves_subset
      (C.sphere_smooth b) y hclosed.isOpen_compl hyO
  have hVfront : c.neighborhood ∩ frontier C.region ⊆
      Set.range (fun y : Sphere 2 => (C.sphere b y).1) := by
    rintro z ⟨hzV, hzfront⟩
    obtain ⟨d', hd'⟩ := Set.mem_iUnion.mp (C.frontier_subset_spheres hzfront)
    by_cases hdb : d' = b
    · subst hdb
      exact hd'
    · exact absurd (Set.mem_iUnion.mpr ⟨⟨d', hdb⟩, hd'⟩) (hcO hzV)
  have hpos : c.positiveHalf ⊆ d.outer ∨ c.positiveHalf ⊆ d.inner :=
    hcpos.isPreconnected.subset_or_subset d.isOpen_outer d.isOpen_inner d.disjoint_outer_inner
      fun z hz => d.union_eq_compl.symm ▸ c.positiveHalf_subset_compl_range hz
  have hneg : c.negativeHalf ⊆ d.outer ∨ c.negativeHalf ⊆ d.inner :=
    hcneg.isPreconnected.subset_or_subset d.isOpen_outer d.isOpen_inner d.disjoint_outer_inner
      fun z hz => d.union_eq_compl.symm ▸ c.negativeHalf_subset_compl_range hz
  have hnotbothOuter : ¬ (c.positiveHalf ⊆ d.outer ∧ c.negativeHalf ⊆ d.outer) :=
    (DifferentialGeometry.Topology.SphereSeparation.not_both_normalHalves_subset_of_twoSidedCover
      d.disjoint_outer_inner d.union_eq_compl d.closure_outer d.closure_inner c).1
  have hnotbothInner : ¬ (c.positiveHalf ⊆ d.inner ∧ c.negativeHalf ⊆ d.inner) :=
    (DifferentialGeometry.Topology.SphereSeparation.not_both_normalHalves_subset_of_twoSidedCover
      d.disjoint_outer_inner d.union_eq_compl d.closure_outer d.closure_inner c).2
  have hycl : e y ∈ closure C.interiorImage := by
    rw [C.closure_interiorImage_eq_region]
    exact (C.sphere b y).2
  obtain ⟨q, hqV, hqW⟩ :=
    mem_closure_iff.mp hycl c.neighborhood c.isOpen_neighborhood c.image_mem_neighborhood
  have hqinner : q ∈ d.inner := d.interiorImage_subset_inner hqW
  have hqnotrange : q ∉ Set.range (fun y : Sphere 2 => (C.sphere b y).1) :=
    d.inner_subset_compl hqinner
  have hqhalves : q ∈ c.positiveHalf ∪ c.negativeHalf := by
    rw [← c.neighborhood_diff_range_eq_halves]
    exact ⟨hqV, hqnotrange⟩
  have contains : ∀ {H : Set P.Carrier}, IsPreconnected H → H ⊆ c.neighborhood →
      H ⊆ (Set.range (fun y : Sphere 2 => (C.sphere b y).1))ᶜ →
      (H ∩ C.interiorImage).Nonempty → H ⊆ C.region := by
    intro H hHpre hHV hHrange hneW
    have hdisj : Disjoint H (frontier C.region) :=
      Set.disjoint_left.mpr fun z hzH hzfront =>
        hHrange hzH (hVfront ⟨hHV hzH, hzfront⟩)
    have hne : (H ∩ C.region).Nonempty :=
      hneW.imp fun z hz => ⟨hz.1, C.interiorImage_subset_region hz.2⟩
    exact (DifferentialGeometry.Topology.isPreconnected_subset_interior_of_meets_of_disjoint_frontier
      hHpre hne hdisj).trans interior_subset
  rcases hqhalves with hqpos | hqneg
  · have hposInner : c.positiveHalf ⊆ d.inner := by
      rcases hpos with h | h
      · exact absurd ⟨h hqpos, hqinner⟩ fun hbad => d.disjoint_outer_inner.le_bot hbad
      · exact h
    have hnegOuter : c.negativeHalf ⊆ d.outer := by
      rcases hneg with h | h
      · exact h
      · exact absurd ⟨hposInner, h⟩ hnotbothInner
    have hposregion : c.positiveHalf ⊆ C.region :=
      contains hcpos.isPreconnected (fun z hz => hz.1)
        c.positiveHalf_subset_compl_range ⟨q, hqpos, hqW⟩
    refine ⟨c.neighborhood, c.isOpen_neighborhood.mem_nhds c.image_mem_neighborhood, ?_⟩
    rintro z ⟨hzV, hzRc⟩
    have hznotrange : z ∉ Set.range (fun y : Sphere 2 => (C.sphere b y).1) := by
      rintro ⟨y', hy'⟩
      exact hzRc (hy' ▸ (C.sphere b y').2)
    have hzhalves : z ∈ c.positiveHalf ∪ c.negativeHalf := by
      rw [← c.neighborhood_diff_range_eq_halves]
      exact ⟨hzV, hznotrange⟩
    rcases hzhalves with hz | hz
    · exact absurd (hposregion hz) hzRc
    · exact hnegOuter hz
  · have hnegInner : c.negativeHalf ⊆ d.inner := by
      rcases hneg with h | h
      · exact absurd ⟨h hqneg, hqinner⟩ fun hbad => d.disjoint_outer_inner.le_bot hbad
      · exact h
    have hposOuter : c.positiveHalf ⊆ d.outer := by
      rcases hpos with h | h
      · exact h
      · exact absurd ⟨h, hnegInner⟩ hnotbothInner
    have hnegregion : c.negativeHalf ⊆ C.region :=
      contains hcneg.isPreconnected (fun z hz => hz.1)
        c.negativeHalf_subset_compl_range ⟨q, hqneg, hqW⟩
    refine ⟨c.neighborhood, c.isOpen_neighborhood.mem_nhds c.image_mem_neighborhood, ?_⟩
    rintro z ⟨hzV, hzRc⟩
    have hznotrange : z ∉ Set.range (fun y : Sphere 2 => (C.sphere b y).1) := by
      rintro ⟨y', hy'⟩
      exact hzRc (hy' ▸ (C.sphere b y').2)
    have hzhalves : z ∈ c.positiveHalf ∪ c.negativeHalf := by
      rw [← c.neighborhood_diff_range_eq_halves]
      exact ⟨hzV, hznotrange⟩
    rcases hzhalves with hz | hz
    · exact hposOuter hz
    · exact absurd (hnegregion hz) hzRc

end SphericalSide

theorem exists_sphericalSide (P : OrientedThreeStage.{u}) [ConnectedSpace P.Carrier]
    [SimplyConnectedSpace P.Carrier] (C : SmoothSphericalRegion P) (b : C.Boundary) :
    Nonempty (SphericalSide C b) := by
  classical
  let : LocallyPathConnectedSpace P.Carrier :=
    ChartedSpace.locallyPathConnectedSpace ThreeSpace P.Carrier
  let : LocallyConnectedSpace P.Carrier :=
    ChartedSpace.locallyConnectedSpace ThreeSpace P.Carrier
  obtain ⟨h⟩ := DifferentialGeometry.Topology.exists_smoothTwoSidedCollar_of_smoothSphereEmbedding
    (fun y : Sphere 2 => (C.sphere b y).1) (C.sphere_smooth b)
  let n := h.toTwoSidedCollar
  have hBopen : IsOpen n.negativeSide := n.isOpen_negativeSide
  have hDopen : IsOpen n.positiveSide := n.isOpen_positiveSide
  have hBconn : IsConnected n.negativeSide :=
    isConnected_connectedComponent.image (Subtype.val : n.complement → P.Carrier)
      continuous_subtype_val.continuousOn
  have hDconn : IsConnected n.positiveSide :=
    isConnected_connectedComponent.image (Subtype.val : n.complement → P.Carrier)
      continuous_subtype_val.continuousOn
  have hBsub : n.negativeSide ⊆
      (Set.range (fun y : Sphere 2 => (C.sphere b y).1))ᶜ := n.negativeSide_subset_complement
  have hDsub : n.positiveSide ⊆
      (Set.range (fun y : Sphere 2 => (C.sphere b y).1))ᶜ := n.positiveSide_subset_complement
  have hBdisj : Disjoint n.negativeSide n.positiveSide := n.disjoint_negativeSide_positiveSide
  have hunionSplit : n.complement = n.negativeSide ∪ n.positiveSide :=
    n.complement_eq_negativeSide_union_positiveSide
  have hunion : n.negativeSide ∪ n.positiveSide =
      (Set.range (fun y : Sphere 2 => (C.sphere b y).1))ᶜ := hunionSplit.symm
  have hunionComm : n.positiveSide ∪ n.negativeSide =
      (Set.range (fun y : Sphere 2 => (C.sphere b y).1))ᶜ := by
    rw [Set.union_comm]; exact hunion
  have hBcl : closure n.negativeSide =
      n.negativeSide ∪ Set.range (fun y : Sphere 2 => (C.sphere b y).1) :=
    n.closure_negativeSide
  have hDcl : closure n.positiveSide =
      n.positiveSide ∪ Set.range (fun y : Sphere 2 => (C.sphere b y).1) :=
    n.closure_positiveSide
  have hsplit : C.interiorImage ⊆ n.negativeSide ∨ C.interiorImage ⊆ n.positiveSide :=
    interiorImage_subset_side_of_union P C b hBopen hDopen hBdisj hunionSplit
  have hregion : ∀ S T : Set P.Carrier, Disjoint S T →
      closure T = T ∪ Set.range (fun y : Sphere 2 => (C.sphere b y).1) →
      S ⊆ (Set.range (fun y : Sphere 2 => (C.sphere b y).1))ᶜ →
      C.interiorImage ⊆ T → Disjoint S C.region := by
    intro S T hST hTcl hSsub hW
    refine Set.disjoint_left.mpr fun z hzS hzR => ?_
    have hcl : C.region ⊆ closure T := by
      rw [← C.closure_interiorImage_eq_region]
      exact closure_mono hW
    rw [hTcl] at hcl
    rcases hcl hzR with hzT | hzrange
    · exact hST.le_bot ⟨hzS, hzT⟩
    · exact hSsub hzS hzrange
  rcases hsplit with hW | hW
  · refine ⟨SphericalSide.mk n.positiveSide n.negativeSide hDopen hBopen hDconn hBconn
      hBdisj.symm (hregion n.positiveSide n.negativeSide hBdisj.symm hBcl hDsub hW) hunionComm
      hDcl hBcl hW⟩
  · refine ⟨SphericalSide.mk n.negativeSide n.positiveSide hBopen hDopen hBconn hDconn
      hBdisj (hregion n.negativeSide n.positiveSide hBdisj hDcl hBsub hW) hunion
      hBcl hDcl hW⟩

noncomputable def sphericalSide (P : OrientedThreeStage.{u}) [ConnectedSpace P.Carrier]
    [SimplyConnectedSpace P.Carrier] (C : SmoothSphericalRegion P) (b : C.Boundary) :
    SphericalSide C b :=
  Classical.choice (exists_sphericalSide P C b)

theorem exists_exteriorRegions (P : OrientedThreeStage.{u}) [ConnectedSpace P.Carrier]
    [SimplyConnectedSpace P.Carrier] (C : SmoothSphericalRegion P) :
    Nonempty (ExteriorRegions C) := by
  classical
  let : LocallyConnectedSpace P.Carrier :=
    ChartedSpace.locallyConnectedSpace ThreeSpace P.Carrier
  refine rfs_exterior_branches_of_boundary_sides P C
    (fun b => (sphericalSide P C b).outer)
    (fun b => (sphericalSide P C b).isOpen_outer)
    (fun b => (sphericalSide P C b).isConnected_outer)
    (fun b => Set.disjoint_iff_inter_eq_empty.mp (sphericalSide P C b).disjoint_outer_region)
    (fun b => (sphericalSide P C b).closure_outer) ?_ ?_
  · intro b x
    exact DifferentialGeometry.Topology.SphereSeparation.exists_embeddedSphereSideNormalChart_of_isOpen_side
      (C.sphere_smooth b) (sphericalSide P C b).isOpen_outer
      (sphericalSide P C b).isOpen_inner (sphericalSide P C b).outer_subset_compl
      (sphericalSide P C b).disjoint_outer_inner (sphericalSide P C b).union_eq_compl
      (sphericalSide P C b).closure_outer (sphericalSide P C b).closure_inner x
  · refine DifferentialGeometry.Topology.union_iUnion_closure_eq_univ_of_local_side
      (fun b => Set.range (fun y : Sphere 2 => (C.sphere b y).1))
      (fun b => (sphericalSide P C b).outer) C.region C.compact.isClosed C.connected.nonempty
      C.frontier_subset_spheres (fun b => (sphericalSide P C b).isOpen_outer) ?_ ?_
    · intro b z hz
      rw [(sphericalSide P C b).closure_outer] at hz
      rcases hz.1 with h | h
      · exact h
      · obtain ⟨y, hy⟩ := h
        exact absurd (hy ▸ (C.sphere b y).2) hz.2
    · intro b p hp
      obtain ⟨y, rfl⟩ := hp
      exact (sphericalSide P C b).exists_nhds_inter_compl_region_subset y

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ExteriorRegion.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ComparisonDefs.lean ======
section




noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem standardCapL_pos : 0 < standardCapL := by
  rw [standardCapL, standardCapA0]
  have h : 0 < Real.pi / Real.sqrt 2 :=
    div_pos Real.pi_pos (Real.sqrt_pos.2 (by norm_num))
  linarith

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)
  (c : ConnectedComponents (H.stage i.succ).Carrier)

abbrev transition (_G : GeometricCutoffRecord H i parameters) := (H.event i).transition

abbrev Parent := (H.stage i.castSucc).component (G.transition.childParent c)
abbrev Child (_G : GeometricCutoffRecord H i parameters)
    (c : ConnectedComponents (H.stage i.succ).Carrier) := (H.stage i.succ).component c


abbrev ChildBoundary := {b : (H.event i).RetainedBoundaryIndex // ∀ y : Sphere 2,
  ConnectedComponents.mk (G.transition.trace.tubes.coreBoundarySphere b.1 y) =
    G.transition.childCoreComponent c}

structure ComparisonSupport where
  level : G.ChildBoundary c → ℝ
  level_lower : ∀ b, -(G.static b.1).delta⁻¹ < level b
  level_below_tip : ∀ b, level b < (G.static b.1).witness.tipCoordinate
  level_negative : ∀ b, level b < 0
  collarParameter : (b : G.ChildBoundary c) →
    Sphere 2 × Icc (level b) 0 → neckCentralDomain (G.static b.1).delta
  collarParameter_eq : ∀ b x, (collarParameter b x).1.1 = (x.1, x.2.1)
  collar : (b : G.ChildBoundary c) → C(Sphere 2 × Icc (level b) 0, (G.Parent c).Carrier)
  collar_eq : ∀ b x, (collar b x).1 =
    ((G.static b.1).neck.chart (collarParameter b x).1).1
  collar_core_intersection : ∀ b,
    Set.range (collar b) ∩ Set.range (G.transition.childCoreIntoParent c) =
      Set.range (fun y => collar b (y, ⟨0, (level_negative b).le, le_rfl⟩))
  collar_disjoint : Pairwise fun b d => Disjoint (Set.range (collar b)) (Set.range (collar d))
  support : SmoothSphericalRegion (G.Parent c)
  support_eq : support.region = Set.range (G.transition.childCoreIntoParent c) ∪
    (⋃ b, Set.range (collar b))
  support_terminal : ∀ x ∈ support.region, x.1 ∈ (H.event i).incoming.terminalRegularRegion
  boundaryLabel : G.ChildBoundary c ≃ support.Boundary
  boundary_eq : ∀ b,
    (Subtype.val : support.region → (G.Parent c).Carrier) '' Set.range (support.sphere (boundaryLabel b)) =
      Set.range (fun y => collar b (y, ⟨level b, le_rfl, (level_negative b).le⟩))
  exterior : ExteriorRegions support
  localCollapse : (b : G.ChildBoundary c) →
    C(neckCentralDomain (G.static b.1).delta, (G.Child c).Carrier)
  localCollapse_eq : ∀ b x, (localCollapse b x).1 =
    (G.static b.1).inclusion ((G.static b.1).witness.collapse x)
  tip : G.ChildBoundary c → (G.Child c).Carrier
  tip_eq : ∀ b, (tip b).1 = (G.static b.1).inclusion (G.static b.1).witness.tip

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)
  (c : ConnectedComponents (H.stage i.succ).Carrier)

def comparisonLevel (b : G.ChildBoundary c) : ℝ :=
  (-(G.static b.1).delta⁻¹ + (G.static b.1).witness.tipCoordinate) / 2

theorem comparisonLevel_lower (b : G.ChildBoundary c) :
    -(G.static b.1).delta⁻¹ < G.comparisonLevel c b := by
  have h := (G.static b.1).witness.tipCoordinate_lower
  simp only [comparisonLevel]
  linarith

theorem comparisonLevel_below_tip (b : G.ChildBoundary c) :
    G.comparisonLevel c b < (G.static b.1).witness.tipCoordinate := by
  have h := (G.static b.1).witness.tipCoordinate_lower
  simp only [comparisonLevel]
  linarith

theorem comparisonLevel_negative (b : G.ChildBoundary c) : G.comparisonLevel c b < 0 := by
  have h2 := (G.static b.1).witness.tipCoordinate_upper
  have h3 := parameters.fixed.collar_pos
  have h4 : 0 < standardCapL := standardCapL_pos
  have h5 : 0 < (G.static b.1).delta⁻¹ := inv_pos.mpr (G.static b.1).neck.delta_pos
  simp only [comparisonLevel]
  linarith

theorem comparisonLevel_mem_Icc (b : G.ChildBoundary c) :
    G.comparisonLevel c b ∈ Icc (G.comparisonLevel c b) 0 :=
  ⟨le_rfl, (G.comparisonLevel_negative c b).le⟩

theorem collarParameter_mem (b : G.ChildBoundary c)
    (x : Sphere 2 × ↑(Icc (G.comparisonLevel c b) 0)) :
    -(G.static b.1).delta⁻¹ < (x.2 : ℝ) ∧ (x.2 : ℝ) < (G.static b.1).delta⁻¹ := by
  have h1 : -(G.static b.1).delta⁻¹ < (x.2 : ℝ) :=
    lt_of_lt_of_le (G.comparisonLevel_lower c b) x.2.2.1
  have h2 : (x.2 : ℝ) < (G.static b.1).delta⁻¹ :=
    lt_of_le_of_lt x.2.2.2 (inv_pos.mpr (G.static b.1).neck.delta_pos)
  exact ⟨h1, h2⟩

def collarParameter (b : G.ChildBoundary c)
    (x : Sphere 2 × ↑(Icc (G.comparisonLevel c b) 0)) :
    neckCentralDomain (G.static b.1).delta :=
  ⟨⟨(x.1, x.2.1), by
      obtain ⟨h1, h2⟩ := G.collarParameter_mem c b x
      exact ⟨by linarith, by linarith⟩⟩,
    G.collarParameter_mem c b x⟩

theorem collarParameter_apply (b : G.ChildBoundary c)
    (x : Sphere 2 × ↑(Icc (G.comparisonLevel c b) 0)) :
    (G.collarParameter c b x).1.1 = (x.1, x.2.1) := rfl

theorem collarBuffer_continuous (b : G.ChildBoundary c) :
    Continuous (fun x : Sphere 2 × ↑(Icc (G.comparisonLevel c b) 0) =>
      (⟨(x.1, x.2.1), by
        obtain ⟨h1, h2⟩ := G.collarParameter_mem c b x
        exact ⟨by linarith, by linarith⟩⟩ : neckBuffer (G.static b.1).delta)) := by
  apply Continuous.subtype_mk
  exact continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

theorem collarParameter_continuous (b : G.ChildBoundary c) :
    Continuous (G.collarParameter c b) :=
  Continuous.subtype_mk (G.collarBuffer_continuous c b) (fun x => G.collarParameter_mem c b x)

theorem collarSecond_preconnectedSpace (b : G.ChildBoundary c) :
    PreconnectedSpace ↑(Icc (G.comparisonLevel c b) 0) :=
  isPreconnected_iff_preconnectedSpace.mp (isPreconnected_Icc (a := G.comparisonLevel c b) (b := 0))

def collarChartFun (b : G.ChildBoundary c) :
    Sphere 2 × ↑(Icc (G.comparisonLevel c b) 0) → (H.stage i.castSucc).Carrier :=
  fun x => ((G.static b.1).neck.chart (G.collarParameter c b x)).1

theorem collarChartFun_continuous (b : G.ChildBoundary c) :
    Continuous (G.collarChartFun c b) :=
  (continuous_subtype_val.comp (G.static b.1).neck.chart.continuous).comp
    (continuous_subtype_val.comp (G.collarParameter_continuous c b))

theorem collarChartFun_zero_eq_boundarySphere (b : G.ChildBoundary c) (y : Sphere 2) :
    G.collarChartFun c b (y, ⟨0, (G.comparisonLevel_negative c b).le, le_rfl⟩) =
      G.transition.trace.tubes.boundarySphere b.1.1 y := by
  set z0 : ↑(Icc (G.comparisonLevel c b) 0) :=
    ⟨0, (G.comparisonLevel_negative c b).le, le_rfl⟩ with hz0
  set Y : neckBuffer (G.static b.1).delta := (G.collarParameter c b (y, z0)).1 with hY
  have hY1 : Y.1.1 = y := rfl
  have hY2 : Y.1.2 = 0 := rfl
  set W : neckBuffer (G.delta b.1.1.1) :=
    ⟨(Y.1.1, (if b.1.1.2 then 1 else -1) * (1 + Y.1.2)), G.recenter_in_buffer b.1 Y⟩ with hW
  have hrc : (G.static b.1).neck.chart Y = (G.neck b.1.1.1).chart W :=
    G.recenter_chart b.1 Y (G.recenter_in_buffer b.1 Y)
  set Z : TubeDomain := (y, TubeSystem.boundaryLevel b.1.1.2) with hZ
  have htube : (G.transition.trace.tubes.tube b.1.1.1 Z) =
      ((G.neck b.1.1.1).chart ⟨(Z.1, Z.2.1), G.tube_in_buffer b.1.1.1 Z⟩).1 :=
    G.tube_eq b.1.1.1 Z (G.tube_in_buffer b.1.1.1 Z)
  have hpair : (Y.1.1, (if b.1.1.2 then 1 else -1) * (1 + Y.1.2)) = (Z.1, Z.2.1) := by
    rw [hY1, hY2, hZ]
    cases b.1.1.2 <;> simp [TubeSystem.boundaryLevel]
  have hWval : W = ⟨(Z.1, Z.2.1), G.tube_in_buffer b.1.1.1 Z⟩ := by
    rw [hW]
    exact Subtype.ext hpair
  calc G.collarChartFun c b (y, z0)
      = ((G.static b.1).neck.chart Y).1 := by rw [collarChartFun, ← hY]
    _ = ((G.neck b.1.1.1).chart W).1 := by rw [hrc]
    _ = ((G.neck b.1.1.1).chart ⟨(Z.1, Z.2.1), G.tube_in_buffer b.1.1.1 Z⟩).1 := by
          rw [hWval]
    _ = (G.transition.trace.tubes.tube b.1.1.1 Z) := htube.symm
    _ = G.transition.trace.tubes.boundarySphere b.1.1 y := rfl

theorem collarChartFun_mem_parent (b : G.ChildBoundary c)
    (x : Sphere 2 × ↑(Icc (G.comparisonLevel c b) 0)) :
    ConnectedComponents.mk (G.collarChartFun c b x) = G.transition.childParent c := by
  let : PreconnectedSpace ↑(Icc (G.comparisonLevel c b) 0) := G.collarSecond_preconnectedSpace c b
  set z0 : ↑(Icc (G.comparisonLevel c b) 0) :=
    ⟨0, (G.comparisonLevel_negative c b).le, le_rfl⟩ with hz0
  have hcont : Continuous (fun z : ↑(Icc (G.comparisonLevel c b) 0) =>
      G.collarChartFun c b (x.1, z)) :=
    (G.collarChartFun_continuous c b).comp (continuous_const.prodMk continuous_id)
  have hpre : IsPreconnected (Set.range fun z : ↑(Icc (G.comparisonLevel c b) 0) =>
      G.collarChartFun c b (x.1, z)) := isPreconnected_range hcont
  have hsub := hpre.subset_connectedComponent (Set.mem_range_self z0)
  have hmem : G.collarChartFun c b (x.1, x.2) ∈
      connectedComponent (G.collarChartFun c b (x.1, z0)) :=
    hsub (Set.mem_range_self x.2)
  have heq1 : ConnectedComponents.mk (G.collarChartFun c b (x.1, x.2)) =
      ConnectedComponents.mk (G.collarChartFun c b (x.1, z0)) :=
    ConnectedComponents.coe_eq_coe'.mpr hmem
  have heq2 : ConnectedComponents.mk (G.collarChartFun c b (x.1, z0)) =
      G.transition.childParent c := by
    have hz : z0 = ⟨0, (G.comparisonLevel_negative c b).le, le_rfl⟩ := Subtype.ext rfl
    rw [hz, G.collarChartFun_zero_eq_boundarySphere c b x.1]
    exact G.transition.childCore_mem_parent c
      ⟨⟨G.transition.trace.tubes.boundarySphere b.1.1 x.1,
        G.transition.trace.tubes.boundarySphere_mem_core b.1.1 x.1⟩, b.2 x.1⟩
  exact heq1.trans heq2

def collarMap (b : G.ChildBoundary c) :
    C(Sphere 2 × ↑(Icc (G.comparisonLevel c b) 0), (G.Parent c).Carrier) :=
  ⟨fun x => ⟨G.collarChartFun c b x, G.collarChartFun_mem_parent c b x⟩,
    Continuous.subtype_mk (G.collarChartFun_continuous c b)
      (fun x => G.collarChartFun_mem_parent c b x)⟩

theorem collarMap_apply (b : G.ChildBoundary c)
    (x : Sphere 2 × ↑(Icc (G.comparisonLevel c b) 0)) :
    (G.collarMap c b x).1 = ((G.static b.1).neck.chart (G.collarParameter c b x)).1 := rfl

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}

theorem retainedBoundary_side_eq (G : GeometricCutoffRecord H i parameters)
    {α : (H.event i).transition.trace.tubes.Index} {s t : Bool}
    (hb : (H.event i).RetainedBoundary (α, s)) (hd : (H.event i).RetainedBoundary (α, t)) :
    s = t := by
  cases s <;> cases t
  · rfl
  · exact absurd hb ((G.one_retained_side α).mp hd)
  · exact absurd hd ((G.one_retained_side α).mp hb)
  · rfl

variable (G : GeometricCutoffRecord H i parameters)
  (c : ConnectedComponents (H.stage i.succ).Carrier)

theorem collarChartFun_mem_neckChart_range (b : G.ChildBoundary c)
    (x : Sphere 2 × ↑(Icc (G.comparisonLevel c b) 0)) :
    ∃ w : neckBuffer (G.delta b.1.1.1),
      G.collarChartFun c b x = ((G.neck b.1.1.1).chart w).1 :=
  ⟨⟨((G.collarParameter c b x).1.1.1,
      (if b.1.1.2 then 1 else -1) * (1 + (G.collarParameter c b x).1.1.2)),
      G.recenter_in_buffer b.1 (G.collarParameter c b x).1⟩,
    congrArg Subtype.val (G.recenter_chart b.1 (G.collarParameter c b x).1
      (G.recenter_in_buffer b.1 (G.collarParameter c b x).1))⟩

theorem collarMap_pairwise_disjoint :
    Pairwise fun b d => Disjoint (Set.range (G.collarMap c b)) (Set.range (G.collarMap c d)) := by
  intro b d hbd
  have hne : b.1.1.1 ≠ d.1.1.1 := by
    intro hidx
    refine hbd (Subtype.ext (Subtype.ext (Prod.ext hidx ?_)))
    exact retainedBoundary_side_eq G b.1.2 (hidx.symm ▸ d.1.2)
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨x, hx⟩ := hp
  obtain ⟨x', hx'⟩ := hq
  obtain ⟨w, hw⟩ := G.collarChartFun_mem_neckChart_range c b x
  obtain ⟨w', hw'⟩ := G.collarChartFun_mem_neckChart_range c d x'
  have hbp : ((G.neck b.1.1.1).chart w).1 = p.1 := hw.symm.trans (congrArg Subtype.val hx)
  have hdp : ((G.neck d.1.1.1).chart w').1 = p.1 := hw'.symm.trans (congrArg Subtype.val hx')
  have heq : (G.neck b.1.1.1).chart w = (G.neck d.1.1.1).chart w' := Subtype.ext (hbp.trans hdp.symm)
  have hmem : ((G.neck b.1.1.1).chart w) ∈ Set.range (G.neck d.1.1.1).chart := by
    rw [heq]
    exact Set.mem_range_self w'
  exact (Set.disjoint_left.mp (G.buffer_disjoint hne)) (Set.mem_range_self w) hmem

theorem collarMap_zero_mem_childCore_range (b : G.ChildBoundary c) (y : Sphere 2) :
    G.collarMap c b (y, ⟨0, (G.comparisonLevel_negative c b).le, le_rfl⟩) ∈
      Set.range (G.transition.childCoreIntoParent c) := by
  refine ⟨⟨⟨G.transition.trace.tubes.boundarySphere b.1.1 y,
      G.transition.trace.tubes.boundarySphere_mem_core b.1.1 y⟩, b.2 y⟩, ?_⟩
  apply Subtype.ext
  exact (G.collarChartFun_zero_eq_boundarySphere c b y).symm

theorem childCoreIntoParent_terminal (x : G.transition.ChildCore c) :
    (G.transition.childCoreIntoParent c x).1 ∈ (H.event i).incoming.terminalRegularRegion := by
  have hret : x.1 ∈ G.transition.trace.retainedCore := by
    obtain ⟨q, hq, _⟩ := G.transition.childCore_mapsTo_child c x
    exact ⟨q.1, hq⟩
  exact G.retained_terminal x.1 hret

theorem collarMap_terminal (b : G.ChildBoundary c)
    (x : Sphere 2 × ↑(Icc (G.comparisonLevel c b) 0)) :
    (G.collarMap c b x).1 ∈ (H.event i).incoming.terminalRegularRegion := by
  obtain ⟨w, hw⟩ := G.collarChartFun_mem_neckChart_range c b x
  have h1 : (G.collarMap c b x).1 = ((G.neck b.1.1.1).chart w).1 := hw
  rw [h1]
  exact ((G.neck b.1.1.1).chart w).2

end GeometricCutoffRecord

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ComparisonDefs.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SupportRegion.lean ======
section


noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}

noncomputable abbrev supportRegion (G : GeometricCutoffRecord H i parameters)
    (c : ConnectedComponents (H.stage i.succ).Carrier) : Set (G.Parent c).Carrier :=
  Set.range (G.transition.childCoreIntoParent c) ∪ ⋃ b, Set.range (G.collarMap c b)

theorem isCompact_supportRegion (G : GeometricCutoffRecord H i parameters)
    (c : ConnectedComponents (H.stage i.succ).Carrier) :
    IsCompact (supportRegion G c) := by
  refine IsCompact.union ?_ ?_
  · let : CompactSpace (G.transition.ChildCore c) := G.transition.childCore_compactSpace c
    exact isCompact_range (G.transition.childCoreIntoParent c).continuous
  · exact isCompact_iUnion fun b => isCompact_range (G.collarMap c b).continuous

theorem sphere_connectedSpace : ConnectedSpace (Sphere 2) :=
  isConnected_iff_connectedSpace.mp
    (isConnected_sphere (E := EuclideanSpace ℝ (Fin 3))
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 zero_le_one)

theorem isConnected_supportRegion (G : GeometricCutoffRecord H i parameters)
    (c : ConnectedComponents (H.stage i.succ).Carrier) :
    IsConnected (supportRegion G c) := by
  have hA : IsConnected (Set.range (G.transition.childCoreIntoParent c) :
      Set (G.Parent c).Carrier) := by
    obtain ⟨x₀, hx₀⟩ := ConnectedComponents.surjective_coe (G.transition.childCoreComponent c)
    have hset : ({z : G.transition.trace.tubes.core |
        ConnectedComponents.mk z = G.transition.childCoreComponent c} : Set _) =
        connectedComponent x₀ := by
      ext z
      rw [← hx₀]
      exact ConnectedComponents.coe_eq_coe'
    have hic : IsConnected ({z : G.transition.trace.tubes.core |
        ConnectedComponents.mk z = G.transition.childCoreComponent c} : Set _) :=
      hset ▸ isConnected_connectedComponent
    have hcs : ConnectedSpace (G.transition.ChildCore c) := isConnected_iff_connectedSpace.mp hic
    have huniv : IsConnected (Set.univ : Set (G.transition.ChildCore c)) :=
      connectedSpace_iff_univ.mp hcs
    let f : G.transition.ChildCore c → (G.Parent c).Carrier :=
      ⇑(G.transition.childCoreIntoParent c)
    have hf : Continuous f := (G.transition.childCoreIntoParent c).continuous
    have himg : IsConnected (f '' Set.univ) := huniv.image f hf.continuousOn
    rw [Set.image_univ] at himg
    exact himg
  have hC : ∀ b : G.ChildBoundary c, IsConnected (Set.range (G.collarMap c b)) := by
    intro b
    let : ConnectedSpace (Sphere 2) := sphere_connectedSpace
    let : ConnectedSpace ↑(Icc (G.comparisonLevel c b) 0) :=
      { toPreconnectedSpace := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
        toNonempty := ⟨⟨0, (G.comparisonLevel_negative c b).le, le_rfl⟩⟩ }
    have hdom : IsConnected (Set.univ : Set (Sphere 2 × ↑(Icc (G.comparisonLevel c b) 0))) :=
      connectedSpace_iff_univ.mp inferInstance
    simpa only [Set.image_univ] using
      hdom.image (G.collarMap c b) (G.collarMap c b).continuous.continuousOn
  have hmeet : ∀ b : G.ChildBoundary c,
      (Set.range (G.collarMap c b) ∩ Set.range (G.transition.childCoreIntoParent c) :
        Set (G.Parent c).Carrier).Nonempty := by
    intro b
    refine ⟨G.collarMap c b (DifferentialGeometry.Topology.sphereTwoNorth,
      ⟨0, (G.comparisonLevel_negative c b).le, le_rfl⟩), Set.mem_range_self _, ?_⟩
    exact G.collarMap_zero_mem_childCore_range c b DifferentialGeometry.Topology.sphereTwoNorth
  let s : Option (G.ChildBoundary c) → Set (G.Parent c).Carrier := fun o =>
    match o with
    | none => Set.range (G.transition.childCoreIntoParent c)
    | some b => Set.range (G.collarMap c b)
  have hs : ∀ o, IsConnected (s o) := by
    rintro (_ | b)
    · exact hA
    · exact hC b
  have hK : ∀ o o', Relation.ReflTransGen (fun x y => (s x ∩ s y).Nonempty) o o' := by
    intro o o'
    match o, o' with
    | none, none => exact Relation.ReflTransGen.refl
    | none, some b =>
        refine Relation.ReflTransGen.tail Relation.ReflTransGen.refl ?_
        change (Set.range (G.transition.childCoreIntoParent c) ∩
          Set.range (G.collarMap c b)).Nonempty
        exact (hmeet b).mono (Set.inter_comm _ _).subset
    | some b, none =>
        refine Relation.ReflTransGen.tail Relation.ReflTransGen.refl ?_
        change (Set.range (G.collarMap c b) ∩
          Set.range (G.transition.childCoreIntoParent c)).Nonempty
        exact hmeet b
    | some b, some b' =>
        have h1 : Relation.ReflTransGen (fun x y => (s x ∩ s y).Nonempty) (some b) none :=
          Relation.ReflTransGen.tail Relation.ReflTransGen.refl (by
            change (Set.range (G.collarMap c b) ∩
              Set.range (G.transition.childCoreIntoParent c)).Nonempty
            exact hmeet b)
        have h2 : Relation.ReflTransGen (fun x y => (s x ∩ s y).Nonempty) none (some b') :=
          Relation.ReflTransGen.tail Relation.ReflTransGen.refl (by
            change (Set.range (G.transition.childCoreIntoParent c) ∩
              Set.range (G.collarMap c b')).Nonempty
            exact (hmeet b').mono (Set.inter_comm _ _).subset)
        exact h1.trans h2
  have hmain : IsConnected (⋃ o, s o) := IsConnected.iUnion_of_reflTransGen hs hK
  simpa only [Set.iUnion_option, s, supportRegion] using hmain

noncomputable def levelSphere (G : GeometricCutoffRecord H i parameters)
    (c : ConnectedComponents (H.stage i.succ).Carrier) (b : G.ChildBoundary c) :
    C(Sphere 2, (G.Parent c).Carrier) :=
  (G.collarMap c b).comp
    ⟨fun y : Sphere 2 =>
      (y, ⟨G.comparisonLevel c b, le_rfl, (G.comparisonLevel_negative c b).le⟩),
      continuous_id.prodMk continuous_const⟩

theorem levelSphere_apply (G : GeometricCutoffRecord H i parameters)
    (c : ConnectedComponents (H.stage i.succ).Carrier) (b : G.ChildBoundary c) (y : Sphere 2) :
    levelSphere G c b y =
      G.collarMap c b (y, ⟨G.comparisonLevel c b, le_rfl,
        (G.comparisonLevel_negative c b).le⟩) := rfl

theorem levelSphere_mem_supportRegion (G : GeometricCutoffRecord H i parameters)
    (c : ConnectedComponents (H.stage i.succ).Carrier) (b : G.ChildBoundary c) (y : Sphere 2) :
    levelSphere G c b y ∈ supportRegion G c :=
  Or.inr (Set.mem_iUnion.mpr ⟨b, Set.mem_range_self _⟩)

theorem pairwise_disjoint_levelSphere (G : GeometricCutoffRecord H i parameters)
    (c : ConnectedComponents (H.stage i.succ).Carrier) :
    Pairwise fun b d => Disjoint (Set.range (levelSphere G c b))
      (Set.range (levelSphere G c d)) := by
  intro b d hbd
  refine Set.disjoint_left.mpr fun z hz hz' => ?_
  obtain ⟨y, rfl⟩ := hz
  obtain ⟨y', hy'⟩ := hz'
  exact Set.disjoint_left.mp (G.collarMap_pairwise_disjoint c hbd)
    (Set.mem_range_self _)
    ⟨(y', ⟨G.comparisonLevel c d, le_rfl, (G.comparisonLevel_negative c d).le⟩), hy'⟩

theorem levelSphere_mem_range_collarMap (G : GeometricCutoffRecord H i parameters)
    (c : ConnectedComponents (H.stage i.succ).Carrier) (b : G.ChildBoundary c) (y : Sphere 2) :
    levelSphere G c b y ∈ Set.range (G.collarMap c b) :=
  Set.mem_range_self _


end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SupportRegion.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SupportRegionNeck.lean ======
section


attribute [local instance]
  DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.SmoothCutCapTransition.coreCharts
  DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.SmoothCutCapTransition.coreSmooth

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)
  (c : ConnectedComponents (H.stage i.succ).Carrier)

theorem neckBuffer_preconnectedSpace (b : G.ChildBoundary c) :
    PreconnectedSpace (neckBuffer (G.static b.1).delta) := by
  have hsphere : PreconnectedSpace (Sphere 2) :=
    isPreconnected_iff_preconnectedSpace.mp
      ((isConnected_sphere (E := EuclideanSpace ℝ (Fin 3))
        (by rw [← Module.finrank_eq_rank]; norm_num) 0 zero_le_one).isPreconnected)
  have hInt : PreconnectedSpace (Ioo (-((G.static b.1).delta)⁻¹ - 1)
      (((G.static b.1).delta)⁻¹ + 1)) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hset : (neckBuffer (G.static b.1).delta : Set (NeckCylinder)) =
      Set.univ ×ˢ Ioo (-((G.static b.1).delta)⁻¹ - 1) (((G.static b.1).delta)⁻¹ + 1) := by
    ext x
    exact ⟨fun h => ⟨trivial, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩
  have hpre : IsPreconnected (neckBuffer (G.static b.1).delta : Set (NeckCylinder)) := by
    rw [hset]
    exact hsphere.isPreconnected_univ.prod isPreconnected_Ioo
  exact isPreconnected_iff_preconnectedSpace.mp hpre

theorem staticNeckChart_mem_parent (b : G.ChildBoundary c)
    (z : neckBuffer (G.static b.1).delta) :
    ConnectedComponents.mk (((G.static b.1).neck.chart z).1 :
      (H.stage i.castSucc).Carrier) = G.transition.childParent c := by
  let : PreconnectedSpace (neckBuffer (G.static b.1).delta) :=
    G.neckBuffer_preconnectedSpace c b
  have hpre : IsPreconnected (Set.range fun w : neckBuffer (G.static b.1).delta =>
      (((G.static b.1).neck.chart w).1 : (H.stage i.castSucc).Carrier)) :=
    isPreconnected_range (continuous_subtype_val.comp (G.static b.1).neck.chart.continuous)
  let y : Sphere 2 := DifferentialGeometry.Topology.sphereTwoNorth
  set z0 : neckBuffer (G.static b.1).delta :=
    (G.collarParameter c b (y, ⟨0, (G.comparisonLevel_negative c b).le, le_rfl⟩)).1 with hz0
  have hpar : ConnectedComponents.mk (((G.static b.1).neck.chart z0).1 :
      (H.stage i.castSucc).Carrier) = G.transition.childParent c := by
    have hchart0 : (((G.static b.1).neck.chart z0).1 : (H.stage i.castSucc).Carrier) =
        G.collarChartFun c b (y, ⟨0, (G.comparisonLevel_negative c b).le, le_rfl⟩) := by
      rw [hz0]
      rfl
    rw [hchart0]
    exact G.collarChartFun_mem_parent c b _
  have hmem := hpre.subset_connectedComponent (Set.mem_range_self z0) (Set.mem_range_self z)
  exact (ConnectedComponents.coe_eq_coe'.mpr hmem).trans hpar

noncomputable def staticNeckPoint (b : G.ChildBoundary c)
    (z : neckBuffer (G.static b.1).delta) : (G.Parent c).Carrier :=
  ⟨((G.static b.1).neck.chart z).1, G.staticNeckChart_mem_parent c b z⟩

@[simp]
theorem staticNeckPoint_apply (b : G.ChildBoundary c) (z : neckBuffer (G.static b.1).delta) :
    (G.staticNeckPoint c b z).1 = ((G.static b.1).neck.chart z).1 := rfl

theorem staticNeckPoint_mem_core (b : G.ChildBoundary c)
    (z : neckBuffer (G.static b.1).delta) (hz : 0 ≤ z.1.2) :
    ((G.static b.1).neck.chart z).1 ∈ G.transition.trace.tubes.core := by
  rw [G.staticNeckChart_eq_neckChart b.1 z]
  refine G.mem_core_of_neckChart_one_le_abs b.1.1.1 _ ?_
  have hsign : |(if b.1.1.2 then (1 : ℝ) else -1)| = 1 := by cases b.1.1.2 <;> norm_num
  rw [abs_mul, hsign, one_mul, abs_of_nonneg (by linarith)]
  linarith

theorem staticNeckPoint_mem_childCore_range (b : G.ChildBoundary c)
    (z : neckBuffer (G.static b.1).delta) (hz : 0 ≤ z.1.2) :
    G.staticNeckPoint c b z ∈ Set.range (G.transition.childCoreIntoParent c) := by
  have hδpos : 0 < ((G.static b.1).delta)⁻¹ := inv_pos.mpr (G.static b.1).neck.delta_pos
  have hbuf : ∀ τ ∈ Icc (0 : ℝ) z.1.2, (z.1.1, τ) ∈ neckBuffer (G.static b.1).delta := by
    intro τ hτ
    exact ⟨by linarith [z.2.1, hτ.1, hδpos], by linarith [hτ.2, z.2.2]⟩
  let : PreconnectedSpace ↑(Icc (0 : ℝ) z.1.2) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let ray : ↑(Icc (0 : ℝ) z.1.2) → G.transition.trace.tubes.core := fun τ =>
    ⟨((G.static b.1).neck.chart ⟨(z.1.1, τ.1), hbuf τ.1 τ.2⟩).1,
      G.staticNeckPoint_mem_core c b ⟨(z.1.1, τ.1), hbuf τ.1 τ.2⟩ τ.2.1⟩
  have hdom : Continuous (fun τ : ↑(Icc (0 : ℝ) z.1.2) =>
      (⟨(z.1.1, τ.1), hbuf τ.1 τ.2⟩ : neckBuffer (G.static b.1).delta)) := by
    apply Continuous.subtype_mk
    exact continuous_const.prodMk continuous_subtype_val
  have hchartcont : Continuous (fun τ : ↑(Icc (0 : ℝ) z.1.2) =>
      ((G.static b.1).neck.chart ⟨(z.1.1, τ.1), hbuf τ.1 τ.2⟩).1) :=
    continuous_subtype_val.comp ((G.static b.1).neck.chart.continuous.comp hdom)
  have hcont : Continuous ray := by
    apply Continuous.subtype_mk
    exact hchartcont
  have hrange : IsPreconnected (Set.range ray) := isPreconnected_range hcont
  have h0mem : ray ⟨0, ⟨le_rfl, hz⟩⟩ =
      G.transition.trace.tubes.coreBoundarySphere b.1.1 z.1.1 := by
    apply Subtype.ext
    change ((G.static b.1).neck.chart ⟨(z.1.1, (0 : ℝ)), hbuf 0 ⟨le_rfl, hz⟩⟩).1 =
      G.transition.trace.tubes.boundarySphere b.1.1 z.1.1
    have harg : (G.collarParameter c b
          (z.1.1, ⟨0, (G.comparisonLevel_negative c b).le, le_rfl⟩)).1 =
        (⟨(z.1.1, (0 : ℝ)), hbuf 0 ⟨le_rfl, hz⟩⟩ :
          neckBuffer (G.static b.1).delta) := by
      apply Subtype.ext
      rw [G.collarParameter_apply c b]
    rw [show ((G.static b.1).neck.chart
          ⟨(z.1.1, (0 : ℝ)), hbuf 0 ⟨le_rfl, hz⟩⟩).1 =
        G.collarChartFun c b
          (z.1.1, ⟨0, (G.comparisonLevel_negative c b).le, le_rfl⟩) from
      congrArg (fun w : neckBuffer (G.static b.1).delta =>
        ((G.static b.1).neck.chart w).1) harg.symm]
    exact G.collarChartFun_zero_eq_boundarySphere c b z.1.1
  have hpoint : ray ⟨z.1.2, ⟨hz, le_rfl⟩⟩ = ⟨((G.static b.1).neck.chart z).1,
      G.staticNeckPoint_mem_core c b z hz⟩ := by
    apply Subtype.ext
    change ((G.static b.1).neck.chart ⟨(z.1.1, z.1.2), _⟩).1 =
      ((G.static b.1).neck.chart z).1
    congr 2
  have hsame : ConnectedComponents.mk ⟨((G.static b.1).neck.chart z).1,
      G.staticNeckPoint_mem_core c b z hz⟩ = G.transition.childCoreComponent c := by
    have h1 : ConnectedComponents.mk (ray ⟨z.1.2, ⟨hz, le_rfl⟩⟩) =
        ConnectedComponents.mk ⟨((G.static b.1).neck.chart z).1,
          G.staticNeckPoint_mem_core c b z hz⟩ := congrArg ConnectedComponents.mk hpoint
    have h2 : ConnectedComponents.mk (ray ⟨z.1.2, ⟨hz, le_rfl⟩⟩) =
        ConnectedComponents.mk (ray ⟨0, ⟨le_rfl, hz⟩⟩) :=
      ConnectedComponents.coe_eq_coe'.mpr
        ((hrange.subset_connectedComponent (Set.mem_range_self _)) (Set.mem_range_self _))
    rw [← h1, h2, h0mem]
    exact b.2 z.1.1
  exact ⟨⟨_, hsame⟩, rfl⟩

theorem staticNeckPoint_mem_collarMap_range (b : G.ChildBoundary c)
    (z : neckBuffer (G.static b.1).delta) (hlev : G.comparisonLevel c b ≤ z.1.2)
    (h0 : z.1.2 ≤ 0) :
    G.staticNeckPoint c b z ∈ Set.range (G.collarMap c b) := by
  let τ : ↑(Icc (G.comparisonLevel c b) 0) := ⟨z.1.2, hlev, h0⟩
  have harg : (G.collarParameter c b (z.1.1, τ)).1 = z := by
    apply Subtype.ext
    rw [G.collarParameter_apply c b]
  refine ⟨(z.1.1, τ), ?_⟩
  apply Subtype.ext
  rw [G.collarMap_apply]
  exact congrArg (fun w : neckBuffer (G.static b.1).delta =>
    ((G.static b.1).neck.chart w).1) harg

theorem staticNeckPoint_notMem_supportRegion (b : G.ChildBoundary c)
    (z : neckBuffer (G.static b.1).delta) (hlt : z.1.2 < G.comparisonLevel c b) :
    G.staticNeckPoint c b z ∉ supportRegion G c := by
  intro hmem
  rw [supportRegion, mem_union, mem_iUnion] at hmem
  have hbret : (H.event i).RetainedBoundary b.1.1 :=
    G.transition.retainedBoundary_of_mem_childCapBoundary c ⟨b.1.1, b.2⟩
  rcases hmem with hcore | ⟨d, hd⟩
  · obtain ⟨x, hx⟩ := hcore
    have hxval : ((G.static b.1).neck.chart z).1 =
        (x.1.1 : (H.stage i.castSucc).Carrier) := congrArg Subtype.val hx.symm
    exact (G.staticNeckChart_ne_childCore_of_coordinate_negative b.1 c b.2 z
      (lt_of_lt_of_le hlt (G.comparisonLevel_negative c b).le) x) hxval
  · obtain ⟨w, hw⟩ := hd
    have hdret : (H.event i).RetainedBoundary d.1.1 :=
      G.transition.retainedBoundary_of_mem_childCapBoundary c ⟨d.1.1, d.2⟩
    have harg_eq : ((G.static b.1).neck.chart z).1 =
        ((G.static d.1).neck.chart (G.collarParameter c d w).1).1 := by
      calc ((G.static b.1).neck.chart z).1 = (G.staticNeckPoint c b z).1 := rfl
        _ = (G.collarMap c d w).1 := congrArg Subtype.val hw.symm
        _ = ((G.static d.1).neck.chart (G.collarParameter c d w).1).1 :=
            G.collarMap_apply c d w
    by_cases hidx : b.1.1.1 = d.1.1.1
    · have hside : b.1.1.2 = d.1.1.2 :=
        G.retainedBoundary_side_eq (α := d.1.1.1) (hidx ▸ hbret) hdret
      have hbd : b = d := Subtype.ext (Subtype.ext (Prod.ext hidx hside))
      subst hbd
      have h2 : (G.collarParameter c b w).1 = z :=
        (G.static b.1).neck.chart_smooth.isEmbedding.injective (Subtype.ext harg_eq.symm)
      have hw2 : (w.2 : ℝ) = z.1.2 := by
        have hval := congrArg (fun u : neckBuffer (G.static b.1).delta => u.1.2) h2
        rw [G.collarParameter_apply c b w] at hval
        exact hval
      exact absurd (hw2 ▸ w.2.2.1) (not_le.mpr hlt)
    · have htube : ((G.neck b.1.1.1).chart
          ⟨(z.1.1, (if b.1.1.2 then (1 : ℝ) else -1) * (1 + z.1.2)),
            G.recenter_in_buffer b.1 z⟩).1 =
          ((G.neck d.1.1.1).chart
          ⟨((G.collarParameter c d w).1.1.1,
            (if d.1.1.2 then (1 : ℝ) else -1) * (1 + (G.collarParameter c d w).1.1.2)),
            G.recenter_in_buffer d.1 (G.collarParameter c d w).1⟩).1 := by
        calc ((G.neck b.1.1.1).chart
              ⟨(z.1.1, (if b.1.1.2 then (1 : ℝ) else -1) * (1 + z.1.2)),
                G.recenter_in_buffer b.1 z⟩).1
            = ((G.static b.1).neck.chart z).1 :=
              (G.staticNeckChart_eq_neckChart b.1 z).symm
          _ = ((G.static d.1).neck.chart (G.collarParameter c d w).1).1 := harg_eq
          _ = ((G.neck d.1.1.1).chart
              ⟨((G.collarParameter c d w).1.1.1,
                (if d.1.1.2 then (1 : ℝ) else -1) *
                  (1 + (G.collarParameter c d w).1.1.2)),
                G.recenter_in_buffer d.1 (G.collarParameter c d w).1⟩).1 :=
              G.staticNeckChart_eq_neckChart d.1 (G.collarParameter c d w).1
      exact Set.disjoint_left.mp (G.buffer_disjoint hidx)
        (Set.mem_range_self _) ⟨_, Subtype.ext htube.symm⟩

theorem staticNeckPoint_mem_supportRegion_iff (b : G.ChildBoundary c)
    (z : neckBuffer (G.static b.1).delta) :
    G.staticNeckPoint c b z ∈ supportRegion G c ↔ G.comparisonLevel c b ≤ z.1.2 := by
  constructor
  · intro hmem
    by_contra hlt
    exact G.staticNeckPoint_notMem_supportRegion c b z (not_le.mp hlt) hmem
  · intro hlev
    rcases le_or_gt z.1.2 (0 : ℝ) with h0 | h0
    · exact Or.inr (Set.mem_iUnion.mpr
        ⟨b, G.staticNeckPoint_mem_collarMap_range c b z hlev h0⟩)
    · exact Or.inl (G.staticNeckPoint_mem_childCore_range c b z h0.le)

theorem staticNeckPoint_isSmoothEmbedding (b : G.ChildBoundary c) :
    IsSmoothEmbedding NeckCylinderModel ThreeModel ∞ (G.staticNeckPoint c b) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hF : IsSmoothEmbedding NeckCylinderModel ThreeModel ∞
      (fun z : ↥(neckBuffer (G.static b.1).delta) =>
        ((G.static b.1).neck.chart z).1) :=
    IsSmoothEmbedding.comp
      (g := (Subtype.val : ↥((H.event i).incoming.terminalRegularOpen) →
        (H.stage i.castSucc).Carrier))
      (f := (G.static b.1).neck.chart)
      (IsSmoothEmbedding.of_opens ((H.event i).incoming.terminalRegularOpen))
      (G.static b.1).neck.chart_smooth hn
  have hg : IsSmoothEmbedding NeckCylinderModel ThreeModel ∞
      ((Subtype.val : (G.Parent c).Carrier → (H.stage i.castSucc).Carrier) ∘
        G.staticNeckPoint c b) := by
    have hEq : ((Subtype.val : (G.Parent c).Carrier → (H.stage i.castSucc).Carrier) ∘
        G.staticNeckPoint c b) =
        (fun z : ↥(neckBuffer (G.static b.1).delta) =>
          ((G.static b.1).neck.chart z).1) := rfl
    rw [hEq]
    exact hF
  exact DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen
    (I := NeckCylinderModel) (J := ThreeModel)
    (M := ↥(neckBuffer (G.static b.1).delta))
    (N := (H.stage i.castSucc).Carrier)
    ((H.stage i.castSucc).componentOpen (G.transition.childParent c))
    (G.staticNeckPoint c b) hg

theorem exists_diffeomorph_range_staticNeck (b : G.ChildBoundary c) :
    ∃ (V : TopologicalSpace.Opens (G.Parent c).Carrier)
      (Φ : ↥(neckBuffer (G.static b.1).delta) ≃ₘ⟮NeckCylinderModel, ThreeModel⟯ V),
      (V : Set (G.Parent c).Carrier) = Set.range (G.staticNeckPoint c b) ∧
      (∀ z, (Φ z : (G.Parent c).Carrier) = G.staticNeckPoint c b z) ∧
      ∀ y : V, G.staticNeckPoint c b (Φ.symm y) = (y : (G.Parent c).Carrier) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) =
      Module.finrank ℝ ThreeSpace := by
    simp [Module.finrank_prod, ThreeSpace]
  obtain ⟨V, Φ, hV, hval, hsymm⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diffeomorph_onto_range_of_injective_immersion
      (G.staticNeckPoint c b) (G.staticNeckPoint_isSmoothEmbedding c b).contMDiff
      (G.staticNeckPoint_isSmoothEmbedding c b).isEmbedding.injective
      (fun z => DifferentialGeometry.Topology.Manifold.injective_mfderiv_of_isImmersionAt
        NeckCylinderModel ThreeModel (G.staticNeckPoint c b) z
        ((G.staticNeckPoint_isSmoothEmbedding c b).isImmersion.isImmersionAt z))
      hdim
  exact ⟨V, Φ, hV, hval, hsymm⟩

theorem extChartAt_neckBuffer_snd_apply
    (b : G.ChildBoundary c) (z₀ z : neckBuffer (G.static b.1).delta) :
    (extChartAt NeckCylinderModel z₀ z).2 = z.1.2 := by
  rw [extChartAt, OpenPartialHomeomorph.extend_coe]
  rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
  simp only [Set.domRestrict_apply, Function.comp_apply]
  rw [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_apply, chartAt_self_eq]
  rfl

theorem exists_staticNeck_inverse (b : G.ChildBoundary c) :
    ∃ σ : PartialDiffeomorph ThreeModel NeckCylinderModel (G.Parent c).Carrier
        ↥(neckBuffer (G.static b.1).delta) ∞,
      σ.source = Set.range (G.staticNeckPoint c b) ∧
      (∀ y, y ∈ Set.range (G.staticNeckPoint c b) → G.staticNeckPoint c b (σ y) = y) ∧
      (∀ z, σ (G.staticNeckPoint c b z) = z) := by
  obtain ⟨V, Φ, hV, hval, hsymm⟩ := G.exists_diffeomorph_range_staticNeck c b
  let y₀ : Sphere 2 := DifferentialGeometry.Topology.sphereTwoNorth
  have hδpos : 0 < ((G.static b.1).delta)⁻¹ := inv_pos.mpr (G.static b.1).neck.delta_pos
  have hz₀ : (y₀, (0 : ℝ)) ∈ neckBuffer (G.static b.1).delta := ⟨by linarith, by linarith⟩
  have hVne : Nonempty V :=
    ⟨⟨G.staticNeckPoint c b ⟨(y₀, 0), hz₀⟩, by
      change G.staticNeckPoint c b ⟨(y₀, 0), hz₀⟩ ∈ (V : Set (G.Parent c).Carrier)
      rw [hV]
      exact Set.mem_range_self _⟩⟩
  let σ : PartialDiffeomorph ThreeModel NeckCylinderModel (G.Parent c).Carrier
      ↥(neckBuffer (G.static b.1).delta) ∞ :=
    (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph ThreeModel V hVne).symm.trans
      Φ.symm.toPartialDiffeomorph
  have hσapply : ∀ (y : (G.Parent c).Carrier) (hy : y ∈ V),
      σ y = Φ.symm (⟨y, hy⟩ : V) := by
    intro y hy
    rw [show σ y = (Φ.symm.toPartialEquiv)
        ((DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph ThreeModel V
          hVne).symm.toPartialEquiv y) from rfl]
    rw [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply ThreeModel V hVne hy]
    rfl
  refine ⟨σ, ?_, ?_, ?_⟩
  · rw [show σ.source = ((DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph ThreeModel V
        hVne).symm.toPartialEquiv.trans Φ.symm.toPartialEquiv).source from rfl]
    rw [PartialEquiv.trans_source]
    rw [PartialDiffeomorph.symm_toPartialEquiv_source]
    rw [show (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph ThreeModel V
        hVne).target = (V : Set (G.Parent c).Carrier) from
      DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target ThreeModel V hVne]
    rw [show Φ.symm.toPartialEquiv.source = Set.univ from rfl]
    simp only [Set.preimage_univ, Set.inter_univ]
    exact hV
  · intro y hy
    have hyV : y ∈ V := by
      change y ∈ (V : Set (G.Parent c).Carrier)
      rw [hV]
      exact hy
    rw [hσapply y hyV]
    exact hsymm ⟨y, hyV⟩
  · intro z
    have hzV : G.staticNeckPoint c b z ∈ V := by
      change G.staticNeckPoint c b z ∈ (V : Set (G.Parent c).Carrier)
      rw [hV]
      exact Set.mem_range_self z
    rw [hσapply _ hzV]
    have hz : (⟨G.staticNeckPoint c b z, hzV⟩ : V) = Φ z := Subtype.ext (hval z).symm
    rw [hz, Diffeomorph.symm_apply_apply]

theorem exists_ambientChart_staticNeckImage (b : G.ChildBoundary c)
    (z₀ : neckBuffer (G.static b.1).delta) :
    ∃ φ : PartialDiffeomorph ThreeModel ThreeModel (G.Parent c).Carrier
        (EuclideanSpace ℝ (Fin 3)) ∞,
      G.staticNeckPoint c b z₀ ∈ φ.source ∧
      φ (G.staticNeckPoint c b z₀) 0 = z₀.1.2 - G.comparisonLevel c b ∧
      ∀ y ∈ φ.source, (y ∈ supportRegion G c ↔ 0 ≤ φ y 0) := by
  obtain ⟨σ, hσsource, hσinv, hσleft⟩ := G.exists_staticNeck_inverse c b
  let χ := extChartAtPartialDiffeomorph (I := NeckCylinderModel) ∞ z₀
  let ψ : PartialDiffeomorph (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2) × ℝ))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace ℝ (Fin 2) × ℝ) (EuclideanSpace ℝ (Fin 3)) ∞ :=
    ((DifferentialGeometry.Topology.translateDiffeomorph
        ((0 : EuclideanSpace ℝ (Fin 2)), -(G.comparisonLevel c b))).trans
      (DifferentialGeometry.Topology.normalFirstEquiv 2).toDiffeomorph).toPartialDiffeomorph
  let φ := (σ.trans χ).trans ψ
  have hφsource : φ.source = σ.source ∩ σ ⁻¹' (extChartAt NeckCylinderModel z₀).source := by
    rw [show φ.source = (σ.trans χ).source ∩ (σ.trans χ) ⁻¹' ψ.source from
      PartialDiffeomorph.trans_source _ _]
    rw [show (σ.trans χ).source = σ.source ∩ σ ⁻¹' χ.source from
      PartialDiffeomorph.trans_source _ _]
    rw [show ψ.source = Set.univ from rfl, Set.preimage_univ, Set.inter_univ]
    rfl
  have hbase : G.staticNeckPoint c b z₀ ∈ φ.source := by
    rw [hφsource]
    exact ⟨by rw [hσsource]; exact Set.mem_range_self z₀,
      by rw [Set.mem_preimage, hσleft z₀]; exact mem_extChartAt_source z₀⟩
  have hcoord : ∀ y ∈ φ.source, φ y 0 = (σ y).1.2 - G.comparisonLevel c b := by
    intro y hy
    rw [hφsource] at hy
    rw [PartialDiffeomorph.trans_apply, PartialDiffeomorph.trans_apply]
    change (DifferentialGeometry.Topology.normalFirstEquiv 2
      ((extChartAt NeckCylinderModel z₀) (σ y) +
        ((0 : EuclideanSpace ℝ (Fin 2)), -(G.comparisonLevel c b)))) 0 =
      (σ y).1.2 - G.comparisonLevel c b
    rw [DifferentialGeometry.Topology.normalFirstEquiv_zero, Prod.snd_add,
      extChartAt_neckBuffer_snd_apply]
    simp [sub_eq_add_neg]
  refine ⟨φ, hbase, ?_, ?_⟩
  · rw [hcoord (G.staticNeckPoint c b z₀) hbase, hσleft z₀]
  · intro y hy
    have hyφ := hy
    rw [hφsource] at hy
    have hyσ := hy.1
    have hyrange : y ∈ Set.range (G.staticNeckPoint c b) := by
      rw [← hσsource]; exact hyσ
    have hσy : G.staticNeckPoint c b (σ y) = y := hσinv y hyrange
    rw [hcoord y hyφ]
    constructor
    · intro hyK
      have hlev : G.comparisonLevel c b ≤ (σ y).1.2 :=
        (G.staticNeckPoint_mem_supportRegion_iff c b (σ y)).mp (by rwa [hσy])
      linarith
    · intro h0
      rw [← hσy]
      exact (G.staticNeckPoint_mem_supportRegion_iff c b (σ y)).mpr (by linarith)

theorem collarMap_mem_range_staticNeckPoint (b : G.ChildBoundary c)
    (w : Sphere 2 × ↑(Icc (G.comparisonLevel c b) 0)) :
    G.collarMap c b w ∈ Set.range (G.staticNeckPoint c b) := by
  refine ⟨(G.collarParameter c b w).1, ?_⟩
  apply Subtype.ext
  rw [G.staticNeckPoint_apply, G.collarMap_apply]

theorem mem_childCore_range_of_notMem_staticNeckImage (y : (G.Parent c).Carrier)
    (hy : y ∈ supportRegion G c)
    (hnot : ∀ b : G.ChildBoundary c, y ∉ Set.range (G.staticNeckPoint c b)) :
    y ∈ Set.range (G.transition.childCoreIntoParent c) := by
  rw [supportRegion, mem_union, mem_iUnion] at hy
  rcases hy with h | ⟨b, hb⟩
  · exact h
  · obtain ⟨w, hw⟩ := hb
    exact absurd (hw ▸ G.collarMap_mem_range_staticNeckPoint c b w) (hnot b)

theorem exists_childCore_boundary_sphere_of_not_interior (x : G.transition.ChildCore c)
    (hx : ¬ (𝓡∂ 3).IsInteriorPoint x.1) :
    ∃ b : G.ChildBoundary c, ∃ y : Sphere 2,
      G.transition.trace.tubes.coreBoundarySphere b.1.1 y = x.1 := by
  let : CompactSpace G.transition.trace.tubes.core := G.transition.core_compact
  let : LocallyConnectedSpace G.transition.trace.tubes.core := G.transition.core_locallyConnected
  have hbd : x.1 ∈ (𝓡∂ 3).boundary G.transition.trace.tubes.core := by
    by_contra h
    exact hx ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (I := 𝓡∂ 3) x.1).mpr h)
  rw [G.transition.core_boundary] at hbd
  obtain ⟨b', hb'⟩ := Set.mem_iUnion.mp hbd
  obtain ⟨y, hy⟩ := hb'
  have hcomp : ConnectedComponents.mk (G.transition.trace.tubes.coreBoundarySphere b' y) =
      G.transition.childCoreComponent c := hy ▸ x.2
  have hall : ∀ y' : Sphere 2,
      ConnectedComponents.mk (G.transition.trace.tubes.coreBoundarySphere b' y') =
        G.transition.childCoreComponent c := by
    intro y'
    let : ConnectedSpace (Sphere 2) := sphere_connectedSpace
    have hpre : IsPreconnected
        (Set.range (G.transition.trace.tubes.coreBoundarySphere b')) :=
      isPreconnected_range (G.transition.trace.tubes.coreBoundarySphere b').continuous
    exact (ConnectedComponents.coe_eq_coe'.mpr
      ((hpre.subset_connectedComponent (Set.mem_range_self y))
        (Set.mem_range_self y'))).trans hcomp
  exact ⟨⟨⟨b', fun y' => CutCapTopology.childCore_subset_retainedCore _ c (hall y')⟩, hall⟩,
    y, hy⟩

theorem childCore_boundary_mem_range_staticNeckPoint (x : G.transition.ChildCore c)
    (hx : ¬ (𝓡∂ 3).IsInteriorPoint x.1) :
    ∃ b : G.ChildBoundary c,
      G.transition.childCoreIntoParent c x ∈ Set.range (G.staticNeckPoint c b) := by
  obtain ⟨b, y, hy⟩ := G.exists_childCore_boundary_sphere_of_not_interior c x hx
  have hδpos : 0 < ((G.static b.1).delta)⁻¹ := inv_pos.mpr (G.static b.1).neck.delta_pos
  have hz : (y, (0 : ℝ)) ∈ neckBuffer (G.static b.1).delta := ⟨by linarith, by linarith⟩
  refine ⟨b, ⟨⟨(y, 0), hz⟩, ?_⟩⟩
  have hxval : (x.1.1 : (H.stage i.castSucc).Carrier) =
      (G.transition.trace.tubes.boundarySphere b.1.1 y : (H.stage i.castSucc).Carrier) :=
    (congrArg (fun z : G.transition.trace.tubes.core =>
      (z.1 : (H.stage i.castSucc).Carrier)) hy).symm
  apply Subtype.ext
  change ((G.static b.1).neck.chart ⟨(y, (0 : ℝ)), hz⟩).1 =
    (x.1.1 : (H.stage i.castSucc).Carrier)
  rw [hxval]
  change ((G.static b.1).neck.chart ⟨(y, (0 : ℝ)), hz⟩).1 =
    (G.transition.trace.tubes.tube b.1.1.1
      (y, TubeSystem.boundaryLevel b.1.1.2) : (H.stage i.castSucc).Carrier)
  rw [G.tube_eq b.1.1.1 (y, TubeSystem.boundaryLevel b.1.1.2)
    (G.tube_in_buffer b.1.1.1 _)]
  rw [G.staticNeckChart_eq_neckChart b.1 ⟨(y, (0 : ℝ)), hz⟩]
  have hbl : (if b.1.1.2 then (1 : ℝ) else -1) * (1 + (0 : ℝ)) =
      (TubeSystem.boundaryLevel b.1.1.2 : ℝ) := by
    cases hb : b.1.1.2 <;> simp [TubeSystem.boundaryLevel]
  exact congrArg
    (fun w : neckBuffer (G.delta b.1.1.1) => ((G.neck b.1.1.1).chart w).1)
    (Subtype.ext (Prod.ext rfl hbl))

theorem exists_isOpen_subset_supportRegion_of_childCore_notMem_staticNeckImage
    (x : G.transition.ChildCore c)
    (hnot : ∀ b : G.ChildBoundary c,
      G.transition.childCoreIntoParent c x ∉ Set.range (G.staticNeckPoint c b)) :
    ∃ V : Set (G.Parent c).Carrier, IsOpen V ∧
      G.transition.childCoreIntoParent c x ∈ V ∧ V ⊆ supportRegion G c := by
  have hint : (𝓡∂ 3).IsInteriorPoint x.1 := by
    by_contra hx
    obtain ⟨b, hb⟩ := G.childCore_boundary_mem_range_staticNeckPoint c x hx
    exact hnot b hb
  let : CompactSpace G.transition.trace.tubes.core := G.transition.core_compact
  let : LocallyConnectedSpace G.transition.trace.tubes.core :=
    G.transition.core_locallyConnected
  obtain ⟨z₀, hz₀⟩ := ConnectedComponents.surjective_coe (G.transition.childCoreComponent c)
  have hUeq : ({z : G.transition.trace.tubes.core |
      ConnectedComponents.mk z = G.transition.childCoreComponent c} : Set _) =
      connectedComponent z₀ := by
    ext z
    rw [← hz₀]
    exact ConnectedComponents.coe_eq_coe'
  have hUopen : IsOpen ({z : G.transition.trace.tubes.core |
      ConnectedComponents.mk z = G.transition.childCoreComponent c} : Set _) := by
    rw [hUeq]
    exact isOpen_connectedComponent
  have hxU : x.1 ∈ ({z : G.transition.trace.tubes.core |
      ConnectedComponents.mk z = G.transition.childCoreComponent c} : Set _) := x.2
  have hnhds : ({z : G.transition.trace.tubes.core |
      ConnectedComponents.mk z = G.transition.childCoreComponent c} : Set _) ∈ 𝓝 x.1 :=
    hUopen.mem_nhds hxU
  have hW : Subtype.val ''
      ({z : G.transition.trace.tubes.core |
        ConnectedComponents.mk z = G.transition.childCoreComponent c} : Set _) ∈
      𝓝 (x.1.1 : (H.stage i.castSucc).Carrier) :=
    DifferentialGeometry.Topology.immersion_image_mem_nhds
      (G.transition.core_induced.isImmersion.isImmersionAt x.1)
      (by simp [ThreeSpace]) hint hnhds
  obtain ⟨O, hOW, hOopen, hxO⟩ := mem_nhds_iff.mp hW
  refine ⟨Subtype.val ⁻¹' O, hOopen.preimage continuous_subtype_val, hxO, ?_⟩
  rintro y hy
  obtain ⟨w, hwU, hweq⟩ := hOW hy
  exact Or.inl ⟨⟨w, hwU⟩, Subtype.ext hweq⟩
theorem exists_smoothBoundaryAtlas :
    Nonempty (DifferentialGeometry.Topology.SmoothBoundaryAtlas ThreeModel 3
      (supportRegion G c)) := by
  classical
  have hchart : ∀ x : (supportRegion G c),
      ∃ φ : PartialDiffeomorph ThreeModel ThreeModel (G.Parent c).Carrier
          (EuclideanSpace ℝ (Fin 3)) ∞,
        x.val ∈ φ.source ∧ ∀ y ∈ φ.source, (y ∈ supportRegion G c ↔ 0 ≤ φ y 0) := by
    intro x
    by_cases hx : ∃ b : G.ChildBoundary c, x.val ∈ Set.range (G.staticNeckPoint c b)
    · obtain ⟨b, z₀, hz₀⟩ := hx
      obtain ⟨φ, hφ, -, hmem⟩ := G.exists_ambientChart_staticNeckImage c b z₀
      exact ⟨φ, hz₀ ▸ hφ, hmem⟩
    · have hcore : x.val ∈ Set.range (G.transition.childCoreIntoParent c) :=
        G.mem_childCore_range_of_notMem_staticNeckImage c x.val x.2 (by
          intro b hb
          exact hx ⟨b, hb⟩)
      obtain ⟨x', hx'⟩ := hcore
      obtain ⟨V, hVopen, hx'V, hVsub⟩ :=
        G.exists_isOpen_subset_supportRegion_of_childCore_notMem_staticNeckImage c x' (by
          intro b hb
          exact hx ⟨b, hx' ▸ hb⟩)
      obtain ⟨φ, hxin, hsub, hpos⟩ :=
        DifferentialGeometry.Topology.exists_positiveChart_of_mem_open (n := 3) hVopen (hx' ▸ hx'V)
      refine ⟨φ, hxin, ?_⟩
      intro y hy
      exact iff_of_true (hVsub (hsub hy)) (hpos y hy).le
  choose φ hφ hmem using hchart
  exact ⟨{ ambientChart := φ, mem_source := hφ, mem_iff := hmem }⟩

theorem isBoundaryPoint_iff_exists_levelSphere
    (C : DifferentialGeometry.Topology.SmoothBoundaryAtlas ThreeModel 3 (supportRegion G c))
    (hbdry : ∀ x : (supportRegion G c),
      C.ambientChart x x.val 0 = 0 ↔
        ∃ b : G.ChildBoundary c, x.val ∈ Set.range (levelSphere G c b))
    (x : (supportRegion G c)) :
    letI := C.toChartedSpace
    (𝓡∂ 3).IsBoundaryPoint x ↔
      ∃ b : G.ChildBoundary c, x.val ∈ Set.range (levelSphere G c b) := by
  let := C.toChartedSpace
  rw [C.isBoundaryPoint_iff x]
  exact hbdry x

theorem isConnected_interiorImage_supportRegion
    (C : DifferentialGeometry.Topology.SmoothBoundaryAtlas ThreeModel 3 (supportRegion G c)) :
    letI := C.toChartedSpace
    letI := C.isManifold
    IsConnected ((Subtype.val : (supportRegion G c) → (G.Parent c).Carrier) ''
      (𝓡∂ 3).interior (supportRegion G c)) := by
  let := C.toChartedSpace
  let := C.isManifold
  have hconn : IsConnected (supportRegion G c) := isConnected_supportRegion G c
  let : ConnectedSpace (supportRegion G c) := isConnected_iff_connectedSpace.mp hconn
  have hpre : IsPreconnected ((𝓡∂ 3).interior (supportRegion G c)) :=
    DifferentialGeometry.Topology.Manifold.isPreconnected_manifold_interior
  have hne : ((𝓡∂ 3).interior (supportRegion G c)).Nonempty :=
    DifferentialGeometry.Topology.Manifold.dense_manifold_interior.nonempty
  exact ⟨hne.image _, hpre.image _ continuous_subtype_val.continuousOn⟩

noncomputable def sphereFun (b : G.ChildBoundary c) : C(Sphere 2, (supportRegion G c)) :=
  ⟨fun y => ⟨levelSphere G c b y, levelSphere_mem_supportRegion G c b y⟩,
    Continuous.subtype_mk (levelSphere G c b).continuous _⟩

theorem sphereFun_apply (b : G.ChildBoundary c) (y : Sphere 2) :
    (sphereFun G c b y).1 = levelSphere G c b y := rfl

theorem sphereFun_pairwise_disjoint :
    Pairwise fun b d : G.ChildBoundary c =>
      Disjoint (Set.range (sphereFun G c b)) (Set.range (sphereFun G c d)) := by
  intro b d hbd
  refine Set.disjoint_left.mpr fun z hz hz' => ?_
  obtain ⟨y, rfl⟩ := hz
  obtain ⟨y', hy'⟩ := hz'
  exact Set.disjoint_left.mp (pairwise_disjoint_levelSphere G c hbd)
    (Set.mem_range_self y) ⟨y', congrArg Subtype.val hy'⟩

end GeometricCutoffRecord

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SupportRegionNeck.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ComparisonSupportRegion.lean ======
section


set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

namespace SmoothBoundaryAtlas

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {K : Set M}

theorem isSmoothEmbedding_subtypeVal
    (C : SmoothBoundaryAtlas (𝓡 n) n K) [IsManifold (𝓡 n) ∞ M] :
    letI := C.toChartedSpace
    letI := C.isManifold
    IsSmoothEmbedding (𝓡∂ n) (𝓡 n) ∞ (Subtype.val : K → M) := by
  let := C.toChartedSpace
  let := C.isManifold
  refine ⟨?_, Topology.IsEmbedding.subtypeVal⟩
  refine ⟨PUnit, inferInstance, inferInstance, fun x => ?_⟩
  apply IsImmersionAtOfComplement.mk_of_charts
    (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin n)) PUnit)
    (C.chart x) (C.ambientChart x).toOpenPartialHomeomorph
    (C.mem_source x) (C.mem_source x)
    (IsManifold.chart_mem_maximalAtlas x)
    ((C.ambientChart x).toOpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
      (C.ambientChart x).contMDiffOn_toFun (C.ambientChart x).contMDiffOn_invFun)
    (fun y hy => by
      rw [SmoothBoundaryAtlas.chart, OpenPartialHomeomorph.restrictSubtypes_source] at hy
      exact hy)
  intro z hz
  rw [OpenPartialHomeomorph.extend_target'] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hwt : ((𝓡∂ n) w) ∈ (C.ambientChart x).target := by
    rw [SmoothBoundaryAtlas.chart, OpenPartialHomeomorph.restrictSubtypes_target] at hw
    exact hw
  have hst : ((𝓡∂ n) w) ∈
      (C.ambientChart x).toOpenPartialHomeomorph.target := hwt
  have hsymm : (Subtype.val ((C.chart x).symm w) : M) =
      (C.ambientChart x).symm ((𝓡∂ n) w) := by
    rw [SmoothBoundaryAtlas.chart]
    exact OpenPartialHomeomorph.restrictSubtypes_symm_apply _ _ _ _ _ _ _ hst
  have hleft : (𝓡∂ n).symm ((𝓡∂ n) w) = w := (𝓡∂ n).left_inv w
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, hleft, hsymm,
    ContinuousLinearEquiv.prodUnique_apply, modelWithCornersSelf_coe, id_eq]
  exact (C.ambientChart x).toOpenPartialHomeomorph.right_inv hst

end SmoothBoundaryAtlas

end DifferentialGeometry.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)
  (c : ConnectedComponents (H.stage i.succ).Carrier)

theorem mem_neckBuffer_comparisonLevel (b : G.ChildBoundary c) (y : Sphere 2) :
    (y, G.comparisonLevel c b) ∈ neckBuffer (G.static b.1).delta :=
  ⟨by linarith [G.comparisonLevel_lower c b, inv_pos.mpr (G.static b.1).neck.delta_pos],
   by linarith [G.comparisonLevel_negative c b, inv_pos.mpr (G.static b.1).neck.delta_pos]⟩

theorem levelSphere_eq_staticNeckPoint (b : G.ChildBoundary c) (y : Sphere 2) :
    levelSphere G c b y = G.staticNeckPoint c b
      ⟨(y, G.comparisonLevel c b), G.mem_neckBuffer_comparisonLevel c b y⟩ := by
  have harg : (G.collarParameter c b
      (y, ⟨G.comparisonLevel c b, le_rfl, (G.comparisonLevel_negative c b).le⟩)).1 =
      (⟨(y, G.comparisonLevel c b), G.mem_neckBuffer_comparisonLevel c b y⟩ :
        neckBuffer (G.static b.1).delta) := by
    apply Subtype.ext
    rw [G.collarParameter_apply c b]
  apply Subtype.ext
  rw [levelSphere_apply, G.collarMap_apply]
  exact congrArg (fun w : neckBuffer (G.static b.1).delta =>
    ((G.static b.1).neck.chart w).1) harg

theorem staticNeckPoint_range_disjoint (b d : G.ChildBoundary c) (h : b ≠ d) :
    Disjoint (Set.range (G.staticNeckPoint c b)) (Set.range (G.staticNeckPoint c d)) := by
  have hidx : b.1.1.1 ≠ d.1.1.1 := by
    intro hidx
    have hbret : (H.event i).RetainedBoundary b.1.1 :=
      G.transition.retainedBoundary_of_mem_childCapBoundary c ⟨b.1.1, b.2⟩
    have hdret : (H.event i).RetainedBoundary d.1.1 :=
      G.transition.retainedBoundary_of_mem_childCapBoundary c ⟨d.1.1, d.2⟩
    have hside : b.1.1.2 = d.1.1.2 :=
      G.retainedBoundary_side_eq (α := d.1.1.1) (hidx ▸ hbret) hdret
    exact h (Subtype.ext (Subtype.ext (Prod.ext hidx hside)))
  refine Set.disjoint_left.mpr fun y hy hz => ?_
  obtain ⟨z, rfl⟩ := hy
  obtain ⟨w, hw⟩ := hz
  have hstage : ((G.static b.1).neck.chart z).1 = ((G.static d.1).neck.chart w).1 :=
    congrArg (fun p : (G.Parent c).Carrier => (p.1 : (H.stage i.castSucc).Carrier)) hw.symm
  have heq : ((G.neck b.1.1.1).chart
      ⟨(z.1.1, (if b.1.1.2 then (1 : ℝ) else -1) * (1 + z.1.2)),
        G.recenter_in_buffer b.1 z⟩).1 =
      ((G.neck d.1.1.1).chart
      ⟨(w.1.1, (if d.1.1.2 then (1 : ℝ) else -1) * (1 + w.1.2)),
        G.recenter_in_buffer d.1 w⟩).1 := by
    rw [← G.staticNeckChart_eq_neckChart b.1 z, hstage,
      G.staticNeckChart_eq_neckChart d.1 w]
  exact Set.disjoint_left.mp (G.buffer_disjoint hidx)
    (Set.mem_range_self _) ⟨_, Subtype.ext heq.symm⟩

theorem exists_smoothBoundaryAtlas_levelSphere_iff :
    ∃ C : DifferentialGeometry.Topology.SmoothBoundaryAtlas ThreeModel 3
        (supportRegion G c),
      ∀ x : (supportRegion G c),
        C.ambientChart x x.val 0 = 0 ↔
          ∃ b : G.ChildBoundary c, x.val ∈ Set.range (levelSphere G c b) := by
  classical
  have hchart : ∀ x : (supportRegion G c),
      ∃ φ : PartialDiffeomorph ThreeModel ThreeModel (G.Parent c).Carrier
          (EuclideanSpace ℝ (Fin 3)) ∞,
        x.val ∈ φ.source ∧
        (φ x.val 0 = 0 ↔ ∃ b : G.ChildBoundary c, x.val ∈ Set.range (levelSphere G c b)) ∧
        ∀ y ∈ φ.source, (y ∈ supportRegion G c ↔ 0 ≤ φ y 0) := by
    intro x
    by_cases hx : ∃ b : G.ChildBoundary c, x.val ∈ Set.range (G.staticNeckPoint c b)
    · obtain ⟨b, z₀, hz₀⟩ := hx
      obtain ⟨φ, hφ, hcoord, hmem⟩ := G.exists_ambientChart_staticNeckImage c b z₀
      have hsrc : x.val ∈ φ.source := hz₀ ▸ hφ
      refine ⟨φ, hsrc, ?_, hmem⟩
      rw [← hz₀, hcoord]
      constructor
      · intro h0
        have hz2 : z₀.1.2 = G.comparisonLevel c b := by linarith
        have hz02 : z₀ = (⟨(z₀.1.1, G.comparisonLevel c b), by
            refine ⟨?_, ?_⟩ <;>
              linarith [G.comparisonLevel_lower c b, G.comparisonLevel_negative c b,
                inv_pos.mpr (G.static b.1).neck.delta_pos]⟩ :
            neckBuffer (G.static b.1).delta) := by
          apply Subtype.ext
          exact Prod.ext rfl hz2
        refine ⟨b, z₀.1.1, ?_⟩
        rw [G.levelSphere_eq_staticNeckPoint c b z₀.1.1]
        exact congrArg (G.staticNeckPoint c b) hz02.symm
      · rintro ⟨b', y, hy⟩
        rcases eq_or_ne b b' with hbb | hne
        · rw [← hbb] at hy
          rw [G.levelSphere_eq_staticNeckPoint c b y] at hy
          have hzy := (G.staticNeckPoint_isSmoothEmbedding c b).isEmbedding.injective hy
          have h2 : (⟨(y, G.comparisonLevel c b), G.mem_neckBuffer_comparisonLevel c b y⟩ :
              neckBuffer (G.static b.1).delta).1.2 = z₀.1.2 :=
            congrArg (fun q : neckBuffer (G.static b.1).delta => q.1.2) hzy
          linarith
        · rw [G.levelSphere_eq_staticNeckPoint c b' y] at hy
          let q : neckBuffer (G.static b'.1).delta :=
            ⟨(y, G.comparisonLevel c b'), G.mem_neckBuffer_comparisonLevel c b' y⟩
          have hy' : G.staticNeckPoint c b' q = G.staticNeckPoint c b z₀ :=
            (congrArg (G.staticNeckPoint c b') (Subtype.ext rfl)).symm.trans hy
          exact absurd ⟨z₀, hy'.symm⟩ (Set.disjoint_left.mp
            (G.staticNeckPoint_range_disjoint c b' b (Ne.symm hne))
            (Set.mem_range_self q))
    · have hcore : x.val ∈ Set.range (G.transition.childCoreIntoParent c) :=
        G.mem_childCore_range_of_notMem_staticNeckImage c x.val x.2 (by
          intro b hb
          exact hx ⟨b, hb⟩)
      obtain ⟨x', hx'⟩ := hcore
      obtain ⟨V, hVopen, hx'V, hVsub⟩ :=
        G.exists_isOpen_subset_supportRegion_of_childCore_notMem_staticNeckImage c x' (by
          intro b hb
          exact hx ⟨b, hx' ▸ hb⟩)
      obtain ⟨φ, hxin, hsub, hpos⟩ :=
        DifferentialGeometry.Topology.exists_positiveChart_of_mem_open (n := 3) hVopen
          (hx' ▸ hx'V)
      refine ⟨φ, hxin, ?_, ?_⟩
      · constructor
        · intro h0
          exact absurd h0 (ne_of_gt (hpos x.val hxin))
        · rintro ⟨b', hb'⟩
          obtain ⟨y, hy⟩ := hb'
          let q : neckBuffer (G.static b'.1).delta :=
            ⟨(y, G.comparisonLevel c b'), G.mem_neckBuffer_comparisonLevel c b' y⟩
          exact absurd ⟨b', ⟨q, (congrArg (G.staticNeckPoint c b') (Subtype.ext rfl)).trans
            ((G.levelSphere_eq_staticNeckPoint c b' y).symm.trans hy)⟩⟩ hx
      · intro y hy
        exact iff_of_true (hVsub (hsub hy)) (hpos y hy).le
  choose φ hφsrc hφbdry hφiff using hchart
  exact ⟨{ ambientChart := φ, mem_source := hφsrc, mem_iff := hφiff }, hφbdry⟩

noncomputable def translateChart (t : ℝ) : OpenPartialHomeomorph ℝ ℝ :=
  PartialDiffeomorph.toOpenPartialHomeomorph
    (DifferentialGeometry.Topology.translateDiffeomorph t).toPartialDiffeomorph

@[simp]
theorem translateChart_apply (t r : ℝ) : translateChart t r = r + t := rfl

theorem translateChart_mem_maximalAtlas (t : ℝ) :
    translateChart t ∈ IsManifold.maximalAtlas (𝓘(ℝ, ℝ)) ∞ ℝ := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
  · exact (contDiff_id.sub contDiff_const).contMDiff.contMDiffOn

theorem levelSlice_isSmoothEmbedding (b : G.ChildBoundary c) :
    IsSmoothEmbedding (𝓡 2) NeckCylinderModel ∞
      (fun y : Sphere 2 => ((y, G.comparisonLevel c b) : NeckCylinder)) := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2) × ℝ) (Sphere 2 × ℝ) :=
    prodChartedSpace (EuclideanSpace ℝ (Fin 2)) (Sphere 2) ℝ ℝ
  refine ⟨?_, isEmbedding_prodMkLeft (G.comparisonLevel c b)⟩
  refine ⟨ℝ, inferInstance, inferInstance, fun y => ?_⟩
  apply IsImmersionAtOfComplement.mk_of_charts
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2) × ℝ))
    (chartAt (EuclideanSpace ℝ (Fin 2)) y)
    ((chartAt (EuclideanSpace ℝ (Fin 2)) y).prod
      (translateChart (-(G.comparisonLevel c b))))
    (mem_chart_source _ y)
    ⟨mem_chart_source _ y, mem_univ _⟩
    (IsManifold.chart_mem_maximalAtlas y)
    (IsManifold.mem_maximalAtlas_prod (IsManifold.chart_mem_maximalAtlas y)
      (translateChart_mem_maximalAtlas (-(G.comparisonLevel c b))))
    (fun z hz => by refine ⟨by simpa using hz, mem_univ _⟩)
  intro z hz
  rw [Function.comp_apply, Function.comp_apply, OpenPartialHomeomorph.extend_prod]
  rw [PartialEquiv.prod_coe]
  simp only [Function.comp_apply, ContinuousLinearEquiv.refl_apply]
  rw [((chartAt (EuclideanSpace ℝ (Fin 2)) y).extend (𝓡 2)).right_inv hz]
  refine Prod.ext rfl ?_
  rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply,
    modelWithCornersSelf_coe, id_eq]
  change translateChart (-(G.comparisonLevel c b)) (G.comparisonLevel c b) = 0
  rw [translateChart_apply]
  ring

theorem levelSlice_neckBuffer_isSmoothEmbedding (b : G.ChildBoundary c) :
    IsSmoothEmbedding (𝓡 2) NeckCylinderModel ∞
      (fun y : Sphere 2 => (⟨(y, G.comparisonLevel c b), G.mem_neckBuffer_comparisonLevel c b y⟩ :
        ↥(neckBuffer (G.static b.1).delta))) :=
  DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen
    (𝓡 2) (NeckCylinderModel) (neckBuffer (G.static b.1).delta) _
    (G.levelSlice_isSmoothEmbedding c b)

theorem sphereFun_isSmoothEmbedding (b : G.ChildBoundary c) :
    IsSmoothEmbedding (𝓡 2) ThreeModel ∞ (fun y : Sphere 2 => (sphereFun G c b y).1) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hcomp : IsSmoothEmbedding (𝓡 2) ThreeModel ∞
      (G.staticNeckPoint c b ∘
        fun y : Sphere 2 => (⟨(y, G.comparisonLevel c b), G.mem_neckBuffer_comparisonLevel c b y⟩ :
          ↥(neckBuffer (G.static b.1).delta))) :=
    IsSmoothEmbedding.comp (G.staticNeckPoint_isSmoothEmbedding c b)
      (G.levelSlice_neckBuffer_isSmoothEmbedding c b) hn
  have heq : (fun y : Sphere 2 => (sphereFun G c b y).1) =
      (G.staticNeckPoint c b ∘
        fun y : Sphere 2 => (⟨(y, G.comparisonLevel c b), G.mem_neckBuffer_comparisonLevel c b y⟩ :
          ↥(neckBuffer (G.static b.1).delta))) := by
    funext y
    rw [Function.comp_apply, sphereFun_apply, G.levelSphere_eq_staticNeckPoint c b y]
  simpa only [heq] using hcomp

theorem mem_range_sphereFun_iff (b : G.ChildBoundary c) (x : supportRegion G c) :
    x ∈ Set.range (sphereFun G c b) ↔ x.val ∈ Set.range (levelSphere G c b) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩

theorem exists_smoothSphericalRegion_supportRegion :
    ∃ (S : SmoothSphericalRegion (G.Parent c)) (hlabel : G.ChildBoundary c ≃ S.Boundary),
      S.region = supportRegion G c ∧
      (∀ b : G.ChildBoundary c,
        (Subtype.val : S.region → (G.Parent c).Carrier) '' Set.range (S.sphere (hlabel b)) =
          Set.range fun y : Sphere 2 => G.collarMap c b (y,
            ⟨G.comparisonLevel c b, le_rfl, (G.comparisonLevel_negative c b).le⟩)) := by
  obtain ⟨C, hC⟩ := G.exists_smoothBoundaryAtlas_levelSphere_iff c
  let : ChartedSpace (EuclideanHalfSpace 3) (supportRegion G c) := C.toChartedSpace
  let : IsManifold (𝓡∂ 3) ∞ (supportRegion G c) := C.isManifold
  refine ⟨{ region := supportRegion G c
            compact := isCompact_supportRegion G c
            connected := isConnected_supportRegion G c
            charts := C.toChartedSpace
            smooth := C.isManifold
            induced :=
              DifferentialGeometry.Topology.SmoothBoundaryAtlas.isSmoothEmbedding_subtypeVal C
            interior_connected := isConnected_interiorImage_supportRegion G c C
            Boundary := G.ChildBoundary c
            finiteBoundary := Fintype.ofFinite (G.ChildBoundary c)
            sphere := sphereFun G c
            sphere_smooth := fun b => G.sphereFun_isSmoothEmbedding c b
            sphere_disjoint := G.sphereFun_pairwise_disjoint c
            boundary_eq := ?_ }, Equiv.refl (G.ChildBoundary c), rfl, ?_⟩
  · ext x
    rw [Set.mem_iUnion, ModelWithCorners.boundary, Set.mem_ofPred_eq]
    exact (G.isBoundaryPoint_iff_exists_levelSphere c C hC x).trans
      (exists_congr fun b => (G.mem_range_sphereFun_iff c b x).symm)
  · intro b
    rw [← Set.range_comp]
    rfl

end GeometricCutoffRecord

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ComparisonSupportRegion.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/Comparison.lean ======
section




noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem sphereTwo_connectedSpace : ConnectedSpace (Sphere 2) :=
  isConnected_iff_connectedSpace.mp
    (isConnected_sphere (E := EuclideanSpace ℝ (Fin 3))
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 zero_le_one)

theorem riemannianCurveLength_eq_zero_of_apply_eq_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) {a b : ℝ} {q : M}
    (h : ∀ t ∈ Icc a b, γ t = q) : riemannianCurveLength g γ a b = 0 := by
  exact DifferentialGeometry.Geometry.riemannianCurveVariation_eq_zero_of_apply_eq_const g γ h

theorem rfs_exterior_branches (P : OrientedThreeStage.{u}) [ConnectedSpace P.Carrier]
    [SimplyConnectedSpace P.Carrier] (C : SmoothSphericalRegion P) :
    Nonempty (ExteriorRegions C) :=
  exists_exteriorRegions P C

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)
  (c : ConnectedComponents (H.stage i.succ).Carrier)

theorem capPoint_mem_child (b : G.ChildBoundary c) (t : ThreeBall) :
    ConnectedComponents.mk ((G.static b.1).inclusion ((G.static b.1).witness.cap t) :
      (H.stage i.succ).Carrier) = c := by
  obtain ⟨q, hq, -⟩ := G.transition.childCap_mapsTo_child c ⟨b.1.1, b.2⟩ t
  have hcap := (G.static b.1).cap_eq t
  rw [hcap] at hq
  have hinj : (G.static b.1).inclusion ((G.static b.1).witness.cap t) = q.1 := Sum.inl.inj hq
  rw [hinj]
  exact q.2

theorem tipPoint_mem_child (b : G.ChildBoundary c) :
    ConnectedComponents.mk ((G.static b.1).inclusion ((G.static b.1).witness.tip) :
      (H.stage i.succ).Carrier) = c := by
  obtain ⟨t, -, ht⟩ := (G.static b.1).witness.tip_interior
  rw [← ht]
  exact G.capPoint_mem_child c b t

abbrev spherePoint : Sphere 2 := DifferentialGeometry.Topology.sphereTwoNorth

theorem spherePoint_norm (y : Sphere 2) : ‖(y : ThreeSpace)‖ = 1 := by
  have h : dist (y : ThreeSpace) 0 = 1 := Metric.mem_sphere.mp y.2
  rwa [dist_eq_norm, sub_zero] at h

theorem capCentralDomain_preconnectedSpace (b : G.ChildBoundary c) :
    PreconnectedSpace ↑(Ioo (-(G.static b.1).delta⁻¹) (G.static b.1).delta⁻¹) :=
  isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo

def capCentralElement (b : G.ChildBoundary c) :
    Sphere 2 × ↑(Ioo (-(G.static b.1).delta⁻¹) (G.static b.1).delta⁻¹) →
      neckCentralDomain (G.static b.1).delta :=
  fun p => ⟨⟨(p.1, p.2.1), by
      obtain ⟨h1, h2⟩ := p.2.2
      exact ⟨by linarith, by linarith⟩⟩, p.2.2⟩

theorem capCentralElement_continuous (b : G.ChildBoundary c) :
    Continuous (G.capCentralElement c b) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

theorem tipCoordinate_negative (b : G.ChildBoundary c) :
    (G.static b.1).witness.tipCoordinate < 0 := by
  have h2 := (G.static b.1).witness.tipCoordinate_upper
  have h3 := parameters.fixed.collar_pos
  have h4 : 0 < standardCapL := standardCapL_pos
  linarith

theorem radialZero_mem_closedCore (b : G.ChildBoundary c) (y : Sphere 2) :
    (G.static b.1).witness.radial 0 • (y : ThreeSpace) ∈ standardCapClosedCore := by
  have htip := G.tipCoordinate_negative c b
  have h0mem : (0 : ℝ) ∈ Icc (G.static b.1).witness.tipCoordinate 0 := ⟨htip.le, le_rfl⟩
  obtain ⟨hnn, hle⟩ := (G.static b.1).witness.radial_range h0mem
  rw [standardCapClosedCore, Metric.mem_closedBall, dist_zero_right, norm_smul, spherePoint_norm y,
    mul_one, Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle

def capCentralZero (b : G.ChildBoundary c) :
    ↑(Ioo (-(G.static b.1).delta⁻¹) (G.static b.1).delta⁻¹) :=
  ⟨0, ⟨neg_lt_zero.mpr (inv_pos.mpr (G.static b.1).neck.delta_pos),
    inv_pos.mpr (G.static b.1).neck.delta_pos⟩⟩

def capCentralBase (b : G.ChildBoundary c) (y : Sphere 2) :
    Sphere 2 × ↑(Ioo (-(G.static b.1).delta⁻¹) (G.static b.1).delta⁻¹) :=
  (y, G.capCentralZero c b)

def capCollapseMap (b : G.ChildBoundary c) :
    Sphere 2 × ↑(Ioo (-(G.static b.1).delta⁻¹) (G.static b.1).delta⁻¹) →
      (H.stage i.succ).Carrier :=
  fun p => (G.static b.1).inclusion ((G.static b.1).witness.collapse (G.capCentralElement c b p))

theorem capCollapseMap_continuous (b : G.ChildBoundary c) :
    Continuous (G.capCollapseMap c b) :=
  (G.static b.1).inclusion.continuous.comp
    ((G.static b.1).witness.collapse.continuous.comp (G.capCentralElement_continuous c b))

theorem capCollapse_zero_eq (b : G.ChildBoundary c) (y : Sphere 2) :
    (G.static b.1).witness.collapse (G.capCentralElement c b (G.capCentralBase c b y)) =
      (G.static b.1).witness.capChart
        ⟨(G.static b.1).witness.radial 0 • (y : ThreeSpace),
          G.radialZero_mem_closedCore c b y⟩ :=
  (G.static b.1).witness.collapse_radial _ (G.tipCoordinate_negative c b) le_rfl _

theorem capCollapseMap_base_eq_capChart (b : G.ChildBoundary c) (y : Sphere 2) :
    G.capCollapseMap c b (G.capCentralBase c b y) =
      (G.static b.1).inclusion ((G.static b.1).witness.capChart
        ⟨(G.static b.1).witness.radial 0 • (y : ThreeSpace),
          G.radialZero_mem_closedCore c b y⟩) :=
  congrArg (G.static b.1).inclusion (G.capCollapse_zero_eq c b y)

theorem capCollapseMap_base_mem_child (b : G.ChildBoundary c) (y : Sphere 2) :
    ConnectedComponents.mk (G.capCollapseMap c b (G.capCentralBase c b y)) = c := by
  rw [G.capCollapseMap_base_eq_capChart c b y]
  have hmem : (G.static b.1).witness.capChart
      ⟨(G.static b.1).witness.radial 0 • (y : ThreeSpace),
        G.radialZero_mem_closedCore c b y⟩ ∈ Set.range (G.static b.1).witness.cap := by
    rw [← (G.static b.1).witness.capChart_range]
    exact Set.mem_range_self _
  obtain ⟨t, ht⟩ := hmem
  rw [← ht]
  exact G.capPoint_mem_child c b t

theorem connectedComponents_mk_eq_of_mem_preconnected {α : Type*} [TopologicalSpace α] {s : Set α}
    (h : IsPreconnected s) {p q : α} (hp : p ∈ s) (hq : q ∈ s) :
    ConnectedComponents.mk p = ConnectedComponents.mk q :=
  ConnectedComponents.coe_eq_coe'.mpr ((h.subset_connectedComponent hq) hp)

theorem capCollapseMap_preconnected (b : G.ChildBoundary c) :
    IsPreconnected (Set.range (G.capCollapseMap c b)) := by
  have : PreconnectedSpace (Sphere 2) := sphereTwo_connectedSpace.toPreconnectedSpace
  have : PreconnectedSpace ↑(Ioo (-(G.static b.1).delta⁻¹) (G.static b.1).delta⁻¹) :=
    G.capCentralDomain_preconnectedSpace c b
  exact isPreconnected_range (G.capCollapseMap_continuous c b)

theorem collapsePoint_mem_child (b : G.ChildBoundary c)
    (x : neckCentralDomain (G.static b.1).delta) :
    ConnectedComponents.mk ((G.static b.1).inclusion ((G.static b.1).witness.collapse x) :
      (H.stage i.succ).Carrier) = c := by
  have hxmem : (G.static b.1).inclusion ((G.static b.1).witness.collapse x) ∈
      Set.range (G.capCollapseMap c b) := by
    refine ⟨(x.1.1.1, ⟨x.1.1.2, x.2.1, x.2.2⟩), ?_⟩
    have hxeq : G.capCentralElement c b (x.1.1.1, ⟨x.1.1.2, x.2.1, x.2.2⟩) = x :=
      Subtype.ext (Subtype.ext rfl)
    rw [capCollapseMap, hxeq]
  exact (connectedComponents_mk_eq_of_mem_preconnected (G.capCollapseMap_preconnected c b)
    hxmem (Set.mem_range_self (spherePoint, G.capCentralZero c b))).trans
    (G.capCollapseMap_base_mem_child c b spherePoint)

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)
  (c : ConnectedComponents (H.stage i.succ).Carrier)

def localCollapseMap (b : G.ChildBoundary c) :
    C(neckCentralDomain (G.static b.1).delta, (G.Child c).Carrier) :=
  ⟨fun x => ⟨(G.static b.1).inclusion ((G.static b.1).witness.collapse x),
      G.collapsePoint_mem_child c b x⟩,
    Continuous.subtype_mk
      ((G.static b.1).inclusion.continuous.comp (G.static b.1).witness.collapse.continuous)
      (fun x => G.collapsePoint_mem_child c b x)⟩

theorem localCollapseMap_apply (b : G.ChildBoundary c) (x : neckCentralDomain (G.static b.1).delta) :
    (G.localCollapseMap c b x).1 =
      (G.static b.1).inclusion ((G.static b.1).witness.collapse x) := rfl

def tipPoint (b : G.ChildBoundary c) : (G.Child c).Carrier :=
  ⟨(G.static b.1).inclusion ((G.static b.1).witness.tip), G.tipPoint_mem_child c b⟩

theorem tipPoint_apply (b : G.ChildBoundary c) :
    (G.tipPoint c b).1 = (G.static b.1).inclusion ((G.static b.1).witness.tip) := rfl

theorem collarMap_inter_childCore_range_of_subset_ne_zero
    (hsubset : ∀ (b : G.ChildBoundary c) (y : Sphere 2)
      (t : ↑(Icc (G.comparisonLevel c b) 0)),
      G.collarMap c b (y, t) ∈ Set.range (G.transition.childCoreIntoParent c) → (t : ℝ) = 0)
    (b : G.ChildBoundary c) :
    Set.range (G.collarMap c b) ∩ Set.range (G.transition.childCoreIntoParent c) =
      Set.range (fun y : Sphere 2 =>
        G.collarMap c b (y, ⟨0, (G.comparisonLevel_negative c b).le, le_rfl⟩)) := by
  ext p
  constructor
  · rintro ⟨hp, hcore⟩
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨y, t⟩ := x
    have ht : (t : ℝ) = 0 := hsubset b y t hcore
    have ht' : t = ⟨0, (G.comparisonLevel_negative c b).le, le_rfl⟩ := Subtype.ext ht
    refine ⟨y, ?_⟩
    rw [ht']
  · rintro ⟨y, rfl⟩
    exact ⟨Set.mem_range_self _, G.collarMap_zero_mem_childCore_range c b y⟩

theorem support_terminal_of_region (S : SmoothSphericalRegion (G.Parent c))
    (hregion : S.region = Set.range (G.transition.childCoreIntoParent c) ∪
      ⋃ b, Set.range (G.collarMap c b)) :
    ∀ x ∈ S.region, x.1 ∈ (H.event i).incoming.terminalRegularRegion := by
  intro x hx
  rw [hregion] at hx
  rcases hx with hx | hx
  · obtain ⟨y, rfl⟩ := hx
    exact G.childCoreIntoParent_terminal c y
  · obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx
    obtain ⟨w, rfl⟩ := hb
    exact G.collarMap_terminal c b w

theorem rfs_comparison_support_of_region_data
    [SimplyConnectedSpace (G.Parent c).Carrier]
    (S : SmoothSphericalRegion (G.Parent c))
    (hregion : S.region = Set.range (G.transition.childCoreIntoParent c) ∪
      ⋃ b, Set.range (G.collarMap c b))
    (hlabel : G.ChildBoundary c ≃ S.Boundary)
    (hboundary : ∀ b : G.ChildBoundary c,
      (Subtype.val : S.region → (G.Parent c).Carrier) '' Set.range (S.sphere (hlabel b)) =
        Set.range (fun y : Sphere 2 => G.collarMap c b
          (y, ⟨G.comparisonLevel c b, le_rfl, (G.comparisonLevel_negative c b).le⟩))) :
    Nonempty (G.ComparisonSupport c) :=
  ⟨{ level := G.comparisonLevel c
     level_lower := G.comparisonLevel_lower c
     level_below_tip := G.comparisonLevel_below_tip c
     level_negative := G.comparisonLevel_negative c
     collarParameter := G.collarParameter c
     collarParameter_eq := G.collarParameter_apply c
     collar := G.collarMap c
     collar_eq := G.collarMap_apply c
     collar_core_intersection := G.collarMap_inter_childCore_range_of_subset_ne_zero c (by
       intro b y t ht
       by_contra hne
       obtain ⟨z, hz⟩ := ht
       have hzval : (z.1.1 : (H.stage i.castSucc).Carrier) =
           ((G.static b.1).neck.chart (G.collarParameter c b (y, t)).1).1 := by
         have h1 : (G.transition.childCoreIntoParent c z).1 = (G.collarMap c b (y, t)).1 :=
           congrArg Subtype.val hz
         exact h1.trans (G.collarMap_apply c b (y, t))
       have hneg : (G.collarParameter c b (y, t)).1.1.2 < 0 := by
         rw [G.collarParameter_apply c b (y, t)]
         exact lt_of_le_of_ne t.2.2 hne
       exact G.staticNeckChart_ne_childCore_of_coordinate_negative b.1 c b.2
         (G.collarParameter c b (y, t)).1 hneg z hzval.symm)
     collar_disjoint := G.collarMap_pairwise_disjoint c
     support := S
     support_eq := hregion
     support_terminal := G.support_terminal_of_region c S hregion
     boundaryLabel := hlabel
     boundary_eq := hboundary
     exterior := Classical.choice (rfs_exterior_branches (G.Parent c) S)
     localCollapse := G.localCollapseMap c
     localCollapse_eq := fun _ _ => rfl
     tip := G.tipPoint c
     tip_eq := fun _ => rfl }⟩

theorem rfs_comparison_support
    [SimplyConnectedSpace (G.Parent c).Carrier] : Nonempty (G.ComparisonSupport c) := by
  obtain ⟨S, hlabel, hregion, hboundary⟩ := G.exists_smoothSphericalRegion_supportRegion c
  exact rfs_comparison_support_of_region_data G c S hregion hlabel hboundary

namespace ComparisonSupport

variable {G c} (K : G.ComparisonSupport c)


def IsWholeParentMap (f : C((G.Parent c).Carrier, (G.Child c).Carrier)) : Prop :=
  (∀ x : G.transition.ChildCore c,
    f (G.transition.childCoreIntoParent c x) = G.transition.childCoreInclusion c x) ∧
  (∀ b x, f (K.collar b x) = K.localCollapse b (K.collarParameter b x)) ∧
  (∀ b x, x ∈ (K.exterior.exterior (K.boundaryLabel b)).region → f x = K.tip b)

def childCoreIntoParentFun : G.transition.ChildCore c → (G.Parent c).Carrier :=
  ⇑(G.transition.childCoreIntoParent c)

noncomputable def childCoreInclusionCoe : G.transition.ChildCore c → (G.Child c).Carrier :=
  ⇑(G.transition.childCoreInclusion c)

theorem childCoreIntoParent_isEmbedding :
    Topology.IsEmbedding (G.transition.childCoreIntoParent c) := by
  have hcomp : Topology.IsEmbedding (fun x : G.transition.ChildCore c =>
      (x.1.1 : (H.stage i.castSucc).Carrier)) :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have hcomp' : Topology.IsEmbedding (Subtype.val ∘ ⇑(G.transition.childCoreIntoParent c)) :=
    hcomp
  exact (Topology.IsEmbedding.of_comp_iff
    (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding
      (Subtype.val : (G.Parent c).Carrier → (H.stage i.castSucc).Carrier))).mp hcomp'

theorem collar_injective (b : G.ChildBoundary c) : Function.Injective (K.collar b) := by
  intro x y hxy
  have h1 : ((G.static b.1).neck.chart (K.collarParameter b x).1).1 =
      ((G.static b.1).neck.chart (K.collarParameter b y).1).1 := by
    rw [← K.collar_eq b x, ← K.collar_eq b y]
    exact congrArg (fun z : (G.Parent c).Carrier => (z.1 : (H.stage i.castSucc).Carrier)) hxy
  have h2 : (G.static b.1).neck.chart (K.collarParameter b x).1 =
      (G.static b.1).neck.chart (K.collarParameter b y).1 := Subtype.ext h1
  have h3 : (K.collarParameter b x).1 = (K.collarParameter b y).1 :=
    ((G.static b.1).neck.chart_smooth).isEmbedding.injective h2
  have h4 : K.collarParameter b x = K.collarParameter b y := Subtype.ext h3
  have h7 : (K.collarParameter b x).1.1 = (K.collarParameter b y).1.1 :=
    congrArg (fun z : ↑(neckCentralDomain (G.static b.1).delta) => z.1.1) h4
  rw [K.collarParameter_eq b x, K.collarParameter_eq b y] at h7
  obtain ⟨hx1, hx2⟩ := Prod.ext_iff.mp h7
  exact Prod.ext hx1 (Subtype.ext hx2)

theorem collar_isClosedEmbedding (b : G.ChildBoundary c) :
    Topology.IsClosedEmbedding (K.collar b) :=
  Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (K.collar b).continuous (K.collar_injective b)
    (fun _s hs => (hs.isCompact.image (K.collar b).continuous).isClosed)

theorem collarParameter_continuous (b : G.ChildBoundary c) :
    Continuous (K.collarParameter b) := by
  have h2 : Continuous (fun x : Sphere 2 × ↑(Icc (K.level b) 0) =>
      (K.collarParameter b x).1.1) := by
    have heq : (fun x : Sphere 2 × ↑(Icc (K.level b) 0) =>
        (K.collarParameter b x).1.1) =
        fun x => (x.1, ((x.2 : ↑(Icc (K.level b) 0)) : ℝ)) := by
      funext x
      exact K.collarParameter_eq b x
    rw [heq]
    exact continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  exact Continuous.subtype_mk (Continuous.subtype_mk h2 (fun x => (K.collarParameter b x).1.2))
    (fun x => (K.collarParameter b x).2)

theorem exterior_exists (x : (G.Parent c).Carrier) (hx : x ∉ K.support.region) :
    ∃ b : G.ChildBoundary c, x ∈ (K.exterior.exterior (K.boundaryLabel b)).region := by
  have hx' : x ∈ K.support.region ∪ ⋃ e, (K.exterior.exterior e).region := by
    rw [K.exterior.cover]
    trivial
  rcases hx' with hR | hU
  · exact absurd hR hx
  · obtain ⟨e, he⟩ := Set.mem_iUnion.mp hU
    refine ⟨K.boundaryLabel.symm e, ?_⟩
    rw [Equiv.apply_symm_apply]
    exact he

theorem localCollapse_level_zero_eq_childCoreInclusion
    (b : G.ChildBoundary c) (y : Sphere 2) (y' : G.transition.ChildCore c)
    (hy' : G.transition.childCoreIntoParent c y' =
      K.collar b (y, ⟨0, (K.level_negative b).le, le_rfl⟩)) :
    K.localCollapse b (K.collarParameter b (y, ⟨0, (K.level_negative b).le, le_rfl⟩)) =
      G.transition.childCoreInclusion c y' := by
  set x0 : Sphere 2 × ↑(Icc (K.level b) 0) := (y, ⟨0, (K.level_negative b).le, le_rfl⟩) with hx0
  set p : ↑(neckCentralDomain (G.static b.1).delta) := K.collarParameter b x0 with hp
  have hp1 : p.1.1 = (y, (0 : ℝ)) := by
    rw [hp, K.collarParameter_eq b x0]
  have hp2 : p.1.1.2 = (0 : ℝ) := congrArg Prod.snd hp1
  have hz0 : 0 ≤ p.1.1.2 := by rw [hp2]
  set zz : neckRetainedCollar (G.static b.1).delta := ⟨p.1.1, hz0, p.2.2⟩ with hzz
  have hcollapse : (G.static b.1).witness.collapse p =
      (G.static b.1).witness.retained zz := by
    rw [hzz]
    exact (G.static b.1).witness.collapse_retained p hz0
  have hlc : (K.localCollapse b p).1 =
      (G.static b.1).inclusion ((G.static b.1).witness.retained zz) := by
    rw [K.localCollapse_eq b p, hcollapse]
  have hpres : (H.event i).transition.trace.presentation
      ((H.event i).transition.trace.capping.coreInclusion ((G.static b.1).retainedPoint zz).1)
      = Sum.inl ((K.localCollapse b p).1) := by
    rw [hlc]
    exact (G.static b.1).retained_eq zz
  have hpt : ((G.static b.1).retainedPoint zz).1.1 = (K.collar b x0).1 := by
    rw [(G.static b.1).retained_point_eq zz p.1.2, K.collar_eq b x0]
  have hy1 : y'.1.1 = (K.collar b x0).1 :=
    congrArg (fun z : (G.Parent c).Carrier => (z.1 : (H.stage i.castSucc).Carrier)) hy'
  have hcore : ((G.static b.1).retainedPoint zz).1 = y'.1 :=
    Subtype.ext (hpt.trans hy1.symm)
  have hpres' : (H.event i).transition.trace.presentation
      ((H.event i).transition.trace.capping.coreInclusion y'.1)
      = Sum.inl ((K.localCollapse b p).1) := by
    rw [← hcore]
    exact hpres
  have hcc := G.transition.childCoreInclusionFun_eq c y'
  have hinl : Sum.inl ((K.localCollapse b p).1) =
      Sum.inl ((G.transition.childCoreInclusionFun c y').1) := hpres'.symm.trans hcc
  exact Subtype.ext (Sum.inl.inj hinl)

theorem localCollapse_level_eq_tip (b : G.ChildBoundary c) (y : Sphere 2) :
    K.localCollapse b (K.collarParameter b
      (y, ⟨K.level b, le_rfl, (K.level_negative b).le⟩)) = K.tip b := by
  have hlt : (K.collarParameter b
      (y, ⟨K.level b, le_rfl, (K.level_negative b).le⟩)).1.1.2 = K.level b := by
    rw [K.collarParameter_eq b _]
  have hc : (G.static b.1).witness.collapse
      (K.collarParameter b (y, ⟨K.level b, le_rfl, (K.level_negative b).le⟩))
      = (G.static b.1).witness.tip :=
    (G.static b.1).witness.collapse_tip _
      (by
        rw [hlt]
        exact (K.level_below_tip b).le)
  apply Subtype.ext
  rw [K.localCollapse_eq b _, K.tip_eq b, hc]

theorem childCoreIntoParentFun_injective :
    Function.Injective (childCoreIntoParentFun (G := G) (c := c)) :=
  fun _ _ h => (childCoreIntoParent_isEmbedding (G := G) (c := c)).injective h

theorem exists_collarValue (x : (G.Parent c).Carrier)
    (h : ∃ (b : G.ChildBoundary c) (w : Sphere 2 × ↑(Icc (K.level b) 0)),
      K.collar b w = x) :
    ∃ v : (G.Child c).Carrier, ∀ (b : G.ChildBoundary c)
      (w : Sphere 2 × ↑(Icc (K.level b) 0)),
      K.collar b w = x → v = K.localCollapse b (K.collarParameter b w) := by
  obtain ⟨b₀, w₀, hw₀⟩ := h
  refine ⟨K.localCollapse b₀ (K.collarParameter b₀ w₀), fun b w hw => ?_⟩
  have hb : b₀ = b := by
    by_contra hne
    exact (Set.disjoint_left.mp (K.collar_disjoint hne)) ⟨_, hw₀⟩ ⟨_, hw⟩
  subst hb
  have hw' : w₀ = w := K.collar_injective _ (hw₀.trans hw.symm)
  subst hw'
  rfl

noncomputable def collarChoiceValue (x : (G.Parent c).Carrier)
    (h : ∃ (b : G.ChildBoundary c) (w : Sphere 2 × ↑(Icc (K.level b) 0)),
      K.collar b w = x) : (G.Child c).Carrier :=
  Classical.choose (K.exists_collarValue x h)

theorem collarChoiceValue_eq {x : (G.Parent c).Carrier}
    {h : ∃ (b : G.ChildBoundary c) (w : Sphere 2 × ↑(Icc (K.level b) 0)),
      K.collar b w = x} {b : G.ChildBoundary c}
    {w : Sphere 2 × ↑(Icc (K.level b) 0)} (hw : K.collar b w = x) :
    K.collarChoiceValue x h = K.localCollapse b (K.collarParameter b w) :=
  Classical.choose_spec (K.exists_collarValue x h) b w hw

noncomputable def supportFun (d : (G.Child c).Carrier) (x : (G.Parent c).Carrier) :
    (G.Child c).Carrier := by
  classical
  exact if h : ∃ y : G.transition.ChildCore c, childCoreIntoParentFun y = x then
    childCoreInclusionCoe (Classical.choose h)
  else if h' : ∃ (b : G.ChildBoundary c) (w : Sphere 2 × ↑(Icc (K.level b) 0)),
      K.collar b w = x then
    K.collarChoiceValue x h'
  else d

theorem supportFun_core (d : (G.Child c).Carrier) (y : G.transition.ChildCore c) :
    K.supportFun d (childCoreIntoParentFun y) = childCoreInclusionCoe y := by
  have h : ∃ y' : G.transition.ChildCore c,
      childCoreIntoParentFun y' = childCoreIntoParentFun y := ⟨y, rfl⟩
  rw [supportFun, dite_eq_left h]
  exact congrArg childCoreInclusionCoe
    (childCoreIntoParentFun_injective (G := G) (c := c) (Classical.choose_spec h))

theorem supportFun_collar (d : (G.Child c).Carrier) (b : G.ChildBoundary c)
    (w : Sphere 2 × ↑(Icc (K.level b) 0)) :
    K.supportFun d (K.collar b w) = K.localCollapse b (K.collarParameter b w) := by
  by_cases h : ∃ y : G.transition.ChildCore c, childCoreIntoParentFun y = K.collar b w
  · rw [supportFun, dite_eq_left h]
    have hmem : K.collar b w ∈ Set.range (K.collar b) ∩
        Set.range (G.transition.childCoreIntoParent c) :=
      ⟨Set.mem_range_self w, ⟨Classical.choose h, Classical.choose_spec h⟩⟩
    rw [K.collar_core_intersection b] at hmem
    obtain ⟨y', hy'⟩ := Set.mem_range.mp hmem
    have hw : w = (y', ⟨0, (K.level_negative b).le, le_rfl⟩) :=
      (K.collar_injective b hy').symm
    have hpp : K.collarParameter b w =
        K.collarParameter b (y', ⟨0, (K.level_negative b).le, le_rfl⟩) := by
      apply Subtype.ext
      apply Subtype.ext
      rw [K.collarParameter_eq b w,
        K.collarParameter_eq b (y', ⟨0, (K.level_negative b).le, le_rfl⟩), hw]
    rw [hpp]
    refine (K.localCollapse_level_zero_eq_childCoreInclusion b y' (Classical.choose h) ?_).symm
    exact (Classical.choose_spec h).trans (congrArg (K.collar b) hw)
  · have h' : ∃ (b' : G.ChildBoundary c) (w' : Sphere 2 × ↑(Icc (K.level b') 0)),
        K.collar b' w' = K.collar b w := ⟨b, w, rfl⟩
    rw [supportFun, dite_eq_right h, dite_eq_left h']
    exact K.collarChoiceValue_eq rfl

theorem childCoreIntoParentFun_continuous :
    Continuous (childCoreIntoParentFun (G := G) (c := c)) :=
  (G.transition.childCoreIntoParent c).continuous

theorem isClosed_range_childCoreIntoParentFun :
    IsClosed (Set.range (childCoreIntoParentFun (G := G) (c := c))) := by
  have hcl : IsClosed {z : (H.event i).transition.trace.tubes.core |
      ConnectedComponents.mk z = G.transition.childCoreComponent c} := by
    obtain ⟨z₀, hz₀⟩ := ConnectedComponents.surjective_coe (G.transition.childCoreComponent c)
    have hset : {z : (H.event i).transition.trace.tubes.core |
        ConnectedComponents.mk z = G.transition.childCoreComponent c} = connectedComponent z₀ := by
      ext z
      rw [← ConnectedComponents.coe_eq_coe', hz₀]
      exact Iff.rfl
    rw [hset]
    exact isClosed_connectedComponent
  have hcompact : IsCompact {z : (H.event i).transition.trace.tubes.core |
      ConnectedComponents.mk z = G.transition.childCoreComponent c} :=
    @IsClosed.isCompact _ _ _ G.transition.core_compact hcl
  have hsub : CompactSpace (G.transition.ChildCore c) := isCompact_iff_compactSpace.mp hcompact
  exact (@isCompact_range _ _ _ _ hsub _
    (childCoreIntoParentFun_continuous (G := G) (c := c))).isClosed

theorem continuousOn_supportFun_range_core (d : (G.Child c).Carrier) :
    ContinuousOn (K.supportFun d) (Set.range (childCoreIntoParentFun (G := G) (c := c))) := by
  have hind : Topology.IsInducing (childCoreIntoParentFun (G := G) (c := c)) :=
    (childCoreIntoParent_isEmbedding (G := G) (c := c)).isInducing
  rw [← Set.image_univ, hind.continuousOn_image_iff, continuousOn_univ]
  exact (G.transition.childCoreInclusion c).continuous.congr
    fun y => (K.supportFun_core d y).symm

theorem continuousOn_supportFun_range_collar (d : (G.Child c).Carrier) (b : G.ChildBoundary c) :
    ContinuousOn (K.supportFun d) (Set.range (K.collar b)) := by
  have hind : Topology.IsInducing (K.collar b) :=
    (K.collar_isClosedEmbedding b).isEmbedding.isInducing
  rw [← Set.image_univ, hind.continuousOn_image_iff, continuousOn_univ]
  exact ((K.localCollapse b).continuous.comp (K.collarParameter_continuous b)).congr
    fun w => (K.supportFun_collar d b w).symm

theorem continuousOn_supportFun_region (d : (G.Child c).Carrier) :
    ContinuousOn (K.supportFun d) K.support.region := by
  classical
  let piece : Option (G.ChildBoundary c) → Set (G.Parent c).Carrier := fun o =>
    match o with
    | none => Set.range (childCoreIntoParentFun (G := G) (c := c))
    | some b => Set.range (K.collar b)
  have hcover : ⋃ o, piece o = K.support.region := by
    rw [Set.iUnion_option piece]
    simp only [piece, K.support_eq]
    rfl
  rw [← hcover]
  refine (locallyFinite_of_finite piece).continuousOn_iUnion ?_ ?_
  · intro o
    cases o with
    | none => exact isClosed_range_childCoreIntoParentFun (G := G) (c := c)
    | some b => exact (K.collar_isClosedEmbedding b).isClosed_range
  · intro o
    cases o with
    | none => exact K.continuousOn_supportFun_range_core d
    | some b => exact K.continuousOn_supportFun_range_collar d b

noncomputable def wholeParentMapFun (d : (G.Child c).Carrier) (x : (G.Parent c).Carrier) :
    (G.Child c).Carrier := by
  classical
  exact if hx : x ∈ K.support.region then K.supportFun d x
    else K.tip (Classical.choose (K.exterior_exists x hx))

theorem wholeParentMapFun_of_mem (d : (G.Child c).Carrier) {x : (G.Parent c).Carrier}
    (hx : x ∈ K.support.region) :
    K.wholeParentMapFun d x = K.supportFun d x := by
  rw [wholeParentMapFun, dite_eq_left hx]

theorem wholeParentMapFun_of_notMem (d : (G.Child c).Carrier) {x : (G.Parent c).Carrier}
    (hx : x ∉ K.support.region) :
    K.wholeParentMapFun d x = K.tip (Classical.choose (K.exterior_exists x hx)) := by
  rw [wholeParentMapFun, dite_eq_right hx]

theorem wholeParentMapFun_continuousOn_region (d : (G.Child c).Carrier) :
    ContinuousOn (K.wholeParentMapFun d) K.support.region :=
  (K.continuousOn_supportFun_region d).congr fun _ hx => K.wholeParentMapFun_of_mem d hx

theorem wholeParentMapFun_eq_tip_of_mem_exterior (d : (G.Child c).Carrier)
    {e : K.support.Boundary} {x : (G.Parent c).Carrier}
    (hx : x ∈ (K.exterior.exterior e).region) :
    K.wholeParentMapFun d x = K.tip (K.boundaryLabel.symm e) := by
  by_cases hR : x ∈ K.support.region
  · have hxint : x ∈ (Subtype.val : K.support.region → (G.Parent c).Carrier) ''
        Set.range (K.support.sphere e) := by
      rw [← K.exterior.intersection e]
      exact ⟨hx, hR⟩
    have hx' : x ∈ (Subtype.val : K.support.region → (G.Parent c).Carrier) ''
        Set.range (K.support.sphere (K.boundaryLabel (K.boundaryLabel.symm e))) := by
      rw [Equiv.apply_symm_apply]
      exact hxint
    rw [K.boundary_eq (K.boundaryLabel.symm e)] at hx'
    obtain ⟨y', hy'⟩ := hx'
    rw [K.wholeParentMapFun_of_mem d hR, ← hy',
      K.supportFun_collar d (K.boundaryLabel.symm e)]
    exact K.localCollapse_level_eq_tip (K.boundaryLabel.symm e) y'
  · have heq : K.boundaryLabel (Classical.choose (K.exterior_exists x hR)) = e := by
      by_contra hne
      exact (Set.disjoint_left.mp (K.exterior.disjoint hne))
        (Classical.choose_spec (K.exterior_exists x hR)) hx
    have hb : Classical.choose (K.exterior_exists x hR) = K.boundaryLabel.symm e :=
      K.boundaryLabel.injective (heq.trans (Equiv.apply_symm_apply K.boundaryLabel e).symm)
    rw [K.wholeParentMapFun_of_notMem d hR, hb]

theorem wholeParentMapFun_continuousOn_exterior (d : (G.Child c).Carrier)
    (e : K.support.Boundary) :
    ContinuousOn (K.wholeParentMapFun d) (K.exterior.exterior e).region :=
  continuousOn_const.congr fun _ hx => K.wholeParentMapFun_eq_tip_of_mem_exterior d hx

theorem wholeParentMapFun_continuous (d : (G.Child c).Carrier) :
    Continuous (K.wholeParentMapFun d) := by
  classical
  let finBoundary : Fintype K.support.Boundary := K.support.finiteBoundary
  let piece : Option K.support.Boundary → Set (G.Parent c).Carrier := fun o =>
    match o with
    | none => K.support.region
    | some e => (K.exterior.exterior e).region
  refine (locallyFinite_of_finite piece).continuous ?_ ?_ ?_
  · rw [Set.iUnion_option piece]
    simp only [piece]
    exact K.exterior.cover
  · intro o
    cases o with
    | none => exact K.support.compact.isClosed
    | some e => exact (K.exterior.exterior e).compact.isClosed
  · intro o
    cases o with
    | none => exact K.wholeParentMapFun_continuousOn_region d
    | some e => exact K.wholeParentMapFun_continuousOn_exterior d e

noncomputable def wholeParentMap (d : (G.Child c).Carrier) :
    C((G.Parent c).Carrier, (G.Child c).Carrier) :=
  ⟨K.wholeParentMapFun d, K.wholeParentMapFun_continuous d⟩

@[simp] theorem wholeParentMap_apply (d : (G.Child c).Carrier) (x : (G.Parent c).Carrier) :
    K.wholeParentMap d x = K.wholeParentMapFun d x := rfl

theorem wholeParentMap_of_mem (d : (G.Child c).Carrier) {x : (G.Parent c).Carrier}
    (hx : x ∈ K.support.region) :
    K.wholeParentMap d x = K.supportFun d x := by
  rw [wholeParentMap_apply, K.wholeParentMapFun_of_mem d hx]

theorem wholeParentMap_isWholeParentMap (d : (G.Child c).Carrier) :
    K.IsWholeParentMap (K.wholeParentMap d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    refine (K.wholeParentMap_of_mem d ?_).trans (K.supportFun_core d y)
    rw [K.support_eq]
    exact Or.inl ⟨y, rfl⟩
  · intro b w
    refine (K.wholeParentMap_of_mem d ?_).trans (K.supportFun_collar d b w)
    rw [K.support_eq]
    exact Or.inr (Set.mem_iUnion.mpr ⟨b, Set.mem_range_self w⟩)
  · intro b x hx
    rw [K.wholeParentMap_apply, K.wholeParentMapFun_eq_tip_of_mem_exterior d hx,
      Equiv.symm_apply_apply]

theorem exists_unique_wholeParentMap :
    ∃! f : C((G.Parent c).Carrier, (G.Child c).Carrier), K.IsWholeParentMap f := by
  classical
  obtain ⟨q₀, hq₀⟩ := ConnectedComponents.surjective_coe c
  let d : (G.Child c).Carrier := ⟨q₀, hq₀⟩
  refine ⟨K.wholeParentMap d, K.wholeParentMap_isWholeParentMap d, ?_⟩
  · intro g hg
    apply ContinuousMap.ext
    intro x
    rw [K.wholeParentMap_apply]
    have hx' : x ∈ K.support.region ∪ ⋃ e, (K.exterior.exterior e).region := by
      rw [K.exterior.cover]
      trivial
    rcases hx' with hR | hU
    · have hmem : x ∈ Set.range (G.transition.childCoreIntoParent c) ∪
          ⋃ b, Set.range (K.collar b) := by
        rw [← K.support_eq]
        exact hR
      rcases hmem with hc | hcoll
      · obtain ⟨y, hy⟩ := Set.mem_range.mp hc
        have hxR : G.transition.childCoreIntoParent c y ∈ K.support.region := by
          rw [K.support_eq]
          exact Or.inl ⟨y, rfl⟩
        have hwv : K.wholeParentMapFun d (G.transition.childCoreIntoParent c y) =
            childCoreInclusionCoe y :=
          (K.wholeParentMapFun_of_mem d hxR).trans (K.supportFun_core d y)
        rw [← hy]
        exact (hg.1 y).trans hwv.symm
      · obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hcoll
        obtain ⟨w, hw⟩ := Set.mem_range.mp hb
        have hxR : K.collar b w ∈ K.support.region := by
          rw [K.support_eq]
          exact Or.inr (Set.mem_iUnion.mpr ⟨b, Set.mem_range_self w⟩)
        have hwv : K.wholeParentMapFun d (K.collar b w) =
            K.localCollapse b (K.collarParameter b w) :=
          (K.wholeParentMapFun_of_mem d hxR).trans (K.supportFun_collar d b w)
        rw [← hw]
        exact (hg.2.1 b w).trans hwv.symm
    · obtain ⟨e, he⟩ := Set.mem_iUnion.mp hU
      have hge : g x = K.tip (K.boundaryLabel.symm e) := by
        refine hg.2.2 (K.boundaryLabel.symm e) x ?_
        rwa [Equiv.apply_symm_apply]
      rw [hge, K.wholeParentMapFun_eq_tip_of_mem_exterior d he]

def canonicalWholeParentMap : C((G.Parent c).Carrier, (G.Child c).Carrier) :=
  Classical.choose K.exists_unique_wholeParentMap

theorem wholeParentMap_spec : K.IsWholeParentMap K.canonicalWholeParentMap :=
  (Classical.choose_spec K.exists_unique_wholeParentMap).1

theorem rfs_whole_parent_map_eq_wholeParentMap (d : (G.Child c).Carrier) :
    K.canonicalWholeParentMap = K.wholeParentMap d :=
  ((Classical.choose_spec K.exists_unique_wholeParentMap).2 _
    (K.wholeParentMap_isWholeParentMap d)).symm

theorem rfs_whole_parent_map_childCore (x : G.transition.ChildCore c) :
    K.canonicalWholeParentMap (G.transition.childCoreIntoParent c x) =
      G.transition.childCoreInclusion c x :=
  K.wholeParentMap_spec.1 x

theorem rfs_whole_parent_map_collar (b : G.ChildBoundary c)
    (w : Sphere 2 × ↑(Icc (K.level b) 0)) :
    K.canonicalWholeParentMap (K.collar b w) =
      K.localCollapse b (K.collarParameter b w) :=
  K.wholeParentMap_spec.2.1 b w

theorem rfs_whole_parent_map_eq_tip_of_mem_exterior (b : G.ChildBoundary c)
    {x : (G.Parent c).Carrier}
    (hx : x ∈ (K.exterior.exterior (K.boundaryLabel b)).region) :
    K.canonicalWholeParentMap x = K.tip b :=
  K.wholeParentMap_spec.2.2 b x hx

theorem rfs_whole_parent_map_locallyConstant_of_notMem {x : (G.Parent c).Carrier}
    (hx : x ∉ K.support.region) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, K.canonicalWholeParentMap y = K.canonicalWholeParentMap x := by
  classical
  let : Fintype K.support.Boundary := K.support.finiteBoundary
  obtain ⟨b₀, hb₀⟩ := K.exterior_exists x hx
  have hxS : x ∈ (K.exterior.exterior (K.boundaryLabel b₀)).region := hb₀
  have hclosed : IsClosed (K.support.region ∪
      ⋃ e : {e' : K.support.Boundary // e' ≠ K.boundaryLabel b₀},
        (K.exterior.exterior e.1).region) :=
    K.support.compact.isClosed.union
      (isClosed_iUnion_of_finite fun e : {e' : K.support.Boundary // e' ≠ K.boundaryLabel b₀} =>
        (K.exterior.exterior e.1).compact.isClosed)
  have hxU : x ∈ (K.support.region ∪
      ⋃ e : {e' : K.support.Boundary // e' ≠ K.boundaryLabel b₀},
        (K.exterior.exterior e.1).region)ᶜ := by
    intro hmem
    rcases hmem with hR | hU
    · exact hx hR
    · obtain ⟨e, he⟩ := Set.mem_iUnion.mp hU
      exact (Set.disjoint_left.mp (K.exterior.disjoint (Ne.symm e.2))) hxS he
  refine ⟨_, hclosed.isOpen_compl.mem_nhds hxU, ?_⟩
  intro y hy
  have hyS : y ∈ (K.exterior.exterior (K.boundaryLabel b₀)).region := by
    have hcover : y ∈ K.support.region ∪ ⋃ e, (K.exterior.exterior e).region := by
      rw [K.exterior.cover]
      trivial
    rcases hcover with hR | hU
    · exact absurd hR (fun h => hy (Or.inl h))
    · obtain ⟨e, he⟩ := Set.mem_iUnion.mp hU
      by_cases hee : e = K.boundaryLabel b₀
      · rwa [hee] at he
      · exact absurd (Set.mem_iUnion.mpr ⟨⟨e, hee⟩, he⟩) (fun h => hy (Or.inr h))
  rw [K.rfs_whole_parent_map_eq_tip_of_mem_exterior b₀ hxS,
    K.rfs_whole_parent_map_eq_tip_of_mem_exterior b₀ hyS]

theorem rfs_whole_parent_map_curveLength_eq_zero_of_mapsTo_compl
    {γ : ℝ → (G.Parent c).Carrier} {a b : ℝ}
    (hγ : ContinuousOn γ (Icc a b))
    (hmap : ∀ t ∈ Icc a b, γ t ∉ K.support.region) :
    riemannianCurveLength (H.event i).outputMetric
      (fun t => (K.canonicalWholeParentMap (γ t)).1) a b = 0 := by
  by_cases hab : a ≤ b
  · refine riemannianCurveLength_eq_zero_of_apply_eq_const _ _
      (q := (K.canonicalWholeParentMap (γ a)).1) ?_
    let γ' : Icc a b → (G.Parent c).Carrier := fun t => γ t
    have hcont : Continuous γ' := hγ.domRestrict
    have hlc : IsLocallyConstant (fun t : Icc a b => K.canonicalWholeParentMap (γ' t)) := by
      rw [IsLocallyConstant.iff_exists_open]
      intro t
      have ht : γ t ∉ K.support.region := hmap t t.2
      obtain ⟨U, hU, hfU⟩ := K.rfs_whole_parent_map_locallyConstant_of_notMem ht
      obtain ⟨V, hVU, hVo, htV⟩ := mem_nhds_iff.mp hU
      exact ⟨γ' ⁻¹' V, hcont.isOpen_preimage V hVo, htV,
        fun s hs => hfU (γ' s) (hVU hs)⟩
    have hpre : PreconnectedSpace (Icc a b) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    have hconst := congrFun (@IsLocallyConstant.eq_const (Icc a b)
      ((G.Child c).Carrier) inferInstance hpre
      (fun t : Icc a b => K.canonicalWholeParentMap (γ' t)) hlc ⟨a, left_mem_Icc.mpr hab⟩)
    intro t ht
    exact congrArg Subtype.val (hconst ⟨t, ht⟩)
  · exact riemannianCurveLength_eq_zero_of_apply_eq_const _ _
      (q := (K.canonicalWholeParentMap (γ a)).1)
      (fun t ht => absurd (ht.1.trans ht.2) hab)

theorem rfs_whole_parent_map_surjective_of_cover
    (hcov : Set.range (G.transition.childCoreInclusion c) ∪
      (⋃ b : G.ChildBoundary c, Set.range (fun w : Sphere 2 × ↑(Icc (K.level b) 0) =>
        K.localCollapse b (K.collarParameter b w))) = univ) :
    Function.Surjective K.canonicalWholeParentMap := by
  intro v
  have hv : v ∈ Set.range (G.transition.childCoreInclusion c) ∪
      (⋃ b : G.ChildBoundary c, Set.range (fun w : Sphere 2 × ↑(Icc (K.level b) 0) =>
        K.localCollapse b (K.collarParameter b w))) := by
    rw [hcov]
    trivial
  rcases hv with hcore | hcollar
  · obtain ⟨y, rfl⟩ := hcore
    exact ⟨G.transition.childCoreIntoParent c y, K.rfs_whole_parent_map_childCore y⟩
  · obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hcollar
    obtain ⟨w, rfl⟩ := hb
    exact ⟨K.collar b w, K.rfs_whole_parent_map_collar b w⟩

def LocalTerminalLengthControl (f : C((G.Parent c).Carrier, (G.Child c).Carrier)) : Prop :=
  ∀ x ∈ K.support.region, ∃ U ∈ 𝓝 x,
    (∀ y ∈ U, y.1 ∈ (H.event i).incoming.terminalRegularRegion) ∧
    (∀ y ∈ U, ∀ z ∈ U,
      ∀ hy : y.1 ∈ (H.event i).incoming.terminalRegularRegion,
      ∀ hz : z.1 ∈ (H.event i).incoming.terminalRegularRegion,
        riemannianEDistOf (H.event i).outputMetric (f y).1 (f z).1 ≤
          riemannianEDistOf (H.event i).terminal.metric ⟨y.1, hy⟩ ⟨z.1, hz⟩) ∧
    (∀ (γ : ℝ → (H.event i).incoming.terminalRegularOpen)
      (hparent : ∀ t, ConnectedComponents.mk (γ t).1 = G.transition.childParent c)
      (a b : ℝ), a ≤ b → ContinuousOn γ (Icc a b) →
      (∀ t ∈ Icc a b, (⟨(γ t).1, hparent t⟩ : (G.Parent c).Carrier) ∈ U) →
      riemannianCurveLength (H.event i).terminal.metric γ a b ≠ ⊤ →
      riemannianCurveLength (H.event i).outputMetric
        (fun t => (f ⟨(γ t).1, hparent t⟩).1) a b ≤
          riemannianCurveLength (H.event i).terminal.metric γ a b)

theorem rfs_whole_parent_map_localTerminalLengthControl_of_lipschitz
    (hf : ∀ (y z : (G.Parent c).Carrier),
      ∀ hy : y.1 ∈ (H.event i).incoming.terminalRegularRegion,
      ∀ hz : z.1 ∈ (H.event i).incoming.terminalRegularRegion,
      riemannianEDistOf (H.event i).outputMetric (K.canonicalWholeParentMap y).1
        (K.canonicalWholeParentMap z).1 ≤
      riemannianEDistOf (H.event i).terminal.metric ⟨y.1, hy⟩ ⟨z.1, hz⟩) :
    K.LocalTerminalLengthControl K.canonicalWholeParentMap := by
  intro x hx
  refine ⟨{y : (G.Parent c).Carrier | y.1 ∈ (H.event i).incoming.terminalRegularRegion},
    ((H.event i).incoming.terminalRegularRegion_isOpen.preimage continuous_subtype_val).mem_nhds
      (K.support_terminal x hx),
    fun _ hy => hy, fun y _ z _ hy hz => hf y z hy hz, ?_⟩
  intro γ hparent a b hab hγ hU hlen
  unfold riemannianCurveLength
  refine iSup_le fun p => ?_
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (le_iSup (fun q : ℕ ×
    {u : ℕ → ℝ // Monotone u ∧ ∀ j, u j ∈ Icc a b} =>
      ∑ j ∈ Finset.range q.1, riemannianEDistOf (H.event i).terminal.metric
        (γ (q.2.1 (j + 1))) (γ (q.2.1 j))) p)
  exact hf ⟨(γ (p.2.1 (k + 1))).1, hparent (p.2.1 (k + 1))⟩
    ⟨(γ (p.2.1 k)).1, hparent (p.2.1 k)⟩ (γ (p.2.1 (k + 1))).2 (γ (p.2.1 k)).2

theorem rfs_collapse_degree_of_local_inputs
    (hlip : ∀ (y z : (G.Parent c).Carrier),
      ∀ hy : y.1 ∈ (H.event i).incoming.terminalRegularRegion,
      ∀ hz : z.1 ∈ (H.event i).incoming.terminalRegularRegion,
      riemannianEDistOf (H.event i).outputMetric (K.canonicalWholeParentMap y).1
        (K.canonicalWholeParentMap z).1 ≤
      riemannianEDistOf (H.event i).terminal.metric ⟨y.1, hy⟩ ⟨z.1, hz⟩)
    (hcov : Set.range (G.transition.childCoreInclusion c) ∪
      (⋃ b : G.ChildBoundary c, Set.range (fun w : Sphere 2 × ↑(Icc (K.level b) 0) =>
        K.localCollapse b (K.collarParameter b w))) = univ) :
    K.LocalTerminalLengthControl K.canonicalWholeParentMap ∧
    (∀ x ∉ K.support.region, ∃ U ∈ 𝓝 x, ∀ y ∈ U,
      K.canonicalWholeParentMap y = K.canonicalWholeParentMap x) ∧
    (∀ x : G.transition.ChildCore c,
      K.canonicalWholeParentMap (G.transition.childCoreIntoParent c x) =
        G.transition.childCoreInclusion c x) ∧
    Function.Surjective K.canonicalWholeParentMap :=
  ⟨K.rfs_whole_parent_map_localTerminalLengthControl_of_lipschitz hlip,
    fun _ hx => K.rfs_whole_parent_map_locallyConstant_of_notMem hx,
    fun x => K.rfs_whole_parent_map_childCore x,
    K.rfs_whole_parent_map_surjective_of_cover hcov⟩

theorem collarParameter_fst (b : G.ChildBoundary c)
    (w : Sphere 2 × ↑(Icc (K.level b) 0)) :
    (K.collarParameter b w).1.1.1 = w.1 :=
  congrArg Prod.fst (K.collarParameter_eq b w)

theorem collarParameter_snd (b : G.ChildBoundary c)
    (w : Sphere 2 × ↑(Icc (K.level b) 0)) :
    (K.collarParameter b w).1.1.2 = (w.2 : ℝ) :=
  congrArg (fun p : Sphere 2 × ℝ => p.2) (K.collarParameter_eq b w)

private theorem standardCapL_pos : (0 : ℝ) < standardCapL := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h : 0 < Real.pi / Real.sqrt 2 := div_pos hpi hsqrt
  simp only [standardCapL, standardCapA0]
  linarith

theorem exists_collarParameter_collapse_eq_cap (b : G.ChildBoundary c) (x : ThreeBall) :
    ∃ w : Sphere 2 × ↑(Icc (K.level b) 0),
      (K.localCollapse b (K.collarParameter b w)).1 =
        (G.static b.1).inclusion ((G.static b.1).witness.cap x) := by
  classical
  have hmem : (G.static b.1).witness.cap x ∈
      Set.range (G.static b.1).witness.capChart := by
    rw [(G.static b.1).witness.capChart_range]
    exact Set.mem_range_self x
  obtain ⟨x₀, hx₀⟩ := hmem
  have hnorm_le : ‖x₀.1‖ ≤ standardCapL := by
    simpa [standardCapClosedCore, Metric.mem_closedBall, dist_eq_norm] using x₀.2
  by_cases hzero : x₀.1 = 0
  · refine ⟨((G.static b.1).neck.sphereMark,
      ⟨K.level b, le_rfl, (K.level_negative b).le⟩), ?_⟩
    have hx0eq : x₀ = (⟨0, by simpa [standardCapClosedCore, hzero] using x₀.2⟩ :
        standardCapClosedCore) := Subtype.ext hzero
    have hcap : (G.static b.1).witness.cap x = (G.static b.1).witness.tip := by
      rw [← hx₀, hx0eq]
      exact (G.static b.1).witness.capChart_tip _
    have hcoll : (G.static b.1).witness.collapse
        (K.collarParameter b ((G.static b.1).neck.sphereMark,
          ⟨K.level b, le_rfl, (K.level_negative b).le⟩)) =
        (G.static b.1).witness.tip := by
      refine (G.static b.1).witness.collapse_tip _ ?_
      rw [K.collarParameter_snd b _]
      exact (K.level_below_tip b).le
    rw [K.localCollapse_eq b _, hcoll, hcap]
  · have hpos : 0 < ‖x₀.1‖ := norm_pos_iff.mpr hzero
    let y : Sphere 2 :=
      ⟨(‖x₀.1‖⁻¹ : ℝ) • x₀.1, by
        rw [Metric.mem_sphere, dist_zero_right]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x₀.1))]
        exact inv_mul_cancel₀ (ne_of_gt hpos)⟩
    have htip_le : (G.static b.1).witness.tipCoordinate ≤ 0 := by
      have h1 := (G.static b.1).witness.tipCoordinate_upper
      have h2 := parameters.fixed.collar_pos
      have h3 := standardCapL_pos
      linarith
    obtain ⟨zz, hzz, hzzr⟩ : ∃ zz ∈ Set.Icc (G.static b.1).witness.tipCoordinate 0,
        (G.static b.1).witness.radial zz = ‖x₀.1‖ := by
      have hsub := intermediate_value_Icc htip_le (G.static b.1).witness.radial_continuous
      have hmem' : ‖x₀.1‖ ∈ Set.Icc
          ((G.static b.1).witness.radial (G.static b.1).witness.tipCoordinate)
          ((G.static b.1).witness.radial 0) := by
        rw [(G.static b.1).witness.radial_tip, (G.static b.1).witness.radial_boundary]
        exact ⟨norm_nonneg _, hnorm_le⟩
      exact hsub hmem'
    have hzz_gt : (G.static b.1).witness.tipCoordinate < zz := by
      rcases lt_trichotomy zz (G.static b.1).witness.tipCoordinate with h | h | h
      · exact absurd h (not_lt.mpr hzz.1)
      · rw [h, (G.static b.1).witness.radial_tip] at hzzr
        exact absurd hzzr.symm (ne_of_gt hpos)
      · exact h
    have hsmul : (G.static b.1).witness.radial zz • y.1 = x₀.1 := by
      rw [hzzr]
      exact smul_inv_smul₀ (ne_of_gt hpos) x₀.1
    have hlevel : K.level b ≤ (⟨zz, (lt_trans (K.level_below_tip b) hzz_gt).le, hzz.2⟩ :
        ↑(Icc (K.level b) 0)) := (lt_trans (K.level_below_tip b) hzz_gt).le
    refine ⟨(y, ⟨zz, hlevel, hzz.2⟩), ?_⟩
    have hball : (G.static b.1).witness.radial
        ((K.collarParameter b (y, ⟨zz, hlevel, hzz.2⟩)).1.1.2) •
        ((K.collarParameter b (y, ⟨zz, hlevel, hzz.2⟩)).1.1.1.1) ∈ standardCapClosedCore := by
      rw [K.collarParameter_snd b (y, ⟨zz, hlevel, hzz.2⟩),
        K.collarParameter_fst b (y, ⟨zz, hlevel, hzz.2⟩), hsmul]
      exact x₀.2
    have hgt : (G.static b.1).witness.tipCoordinate <
        (K.collarParameter b (y, ⟨zz, hlevel, hzz.2⟩)).1.1.2 := by
      rw [K.collarParameter_snd b (y, ⟨zz, hlevel, hzz.2⟩)]
      exact hzz_gt
    have hle : (K.collarParameter b (y, ⟨zz, hlevel, hzz.2⟩)).1.1.2 ≤ 0 := by
      rw [K.collarParameter_snd b (y, ⟨zz, hlevel, hzz.2⟩)]
      exact hzz.2
    have hcollapse : (G.static b.1).witness.collapse
        (K.collarParameter b (y, ⟨zz, hlevel, hzz.2⟩)) =
        (G.static b.1).witness.capChart x₀ := by
      rw [(G.static b.1).witness.collapse_radial (K.collarParameter b (y, ⟨zz, hlevel, hzz.2⟩))
        hgt hle hball]
      refine congrArg (G.static b.1).witness.capChart (Subtype.ext ?_)
      simp only [K.collarParameter_snd b (y, ⟨zz, hlevel, hzz.2⟩),
        K.collarParameter_fst b (y, ⟨zz, hlevel, hzz.2⟩)]
      exact hsmul
    rw [K.localCollapse_eq b (K.collarParameter b (y, ⟨zz, hlevel, hzz.2⟩)), hcollapse, hx₀]

theorem rfs_collapse_cover :
    Set.range (G.transition.childCoreInclusion c) ∪
      (⋃ b : G.ChildBoundary c, Set.range (fun w : Sphere 2 × ↑(Icc (K.level b) 0) =>
        K.localCollapse b (K.collarParameter b w))) = univ := by
  have hcov := G.transition.range_childCoreInclusion_union_range_childCap c
  refine Set.eq_univ_of_forall fun v => ?_
  have hv : v ∈ Set.range (G.transition.childCoreInclusion c) ∪
      ⋃ b : G.transition.ChildCapBoundary c, Set.range (G.transition.childCap c b) := by
    rw [hcov]
    trivial
  rcases hv with h | h
  · exact Or.inl h
  · obtain ⟨b, hb⟩ := Set.mem_iUnion.mp h
    obtain ⟨z, hz⟩ := hb
    have hbRet : (H.event i).RetainedBoundary b.1 :=
      G.transition.retainedBoundary_of_mem_childCapBoundary c b
    obtain ⟨w, hw⟩ := K.exists_collarParameter_collapse_eq_cap
      (⟨⟨b.1, hbRet⟩, b.2⟩ : G.ChildBoundary c) z
    refine Or.inr (Set.mem_iUnion.mpr ⟨(⟨⟨b.1, hbRet⟩, b.2⟩ : G.ChildBoundary c), ?_⟩)
    refine ⟨w, Subtype.ext ?_⟩
    have hz1 : (G.transition.childCap c b z).1 =
        (G.static (⟨b.1, hbRet⟩ : (H.event i).RetainedBoundaryIndex)).inclusion
          ((G.static (⟨b.1, hbRet⟩ : (H.event i).RetainedBoundaryIndex)).witness.cap z) :=
      Sum.inl.inj ((G.transition.childCapFun_eq c b z).symm.trans
        ((G.static (⟨b.1, hbRet⟩ : (H.event i).RetainedBoundaryIndex)).cap_eq z))
    exact hw.trans (hz1.symm.trans (congrArg Subtype.val hz))


theorem childCore_subset_old (x : G.transition.ChildCore c) : x.1 ∈ (H.event i).old := by
  have hcoreCompact : CompactSpace G.transition.trace.tubes.core := G.transition.core_compact
  have hcoreConnected : LocallyConnectedSpace G.transition.trace.tubes.core :=
    G.transition.core_locallyConnected
  have h := CutCapTopology.childCore_subset_retainedCore (E := G.transition.trace) c x.2
  rw [G.old_eq_retained]
  exact h

theorem oldOutput_eq_childCoreInclusion (x : G.transition.ChildCore c) :
    (H.event i).oldOutput ⟨x.1, childCore_subset_old x⟩ =
      (G.transition.childCoreInclusion c x).1 :=
  Sum.inl.inj (((H.event i).oldOutput_eq
    ⟨x.1, childCore_subset_old x⟩).symm.trans (G.transition.childCoreInclusionFun_eq c x))

theorem rfs_collapse_degree_of_lipschitz_and_degree
    (hlip : ∀ (y z : (G.Parent c).Carrier),
      ∀ hy : y.1 ∈ (H.event i).incoming.terminalRegularRegion,
      ∀ hz : z.1 ∈ (H.event i).incoming.terminalRegularRegion,
      riemannianEDistOf (H.event i).outputMetric (K.canonicalWholeParentMap y).1
        (K.canonicalWholeParentMap z).1 ≤
      riemannianEDistOf (H.event i).terminal.metric ⟨y.1, hy⟩ ⟨z.1, hz⟩)
    (hclass : integralHomologyMap 3 K.canonicalWholeParentMap
      (fundamentalClass (G.Parent c).orientation) =
      fundamentalClass (G.Child c).orientation) :
    K.LocalTerminalLengthControl K.canonicalWholeParentMap ∧
    (∀ x ∉ K.support.region, ∃ U ∈ 𝓝 x, ∀ y ∈ U,
      K.canonicalWholeParentMap y = K.canonicalWholeParentMap x) ∧
    (∀ x : G.transition.ChildCore c,
      K.canonicalWholeParentMap (G.transition.childCoreIntoParent c x) =
        G.transition.childCoreInclusion c x) ∧
    integralHomologyMap 3 K.canonicalWholeParentMap
      (fundamentalClass (G.Parent c).orientation) =
      fundamentalClass (G.Child c).orientation ∧
    Function.Surjective K.canonicalWholeParentMap := by
  obtain ⟨h1, h2, h3, h4⟩ := K.rfs_collapse_degree_of_local_inputs hlip K.rfs_collapse_cover
  exact ⟨h1, h2, h3, hclass, h4⟩

end ComparisonSupport

theorem rfs_child_comparison_of_local_length_comparison
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    (hdegree : ∀ c, integralHomologyMap 3 (Kc c).canonicalWholeParentMap
      (fundamentalClass (G.Parent c).orientation) =
      fundamentalClass (G.Child c).orientation)
    (hlocal : ∃ s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
      (∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) ∧
      Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
      ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x ∈ (Kc c).support.region,
        ∃ U ∈ 𝓝 x, ∀ (a b : ℝ) (γ : ℝ → (G.Parent c).Carrier),
          a ≤ b → ContinuousOn γ (Icc a b) → MapsTo γ (Icc a b) U →
          riemannianCurveLength ((H.stage i.castSucc).componentMetric
            ((H.event i).incoming.flow.base.metric s)
            (G.transition.childParent c)) γ a b ≠ ⊤ →
          riemannianCurveLength
            ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
            (fun t => (Kc c).canonicalWholeParentMap (γ t)) a b ≤
          ENNReal.ofReal (ell s) * riemannianCurveLength
            ((H.stage i.castSucc).componentMetric
              ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) γ a b) :
    ∃ f : (c : ConnectedComponents (H.stage i.succ).Carrier) →
        C((G.Parent c).Carrier, (G.Child c).Carrier),
      (∀ c, ∃ K : G.ComparisonSupport c, f c = K.canonicalWholeParentMap) ∧
      (∀ c, integralHomologyMap 3 (f c)
          (fundamentalClass (G.Parent c).orientation) =
        fundamentalClass (G.Child c).orientation) ∧
      ∃ s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
        (∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) ∧
        Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
        ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x y : (G.Parent c).Carrier,
          riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
            (f c x) (f c y) ≤ ENNReal.ofReal (ell s) *
            riemannianEDistOf ((H.stage i.castSucc).componentMetric
              ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) x y := by
  obtain ⟨s₀, hs₀, ell, hell, htend, hloc⟩ := hlocal
  refine ⟨fun c => (Kc c).canonicalWholeParentMap, fun c => ⟨Kc c, rfl⟩,
    fun c => hdegree c, s₀, hs₀, ell, hell, htend, ?_⟩
  intro c s hs x y
  let gs : SmoothRiemannianMetric ThreeModel (G.Parent c).Carrier :=
    (H.stage i.castSucc).componentMetric ((H.event i).incoming.flow.base.metric s)
      (G.transition.childParent c)
  let hc : SmoothRiemannianMetric ThreeModel (G.Child c).Carrier :=
    (H.stage i.succ).componentMetric (H.event i).outputMetric c
  have hL : (0 : ℝ) ≤ ell s := le_trans zero_le_one (hell s hs)
  have hlocFull : ∀ x : (G.Parent c).Carrier, ∃ U ∈ 𝓝 x,
      ∀ (a b : ℝ) (γ : ℝ → (G.Parent c).Carrier),
        a ≤ b → ContinuousOn γ (Icc a b) → MapsTo γ (Icc a b) U →
        riemannianCurveLength gs γ a b ≠ ⊤ →
        riemannianCurveLength hc (fun t => (Kc c).canonicalWholeParentMap (γ t)) a b ≤
          ENNReal.ofReal (ell s) * riemannianCurveLength gs γ a b := by
    intro x
    by_cases hx : x ∈ (Kc c).support.region
    · obtain ⟨U, hU, hU'⟩ := hloc c s hs x hx
      exact ⟨U, hU, hU'⟩
    · obtain ⟨U, hU, hconst⟩ := (Kc c).rfs_whole_parent_map_locallyConstant_of_notMem hx
      refine ⟨U, hU, fun a b γ hab hγ hmap hfin => ?_⟩
      have hone : ∀ t ∈ Icc a b, (fun t => (Kc c).canonicalWholeParentMap (γ t)) t =
          (Kc c).canonicalWholeParentMap x :=
        fun t ht => hconst (γ t) (hmap ht)
      have hzero := riemannianCurveLength_eq_zero_of_apply_eq_const (g := hc)
        (γ := fun t => (Kc c).canonicalWholeParentMap (γ t))
        (a := a) (b := b) (q := (Kc c).canonicalWholeParentMap x) hone
      rw [hzero]
      exact bot_le
  let : SecondCountableTopology (G.Parent c).Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace (G.Parent c).Carrier
  let : SecondCountableTopology (G.Child c).Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace (G.Child c).Carrier
  by_cases hfin : riemannianEDistOf gs x y = ⊤
  · rw [hfin, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr
      (lt_of_lt_of_le (zero_lt_one : (0 : ℝ) < 1) (hell s hs))))]
    exact le_top
  · have hlocCoe : ∀ x : (G.Parent c).Carrier, ∃ U ∈ 𝓝 x,
        ∀ (a b : ℝ) (γ : ℝ → (G.Parent c).Carrier),
          a ≤ b → ContinuousOn γ (Icc a b) → MapsTo γ (Icc a b) U →
          riemannianCurveLength gs γ a b ≠ ⊤ →
          riemannianCurveLength hc (fun t => (Kc c).canonicalWholeParentMap (γ t)) a b ≤
            ↑(NNReal.mk (ell s) hL) * riemannianCurveLength gs γ a b :=
      fun x => by
        obtain ⟨U, hU, hU'⟩ := hlocFull x
        exact ⟨U, hU, fun a b γ hab hγ hmap hfin => by
          simpa only [ENNReal.ofReal_eq_coe_nnreal hL] using hU' a b γ hab hγ hmap hfin⟩
    have h := rfs_local_to_global_length_of_ne_top gs hc
      ((Kc c).canonicalWholeParentMap) (NNReal.mk (ell s) hL) hlocCoe hfin
    rwa [ENNReal.ofReal_eq_coe_nnreal hL]


theorem rfs_child_comparison_maps_of_inputs
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c) :
    ∃ f : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      C((G.Parent c).Carrier, (G.Child c).Carrier),
      ∀ c, ∃ K : G.ComparisonSupport c, f c = K.canonicalWholeParentMap :=
  ⟨fun c => (Kc c).canonicalWholeParentMap, fun c => ⟨Kc c, rfl⟩⟩

theorem rfs_child_comparison_length_of_inputs
    (f : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      C((G.Parent c).Carrier, (G.Child c).Carrier))
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    (hf : ∀ c, f c = (Kc c).canonicalWholeParentMap)
    (s₀ : ℝ) (hs₀ : s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ)) (ell : ℝ → ℝ)
    (hell : ∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s)
    (htend : Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1))
    (hlen : ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x y : (G.Parent c).Carrier,
      riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
        ((Kc c).canonicalWholeParentMap x) ((Kc c).canonicalWholeParentMap y) ≤
      ENNReal.ofReal (ell s) * riemannianEDistOf
        ((H.stage i.castSucc).componentMetric
          ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) x y) :
    ∃ s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
      (∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) ∧
      Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
      ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x y : (G.Parent c).Carrier,
        riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
          (f c x) (f c y) ≤
        ENNReal.ofReal (ell s) * riemannianEDistOf
          ((H.stage i.castSucc).componentMetric
            ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) x y :=
  ⟨s₀, hs₀, ell, hell, htend, fun c s hs x y => by
    rw [hf c]
    exact hlen c s hs x y⟩

end GeometricCutoffRecord

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/Comparison.lean ======
