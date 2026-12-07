import Submission.RoundedBoundaryStructure

noncomputable section


open LeanEval.Geometry
open scoped Manifold ContDiff Topology

namespace Submission

open Set
open Topology
open ComplexCoordinateDisk

namespace AmbientC1CompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X]

/-- A genuine local product chart around a point of the ambient C¹ boundary.  In these
coordinates the first coordinate is normal, the second coordinate is tangential, and the
surface occupies the nonnegative normal side.  The rectangular target condition is the datum
needed to turn a partial ambient chart into an honest product embedding. -/
structure BoundaryLocalProductChart (K : AmbientC1CompactSurface X)
    (p : frontier K.carrier) where
  chart : AmbientRealC1OpenPartialHomeomorph X
  mem_source : p.1 ∈ chart.toOpenPartialHomeomorph.source
  isImage : chart.toOpenPartialHomeomorph.IsImage K.carrier coordinateHalfPlane
  tangentCenter : ℝ
  radius : ℝ
  radius_pos : 0 < radius
  map_anchor : chart.toOpenPartialHomeomorph p.1 = (0, tangentCenter)
  rectangle_subset_target :
    ∀ {s t : ℝ}, s ∈ Ioo (tangentCenter - radius) (tangentCenter + radius) →
      t ∈ Ioo (-radius) radius →
      (t, s) ∈ chart.toOpenPartialHomeomorph.target

omit [ConnectedSpace X] in
/-- Every point of the compact C¹ frontier admits a rectangular local product chart. -/
noncomputable def boundaryLocalProductChart (K : AmbientC1CompactSurface X)
    (p : frontier K.carrier) : BoundaryLocalProductChart K p := by
  let e := K.boundaryC1Chart p
  have hpE : p.1 ∈ e.toOpenPartialHomeomorph.source :=
    K.mem_boundaryC1Chart_source p
  have himage : e.toOpenPartialHomeomorph.IsImage
      K.carrier coordinateHalfPlane :=
    K.boundaryC1Chart_isImage p
  have hepFrontier : e.toOpenPartialHomeomorph p.1 ∈ frontier coordinateHalfPlane :=
    (himage.frontier.apply_mem_iff hpE).mpr p.2
  have hepLine : e.toOpenPartialHomeomorph p.1 ∈ coordinateBoundaryLine := by
    rwa [← frontier_coordinateHalfPlane]
  have hepFirst : (e.toOpenPartialHomeomorph p.1).1 = 0 := by
    exact hepLine
  have hepTarget : e.toOpenPartialHomeomorph p.1 ∈
      e.toOpenPartialHomeomorph.target :=
    e.toOpenPartialHomeomorph.map_source hpE
  let hex : ∃ r > 0, Metric.ball (e.toOpenPartialHomeomorph p.1) r ⊆
      e.toOpenPartialHomeomorph.target := Metric.mem_nhds_iff.mp
    (e.toOpenPartialHomeomorph.open_target.mem_nhds hepTarget)
  let r := Classical.choose hex
  have hr : 0 < r := (Classical.choose_spec hex).1
  have hball : Metric.ball (e.toOpenPartialHomeomorph p.1) r ⊆
      e.toOpenPartialHomeomorph.target := (Classical.choose_spec hex).2
  refine
    { chart := e
      mem_source := hpE
      isImage := himage
      tangentCenter := (e.toOpenPartialHomeomorph p.1).2
      radius := r
      radius_pos := hr
      map_anchor := Prod.ext hepFirst rfl
      rectangle_subset_target := ?_ }
  intro s t hs ht
  apply hball
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  constructor
  · rw [hepFirst, Real.dist_eq]
    simp only [sub_zero]
    exact abs_lt.mpr ht
  · rw [Real.dist_eq]
    apply abs_sub_lt_iff.mpr
    constructor <;> linarith [hs.1, hs.2]

namespace BoundaryLocalProductChart

variable {K : AmbientC1CompactSurface X} {p : frontier K.carrier}

/-- The open tangential interval of a local boundary product chart. -/
abbrev TangentDomain (B : BoundaryLocalProductChart K p) : Type :=
  Ioo (B.tangentCenter - B.radius) (B.tangentCenter + B.radius)

/-- The open normal interval of a local boundary product chart. -/
abbrev NormalDomain (B : BoundaryLocalProductChart K p) : Type :=
  Ioo (-B.radius) B.radius

/-- The zero point in the normal interval. -/
def zeroNormal (B : BoundaryLocalProductChart K p) : B.NormalDomain :=
  ⟨0, by simpa only [mem_Ioo, neg_lt_zero] using
    And.intro B.radius_pos B.radius_pos⟩

/-- Swap tangential and normal coordinates into the ambient chart convention. -/
def coordinateMap (B : BoundaryLocalProductChart K p)
    (q : B.TangentDomain × B.NormalDomain) : ℝ × ℝ :=
  (q.2.1, q.1.1)

omit [T2Space X] [ConnectedSpace X] in
theorem coordinateMap_isOpenEmbedding (B : BoundaryLocalProductChart K p) :
    IsOpenEmbedding B.coordinateMap := by
  have ht : IsOpenEmbedding
      ((↑) : B.TangentDomain → ℝ) :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal
  have hn : IsOpenEmbedding
      ((↑) : B.NormalDomain → ℝ) :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal
  have hprod : IsOpenEmbedding
      (Prod.map ((↑) : B.TangentDomain → ℝ)
        ((↑) : B.NormalDomain → ℝ)) :=
    ht.prodMap hn
  have hswap : IsOpenEmbedding (Homeomorph.prodComm ℝ ℝ) :=
    (Homeomorph.prodComm ℝ ℝ).isOpenEmbedding
  change IsOpenEmbedding
    ((Homeomorph.prodComm ℝ ℝ) ∘
      Prod.map ((↑) : B.TangentDomain → ℝ)
        ((↑) : B.NormalDomain → ℝ))
  exact hswap.comp hprod

omit [T2Space X] [ConnectedSpace X] in
theorem coordinateMap_mem_target (B : BoundaryLocalProductChart K p)
    (q : B.TangentDomain × B.NormalDomain) :
    B.coordinateMap q ∈ B.chart.toOpenPartialHomeomorph.target :=
  B.rectangle_subset_target q.1.2 q.2.2

/-- Read the coordinate rectangle as an open subset of the partial chart target. -/
def targetCoordinateMap (B : BoundaryLocalProductChart K p) :
    B.TangentDomain × B.NormalDomain →
      B.chart.toOpenPartialHomeomorph.target :=
  Set.codRestrict B.coordinateMap _ B.coordinateMap_mem_target

omit [T2Space X] [ConnectedSpace X] in
theorem targetCoordinateMap_isOpenEmbedding (B : BoundaryLocalProductChart K p) :
    IsOpenEmbedding B.targetCoordinateMap := by
  have h := B.coordinateMap_isOpenEmbedding
  refine
    { toIsEmbedding := h.isEmbedding.codRestrict _ B.coordinateMap_mem_target
      isOpen_range := ?_ }
  exact (h.isOpenMap.codRestrict B.coordinateMap_mem_target).isOpen_range

/-- The honest local bicollar map obtained by reading the whole coordinate rectangle through
the inverse ambient chart. -/
def collarMap (B : BoundaryLocalProductChart K p)
    (q : B.TangentDomain × B.NormalDomain) : X :=
  B.chart.toOpenPartialHomeomorph.symm (B.coordinateMap q)

omit [T2Space X] [ConnectedSpace X] in
theorem collarMap_isOpenEmbedding (B : BoundaryLocalProductChart K p) :
    IsOpenEmbedding B.collarMap := by
  have he := B.chart.toOpenPartialHomeomorph.symm.isOpenEmbedding_restrict
  have hcomp := he.comp B.targetCoordinateMap_isOpenEmbedding
  change IsOpenEmbedding
    (B.chart.toOpenPartialHomeomorph.symm.source.domRestrict
      B.chart.toOpenPartialHomeomorph.symm ∘ B.targetCoordinateMap)
  exact hcomp

/-- The zero slice of the local product embedding. -/
def tangentMap (B : BoundaryLocalProductChart K p)
    (s : B.TangentDomain) : X :=
  B.collarMap (s, B.zeroNormal)

omit [T2Space X] [ConnectedSpace X] in
theorem tangentMap_isEmbedding (B : BoundaryLocalProductChart K p) :
    IsEmbedding B.tangentMap := by
  have hz : IsEmbedding (fun s : B.TangentDomain => (s, B.zeroNormal)) :=
    isEmbedding_prodMkLeft B.zeroNormal
  exact B.collarMap_isOpenEmbedding.isEmbedding.comp hz

omit [T2Space X] [ConnectedSpace X] in
@[simp]
theorem collarMap_zero (B : BoundaryLocalProductChart K p)
    (s : B.TangentDomain) :
    B.collarMap (s, B.zeroNormal) = B.tangentMap s :=
  rfl

omit [T2Space X] [ConnectedSpace X] in
theorem tangentMap_mem_frontier (B : BoundaryLocalProductChart K p)
    (s : B.TangentDomain) :
    B.tangentMap s ∈ frontier K.carrier := by
  let z : ℝ × ℝ := (0, s.1)
  have hzTarget : z ∈ B.chart.toOpenPartialHomeomorph.target := by
    exact B.rectangle_subset_target s.2 (by
      simpa only [mem_Ioo, neg_lt_zero] using
        And.intro B.radius_pos B.radius_pos)
  have hxSource : B.chart.toOpenPartialHomeomorph.symm z ∈
      B.chart.toOpenPartialHomeomorph.source :=
    B.chart.toOpenPartialHomeomorph.mapsTo_symm hzTarget
  have hfrontierImage : B.chart.toOpenPartialHomeomorph.IsImage
      (frontier K.carrier) coordinateBoundaryLine := by
    simpa only [frontier_coordinateHalfPlane] using B.isImage.frontier
  apply (hfrontierImage.apply_mem_iff hxSource).mp
  rw [B.chart.toOpenPartialHomeomorph.right_inv hzTarget]
  exact rfl

omit [T2Space X] [ConnectedSpace X] in
/-- The sign of the local normal coordinate exactly detects the side of the compact surface. -/
theorem collarMap_mem_carrier_iff (B : BoundaryLocalProductChart K p)
    (q : B.TangentDomain × B.NormalDomain) :
    B.collarMap q ∈ K.carrier ↔ 0 ≤ q.2.1 := by
  have hqTarget := B.coordinateMap_mem_target q
  have hxSource : B.collarMap q ∈ B.chart.toOpenPartialHomeomorph.source :=
    B.chart.toOpenPartialHomeomorph.mapsTo_symm hqTarget
  have h : B.chart.toOpenPartialHomeomorph (B.collarMap q) ∈
      coordinateHalfPlane ↔ B.collarMap q ∈ K.carrier :=
    B.isImage.apply_mem_iff hxSource
  have hinv : B.chart.toOpenPartialHomeomorph (B.collarMap q) =
      B.coordinateMap q := by
    exact B.chart.toOpenPartialHomeomorph.right_inv hqTarget
  rw [← h, hinv]
  exact Iff.rfl

omit [T2Space X] [ConnectedSpace X] in
theorem collarMap_mem_interior_of_pos (B : BoundaryLocalProductChart K p)
    (q : B.TangentDomain × B.NormalDomain) (hq : 0 < q.2.1) :
    B.collarMap q ∈ interior K.carrier := by
  have hcoordInterior : B.coordinateMap q ∈ interior coordinateHalfPlane := by
    rw [SurfaceLayer.interior_coordinateHalfPlane_eq]
    exact hq
  have hqTarget := B.coordinateMap_mem_target q
  have hxSource : B.collarMap q ∈ B.chart.toOpenPartialHomeomorph.source :=
    B.chart.toOpenPartialHomeomorph.mapsTo_symm hqTarget
  have h : B.chart.toOpenPartialHomeomorph (B.collarMap q) ∈
      interior coordinateHalfPlane ↔ B.collarMap q ∈ interior K.carrier :=
    B.isImage.interior.apply_mem_iff hxSource
  have hinv : B.chart.toOpenPartialHomeomorph (B.collarMap q) =
      B.coordinateMap q := by
    exact B.chart.toOpenPartialHomeomorph.right_inv hqTarget
  rw [hinv] at h
  exact h.mp hcoordInterior

omit [T2Space X] [ConnectedSpace X] in
theorem collarMap_not_mem_carrier_of_neg (B : BoundaryLocalProductChart K p)
    (q : B.TangentDomain × B.NormalDomain) (hq : q.2.1 < 0) :
    B.collarMap q ∉ K.carrier := by
  rw [B.collarMap_mem_carrier_iff]
  exact not_le.mpr hq

omit [T2Space X] [ConnectedSpace X] in
/-- The selected frontier point is the center of the local zero slice. -/
theorem tangentMap_center (B : BoundaryLocalProductChart K p) :
    B.tangentMap
        ⟨B.tangentCenter, by
          constructor <;> linarith [B.radius_pos]⟩ = p.1 := by
  have hzTarget : (0, B.tangentCenter) ∈
      B.chart.toOpenPartialHomeomorph.target := by
    rw [← B.map_anchor]
    exact B.chart.toOpenPartialHomeomorph.map_source B.mem_source
  change B.chart.toOpenPartialHomeomorph.symm (0, B.tangentCenter) = p.1
  rw [← B.map_anchor]
  exact B.chart.toOpenPartialHomeomorph.left_inv B.mem_source

/-- An ambient open neighborhood whose intersection with the frontier is contained in the local
zero slice.  It is the tangential strip of the rectangular product chart. -/
def boundaryArcAmbientNeighborhood (B : BoundaryLocalProductChart K p) : Set X :=
  B.chart.toOpenPartialHomeomorph.source ∩
    B.chart.toOpenPartialHomeomorph ⁻¹'
      (univ ×ˢ Ioo (B.tangentCenter - B.radius)
        (B.tangentCenter + B.radius))

omit [T2Space X] [ConnectedSpace X] in
theorem isOpen_boundaryArcAmbientNeighborhood
    (B : BoundaryLocalProductChart K p) :
    IsOpen B.boundaryArcAmbientNeighborhood := by
  exact B.chart.toOpenPartialHomeomorph.isOpen_inter_preimage
    (isOpen_univ.prod isOpen_Ioo)

omit [T2Space X] [ConnectedSpace X] in
theorem mem_boundaryArcAmbientNeighborhood
    (B : BoundaryLocalProductChart K p) :
    p.1 ∈ B.boundaryArcAmbientNeighborhood := by
  refine ⟨B.mem_source, ?_⟩
  change B.chart.toOpenPartialHomeomorph p.1 ∈
    univ ×ˢ Ioo (B.tangentCenter - B.radius)
      (B.tangentCenter + B.radius)
  rw [B.map_anchor]
  exact ⟨mem_univ _, by
    constructor <;> linarith [B.radius_pos]⟩

omit [T2Space X] [ConnectedSpace X] in
/-- Every frontier point in the selected tangential strip is reached by the zero slice of the
honest product embedding. -/
theorem frontier_inter_boundaryArcAmbientNeighborhood_subset_range
    (B : BoundaryLocalProductChart K p) :
    frontier K.carrier ∩ B.boundaryArcAmbientNeighborhood ⊆
      Set.range B.tangentMap := by
  intro q hq
  have hqSource : q ∈ B.chart.toOpenPartialHomeomorph.source := hq.2.1
  have hqStrip : B.chart.toOpenPartialHomeomorph q ∈
      univ ×ˢ Ioo (B.tangentCenter - B.radius)
        (B.tangentCenter + B.radius) := hq.2.2
  have hfrontierImage : B.chart.toOpenPartialHomeomorph.IsImage
      (frontier K.carrier) coordinateBoundaryLine := by
    simpa only [frontier_coordinateHalfPlane] using B.isImage.frontier
  have hqLine : B.chart.toOpenPartialHomeomorph q ∈ coordinateBoundaryLine :=
    (hfrontierImage.apply_mem_iff hqSource).mpr hq.1
  have hqFirst : (B.chart.toOpenPartialHomeomorph q).1 = 0 := hqLine
  let s : B.TangentDomain :=
    ⟨(B.chart.toOpenPartialHomeomorph q).2, hqStrip.2⟩
  refine ⟨s, ?_⟩
  change B.chart.toOpenPartialHomeomorph.symm
      (0, (B.chart.toOpenPartialHomeomorph q).2) = q
  rw [← hqFirst]
  exact B.chart.toOpenPartialHomeomorph.left_inv hqSource

end BoundaryLocalProductChart

omit [ConnectedSpace X] in
/-- Compactness turns the pointwise product charts into finitely many genuine local boundary
bicollars.  Their tangential strips cover the full frontier. -/
theorem exists_finite_boundaryLocalProductChart_cover
    (K : AmbientC1CompactSurface X) :
    ∃ s : Finset (frontier K.carrier),
      frontier K.carrier ⊆
        ⋃ p ∈ s,
          (K.boundaryLocalProductChart p).boundaryArcAmbientNeighborhood := by
  let U : frontier K.carrier → Set X := fun p =>
    (K.boundaryLocalProductChart p).boundaryArcAmbientNeighborhood
  have hUopen : ∀ p, IsOpen (U p) := fun p =>
    (K.boundaryLocalProductChart p).isOpen_boundaryArcAmbientNeighborhood
  have hcover : frontier K.carrier ⊆ ⋃ p, U p := by
    intro q hq
    exact mem_iUnion.mpr
      ⟨(⟨q, hq⟩ : frontier K.carrier),
        (K.boundaryLocalProductChart ⟨q, hq⟩).mem_boundaryArcAmbientNeighborhood⟩
  obtain ⟨s, hs⟩ := K.isCompact_frontier.elim_finite_subcover U hUopen hcover
  exact ⟨s, hs⟩

end AmbientC1CompactSurface

end Submission
