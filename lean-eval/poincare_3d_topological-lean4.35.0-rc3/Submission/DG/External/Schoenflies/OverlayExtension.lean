-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/Schoenflies/FreshDenseSelection.lean, DifferentialGeometry/External/Schoenflies/QuantitativeStages.lean, DifferentialGeometry/External/Schoenflies/SourceOverlay.lean, DifferentialGeometry/External/Schoenflies/SourceAttachment.lean, DifferentialGeometry/External/Schoenflies/OverlayExtension.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Separation.Connected
import Submission.DG.External.Schoenflies.BoundaryContinuity2
import Submission.DG.External.Schoenflies.TargetOverlay
import Submission.DG.External.Schoenflies.StageTransition
import Submission.DG.External.Schoenflies.GridAttach

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/Schoenflies/FreshDenseSelection.lean ======
section


/-!
# Selecting a finite dense list of fresh boundary anchors

`FreshDense fresh delta` is the order-free condition used by the anchored square mesh: every
connected subset of the model curve avoiding `fresh` has diameter at most `delta / 2`.

A dense set of eligible anchors contains a finite list with this property.  For each pair of
model-curve points at distance at least `delta / 2`, two eligible anchors separate the pair.
The same anchors separate every nearby pair, because the complementary sides of the associated
cut arcs are open.  The far-pair set is compact, so finitely many such neighborhoods cover it.
Any connected set avoiding all selected anchors must therefore have the required diameter.

## Blueprint

* `Schoenflies.exists_finite_freshDense_of_dense` — a dense eligible subset of the model curve
  supplies a finite `FreshDense` list at every positive scale.
* `Schoenflies.TargetSegmentCover.MeshOverlayTransferData` — the complete output of one
  reverse overlay-transfer stage, packaged for the stage recursion.
* `Schoenflies.TargetSegmentCover.nonempty_meshOverlayTransferData_inside` — in the standard
  closed Jordan domain, separation and the outer-cycle invariant construct that stage data.
* `Schoenflies.TargetSegmentCover.MeshOverlayTransferData.diam_targetStar_lt` — the transferred
  target stars have diameter less than twice the selected mesh scale.
-/

open Metric Set Topology
open scoped Graph

namespace Schoenflies

/-- Removing finitely many forbidden points from a relatively dense subset of a Jordan curve
leaves it relatively dense.  The proof works in the curve subtype, which is a nontrivial
connected T₁ space and therefore has no isolated points. -/
theorem IsJordanCurve.subset_closure_sdiff_finite
    {C eligible forbidden : Set Plane} (hC : IsJordanCurve C)
    (heligible : eligible ⊆ C) (hdense : C ⊆ closure eligible)
    (hforbidden : forbidden.Finite) : C ⊆ closure (eligible \ forbidden) := by
  let eligible' : Set C := {x | x.1 ∈ eligible}
  let forbidden' : Set C := {x | x.1 ∈ forbidden}
  have heligibleImage : ((↑) : C → Plane) '' eligible' = eligible := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, heligible hx⟩, hx, rfl⟩
  have heligibleDense : Dense eligible' := by
    rw [Subtype.dense_iff, heligibleImage]
    exact hdense
  have hforbiddenFinite : forbidden'.Finite := by
    apply hforbidden.preimage
    exact Set.injOn_of_injective Subtype.val_injective
  have : ConnectedSpace C := Subtype.connectedSpace hC.isConnected
  have : Nontrivial C := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hC.exists_ne
    exact ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, fun h => hxy (congrArg Subtype.val h)⟩⟩
  have hcleanDense : Dense (eligible' \ forbidden') :=
    heligibleDense.sdiff_finite hforbiddenFinite
  rw [Subtype.dense_iff] at hcleanDense
  have hcleanImage : ((↑) : C → Plane) '' (eligible' \ forbidden') =
      eligible \ forbidden := by
    ext x
    constructor
    · rintro ⟨y, ⟨hyEligible, hyForbidden⟩, rfl⟩
      exact ⟨hyEligible, hyForbidden⟩
    · rintro ⟨hxEligible, hxForbidden⟩
      exact ⟨⟨x, heligible hxEligible⟩, ⟨hxEligible, hxForbidden⟩, rfl⟩
  rwa [hcleanImage] at hcleanDense

/-- A dense eligible subset of the model curve contains a finite list which separates every
pair of model-curve points at distance more than `delta / 2`. -/
theorem exists_finite_freshDense_of_dense {eligible : Set Plane}
    (heligible : eligible ⊆ modelCurve) (hdense : modelCurve ⊆ closure eligible)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ fresh : List Plane, (∀ z ∈ fresh, z ∈ eligible) ∧ FreshDense fresh delta := by
  classical
  let farPairs : Set (Plane × Plane) :=
    modelCurve ×ˢ modelCurve ∩
      {q | delta / 2 ≤ dist q.1 q.2}
  have hfarClosed : IsClosed {q : Plane × Plane | delta / 2 ≤ dist q.1 q.2} :=
    isClosed_le continuous_const (continuous_fst.dist continuous_snd)
  have hfarCompact : IsCompact farPairs :=
    (isCompact_modelCurve.prod isCompact_modelCurve).inter_right hfarClosed
  have hseparate : ∀ q : farPairs,
      ∃ a ∈ eligible, ∃ b ∈ eligible, ∃ A₁ A₂ : Set Plane,
        a ≠ b ∧ IsCutPair modelCurve a b A₁ A₂ ∧
          q.1.1 ∈ A₁ ∧ q.1.1 ∉ A₂ ∧ q.1.2 ∈ A₂ ∧ q.1.2 ∉ A₁ := by
    intro q
    have hqCurve : q.1.1 ∈ modelCurve ∧ q.1.2 ∈ modelCurve := q.2.1
    have hqne : q.1.1 ≠ q.1.2 := by
      intro h
      have hle := q.2.2
      change delta / 2 ≤ dist q.1.1 q.1.2 at hle
      rw [h, dist_self] at hle
      linarith
    exact exists_separating_anchors isJordanCurve_modelCurve heligible hdense
      hqCurve.1 hqCurve.2 hqne
  choose a haEligible b hbEligible A₁ A₂ hab hcut hxA₁ hxA₂ hyA₂ hyA₁ using hseparate
  let U : farPairs → Set (Plane × Plane) := fun q => (A₂ q)ᶜ ×ˢ (A₁ q)ᶜ
  have hUopen : ∀ q, IsOpen (U q) := by
    intro q
    exact hcut q |>.snd.isArc.isClosed.isOpen_compl.prod
      (hcut q |>.fst.isArc.isClosed.isOpen_compl)
  have hfarCover : farPairs ⊆ ⋃ q, U q := by
    intro q hq
    exact Set.mem_iUnion.2 ⟨⟨q, hq⟩, hxA₂ ⟨q, hq⟩, hyA₁ ⟨q, hq⟩⟩
  obtain ⟨indices, hindices⟩ :=
    hfarCompact.elim_finite_subcover U hUopen hfarCover
  let fresh : List Plane := indices.toList.flatMap fun q => [a q, b q]
  refine ⟨fresh, ?_, ?_⟩
  · intro z hz
    obtain ⟨q, hq, hzq⟩ := List.mem_flatMap.1 hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hzq
    rcases hzq with rfl | rfl
    · exact haEligible q
    · exact hbEligible q
  · intro S hS hSconn x hx y hy
    by_contra hxy
    have hxyFar : delta / 2 ≤ dist x y := le_of_not_ge hxy
    have hpair : (x, y) ∈ farPairs := by
      exact ⟨⟨(hS hx).1, (hS hy).1⟩, hxyFar⟩
    obtain ⟨q, hqIndices, hqU⟩ := Set.mem_iUnion₂.1 (hindices hpair)
    have hqList : q ∈ indices.toList := by simpa using hqIndices
    have haFresh : a q ∈ fresh := by
      apply List.mem_flatMap.2
      exact ⟨q, hqList, by simp⟩
    have hbFresh : b q ∈ fresh := by
      apply List.mem_flatMap.2
      exact ⟨q, hqList, by simp⟩
    have haNotS : a q ∉ S := by
      intro haS
      exact (hS haS).2 haFresh
    have hbNotS : b q ∉ S := by
      intro hbS
      exact (hS hbS).2 hbFresh
    have hScover : S ⊆ (A₂ q)ᶜ ∪ (A₁ q)ᶜ := by
      intro z hzS
      have hzCurve : z ∈ modelCurve := (hS hzS).1
      have hzUnion : z ∈ A₁ q ∪ A₂ q := by
        rw [hcut q |>.union_eq]
        exact hzCurve
      rcases hzUnion with hzA₁ | hzA₂
      · by_cases hzA₂ : z ∈ A₂ q
        · have hzEnds : z ∈ ({a q, b q} : Set Plane) := by
            rw [← hcut q |>.inter_eq]
            exact ⟨hzA₁, hzA₂⟩
          rcases hzEnds with rfl | rfl
          · exact (haNotS hzS).elim
          · exact (hbNotS hzS).elim
        · exact Or.inl hzA₂
      · by_cases hzA₁ : z ∈ A₁ q
        · have hzEnds : z ∈ ({a q, b q} : Set Plane) := by
            rw [← hcut q |>.inter_eq]
            exact ⟨hzA₁, hzA₂⟩
          rcases hzEnds with rfl | rfl
          · exact (haNotS hzS).elim
          · exact (hbNotS hzS).elim
        · exact Or.inr hzA₁
    have hxOpen : x ∈ (A₂ q)ᶜ := hqU.1
    have hyOpen : y ∈ (A₁ q)ᶜ := hqU.2
    obtain ⟨z, hzS, hzA₂, hzA₁⟩ := hSconn
      (A₂ q)ᶜ (A₁ q)ᶜ
      (hcut q |>.snd.isArc.isClosed.isOpen_compl)
      (hcut q |>.fst.isArc.isClosed.isOpen_compl) hScover
      ⟨x, hx, hxOpen⟩ ⟨y, hy, hyOpen⟩
    have hzUnion : z ∈ A₁ q ∪ A₂ q := by
      rw [hcut q |>.union_eq]
      exact (hS hzS).1
    exact hzUnion.elim hzA₁ hzA₂

/-- A finite boundary list is a metric net at scale `delta`.  This explicit consequence is
retained for the boundary-continuity construction; `FreshDense` itself is the order-free
connected-component estimate needed by the target mesh. -/
def FreshNet (fresh : List Plane) (delta : ℝ) : Prop :=
  ∀ x ∈ modelCurve, ∃ z ∈ fresh, dist x z < delta

theorem FreshDense.mono {fresh fresh' : List Plane} {delta : ℝ}
    (h : FreshDense fresh delta) (hsub : ∀ z ∈ fresh, z ∈ fresh') :
    FreshDense fresh' delta := by
  intro A hA hAconn x hx y hy
  apply h A _ hAconn x hx y hy
  intro z hz
  have hz' := hA hz
  exact ⟨hz'.1, fun hzf => hz'.2 (hsub z hzf)⟩

theorem FreshNet.mono {fresh fresh' : List Plane} {delta : ℝ}
    (h : FreshNet fresh delta) (hsub : ∀ z ∈ fresh, z ∈ fresh') :
    FreshNet fresh' delta := by
  intro x hx
  obtain ⟨z, hz, hzx⟩ := h x hx
  exact ⟨z, hsub z hz, hzx⟩

/-- A relatively dense eligible subset of the compact model curve supplies a finite metric
net consisting entirely of eligible points. -/
theorem exists_finite_freshNet_of_dense {eligible : Set Plane}
    (hdense : modelCurve ⊆ closure eligible)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ fresh : List Plane, (∀ z ∈ fresh, z ∈ eligible) ∧ FreshNet fresh delta := by
  let U : eligible → Set Plane := fun z => ball (z : Plane) delta
  have hcover : modelCurve ⊆ ⋃ z, U z := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := Metric.mem_closure_iff.1 (hdense hx) delta hdelta
    apply Set.mem_iUnion.2
    refine ⟨⟨z, hz⟩, ?_⟩
    exact mem_ball.2 hzx
  obtain ⟨indices, hindices⟩ :=
    isCompact_modelCurve.elim_finite_subcover U (fun _ => isOpen_ball) hcover
  let fresh : List Plane := indices.toList.map Subtype.val
  refine ⟨fresh, ?_, ?_⟩
  · intro z hz
    change z ∈ indices.toList.map Subtype.val at hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    exact w.property
  · intro x hx
    obtain ⟨z, hzi, hz⟩ := Set.mem_iUnion₂.1 (hindices hx)
    refine ⟨z, ?_, ?_⟩
    · apply List.mem_map.2
      exact ⟨z, by simpa using hzi, rfl⟩
    · exact mem_ball.1 hz

/-- The two finite selections can be combined without losing either property. -/
theorem exists_finite_freshDenseNet_of_dense {eligible : Set Plane}
    (heligible : eligible ⊆ modelCurve) (hdense : modelCurve ⊆ closure eligible)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ fresh : List Plane, (∀ z ∈ fresh, z ∈ eligible) ∧
      FreshDense fresh delta ∧ FreshNet fresh delta := by
  obtain ⟨dense, hdenseMem, hdenseProp⟩ :=
    exists_finite_freshDense_of_dense heligible hdense hdelta
  obtain ⟨net, hnetMem, hnetProp⟩ :=
    exists_finite_freshNet_of_dense hdense hdelta
  refine ⟨dense ++ net, ?_, hdenseProp.mono ?_, hnetProp.mono ?_⟩
  · intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact hdenseMem z hz
    · exact hnetMem z hz
  · exact fun z hz => List.mem_append_left _ hz
  · exact fun z hz => List.mem_append_right _ hz

/-! ### Fresh lists for a generated target overlay -/

namespace TargetSegmentCover

variable {γ : Type*} {S₀ : CellStructure γ} {srcOuter srcDom : Set Plane}
  {P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1)}

/-- Strongly accessible points on the source boundary. -/
def accessibleSourceBoundary
    (_P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1)) :
    Set Plane :=
  {x | x ∈ srcOuter ∧ StronglyAccessible (srcDom \ srcOuter) x}

/-- Boundary points whose source-side preimages are strongly accessible. -/
def accessibleTargetBoundary
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1)) :
    Set Plane :=
  {z | z ∈ modelCurve ∧
    StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z)}

/-- Relative density of strongly accessible source-boundary points transports through the
current skeleton homeomorphism to relative density on the model curve. -/
theorem accessibleTargetBoundary_dense_of_source
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
    (hsource : srcOuter ⊆ closure (accessibleSourceBoundary P)) :
    modelCurve ⊆ closure (accessibleTargetBoundary P) := by
  intro z hzCurve
  rw [Metric.mem_closure_iff]
  intro epsilon hepsilon
  have hzTgtOuter : z ∈ P.tgt.outerSet := by
    rw [P.tgt_isWeaklyAdmissible.outerSet_eq]
    exact hzCurve
  have hzTgtSkeleton : z ∈ P.tgt.skeletonSet :=
    P.tgt.outerSet_subset_skeletonSet hzTgtOuter
  have hxSrcOuterSet : P.homeo.invFun z ∈ P.src.outerSet := by
    rw [← P.homeo.symm.image_outerSet]
    exact ⟨z, hzTgtOuter, rfl⟩
  have hxSrcOuter : P.homeo.invFun z ∈ srcOuter := by
    exact (Set.ext_iff.mp P.src_isWeaklyAdmissible.outerSet_eq _).mp
      hxSrcOuterSet
  have hxSrcSkeleton : P.homeo.invFun z ∈ P.src.skeletonSet :=
    P.src.outerSet_subset_skeletonSet hxSrcOuterSet
  have hright : P.homeo.toFun (P.homeo.invFun z) = z :=
    P.homeo.rightInvOn hzTgtSkeleton
  obtain ⟨delta, hdelta, hclose⟩ := Metric.continuousWithinAt_iff.1
    (P.homeo.continuousOn_toFun _ hxSrcSkeleton) epsilon hepsilon
  obtain ⟨x, hxAccessible, hxdist⟩ :=
    Metric.mem_closure_iff.1 (hsource hxSrcOuter) delta hdelta
  have hxSrcOuterSet' : x ∈ P.src.outerSet := by
    rw [P.src_isWeaklyAdmissible.outerSet_eq]
    exact hxAccessible.1
  have hxSrcSkeleton' : x ∈ P.src.skeletonSet :=
    P.src.outerSet_subset_skeletonSet hxSrcOuterSet'
  have hxTgtOuter : P.homeo.toFun x ∈ P.tgt.outerSet := by
    rw [← P.homeo.image_outerSet]
    exact ⟨x, hxSrcOuterSet', rfl⟩
  have hxCurve : P.homeo.toFun x ∈ modelCurve := by
    exact (Set.ext_iff.mp P.tgt_isWeaklyAdmissible.outerSet_eq _).mp
      hxTgtOuter
  have hleft : P.homeo.invFun (P.homeo.toFun x) = x :=
    P.homeo.leftInvOn hxSrcSkeleton'
  refine ⟨P.homeo.toFun x, ⟨hxCurve, ?_⟩, ?_⟩
  · rw [hleft]
    exact hxAccessible.2
  · have := hclose hxSrcSkeleton' (by rwa [dist_comm])
    rwa [hright, dist_comm] at this

/-- In the standard generated-pair setting, tangent density on the source region supplies the
density hypothesis needed by finite fresh-list selection. -/
theorem accessibleTargetBoundary_dense_of_region
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
    (hsep : IsSeparating srcOuter)
    (hregion : IsRegionOf srcOuter (srcDom \ srcOuter)) :
    modelCurve ⊆ closure (accessibleTargetBoundary P) :=
  accessibleTargetBoundary_dense_of_source P (tangent_dense hsep hregion)

/-- For the closed Jordan domain used by the stage tower, the required source region is
literally `inside srcOuter`, so accessible target-boundary density follows from
separation of the source curve. -/
theorem accessibleTargetBoundary_dense_inside
    {C : Set Plane}
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (hsep : IsSeparating C) :
    modelCurve ⊆ closure (accessibleTargetBoundary P) := by
  apply accessibleTargetBoundary_dense_of_region P hsep
  rw [union_inside_sdiff]
  exact IsRegionOf.inside C

/-- If accessible target-boundary points are relatively dense, then at every positive scale
there is a finite dense list of accessible points avoiding all old target vertices and hence
all old nonouter target-edge carriers. -/
theorem exists_clean_freshDense_of_accessibleTargetBoundary_dense
    (P : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
    (haccessible : modelCurve ⊆ closure (accessibleTargetBoundary P))
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ fresh : List Plane,
      (∀ z ∈ fresh, z ∈ modelCurve) ∧
      (∀ z ∈ fresh,
        StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z)) ∧
      FreshAvoidsTargetNonouterEdges P fresh ∧ FreshDense fresh delta ∧
      FreshNet fresh delta := by
  have : Graph.Finite P.tgt.graph :=
    CellStructure.Realization.finite_graph P.tgt
  have haccessibleSubset : accessibleTargetBoundary P ⊆ modelCurve :=
    fun _ hz => hz.1
  have hcleanDense : modelCurve ⊆
      closure (accessibleTargetBoundary P \ V(P.tgt.graph)) :=
    isJordanCurve_modelCurve.subset_closure_sdiff_finite
      haccessibleSubset haccessible (Graph.finite_vertexSet (G := P.tgt.graph))
  obtain ⟨fresh, hfreshClean, hdense, hnet⟩ := exists_finite_freshDenseNet_of_dense
    (Set.sdiff_subset.trans haccessibleSubset) hcleanDense hdelta
  have hfresh : ∀ z ∈ fresh, z ∈ modelCurve := by
    intro z hz
    exact (hfreshClean z hz).1.1
  have hstrong : ∀ z ∈ fresh,
      StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z) := by
    intro z hz
    exact (hfreshClean z hz).1.2
  have havoidVertices : ∀ z ∈ fresh, z ∉ V(P.tgt.graph) := by
    intro z hz
    exact (hfreshClean z hz).2
  exact ⟨fresh, hfresh, hstrong,
    freshAvoidsTargetNonouterEdges_of_avoids_targetVertices hfresh havoidVertices,
    hdense, hnet⟩

/-- Dense accessible boundary points now suffice for the full overlay reverse transfer.  The
mesh scale, finite clean fresh list, fresh abstract edge names, and transferred generated pair
are all selected internally. -/
theorem exists_finite_transfer_toward_source_meshOverlay_of_accessibleBoundary_dense
    [Infinite γ] (Q : TargetSegmentCover P)
    (haccessible : modelCurve ⊆ closure (accessibleTargetBoundary P))
    (hcycle : S₀.OuterEdgesFormCycle) (anchors : List Plane) :
    ∃ (delta : ℝ) (fresh : List Plane),
      0 < delta ∧ delta < 4 ∧
      (∀ z ∈ fresh, z ∈ modelCurve) ∧
      (∀ z ∈ fresh,
        StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z)) ∧
      FreshAvoidsTargetNonouterEdges P fresh ∧ FreshDense fresh delta ∧
      FreshNet fresh delta ∧
      ∃ (name : Piece → γ) (hname : InjOn name E(Q.meshOverlay delta fresh anchors))
          (T : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1))
          (par : γ → γ),
        IsTargetTransferOf T P
          ((Q.meshOverlay delta fresh anchors).relabelEdges name hname)
          ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) par := by
  obtain ⟨delta, hdelta, hdelta4, htransfer⟩ :=
    Q.exists_scale_finite_transfer_toward_source_meshOverlay hcycle
  obtain ⟨fresh, hfresh, hstrong, havoid, hdense, hnet⟩ :=
    exists_clean_freshDense_of_accessibleTargetBoundary_dense
      P haccessible hdelta
  obtain ⟨name, hname, T, par, hT⟩ :=
    htransfer fresh anchors hfresh hstrong havoid hdense
  exact ⟨delta, fresh, hdelta, hdelta4, hfresh, hstrong, havoid, hdense, hnet,
    name, hname, T, par, hT⟩

/-- The complete finite data selected by one reverse overlay-transfer stage.  Packaging the
dependent edge relabelling and its transferred generated pair together makes this construction
directly usable by the stage recursion. -/
structure MeshOverlayTransferData (Q : TargetSegmentCover P) (anchors : List Plane) where
  /-- The positive mesh scale selected for this target. -/
  delta : ℝ
  /-- The finite accessible boundary-anchor list. -/
  fresh : List Plane
  delta_pos : 0 < delta
  delta_lt_four : delta < 4
  fresh_mem : ∀ z ∈ fresh, z ∈ modelCurve
  fresh_accessible : ∀ z ∈ fresh,
    StronglyAccessible (srcDom \ srcOuter) (P.homeo.invFun z)
  fresh_avoids : FreshAvoidsTargetNonouterEdges P fresh
  fresh_dense : FreshDense fresh delta
  /-- The selected points also form an explicit metric net on the target boundary. -/
  fresh_net : FreshNet fresh delta
  /-- Fresh abstract names for all edges of the finite overlay. -/
  name : Piece → γ
  name_inj : InjOn name E(Q.meshOverlay delta fresh anchors)
  /-- The generated pair after reverse transfer. -/
  pair : GeneratedPair S₀ srcOuter srcDom modelCurve (Plane.closedSquare 0 1)
  /-- The abstract parent map of the transfer. -/
  parent : γ → γ
  transfer : IsTargetTransferOf pair P
    ((Q.meshOverlay delta fresh anchors).relabelEdges name name_inj)
    ((Q.meshOverlay delta fresh anchors).relabelDrawing name segmentDrawing) parent

/-- Dense accessible target-boundary points construct the packaged data for one complete
reverse overlay-transfer stage. -/
theorem nonempty_meshOverlayTransferData_of_accessibleBoundary_dense
    [Infinite γ] (Q : TargetSegmentCover P)
    (haccessible : modelCurve ⊆ closure (accessibleTargetBoundary P))
    (hcycle : S₀.OuterEdgesFormCycle) (anchors : List Plane) :
    Nonempty (MeshOverlayTransferData Q anchors) := by
  obtain ⟨delta, fresh, hdelta, hdelta4, hfresh, hstrong, havoid, hdense, hnet,
      name, hname, T, par, hT⟩ :=
    Q.exists_finite_transfer_toward_source_meshOverlay_of_accessibleBoundary_dense
      haccessible hcycle anchors
  exact ⟨{
    delta := delta
    fresh := fresh
    delta_pos := hdelta
    delta_lt_four := hdelta4
    fresh_mem := hfresh
    fresh_accessible := hstrong
    fresh_avoids := havoid
    fresh_dense := hdense
    fresh_net := hnet
    name := name
    name_inj := hname
    pair := T
    parent := par
    transfer := hT }⟩

/-- **Reverse overlay-transfer stage for a closed Jordan domain.** Tangent
density supplies the accessible anchors, finite deletion avoids the old target vertices, and
compactness selects a finite `FreshDense` list at the internally chosen mesh scale. -/
theorem nonempty_meshOverlayTransferData_inside
    [Infinite γ] {C : Set Plane}
    {P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1)}
    (Q : TargetSegmentCover P) (hsep : IsSeparating C)
    (hcycle : S₀.OuterEdgesFormCycle) (anchors : List Plane) :
    Nonempty (MeshOverlayTransferData Q anchors) :=
  nonempty_meshOverlayTransferData_of_accessibleBoundary_dense Q
    (accessibleTargetBoundary_dense_inside P hsep) hcycle anchors

/-- The packaged reverse-transfer data can be selected below any positive prescribed scale. -/
theorem exists_meshOverlayTransferData_lt_of_accessibleBoundary_dense
    [Infinite γ] (Q : TargetSegmentCover P)
    (haccessible : modelCurve ⊆ closure (accessibleTargetBoundary P))
    (hcycle : S₀.OuterEdgesFormCycle) (anchors : List Plane)
    {bound : ℝ} (hbound : 0 < bound) :
    ∃ w : MeshOverlayTransferData Q anchors, w.delta < bound := by
  obtain ⟨delta, hdelta, hdelta4, hdeltabound, htransfer⟩ :=
    Q.exists_scale_finite_transfer_toward_source_meshOverlay_lt hcycle hbound
  obtain ⟨fresh, hfresh, hstrong, havoid, hdense, hnet⟩ :=
    exists_clean_freshDense_of_accessibleTargetBoundary_dense
      P haccessible hdelta
  obtain ⟨name, hname, T, par, hT⟩ :=
    htransfer fresh anchors hfresh hstrong havoid hdense
  exact ⟨{
    delta := delta
    fresh := fresh
    delta_pos := hdelta
    delta_lt_four := hdelta4
    fresh_mem := hfresh
    fresh_accessible := hstrong
    fresh_avoids := havoid
    fresh_dense := hdense
    fresh_net := hnet
    name := name
    name_inj := hname
    pair := T
    parent := par
    transfer := hT }, hdeltabound⟩

/-- In the standard closed Jordan domain, a reverse-transfer stage exists below every positive
prescribed scale. -/
theorem exists_meshOverlayTransferData_lt_inside
    [Infinite γ] {C : Set Plane}
    {P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1)}
    (Q : TargetSegmentCover P) (hsep : IsSeparating C)
    (hcycle : S₀.OuterEdgesFormCycle) (anchors : List Plane)
    {bound : ℝ} (hbound : 0 < bound) :
    ∃ w : MeshOverlayTransferData Q anchors, w.delta < bound :=
  exists_meshOverlayTransferData_lt_of_accessibleBoundary_dense Q
    (accessibleTargetBoundary_dense_inside P hsep) hcycle anchors hbound

namespace MeshOverlayTransferData

variable {Q : TargetSegmentCover P} {anchors : List Plane}

/-- Every target face created by the reverse overlay transfer has diameter below the selected
mesh scale.  The target cell is connected and misses the new skeleton, hence lies in one bounded
face of the contained square mesh; `squareMesh_face_small` supplies the bound. -/
theorem diam_closure_targetFace_lt (w : MeshOverlayTransferData Q anchors)
    {F : γ} (hF : F ∈ w.pair.str.faces) :
    Metric.diam (closure (w.pair.tgt.cell F)) < w.delta := by
  obtain ⟨z, hz⟩ := w.pair.tgt_isFaceJordan.nonempty hF
  have hzOpen : z ∈ Plane.openSquare 0 1 := by
    have hzInterior := w.pair.tgt_face_subset_interior hF hz
    rwa [closedSquare_sdiff_modelCurve] at hzInterior
  have hmeshSkel :
      Graph.pointSet (squareMesh w.delta w.fresh anchors) segmentDrawing ⊆
        w.pair.tgt.skeletonSet := by
    rw [w.transfer.skeletonSet_eq, Graph.pointSet_relabelEdges]
    exact Q.squareMesh_subset_meshOverlay w.delta w.fresh anchors
  have hcellExterior : w.pair.tgt.cell F ⊆
      Graph.exterior (squareMesh w.delta w.fresh anchors) segmentDrawing := by
    intro x hxCell hxMesh
    exact Set.disjoint_left.1
      (w.pair.tgt.disjoint_cell_skeletonSet w.pair.tgt_isCellDecomposition hF)
      hxCell (hmeshSkel hxMesh)
  have hzExterior :
      z ∈ Graph.exterior (squareMesh w.delta w.fresh anchors) segmentDrawing :=
    hcellExterior hz
  have hcellFace : w.pair.tgt.cell F ⊆
      Graph.face (squareMesh w.delta w.fresh anchors) segmentDrawing z :=
    (w.pair.tgt_isFaceJordan.isConnected hF).isPreconnected.subset_connectedComponentIn
      hz hcellExterior
  have hfaceCurveCompl :
      Graph.face (squareMesh w.delta w.fresh anchors) segmentDrawing z ⊆ modelCurveᶜ := by
    intro x hxFace hxCurve
    exact Graph.face_subset_exterior _ _ _ hxFace
      (modelCurve_subset_squareMesh_pointSet w.delta w.fresh anchors hxCurve)
  have hfaceOpen :
      Graph.face (squareMesh w.delta w.fresh anchors) segmentDrawing z ⊆
        Plane.openSquare 0 1 := by
    have hcomp := (Graph.isConnected_face hzExterior).isPreconnected.subset_connectedComponentIn
      (Graph.mem_face hzExterior) hfaceCurveCompl
    rw [modelCurve_eq_frontier,
      connectedComponentIn_compl_frontier_closedSquare hzOpen] at hcomp
    exact hcomp
  have hfaceBounded : Bornology.IsBounded
      (Graph.face (squareMesh w.delta w.fresh anchors) segmentDrawing z) :=
    (Plane.isBounded_closedSquare 0 1).subset
      (hfaceOpen.trans (Plane.openSquare_subset_closedSquare 0 1))
  have hsmall := squareMesh_face_small w.fresh_mem w.delta_pos w.fresh_dense
    hzExterior hfaceBounded
  calc
    Metric.diam (closure (w.pair.tgt.cell F)) =
        Metric.diam (w.pair.tgt.cell F) := Metric.diam_closure _
    _ ≤ Metric.diam
        (Graph.face (squareMesh w.delta w.fresh anchors) segmentDrawing z) :=
      Metric.diam_mono hcellFace hfaceBounded
    _ < w.delta := hsmall.2

/-- Consequently every closed target star has diameter less than twice the selected scale. -/
theorem diam_targetStar_lt (w : MeshOverlayTransferData Q anchors)
    {σ : γ} (hσ : σ ∈ w.pair.str.cells) :
    Metric.diam (w.pair.tgt.star σ) < 2 * w.delta :=
  w.pair.tgt_isCellDecomposition.diam_star_lt w.pair.str_combInvariants
    (Plane.isBounded_closedSquare 0 1) hσ
    (fun _ hF _ => w.diam_closure_targetFace_lt hF)

end MeshOverlayTransferData

end TargetSegmentCover

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/FreshDenseSelection.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/QuantitativeStages.lean ======
section


/-!
# Quantitative successor stages

The reverse half of the quantitative-refinement recursion is now a closed construction.  From
one generated pair over the closed Jordan domain and one requested positive bound, it selects an
exact finite target-segment cover, a sufficiently fine square-mesh overlay, finitely many clean
accessible boundary anchors, and the reverse finite transfer.  Its target stars are smaller than
the requested bound.

## Blueprint

* `Schoenflies.QuantitativeReverseStage` — all construction data for one reverse quantitative
  successor.
* `Schoenflies.exists_quantitativeReverseStage` — construction from separation
  and the persistent outer-cycle invariant.
* `Schoenflies.QuantitativeReverseStage.transition` — the output is a `StageTransition`.
* `Schoenflies.QuantitativeReverseStage.diam_targetStar_lt_bound` — the uniform half of
  `prop:shrinking-stars` at this successor.
* `Schoenflies.TargetFaceMesh.refine` — subsequent forward transfers preserve the target
  face-mesh estimate.
-/

open Set

namespace Schoenflies

variable {γ : Type*} {S₀ : CellStructure γ} {C : Set Plane}
  {P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1)}

/-- A uniform mesh bound on the closed target 2-cells of a generated pair. -/
def TargetFaceMesh
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (bound : ℝ) : Prop :=
  ∀ {F : γ}, F ∈ P.str.faces → Metric.diam (closure (P.tgt.cell F)) < bound

namespace TargetFaceMesh

variable {T : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1)}
  {par : γ → γ} {bound : ℝ}

/-- A target face-mesh bound survives any compatible refinement. -/
theorem refine (hmesh : TargetFaceMesh P bound) (href : T.tgt.Refines P.tgt par) :
    TargetFaceMesh T bound := by
  intro F hF
  exact lt_of_le_of_lt
    (href.diam_cell_le P.tgt_isCellDecomposition
      (Plane.isBounded_closedSquare 0 1) (T.str.mem_cells_of_mem_faces hF))
    (hmesh (href.parent_mem_faces hF))

/-- In particular, direction (a) of finite transfer preserves the target mesh bound. -/
theorem forwardTransfer (hmesh : TargetFaceMesh P bound)
    {H : Graph Plane γ} {Hdraw : γ → ℝ → Plane}
    (h : IsTransferOf T P H Hdraw par) : TargetFaceMesh T bound :=
  hmesh.refine h.refines_tgt

/-- A target face-mesh estimate gives the corresponding factor-two bound on every star. -/
theorem diam_star_lt (hmesh : TargetFaceMesh P bound)
    {σ : γ} (hσ : σ ∈ P.str.cells) :
    Metric.diam (P.tgt.star σ) < 2 * bound :=
  P.tgt_isCellDecomposition.diam_star_lt P.str_combInvariants
    (Plane.isBounded_closedSquare 0 1) hσ
    (fun _ hF _ => hmesh hF)

end TargetFaceMesh

/-- The complete output of one quantitatively bounded reverse-transfer successor. -/
structure QuantitativeReverseStage
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (anchors : List Plane) (bound : ℝ) where
  /-- A finite exact segment presentation of the old target skeleton. -/
  cover : TargetSegmentCover P
  /-- The chosen overlay and transferred generated pair. -/
  overlay : TargetSegmentCover.MeshOverlayTransferData cover anchors
  /-- Half the requested bound leaves room for the factor two in the star estimate. -/
  delta_lt_half_bound : overlay.delta < bound / 2

namespace QuantitativeReverseStage

variable {anchors : List Plane} {bound : ℝ}
  (w : QuantitativeReverseStage P anchors bound)

/-- The generated pair at the new successor stage. -/
abbrev pair : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1) :=
  w.overlay.pair

/-- The common abstract parent map from the successor to the old stage. -/
abbrev parent : γ → γ := w.overlay.parent

/-- Reverse finite transfer supplies exactly the common transition interface used by the tower. -/
theorem transition : StageTransition w.pair P w.parent :=
  w.overlay.transfer.stageTransition

/-- Every target star at the successor has diameter below the prescribed bound. -/
theorem diam_targetStar_lt_bound {σ : γ} (hσ : σ ∈ w.pair.str.cells) :
    Metric.diam (w.pair.tgt.star σ) < bound := by
  have hstar := w.overlay.diam_targetStar_lt hσ
  linarith [w.delta_lt_half_bound]

/-- The stronger face-level estimate retained by later forward refinements. -/
theorem targetFaceMesh : TargetFaceMesh w.pair w.overlay.delta := by
  intro F hF
  exact w.overlay.diam_closure_targetFace_lt hF

end QuantitativeReverseStage

/-- **Quantitative reverse successor.** Every generated stage over the closed
Jordan domain admits a reverse transferred refinement whose target stars are smaller than any
specified positive bound. -/
theorem exists_quantitativeReverseStage [Infinite γ]
    (P : GeneratedPair S₀ C (C ∪ inside C) modelCurve (Plane.closedSquare 0 1))
    (hsep : IsSeparating C) (hcycle : S₀.OuterEdgesFormCycle)
    (anchors : List Plane) {bound : ℝ} (hbound : 0 < bound) :
    Nonempty (QuantitativeReverseStage P anchors bound) := by
  obtain ⟨Q⟩ := P.exists_targetSegmentCover
  have hhalf : 0 < bound / 2 := by positivity
  obtain ⟨w, hw⟩ := Q.exists_meshOverlayTransferData_lt_inside
    hsep hcycle anchors hhalf
  exact ⟨{ cover := Q, overlay := w, delta_lt_half_bound := hw }⟩

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/QuantitativeStages.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/SourceOverlay.lean ======
section


/-!
# Finite segment overlays on the source side

The outer source curve is deliberately not polygonal, but every nonouter source edge of a
generated pair is polygonal.  This module extracts an exact finite straight-segment cover of
that compact nonboundary carrier and overlays it with the local window grid.  It is the finite
geometric core of the forward half of the quantitative-refinement recursion.

## Blueprint

* `Schoenflies.SourceNonboundarySegmentCover` — an exact finite segment presentation of the
  current source nonboundary skeleton.
* `Schoenflies.GeneratedPair.exists_sourceNonboundarySegmentCover` — every generated pair has
  such a presentation.
* `Schoenflies.SourceNonboundarySegmentCover.localOverlay` — the old compact source core
  overlaid with one fine local grid.
* `Schoenflies.SourceNonboundarySegmentCover.LocalOverlayRelabeling.graph` — the finite inner
  overlay, freshly relabelled and adjoined to the old wild outer graph.
* `Schoenflies.SourceNonboundarySegmentCover.LocalOverlayRelabeling.isSourceExtension` — all
  local source-extension fields, leaving only the two global attachment properties explicit.
* `Schoenflies.SourceNonboundarySegmentCover.LocalOverlayRelabeling.
  isSourceExtension_of_source_connected_two_common` — the global properties follow from the
  carried source-connectedness invariant and two distinct common source/grid vertices.
-/

open Set
open scoped Graph

namespace Schoenflies

open Graph

namespace Graph

variable {β : Type*} {G H : Graph Plane β} {drawing drawing' : β → ℝ → Plane}

/-- Replacing a drawing by a pointwise equal parametrization on the graph's own edges preserves
all drawing axioms. -/
theorem isDrawing_congr_of_eqOn (h : G.IsDrawing drawing)
    (heq : ∀ {e : β}, e ∈ E(G) → drawing' e = drawing e) :
    G.IsDrawing drawing' where
  edge_param := by
    intro e he
    rw [heq he]
    exact h.edge_param he
  vertex_mem_edgeArc := by
    intro e x y v hxy hv hve
    rw [edgeArc, heq hxy.edge_mem] at hve
    exact h.vertex_mem_edgeArc hxy hv hve
  edge_inter := by
    intro e f he hf hef p hpe hpf
    rw [edgeArc, heq he] at hpe
    rw [edgeArc, heq hf] at hpf
    exact h.edge_inter he hf hef hpe hpf

/-- Compatible plane drawings whose carriers meet only at common vertices form a plane drawing
on their union. -/
theorem isDrawing_union_of_common_vertices (hG : G.IsDrawing drawing)
    (hH : H.IsDrawing drawing) (hcompat : G.Compatible H)
    (hcross : ∀ {p : Plane}, p ∈ pointSet G drawing → p ∈ pointSet H drawing →
      p ∈ V(G) ∧ p ∈ V(H)) :
    (G.union H).IsDrawing drawing := by
  have hGle : G ≤ G.union H := Graph.left_le_union _ _
  have hHle : H ≤ G.union H := hcompat.right_le_union
  have inc_of_mem (K : Graph Plane β) (hK : K.IsDrawing drawing)
      {e : β} (he : e ∈ E(K)) {p : Plane} (hpV : p ∈ V(K))
      (hpe : p ∈ edgeArc drawing e) : K.Inc e p := by
    obtain ⟨x, y, hxy⟩ := K.exists_isLink_of_mem_edgeSet he
    rcases hK.vertex_mem_edgeArc hxy hpV hpe with rfl | rfl
    · exact hxy.inc_left
    · exact hxy.inc_right
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases he with he | he
    · obtain ⟨hc, hi, hlink⟩ := hG.edge_param he
      exact ⟨hc, hi, hGle.isLink_mono hlink⟩
    · obtain ⟨hc, hi, hlink⟩ := hH.edge_param he
      exact ⟨hc, hi, hHle.isLink_mono hlink⟩
  · intro e x y v hxy hv hve
    rcases (hcompat.union_isLink).1 hxy with hxyG | hxyH
    · have hvG : v ∈ V(G) := by
        rcases hv with hvG | hvH
        · exact hvG
        · exact (hcross (Graph.edgeArc_subset_pointSet hxyG.edge_mem hve)
            (Graph.vertexSet_subset_pointSet hvH)).1
      exact hG.vertex_mem_edgeArc hxyG hvG hve
    · have hvH : v ∈ V(H) := by
        rcases hv with hvG | hvH
        · exact (hcross (Graph.vertexSet_subset_pointSet hvG)
            (Graph.edgeArc_subset_pointSet hxyH.edge_mem hve)).2
        · exact hvH
      exact hH.vertex_mem_edgeArc hxyH hvH hve
  · intro e f he hf hef p hpe hpf
    rcases he with heG | heH <;> rcases hf with hfG | hfH
    · obtain ⟨hpV, hpeInc, hpfInc⟩ := hG.edge_inter heG hfG hef hpe hpf
      exact ⟨Or.inl hpV, hpeInc.mono hGle, hpfInc.mono hGle⟩
    · obtain ⟨hpVG, hpVH⟩ := hcross
        (Graph.edgeArc_subset_pointSet heG hpe)
        (Graph.edgeArc_subset_pointSet hfH hpf)
      exact ⟨Or.inl hpVG, (inc_of_mem G hG heG hpVG hpe).mono hGle,
        (inc_of_mem H hH hfH hpVH hpf).mono hHle⟩
    · obtain ⟨hpVG, hpVH⟩ := hcross
        (Graph.edgeArc_subset_pointSet hfG hpf)
        (Graph.edgeArc_subset_pointSet heH hpe)
      exact ⟨Or.inl hpVG, (inc_of_mem H hH heH hpVH hpe).mono hHle,
        (inc_of_mem G hG hfG hpVG hpf).mono hGle⟩
    · obtain ⟨hpV, hpeInc, hpfInc⟩ := hH.edge_inter heH hfH hef hpe hpf
      exact ⟨Or.inr hpV, hpeInc.mono hHle, hpfInc.mono hHle⟩

/-- A nonempty walk in a plane drawing has connected geometric carrier. -/
theorem IsDrawing.isConnected_edgesCover_of_isWalk (h : G.IsDrawing drawing)
    {u v : Plane} {W : List β} (hW : G.IsWalk u W v) (hne : W ≠ []) :
    IsConnected (Graph.edgesCover drawing W) := by
  induction hW with
  | nil => exact (hne rfl).elim
  | @cons u w v e W hlink htail ih =>
      rw [Graph.edgesCover_cons]
      by_cases hWnil : W = []
      · subst W
        rw [Graph.edgesCover_nil, Set.union_empty]
        exact (h.edge_isArcBetween hlink).isArc.isConnected
      · apply IsConnected.union
          (Hs := (h.edge_isArcBetween hlink).isArc.isConnected)
          (Ht := ih hWnil)
        refine ⟨w, h.inc_mem_edgeArc hlink.inc_right, ?_⟩
        rw [← h.pointSet_pathGraphOf htail hWnil]
        apply Graph.vertexSet_subset_pointSet
        rw [Graph.pathGraphOf_vertexSet]
        exact Graph.mem_walkVertices_self

/-- The point set of a connected plane drawing is connected. -/
theorem IsDrawing.isConnected_pointSet (h : G.IsDrawing drawing) (hG : G.Connected) :
    IsConnected (Graph.pointSet G drawing) := by
  obtain ⟨c, hc⟩ := hG.nonempty
  have bridge : ∀ {u : Plane}, u ∈ V(G) →
      ∃ A : Set Plane, A ⊆ Graph.pointSet G drawing ∧ c ∈ A ∧ u ∈ A ∧ IsConnected A := by
    intro u hu
    by_cases hcu : c = u
    · subst u
      exact ⟨{c}, fun z hz => by
        rw [Set.mem_singleton_iff] at hz
        exact hz ▸ Graph.vertexSet_subset_pointSet hc,
        Set.mem_singleton c, Set.mem_singleton c, isConnected_singleton⟩
    · obtain ⟨W, hW⟩ := hG.reaches hc hu
      have hWne : W ≠ [] := by
        intro hnil
        subst W
        exact hcu hW.eq_of_nil
      have hsubset : Graph.edgesCover drawing W ⊆ Graph.pointSet G drawing := by
        intro z hz
        obtain ⟨e, heW, hze⟩ := Graph.mem_edgesCover_iff.1 hz
        exact Graph.edgeArc_subset_pointSet (hW.edge_mem heW) hze
      have hcW : c ∈ Graph.edgesCover drawing W := by
        rw [← h.pointSet_pathGraphOf hW hWne]
        apply Graph.vertexSet_subset_pointSet
        rw [Graph.pathGraphOf_vertexSet]
        exact Graph.mem_walkVertices_self
      have huW : u ∈ Graph.edgesCover drawing W := by
        rw [← h.pointSet_pathGraphOf hW hWne]
        apply Graph.vertexSet_subset_pointSet
        rw [Graph.pathGraphOf_vertexSet]
        exact hW.target_mem_walkVertices
      exact ⟨Graph.edgesCover drawing W, hsubset, hcW, huW,
        Schoenflies.Graph.IsDrawing.isConnected_edgesCover_of_isWalk h hW hWne⟩
  refine ⟨⟨c, Graph.vertexSet_subset_pointSet hc⟩, isPreconnected_of_forall c ?_⟩
  intro y hy
  rcases hy with hyV | hyE
  · obtain ⟨A, hA, hcA, hyA, hAconn⟩ := bridge hyV
    exact ⟨A, hA, hcA, hyA, hAconn.isPreconnected⟩
  · obtain ⟨e, he, hye⟩ := Set.mem_iUnion₂.1 hyE
    obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet he
    obtain ⟨A, hA, hcA, huA, hAconn⟩ := bridge huv.left_mem
    let B := Graph.edgeArc drawing e
    have hBconn : IsConnected B := (h.edge_isArcBetween huv).isArc.isConnected
    have huB : u ∈ B := h.inc_mem_edgeArc huv.inc_left
    refine ⟨A ∪ B, Set.union_subset hA (Graph.edgeArc_subset_pointSet he),
      Or.inl hcA, Or.inr hye, ?_⟩
    exact (IsConnected.union ⟨u, huA, huB⟩ hAconn hBconn).isPreconnected

end Graph

variable {γ : Type*} {S₀ : CellStructure γ}
  {srcOuter srcDom tgtOuter tgtDom : Set Plane}
  {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}

/-- A finite exact straight-segment presentation of the compact nonboundary source skeleton. -/
structure SourceNonboundarySegmentCover
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) where
  /-- The straight segments covering the nonboundary carrier. -/
  pieces : List Piece
  /-- No listed segment is degenerate. -/
  nondeg : ∀ Q ∈ pieces, Q.Nondeg
  /-- The listed segments occupy exactly the compact nonboundary source graph. -/
  cover_eq : cover pieces =
    Graph.pointSet P.sourceNonboundaryGraph P.src.drawing
  /-- Every listed segment came from one old nonouter source edge. -/
  source : ∀ Q ∈ pieces, ∃ e ∈ E(P.str.skel),
    e ∉ E(P.str.outerGraph) ∧ Q.seg ⊆ edgeArc P.src.drawing e

namespace GeneratedPair

/-- Every generated pair has a finite exact segment presentation of its compact polygonal
nonboundary source skeleton. -/
theorem exists_sourceNonboundarySegmentCover
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) :
    Nonempty (SourceNonboundarySegmentCover P) := by
  let G := P.sourceNonboundaryGraph
  have hdraw : G.IsDrawing P.src.drawing :=
    P.src.isDrawing.mono P.sourceNonboundaryGraph_le
  have hincident : ∀ z ∈ V(G), ∃ e, G.Inc e z := by
    intro z hz
    change z ∈ P.sourceNonboundaryVertices at hz
    obtain ⟨e, he, heOuter, hinc⟩ := hz
    obtain ⟨w, hlink⟩ := hinc
    have hz' : z ∈ P.sourceNonboundaryVertices :=
      ⟨e, he, heOuter, ⟨w, hlink⟩⟩
    have hw : w ∈ P.sourceNonboundaryVertices :=
      ⟨e, he, heOuter, hlink.inc_right⟩
    have hdeleted :
        (P.src.graph.deleteEdges E(P.str.outerGraph)).IsLink e z w := by
      rw [← Graph.restrict_edgeSet_sdiff_eq_deleteEdges, Graph.restrict_isLink]
      exact ⟨⟨he, heOuter⟩, hlink⟩
    exact ⟨e, w, hdeleted, hz', hw⟩
  have hpoly : ∀ e ∈ E(G), IsPolygonal (edgeArc P.src.drawing e) := by
    intro e he
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    have heDeleted : e ∈ E(P.src.graph.deleteEdges E(P.str.outerGraph)) :=
      hxy.1.edge_mem
    obtain ⟨heSrc, heOuter⟩ := Graph.mem_edgeSet_deleteEdges_iff.1 heDeleted
    have heAbstract : e ∈ E(P.str.skel) := by
      rwa [P.src.edgeSet_graph] at heSrc
    exact P.src_isWeaklyAdmissible.isPolygonal heAbstract heOuter
  obtain ⟨pieces, hnd, hcover, hsource⟩ :=
    hdraw.exists_segmentCover hpoly hincident
  refine ⟨⟨pieces, hnd, hcover, ?_⟩⟩
  intro Q hQ
  obtain ⟨e, heG, hsub⟩ := hsource Q hQ
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet heG
  have heDeleted : e ∈ E(P.src.graph.deleteEdges E(P.str.outerGraph)) :=
    hxy.1.edge_mem
  obtain ⟨heSrc, heOuter⟩ := Graph.mem_edgeSet_deleteEdges_iff.1 heDeleted
  exact ⟨e, by rwa [P.src.edgeSet_graph] at heSrc, heOuter, hsub⟩

end GeneratedPair

namespace SourceNonboundarySegmentCover

variable (Q : SourceNonboundarySegmentCover P)

/-- The two finite segment families in the source local-grid overlay. -/
noncomputable def localPieces (p : Plane) (s epsilon : ℝ) : List Piece :=
  Q.pieces ++ localGridEdges p s (localGridCount s epsilon)

/-- The compact old source core overlaid with a fine local grid.  Old nonboundary vertices and
any prescribed attachment points are retained as overlay vertices. -/
noncomputable def localOverlay (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) : Graph Plane Piece :=
  attachGraph (Q.localPieces p s epsilon)
    (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)

instance localOverlay_finite (p : Plane) (s epsilon : ℝ) (extra : List Plane) :
    (Q.localOverlay p s epsilon extra).Finite := attachGraph_finite _ _

/-- Every source segment of the local overlay is nondegenerate. -/
theorem localPieces_nondeg {p : Plane} {s epsilon : ℝ} (hs : 0 < s) :
    ∀ R ∈ Q.localPieces p s epsilon, R.Nondeg := by
  intro R hR
  rcases List.mem_append.1 hR with hR | hR
  · exact Q.nondeg R hR
  · exact localGridEdges_nondeg hs (one_le_localGridCount s epsilon) R hR

/-- The source local overlay is a finite straight-line plane graph. -/
theorem localOverlay_isDrawing {p : Plane} {s epsilon : ℝ} (hs : 0 < s)
    (extra : List Plane) :
    Graph.IsDrawing (Q.localOverlay p s epsilon extra) segmentDrawing :=
  attachGraph_isDrawing (Q.localPieces_nondeg hs) _

/-- The local overlay occupies exactly the old compact source core together with the grid. -/
theorem localOverlay_pointSet (p : Plane) (s epsilon : ℝ) (extra : List Plane) :
    Graph.pointSet (Q.localOverlay p s epsilon extra) segmentDrawing =
      Graph.pointSet P.sourceNonboundaryGraph P.src.drawing ∪
        cover (localGridEdges p s (localGridCount s epsilon)) := by
  rw [localOverlay, attachGraph_pointSet, localPieces, cover_append, Q.cover_eq]

/-- The whole old compact source core is retained by the local overlay. -/
theorem sourceCore_subset_localOverlay (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) :
    Graph.pointSet P.sourceNonboundaryGraph P.src.drawing ⊆
      Graph.pointSet (Q.localOverlay p s epsilon extra) segmentDrawing := by
  rw [Q.localOverlay_pointSet]
  exact subset_union_left

/-- The whole fine local grid is retained by the source overlay. -/
theorem localGrid_subset_localOverlay (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) :
    cover (localGridEdges p s (localGridCount s epsilon)) ⊆
      Graph.pointSet (Q.localOverlay p s epsilon extra) segmentDrawing := by
  rw [Q.localOverlay_pointSet]
  exact subset_union_right

/-- Every vertex of the raw local grid is retained as a vertex of the combined straight-line
overlay. -/
theorem localGridVertices_subset_localOverlay {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (extra : List Plane) :
    V(localGrid p s (localGridCount s epsilon)) ⊆
      V(Q.localOverlay p s epsilon extra) := by
  intro x hx
  rw [localGrid_eq, pieceListGraph_vertexSet] at hx
  simp only [endSet, Set.mem_ofPred_eq] at hx
  obtain ⟨R, hR, hxR⟩ := hx
  change x ∈ V(overlayGraph (Q.localPieces p s epsilon)
    (attachPoints (Q.localPieces p s epsilon)
      (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)))
  apply overlayGraph_mem_vertexSet_of_mem_cover (Q.localPieces_nondeg hs)
  · exact attachPoints_endsAreCut _ _ R
      (List.mem_append_right Q.pieces hR) x hxR
  · exact mem_cover_iff.2 ⟨R, List.mem_append_right Q.pieces hR, by
      rcases hxR with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _⟩

/-- Away from overlay vertices, an overlay edge meeting a raw local-grid edge is one of its
subdivision pieces. -/
theorem localOverlay_grid_edge_subset {p : Plane} {s epsilon : ℝ} (hs : 0 < s)
    (extra : List Plane) :
    ∀ {A : Piece}, A ∈ E(localGrid p s (localGridCount s epsilon)) → ∀ {R : Piece},
      R ∈ E(Q.localOverlay p s epsilon extra) →
      (edgeArc segmentDrawing R ∩
        (edgeArc segmentDrawing A \ V(Q.localOverlay p s epsilon extra))).Nonempty →
      edgeArc segmentDrawing R ⊆ edgeArc segmentDrawing A := by
  intro A hA R hR hmeet
  have hAList : A ∈ localGridEdges p s (localGridCount s epsilon) := by
    simpa only [localGrid_eq, pieceListGraph_mem_edgeSet] using hA
  obtain ⟨z, hzR, hzA, hznotOverlay⟩ := hmeet
  obtain ⟨R', hR', hzR', hR'A⟩ :=
    exists_overlayPiece_mem_subset
      (points := attachPoints (Q.localPieces p s epsilon)
        (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList))
      (P₀ := A) (List.mem_append_right Q.pieces hAList)
      (by rwa [edgeArc_segmentDrawing] at hzA)
  have hzR'Arc : z ∈ edgeArc segmentDrawing R' := by
    rwa [edgeArc_segmentDrawing]
  have hRR' : R = R' :=
    (Q.localOverlay_isDrawing hs extra).unique_edge_at
      hR hR' hznotOverlay hzR hzR'Arc
  rw [hRR', edgeArc_segmentDrawing, edgeArc_segmentDrawing]
  exact hR'A

/-- The straight-line local overlay contains a plane subdivision of the raw local grid. -/
theorem localGrid_isPlaneSubdivisionExtension {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (extra : List Plane) :
    IsPlaneSubdivisionExtension
      (localGrid p s (localGridCount s epsilon)) segmentDrawing
      (Q.localOverlay p s epsilon extra) segmentDrawing where
  finite := inferInstance
  oldIsDrawing := localGrid_isDrawing hs (one_le_localGridCount s epsilon)
  isDrawing := Q.localOverlay_isDrawing hs extra
  vertexSet_subset := Q.localGridVertices_subset_localOverlay hs extra
  pointSet_subset := by
    rw [localGrid_eq, pieceListGraph_pointSet]
    exact Q.localGrid_subset_localOverlay p s epsilon extra
  edge_subset := by
    intro A hA R hR hmeet
    exact Q.localOverlay_grid_edge_subset hs extra hA hR hmeet

/-- Every edge of the source local overlay is a subsegment either of the old nonboundary
source cover or of the local grid. -/
theorem localOverlay_edge_source {p : Plane} {s epsilon : ℝ} {extra : List Plane}
    {R : Piece} (hR : R ∈ E(Q.localOverlay p s epsilon extra)) :
    (∃ A ∈ Q.pieces, R.seg ⊆ A.seg) ∨
      ∃ A ∈ localGridEdges p s (localGridCount s epsilon), R.seg ⊆ A.seg := by
  change R ∈ overlayPieces (Q.localPieces p s epsilon)
    (attachPoints (Q.localPieces p s epsilon)
      (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)) at hR
  obtain ⟨R₀, hR₀, rfl⟩ := mem_overlayPieces.1 hR
  obtain ⟨A, hA, hsub, -⟩ := subdivide_subset _ _ R₀ hR₀
  rw [orientPiece_seg]
  rcases List.mem_append.1 hA with hA | hA
  · exact Or.inl ⟨A, hA, hsub⟩
  · exact Or.inr ⟨A, hA, hsub⟩

/-- Every vertex of the compact old source core is explicitly retained as a vertex of the
local overlay. -/
theorem sourceCoreVertices_subset_localOverlay {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (extra : List Plane) :
    V(P.sourceNonboundaryGraph) ⊆ V(Q.localOverlay p s epsilon extra) := by
  intro x hx
  change x ∈ V(overlayGraph (Q.localPieces p s epsilon)
    (attachPoints (Q.localPieces p s epsilon)
      (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)))
  apply overlayGraph_mem_vertexSet_of_mem_cover (Q.localPieces_nondeg hs)
  · apply mem_attachPoints_of_mem
    exact List.mem_append_right extra (by
      rw [Finset.mem_toList, mem_vertexFinset]
      exact hx)
  · rw [localPieces, cover_append, Q.cover_eq]
    exact Or.inl (Graph.vertexSet_subset_pointSet hx)

/-- Every old nonouter edge belongs to the compact source-core graph. -/
theorem sourceNonboundaryGraph_edge_mem {e : γ} (he : e ∈ E(P.str.skel))
    (heOuter : e ∉ E(P.str.outerGraph)) :
    e ∈ E(P.sourceNonboundaryGraph) := by
  obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
  have habSrc := hab.map P.src.pos
  have heSrc : e ∈ E(P.src.graph) := by rwa [P.src.edgeSet_graph]
  have hdeleted : (P.src.graph.deleteEdges E(P.str.outerGraph)).IsLink
      e (P.src.pos a) (P.src.pos b) := by
    rw [← Graph.restrict_edgeSet_sdiff_eq_deleteEdges, Graph.restrict_isLink]
    exact ⟨⟨heSrc, heOuter⟩, habSrc⟩
  have ha : P.src.pos a ∈ P.sourceNonboundaryVertices :=
    ⟨e, heSrc, heOuter, habSrc.inc_left⟩
  have hb : P.src.pos b ∈ P.sourceNonboundaryVertices :=
    ⟨e, heSrc, heOuter, habSrc.inc_right⟩
  exact ⟨P.src.pos a, P.src.pos b, hdeleted, ha, hb⟩

/-- Away from overlay vertices, an inner-overlay edge meeting an old open nonboundary edge is
one of that edge's subdivision pieces. -/
theorem localOverlay_edge_subset {p : Plane} {s epsilon : ℝ} (hs : 0 < s)
    (extra : List Plane) :
    ∀ {e : γ}, e ∈ E(P.str.skel) → e ∉ E(P.str.outerGraph) → ∀ {R : Piece},
      R ∈ E(Q.localOverlay p s epsilon extra) →
      (edgeArc segmentDrawing R ∩
        (P.src.cell e \ V(Q.localOverlay p s epsilon extra))).Nonempty →
      edgeArc segmentDrawing R ⊆ edgeArc P.src.drawing e := by
  intro e he heOuter R hR hmeet
  obtain ⟨z, hzR, hzCell, hznotOverlay⟩ := hmeet
  obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
  have hzOldArc : z ∈ edgeArc P.src.drawing e := by
    rw [P.src.cell_edge hab] at hzCell
    exact hzCell.1
  have hzCore : z ∈ Graph.pointSet P.sourceNonboundaryGraph P.src.drawing :=
    Graph.edgeArc_subset_pointSet
      (sourceNonboundaryGraph_edge_mem (P := P) he heOuter) hzOldArc
  have hzCover : z ∈ cover Q.pieces := by rwa [Q.cover_eq]
  obtain ⟨A, hA, hzA⟩ := ClosedPolygon.exists_of_mem_cover hzCover
  obtain ⟨g, hg, hgOuter, hAg⟩ := Q.source A hA
  have hzg : z ∈ edgeArc P.src.drawing g := hAg hzA
  have hznotOldVertex : z ∉ V(P.src.graph) := by
    intro hzV
    rcases P.src.isDrawing.vertex_mem_edgeArc (hab.map P.src.pos) hzV hzOldArc with
      hza | hzb
    · rw [P.src.cell_edge hab] at hzCell
      exact hzCell.2 (by simp [hza])
    · rw [P.src.cell_edge hab] at hzCell
      exact hzCell.2 (by simp [hzb])
  have heg : e = g := P.src.isDrawing.unique_edge_at
    (by change e ∈ E(P.str.skel); exact he)
    (by change g ∈ E(P.str.skel); exact hg)
    hznotOldVertex hzOldArc hzg
  have hAold : A.seg ⊆ edgeArc P.src.drawing e := by rwa [heg]
  obtain ⟨R', hR', hzR', hR'A⟩ :=
    exists_overlayPiece_mem_subset
      (points := attachPoints (Q.localPieces p s epsilon)
        (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList))
      (P₀ := A) (List.mem_append_left _ hA) hzA
  have hzR'Arc : z ∈ edgeArc segmentDrawing R' := by
    rwa [edgeArc_segmentDrawing]
  have hRR' : R = R' :=
    (Q.localOverlay_isDrawing hs extra).unique_edge_at
      hR hR' hznotOverlay hzR hzR'Arc
  rw [hRR', edgeArc_segmentDrawing]
  exact hR'A.trans hAold

/-! ### Containment in the source domain -/

/-- Every grid point with indices in range lies in the local grid's closed square. -/
theorem localGridPoint_mem_closedSquare {p : Plane} {s : ℝ} {k i j : ℕ}
    (hs : 0 < s) (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    gridPt (localGridX p s k) (localGridY p s k) i j ∈ Plane.closedSquare p s := by
  have hxmono := (localGridX_strictMono (p := p) hs hk).monotone
  have hymono := (localGridY_strictMono (p := p) hs hk).monotone
  rw [Plane.closedSquare_eq_inter]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, gridPt]
  constructor
  · constructor
    · calc
        p 0 - s = localGridX p s k 0 := (localGridX_zero p s k).symm
        _ ≤ localGridX p s k i := hxmono (Nat.zero_le i)
    · calc
        localGridX p s k i ≤ localGridX p s k k := hxmono hi
        _ = p 0 + s := localGridX_last hk
  · constructor
    · calc
        p 1 - s = localGridY p s k 0 := (localGridY_zero p s k).symm
        _ ≤ localGridY p s k j := hymono (Nat.zero_le j)
    · calc
        localGridY p s k j ≤ localGridY p s k k := hymono hj
        _ = p 1 + s := localGridY_last hk

/-- The complete local grid carrier lies in its closed square window. -/
theorem cover_localGridEdges_subset_closedSquare {p : Plane} {s : ℝ} {k : ℕ}
    (hs : 0 < s) (hk : 1 ≤ k) :
    cover (localGridEdges p s k) ⊆ Plane.closedSquare p s := by
  intro z hz
  obtain ⟨R, hR, hzR⟩ := mem_cover_iff.1 hz
  rcases (mem_gridEdges_iff hk hk).1 hR with
      ⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
  · exact (Plane.convex_closedSquare p s).segment_subset
      (localGridPoint_mem_closedSquare hs hk (by omega) hj)
      (localGridPoint_mem_closedSquare hs hk (by omega) hj) hzR
  · exact (Plane.convex_closedSquare p s).segment_subset
      (localGridPoint_mem_closedSquare hs hk hi (by omega))
      (localGridPoint_mem_closedSquare hs hk hi (by omega)) hzR

/-- If the closed local window lies in the source domain, then so does the complete finite
inner overlay of the old nonboundary source skeleton with that grid. -/
theorem localOverlay_pointSet_subset {p : Plane} {s epsilon : ℝ} (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom) (extra : List Plane) :
    Graph.pointSet (Q.localOverlay p s epsilon extra) segmentDrawing ⊆ srcDom := by
  rw [Q.localOverlay_pointSet]
  apply Set.union_subset
  · exact (Graph.pointSet_mono P.sourceNonboundaryGraph_le).trans
      P.src_isWeaklyAdmissible.skeletonSet_subset
  · exact (cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon)).trans hwindow

/-- Every edge of the finite inner overlay is polygonal and its nonvertex points lie in the
open source domain.  For an old nonouter edge, weak admissibility puts its open 1-cell in the
interior; if the old arc touches the wild boundary, the touching point is an old core vertex
and hence an overlay vertex.  Grid-sourced edges lie in the chosen interior window. -/
theorem localOverlay_edge_dichotomy {p : Plane} {s epsilon : ℝ} (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) (extra : List Plane) :
    ∀ {R : Piece}, R ∈ E(Q.localOverlay p s epsilon extra) →
      IsPolygonal (edgeArc segmentDrawing R) ∧
        edgeArc segmentDrawing R \ V(Q.localOverlay p s epsilon extra) ⊆
          srcDom \ srcOuter := by
  intro R hR
  refine ⟨by rw [edgeArc_segmentDrawing]; exact isPolygonal_segment _ _, ?_⟩
  intro x hx
  have hxSeg : x ∈ R.seg := by
    rw [← edgeArc_segmentDrawing]
    exact hx.1
  rcases Q.localOverlay_edge_source hR with hOld | hGrid
  · obtain ⟨A, hA, hRA⟩ := hOld
    obtain ⟨e, he, heNotOuter, hAe⟩ := Q.source A hA
    obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
    have hxe : x ∈ edgeArc P.src.drawing e := hAe (hRA hxSeg)
    have hxCell : x ∈ P.src.cell e := by
      rw [P.src.cell_edge hab]
      refine ⟨hxe, ?_⟩
      intro hxEnds
      have habSrc := hab.map P.src.pos
      rcases hxEnds with hxa | hxb
      · apply hx.2
        rw [hxa]
        apply Q.sourceCoreVertices_subset_localOverlay hs extra
        exact ⟨e, by rwa [P.src.edgeSet_graph], heNotOuter, habSrc.inc_left⟩
      · apply hx.2
        rw [hxb]
        apply Q.sourceCoreVertices_subset_localOverlay hs extra
        exact ⟨e, by rwa [P.src.edgeSet_graph], heNotOuter, habSrc.inc_right⟩
    exact P.src_isWeaklyAdmissible.cell_subset he heNotOuter hxCell
  · obtain ⟨A, hA, hRA⟩ := hGrid
    exact hwindow (cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon) (mem_cover_iff.2 ⟨A, hA, hRA hxSeg⟩))

/-- The compact nonboundary source carrier meets the wild outer curve only at vertices common
to the nonboundary and outer source graphs. -/
theorem sourceCore_inter_outer_vertices {x : Plane}
    (hxCore : x ∈ Graph.pointSet P.sourceNonboundaryGraph P.src.drawing)
    (hxOuter : x ∈ srcOuter) :
    x ∈ V(P.sourceNonboundaryGraph) ∧
      x ∈ V(P.str.outerGraph.map P.src.pos) := by
  have hxOuterSet : x ∈ P.src.outerSet := by
    rw [P.src_isWeaklyAdmissible.outerSet_eq]
    exact hxOuter
  change x ∈ Graph.pointSet (P.str.outerGraph.map P.src.pos) P.src.drawing at hxOuterSet
  have hxCoreV : x ∈ V(P.sourceNonboundaryGraph) := by
    rcases hxCore with hxV | hxE
    · exact hxV
    · obtain ⟨e, heCore, hxe⟩ := Set.mem_iUnion₂.1 hxE
      obtain ⟨a, b, habCore⟩ :=
        P.sourceNonboundaryGraph.exists_isLink_of_mem_edgeSet heCore
      have habSrc := P.sourceNonboundaryGraph_le.isLink_mono habCore
      have heDeleted : e ∈ E(P.src.graph.deleteEdges E(P.str.outerGraph)) :=
        habCore.1.edge_mem
      obtain ⟨heSrc, heNotOuter⟩ := Graph.mem_edgeSet_deleteEdges_iff.1 heDeleted
      have hxSrcV : x ∈ V(P.src.graph) := by
        rcases hxOuterSet with hxOuterV | hxOuterE
        · exact (P.str.outerGraph_le.map P.src.pos).vertexSet_mono hxOuterV
        · obtain ⟨f, hfOuterGraph, hxf⟩ := Set.mem_iUnion₂.1 hxOuterE
          have hfOuter : f ∈ E(P.str.outerGraph) := by
            rwa [Graph.edgeSet_map] at hfOuterGraph
          have hfSrc : f ∈ E(P.src.graph) := by
            rw [P.src.edgeSet_graph]
            exact P.str.outerGraph_le.edgeSet_mono hfOuter
          have hef : e ≠ f := fun hef => heNotOuter (hef ▸ hfOuter)
          exact (P.src.isDrawing.edge_inter heSrc hfSrc hef hxe hxf).1
      rcases P.src.isDrawing.vertex_mem_edgeArc habSrc hxSrcV hxe with hxa | hxb
      · exact hxa.symm ▸ habCore.left_mem
      · exact hxb.symm ▸ habCore.right_mem
  refine ⟨hxCoreV, ?_⟩
  rcases hxOuterSet with hxOuterV | hxOuterE
  · exact hxOuterV
  · obtain ⟨f, hfOuter, hxf⟩ := Set.mem_iUnion₂.1 hxOuterE
    obtain ⟨a, b, habOuter⟩ :=
      (P.str.outerGraph.map P.src.pos).exists_isLink_of_mem_edgeSet hfOuter
    have habSrc := (P.str.outerGraph_le.map P.src.pos).isLink_mono habOuter
    have hxSrcV := P.sourceNonboundaryGraph_le.vertexSet_mono hxCoreV
    rcases P.src.isDrawing.vertex_mem_edgeArc habSrc hxSrcV hxf with hxa | hxb
    · exact hxa.symm ▸ habOuter.left_mem
    · exact hxb.symm ▸ habOuter.right_mem

/-! ### Relabelling and adjoining the wild outer graph -/

/-- Fresh abstract edge names for the finite straight-line inner overlay. -/
structure LocalOverlayRelabeling (p : Plane) (s epsilon : ℝ) (extra : List Plane) where
  name : Piece → γ
  name_inj : InjOn name E(Q.localOverlay p s epsilon extra)
  name_fresh : ∀ R ∈ E(Q.localOverlay p s epsilon extra), name R ∉ P.str.cells

/-- An infinite cell-name type supplies a relabelling of the inner overlay disjoint from every
name already used by the current generated structure. -/
theorem exists_localOverlayRelabeling [Infinite γ]
    (p : Plane) (s epsilon : ℝ) (extra : List Plane) :
    Nonempty (Q.LocalOverlayRelabeling p s epsilon extra) := by
  obtain ⟨name, hname, hfresh⟩ := exists_finiteGraph_edgeRelabeling_avoiding γ
    (Q.localOverlay p s epsilon extra) P.str.cells P.str.finite_cells
  exact ⟨⟨name, hname, hfresh⟩⟩

namespace LocalOverlayRelabeling

variable {Q : SourceNonboundarySegmentCover P} {p : Plane} {s epsilon : ℝ}
  {extra : List Plane} (w : Q.LocalOverlayRelabeling p s epsilon extra)

/-- The old outer graph realized on the wild source curve. -/
abbrev outerGraph (_w : Q.LocalOverlayRelabeling p s epsilon extra) : Graph Plane γ :=
  P.str.outerGraph.map P.src.pos

/-- The finite inner overlay after allocation of fresh abstract edge names. -/
noncomputable abbrev innerGraph : Graph Plane γ :=
  (Q.localOverlay p s epsilon extra).relabelEdges w.name w.name_inj

/-- The mixed source extension graph. -/
noncomputable def graph : Graph Plane γ := w.outerGraph.union w.innerGraph

/-- The mixed drawing uses the original parametrizations on the wild outer edges and straight
segments on every freshly named inner edge. -/
noncomputable def drawing : γ → ℝ → Plane := by
  classical
  exact fun e =>
    if e ∈ E(P.str.outerGraph) then P.src.drawing e
    else (Q.localOverlay p s epsilon extra).relabelDrawing w.name segmentDrawing e

/-- The two edge families are disjoint and therefore compatible. -/
theorem compatible : w.outerGraph.Compatible w.innerGraph := by
  apply Graph.Compatible.of_disjoint_edgeSet
  rw [Set.disjoint_left, Graph.edgeSet_map, Graph.edgeSet_relabelEdges]
  intro e heOuter heInner
  obtain ⟨R, hR, hname⟩ := heInner
  rw [← hname] at heOuter
  exact w.name_fresh R hR
    (P.str.mem_cells_of_mem_edgeSet (P.str.outerGraph_le.edgeSet_mono heOuter))

/-- On an old outer edge the mixed drawing is the old source drawing. -/
theorem drawing_of_outer {e : γ} (he : e ∈ E(P.str.outerGraph)) :
    w.drawing e = P.src.drawing e := by simp [drawing, he]

/-- On an inner edge the mixed drawing is the relabelled straight-line drawing. -/
theorem drawing_of_inner {e : γ} (he : e ∈ E(w.innerGraph)) :
    w.drawing e =
      (Q.localOverlay p s epsilon extra).relabelDrawing w.name segmentDrawing e := by
  rw [drawing, ite_eq_right]
  obtain ⟨R, hR, rfl⟩ := he
  exact fun heOuter => w.name_fresh R hR
    (P.str.mem_cells_of_mem_edgeSet (P.str.outerGraph_le.edgeSet_mono heOuter))

/-- The mixed drawing restricts to a plane drawing on the old wild outer graph. -/
theorem outer_isDrawing : w.outerGraph.IsDrawing w.drawing := by
  apply Schoenflies.Graph.isDrawing_congr_of_eqOn
    (P.src.isDrawing.mono (P.str.outerGraph_le.map P.src.pos))
  intro e he
  apply w.drawing_of_outer
  rwa [Graph.edgeSet_map] at he

/-- The mixed drawing restricts to a plane drawing on the straight-line inner overlay. -/
theorem inner_isDrawing (hs : 0 < s) : w.innerGraph.IsDrawing w.drawing := by
  apply Schoenflies.Graph.isDrawing_congr_of_eqOn
    ((Q.localOverlay_isDrawing hs extra).relabelEdges w.name_inj)
  intro e he
  exact w.drawing_of_inner he

/-- The old outer part of the mixed graph occupies exactly the wild source curve. -/
theorem outer_pointSet : Graph.pointSet w.outerGraph w.drawing = srcOuter := by
  calc
    Graph.pointSet w.outerGraph w.drawing =
        Graph.pointSet w.outerGraph P.src.drawing := by
      apply Graph.pointSet_congr
      intro e he
      simpa only [Graph.edgeArc] using congrArg (fun f : ℝ → Plane => f '' unitInterval)
        (w.drawing_of_outer (by rwa [Graph.edgeSet_map] at he))
    _ = P.src.outerSet := rfl
    _ = srcOuter := P.src_isWeaklyAdmissible.outerSet_eq

/-- The inner part occupies exactly the finite straight-line local overlay. -/
theorem inner_pointSet :
    Graph.pointSet w.innerGraph w.drawing =
      Graph.pointSet (Q.localOverlay p s epsilon extra) segmentDrawing := by
  calc
    Graph.pointSet w.innerGraph w.drawing =
        Graph.pointSet w.innerGraph
          ((Q.localOverlay p s epsilon extra).relabelDrawing w.name segmentDrawing) := by
      apply Graph.pointSet_congr
      intro e he
      simpa only [Graph.edgeArc] using congrArg (fun f : ℝ → Plane => f '' unitInterval)
        (w.drawing_of_inner he)
    _ = Graph.pointSet (Q.localOverlay p s epsilon extra) segmentDrawing :=
      Graph.pointSet_relabelEdges w.name_inj

/-- The mixed outer/inner source graph is a plane drawing whenever the local window lies in
the open source domain. -/
theorem graph_isDrawing (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    w.graph.IsDrawing w.drawing := by
  apply Schoenflies.Graph.isDrawing_union_of_common_vertices
    w.outer_isDrawing (w.inner_isDrawing hs) w.compatible
  intro x hxOuter hxInner
  rw [w.outer_pointSet] at hxOuter
  rw [w.inner_pointSet, Q.localOverlay_pointSet] at hxInner
  rcases hxInner with hxCore | hxGrid
  · obtain ⟨hxCoreV, hxOuterV⟩ :=
      sourceCore_inter_outer_vertices (P := P) hxCore hxOuter
    refine ⟨hxOuterV, ?_⟩
    rw [Graph.vertexSet_relabelEdges]
    exact Q.sourceCoreVertices_subset_localOverlay hs extra hxCoreV
  · have hxWindow := cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon) hxGrid
    exact ((hwindow hxWindow).2 hxOuter).elim

/-- The mixed source graph is finite. -/
theorem graph_finite : w.graph.Finite where
  finite_vertexSet := by
    rw [graph, Graph.vertexSet_union, outerGraph, Graph.vertexSet_map,
      Graph.vertexSet_relabelEdges]
    exact ((P.str.finite_vertexSet.subset P.str.outerGraph_le.vertexSet_mono).image
      P.src.pos).union (Graph.finite_vertexSet (Q.localOverlay p s epsilon extra))
  finite_edgeSet := by
    rw [graph, Graph.edgeSet_union, outerGraph, Graph.edgeSet_map,
      Graph.edgeSet_relabelEdges]
    exact (P.str.finite_edgeSet.subset P.str.outerGraph_le.edgeSet_mono).union
      ((Graph.finite_edgeSet (Q.localOverlay p s epsilon extra)).image w.name)

/-- The mixed source graph occupies the wild outer curve, the old compact nonboundary
carrier, and the complete local grid. -/
theorem graph_pointSet :
    Graph.pointSet w.graph w.drawing =
      srcOuter ∪ (Graph.pointSet P.sourceNonboundaryGraph P.src.drawing ∪
        cover (localGridEdges p s (localGridCount s epsilon))) := by
  rw [graph, Graph.pointSet_union, w.outer_pointSet, w.inner_pointSet,
    Q.localOverlay_pointSet]

/-- The complete old source skeleton is retained by the mixed graph. -/
theorem sourceSkeleton_subset_graph :
    P.src.skeletonSet ⊆ Graph.pointSet w.graph w.drawing := by
  rw [P.skeletonSet_eq_sourceNonboundaryGraph_union, w.graph_pointSet]
  intro x hx
  rcases hx with hxCore | hxOuter
  · exact Or.inr (Or.inl hxCore)
  · exact Or.inl hxOuter

/-- Every old source vertex is explicitly retained as a mixed-graph vertex. -/
theorem sourceVertices_subset_graph (hs : 0 < s) :
    V(P.src.graph) ⊆ V(w.graph) := by
  intro x hx
  obtain ⟨z, hz, hzx, -⟩ :=
    P.src_isWeaklyAdmissible.isTwoConnected.hasThreeVertices.exists_ne_ne x x
  obtain ⟨D, hD⟩ :=
    P.src_isWeaklyAdmissible.isTwoConnected.connected.exists_isPath hx hz
  obtain ⟨e, heD, hinc⟩ :=
    hD.isWalk.exists_inc_source (hD.ne_nil (Ne.symm hzx))
  have heSrc : e ∈ E(P.src.graph) := hD.edge_mem heD
  by_cases heOuter : e ∈ E(P.str.outerGraph)
  · rw [graph, Graph.vertexSet_union]
    exact Or.inl
      (((P.str.outerGraph_le.map P.src.pos).inc_congr
        (by rwa [Graph.edgeSet_map])).2 hinc).vertex_mem
  · have hxCore : x ∈ V(P.sourceNonboundaryGraph) := by
      change x ∈ P.sourceNonboundaryVertices
      exact ⟨e, heSrc, heOuter, hinc⟩
    rw [graph, Graph.vertexSet_union]
    exact Or.inr (by
      rw [Graph.vertexSet_relabelEdges]
      exact Q.sourceCoreVertices_subset_localOverlay hs extra hxCore)

/-- The mixed source graph stays in the closed source domain. -/
theorem graph_pointSet_subset (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    Graph.pointSet w.graph w.drawing ⊆ srcDom := by
  rw [graph, Graph.pointSet_union]
  apply Set.union_subset
  · rw [w.outer_pointSet, ← P.src_isWeaklyAdmissible.outerSet_eq]
    exact (Graph.pointSet_mono (P.str.outerGraph_le.map P.src.pos)).trans
      P.src_isWeaklyAdmissible.skeletonSet_subset
  · rw [w.inner_pointSet]
    exact Q.localOverlay_pointSet_subset hs (hwindow.trans sdiff_subset) extra

/-- Every mixed edge is either an old outer edge on the wild curve or a polygonal inner edge
whose nonvertex points lie in the open source domain. -/
theorem graph_edge_dichotomy (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    ∀ {e : γ}, e ∈ E(w.graph) → edgeArc w.drawing e ⊆ srcOuter ∨
      (IsPolygonal (edgeArc w.drawing e) ∧
        edgeArc w.drawing e \ V(w.graph) ⊆ srcDom \ srcOuter) := by
  intro e he
  rcases he with heOuter | heInner
  · exact Or.inl (by
      intro x hx
      rw [← w.outer_pointSet]
      exact Graph.edgeArc_subset_pointSet heOuter hx)
  · obtain ⟨R, hR, rfl⟩ := heInner
    have hname : w.name R ∈ E(w.innerGraph) := ⟨R, hR, rfl⟩
    have hdrawing := w.drawing_of_inner hname
    have harc : edgeArc w.drawing (w.name R) = edgeArc segmentDrawing R := by
      calc
        edgeArc w.drawing (w.name R) =
            edgeArc ((Q.localOverlay p s epsilon extra).relabelDrawing
              w.name segmentDrawing) (w.name R) := by
          simpa only [Graph.edgeArc] using congrArg
            (fun f : ℝ → Plane => f '' unitInterval) hdrawing
        _ = edgeArc segmentDrawing R :=
          Graph.edgeArc_relabelDrawing w.name_inj hR
    rw [harc]
    obtain ⟨hpoly, hinterior⟩ := Q.localOverlay_edge_dichotomy hs hwindow extra hR
    refine Or.inr ⟨hpoly, ?_⟩
    intro x hx
    apply hinterior
    refine ⟨hx.1, ?_⟩
    intro hxVertex
    apply hx.2
    rw [graph, Graph.vertexSet_union]
    exact Or.inr (by rwa [Graph.vertexSet_relabelEdges])

/-- An edge of the mixed graph meeting an old open source edge away from mixed vertices is one
of that edge's subdivision pieces. -/
theorem graph_edge_subset (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    ∀ {e : γ}, e ∈ E(P.str.skel) → ∀ {f : γ}, f ∈ E(w.graph) →
      (edgeArc w.drawing f ∩ (P.src.cell e \ V(w.graph))).Nonempty →
      edgeArc w.drawing f ⊆ edgeArc P.src.drawing e := by
  intro e he f hf hmeet
  obtain ⟨z, hzf, hzCell, hznotGraph⟩ := hmeet
  obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
  have hze : z ∈ edgeArc P.src.drawing e := by
    rw [P.src.cell_edge hab] at hzCell
    exact hzCell.1
  rcases hf with hfOuter | hfInner
  · have hfAbstract : f ∈ E(P.str.outerGraph) := by
      rwa [Graph.edgeSet_map] at hfOuter
    have hzfSrc : z ∈ edgeArc P.src.drawing f := by
      have hdraw := w.drawing_of_outer hfAbstract
      simpa only [Graph.edgeArc] using
        (congrArg (fun g : ℝ → Plane => g '' unitInterval) hdraw ▸ hzf)
    have hznotOld : z ∉ V(P.src.graph) := fun hzOld =>
      hznotGraph (w.sourceVertices_subset_graph hs hzOld)
    have hef : e = f := P.src.isDrawing.unique_edge_at
      (by rw [Graph.edgeSet_map]; exact he)
      (by rw [Graph.edgeSet_map]; exact P.str.outerGraph_le.edgeSet_mono hfAbstract)
      hznotOld hze hzfSrc
    subst f
    have hdraw := w.drawing_of_outer hfAbstract
    rw [Graph.edgeArc, hdraw]
    intro y hy
    exact hy
  · obtain ⟨R, hR, rfl⟩ := hfInner
    have hname : w.name R ∈ E(w.innerGraph) := ⟨R, hR, rfl⟩
    have hdrawing := w.drawing_of_inner hname
    have harc : edgeArc w.drawing (w.name R) = edgeArc segmentDrawing R := by
      calc
        edgeArc w.drawing (w.name R) =
            edgeArc ((Q.localOverlay p s epsilon extra).relabelDrawing
              w.name segmentDrawing) (w.name R) := by
          simpa only [Graph.edgeArc] using congrArg
            (fun g : ℝ → Plane => g '' unitInterval) hdrawing
        _ = edgeArc segmentDrawing R :=
          Graph.edgeArc_relabelDrawing w.name_inj hR
    by_cases heOuter : e ∈ E(P.str.outerGraph)
    · exfalso
      have heMixed : e ∈ E(w.graph) := Or.inl (by
        rw [Graph.edgeSet_map]
        exact heOuter)
      have hne : e ≠ w.name R := fun heq =>
        w.name_fresh R hR (heq ▸ P.str.mem_cells_of_mem_edgeSet he)
      have hzeMixed : z ∈ edgeArc w.drawing e := by
        have hdraw := w.drawing_of_outer heOuter
        simpa only [Graph.edgeArc] using
          (congrArg (fun g : ℝ → Plane => g '' unitInterval) hdraw ▸ hze)
      have hzVertex :=
        (w.graph_isDrawing hs hwindow).edge_inter heMixed (Or.inr hname) hne
          hzeMixed hzf |>.1
      exact hznotGraph hzVertex
    · rw [harc]
      apply Q.localOverlay_edge_subset hs extra he heOuter hR
      refine ⟨z, harc ▸ hzf, hzCell, ?_⟩
      intro hzLocal
      apply hznotGraph
      rw [graph, Graph.vertexSet_union]
      exact Or.inr (by rwa [Graph.vertexSet_relabelEdges])

/-- The mixed graph contains a plane subdivision of the complete old source drawing. -/
theorem source_isPlaneSubdivisionExtension (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    IsPlaneSubdivisionExtension P.src.graph P.src.drawing w.graph w.drawing where
  finite := w.graph_finite
  oldIsDrawing := P.src.isDrawing
  isDrawing := w.graph_isDrawing hs hwindow
  vertexSet_subset := w.sourceVertices_subset_graph hs
  pointSet_subset := w.sourceSkeleton_subset_graph
  edge_subset := by
    intro e he f hf hmeet
    have heAbstract : e ∈ E(P.str.skel) := by
      simpa only [P.src.edgeSet_graph] using he
    obtain ⟨z, hzf, hze, hznot⟩ := hmeet
    obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet heAbstract
    apply w.graph_edge_subset hs hwindow heAbstract hf
    refine ⟨z, hzf, ?_, hznot⟩
    rw [P.src.cell_edge hab]
    refine ⟨hze, ?_⟩
    rintro (rfl | rfl)
    · exact hznot (w.sourceVertices_subset_graph hs (hab.map P.src.pos).left_mem)
    · exact hznot (w.sourceVertices_subset_graph hs (hab.map P.src.pos).right_mem)

/-- The trace of the old source skeleton in the mixed graph remains 2-connected. -/
theorem sourceTrace_isTwoConnected (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    (Graph.traceGraph w.graph w.drawing P.src.skeletonSet).IsTwoConnected :=
  (w.source_isPlaneSubdivisionExtension hs hwindow).trace_isTwoConnected
    P.src_isWeaklyAdmissible.isTwoConnected

/-- Every raw local-grid vertex is retained in the mixed graph. -/
theorem localGridVertices_subset_graph (hs : 0 < s) :
    V(localGrid p s (localGridCount s epsilon)) ⊆ V(w.graph) := by
  intro x hx
  rw [graph, Graph.vertexSet_union]
  exact Or.inr (by
    rw [Graph.vertexSet_relabelEdges]
    exact Q.localGridVertices_subset_localOverlay hs extra hx)

/-- The entire raw local-grid carrier is retained in the mixed graph. -/
theorem localGrid_subset_graph :
    Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing ⊆
      Graph.pointSet w.graph w.drawing := by
  rw [localGrid_eq, pieceListGraph_pointSet, w.graph_pointSet]
  intro x hx
  exact Or.inr (Or.inr hx)

/-- An edge of the mixed graph meeting a raw local-grid edge away from mixed vertices is a
subdivision piece of that grid edge.  An old outer edge cannot meet the grid at all because
the grid window is strictly inside the source domain. -/
theorem graph_grid_edge_subset (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    ∀ {A : Piece}, A ∈ E(localGrid p s (localGridCount s epsilon)) → ∀ {f : γ},
      f ∈ E(w.graph) →
      (edgeArc w.drawing f ∩
        (edgeArc segmentDrawing A \ V(w.graph))).Nonempty →
      edgeArc w.drawing f ⊆ edgeArc segmentDrawing A := by
  intro A hA f hf hmeet
  obtain ⟨z, hzf, hzA, hznotGraph⟩ := hmeet
  have hAList : A ∈ localGridEdges p s (localGridCount s epsilon) := by
    simpa only [localGrid_eq, pieceListGraph_mem_edgeSet] using hA
  have hzWindow : z ∈ Plane.closedSquare p s :=
    cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon)
      (mem_cover_iff.2 ⟨A, hAList, by rwa [edgeArc_segmentDrawing] at hzA⟩)
  rcases hf with hfOuter | hfInner
  · exfalso
    have hzOuter : z ∈ srcOuter := by
      rw [← w.outer_pointSet]
      exact Graph.edgeArc_subset_pointSet hfOuter hzf
    exact (hwindow hzWindow).2 hzOuter
  · obtain ⟨R, hR, rfl⟩ := hfInner
    have hname : w.name R ∈ E(w.innerGraph) := ⟨R, hR, rfl⟩
    have hdrawing := w.drawing_of_inner hname
    have harc : edgeArc w.drawing (w.name R) = edgeArc segmentDrawing R := by
      calc
        edgeArc w.drawing (w.name R) =
            edgeArc ((Q.localOverlay p s epsilon extra).relabelDrawing
              w.name segmentDrawing) (w.name R) := by
          simpa only [Graph.edgeArc] using congrArg
            (fun g : ℝ → Plane => g '' unitInterval) hdrawing
        _ = edgeArc segmentDrawing R :=
          Graph.edgeArc_relabelDrawing w.name_inj hR
    rw [harc]
    apply Q.localOverlay_grid_edge_subset hs extra hA hR
    refine ⟨z, harc ▸ hzf, hzA, ?_⟩
    intro hzLocal
    apply hznotGraph
    rw [graph, Graph.vertexSet_union]
    exact Or.inr (by rwa [Graph.vertexSet_relabelEdges])

/-- The mixed graph also contains a plane subdivision of the raw local grid. -/
theorem localGrid_isPlaneSubdivisionExtension (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    IsPlaneSubdivisionExtension
      (localGrid p s (localGridCount s epsilon)) segmentDrawing
      w.graph w.drawing where
  finite := w.graph_finite
  oldIsDrawing := localGrid_isDrawing hs (one_le_localGridCount s epsilon)
  isDrawing := w.graph_isDrawing hs hwindow
  vertexSet_subset := w.localGridVertices_subset_graph hs
  pointSet_subset := w.localGrid_subset_graph
  edge_subset := by
    intro A hA f hf hmeet
    exact w.graph_grid_edge_subset hs hwindow hA hf hmeet

/-- The local-grid trace inside the mixed graph remains 2-connected. -/
theorem localGridTrace_isTwoConnected (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    (Graph.traceGraph w.graph w.drawing
      (Graph.pointSet (localGrid p s (localGridCount s epsilon))
        segmentDrawing)).IsTwoConnected :=
  (w.localGrid_isPlaneSubdivisionExtension hs hwindow).trace_isTwoConnected
    (localGrid_isTwoConnected hs (one_le_localGridCount s epsilon))

/-- Two distinct mixed vertices lying on both the old source skeleton and the local grid make
the whole mixed graph 2-connected.  The two plane-subdivision traces are 2-connected and
together contain every mixed vertex. -/
theorem graph_isTwoConnected_of_two_common (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    {a b : Plane} (hab : a ≠ b) (haV : a ∈ V(w.graph)) (hbV : b ∈ V(w.graph))
    (haSource : a ∈ P.src.skeletonSet) (hbSource : b ∈ P.src.skeletonSet)
    (haGrid : a ∈ Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing)
    (hbGrid : b ∈ Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing) :
    w.graph.IsTwoConnected := by
  let T := Graph.traceGraph w.graph w.drawing P.src.skeletonSet
  let K := Graph.traceGraph w.graph w.drawing
    (Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing)
  have hT2 : T.IsTwoConnected := w.sourceTrace_isTwoConnected hs hwindow
  have hK2 : K.IsTwoConnected := w.localGridTrace_isTwoConnected hs hwindow
  have haT : a ∈ V(T) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨haV, haSource⟩
  have hbT : b ∈ V(T) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨hbV, hbSource⟩
  have haK : a ∈ V(K) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨haV, haGrid⟩
  have hbK : b ∈ V(K) := by
    rw [Graph.traceGraph_vertexSet]
    exact ⟨hbV, hbGrid⟩
  have hcompat : T.Compatible K :=
    Graph.Compatible.of_le_le (Graph.traceGraph_le _) (Graph.traceGraph_le _)
  have hU2 : (T.union K).IsTwoConnected :=
    hT2.union hcompat hK2 hab haT haK hbT hbK
  apply hU2.of_le_of_vertexSet_subset
    (Graph.union_le (Graph.traceGraph_le _) (Graph.traceGraph_le _))
  intro x hx
  rw [Graph.vertexSet_union]
  have hxPoint : x ∈ Graph.pointSet w.graph w.drawing :=
    Graph.vertexSet_subset_pointSet hx
  rw [w.graph_pointSet] at hxPoint
  rcases hxPoint with hxOuter | hxCore | hxGrid
  · exact Or.inl (by
      rw [Graph.traceGraph_vertexSet]
      exact ⟨hx, by
        rw [P.skeletonSet_eq_sourceNonboundaryGraph_union]
        exact Or.inr hxOuter⟩)
  · exact Or.inl (by
      rw [Graph.traceGraph_vertexSet]
      exact ⟨hx, by
        rw [P.skeletonSet_eq_sourceNonboundaryGraph_union]
        exact Or.inl hxCore⟩)
  · exact Or.inr (by
      rw [Graph.traceGraph_vertexSet, localGrid_eq, pieceListGraph_pointSet]
      exact ⟨hx, hxGrid⟩)

/-- If the old open source skeleton is connected and meets the local grid, then the mixed
carrier remains connected after the wild outer curve is removed. -/
theorem graph_isConnected_diff_of_source_connected (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected (P.src.skeletonSet \ srcOuter))
    (hmeet : ((P.src.skeletonSet \ srcOuter) ∩
      Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing).Nonempty) :
    IsConnected (Graph.pointSet w.graph w.drawing \ srcOuter) := by
  let Kset := Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing
  have hKconn : IsConnected Kset :=
    Schoenflies.Graph.IsDrawing.isConnected_pointSet
      (localGrid_isDrawing hs (one_le_localGridCount s epsilon))
      (localGrid_isTwoConnected hs (one_le_localGridCount s epsilon)).connected
  have hKmiss : Kset ⊆ srcOuterᶜ := by
    intro x hxK hxOuter
    have hxCover : x ∈ cover (localGridEdges p s (localGridCount s epsilon)) := by
      simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxK
    have hxWindow := cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon) hxCover
    exact (hwindow hxWindow).2 hxOuter
  have hcarrier : Graph.pointSet w.graph w.drawing \ srcOuter =
      (P.src.skeletonSet \ srcOuter) ∪ Kset := by
    ext x
    rw [Set.mem_sdiff, Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro ⟨hxGraph, hxNotOuter⟩
      rw [w.graph_pointSet] at hxGraph
      rcases hxGraph with hxOuter | hxCore | hxGrid
      · exact (hxNotOuter hxOuter).elim
      · exact Or.inl ⟨by
          rw [P.skeletonSet_eq_sourceNonboundaryGraph_union]
          exact Or.inl hxCore, hxNotOuter⟩
      · exact Or.inr (by
          simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxGrid)
    · rintro (⟨hxSource, hxNotOuter⟩ | hxK)
      · refine ⟨?_, hxNotOuter⟩
        rw [P.skeletonSet_eq_sourceNonboundaryGraph_union] at hxSource
        rw [w.graph_pointSet]
        rcases hxSource with hxCore | hxOuter
        · exact Or.inr (Or.inl hxCore)
        · exact Or.inl hxOuter
      · refine ⟨?_, hKmiss hxK⟩
        rw [w.graph_pointSet]
        exact Or.inr (Or.inr (by
          simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxK))
  rw [hcarrier]
  exact IsConnected.union hmeet hsource hKconn

/-- The mixed graph is a complete source extension once its two global attachment properties
are supplied.  All finiteness, drawing, subdivision, containment, and edge-geometry fields are
automatic from the exact source cover and the interior-window hypothesis. -/
theorem isSourceExtension (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (htwo : w.graph.IsTwoConnected)
    (hconnected : IsConnected (Graph.pointSet w.graph w.drawing \ srcOuter)) :
    IsSourceExtension P.src srcOuter srcDom w.graph w.drawing where
  finite := w.graph_finite
  isDrawing := w.graph_isDrawing hs hwindow
  isTwoConnected := htwo
  vertexSet_subset := w.sourceVertices_subset_graph hs
  skeletonSet_subset := w.sourceSkeleton_subset_graph
  edge_subset := by
    intro e he f hf hmeet
    exact w.graph_edge_subset hs hwindow he hf hmeet
  pointSet_subset := w.graph_pointSet_subset hs hwindow
  edge_dichotomy := by
    intro f hf
    exact w.graph_edge_dichotomy hs hwindow hf
  isConnected := hconnected

/-- With two common source/grid vertices, only connectedness off the wild outer curve remains
to obtain the complete source extension. -/
theorem isSourceExtension_of_two_common (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    {a b : Plane} (hab : a ≠ b) (haV : a ∈ V(w.graph)) (hbV : b ∈ V(w.graph))
    (haSource : a ∈ P.src.skeletonSet) (hbSource : b ∈ P.src.skeletonSet)
    (haGrid : a ∈ Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing)
    (hbGrid : b ∈ Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing)
    (hconnected : IsConnected (Graph.pointSet w.graph w.drawing \ srcOuter)) :
    IsSourceExtension P.src srcOuter srcDom w.graph w.drawing :=
  w.isSourceExtension hs hwindow
    (w.graph_isTwoConnected_of_two_common hs hwindow hab haV hbV
      haSource hbSource haGrid hbGrid)
    hconnected

/-- At an admissible stage, two distinct common source/grid vertices give the complete source
extension.  One common point joins the two connected carriers off the boundary; both common
vertices make their 2-connected subdivision traces glue. -/
theorem isSourceExtension_of_source_connected_two_common (hs : 0 < s)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected P.src.nonboundary)
    {a b : Plane} (hab : a ≠ b) (haV : a ∈ V(w.graph)) (hbV : b ∈ V(w.graph))
    (haSource : a ∈ P.src.skeletonSet) (hbSource : b ∈ P.src.skeletonSet)
    (haGrid : a ∈ Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing)
    (hbGrid : b ∈ Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing) :
    IsSourceExtension P.src srcOuter srcDom w.graph w.drawing := by
  have hsource' : IsConnected (P.src.skeletonSet \ srcOuter) := by
    rwa [P.src_nonboundary_eq] at hsource
  have haNotOuter : a ∉ srcOuter := by
    intro haOuter
    have haCover : a ∈ cover (localGridEdges p s (localGridCount s epsilon)) := by
      simpa only [localGrid_eq, pieceListGraph_pointSet] using haGrid
    have haWindow := cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon) haCover
    exact (hwindow haWindow).2 haOuter
  apply w.isSourceExtension_of_two_common hs hwindow hab haV hbV
    haSource hbSource haGrid hbGrid
  apply w.graph_isConnected_diff_of_source_connected hs hwindow hsource'
  exact ⟨a, ⟨haSource, haNotOuter⟩, haGrid⟩

end LocalOverlayRelabeling

end SourceNonboundarySegmentCover

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/SourceOverlay.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/SourceAttachment.lean ======
section


/-!
# Auxiliary-crosscut source overlays

A local window can miss the current skeleton, so the raw source/grid overlay need not have the
two common vertices required for 2-connectivity.  The degenerate cases of
`prop:local-grid-attachment` add one polygonal crosscut of the containing face.  This module
builds the corresponding finite straight-line inner overlay while keeping the original wild
outer curve separate.

## Blueprint

* `Schoenflies.SourceNonboundarySegmentCover.crosscutOverlay` — the old compact nonboundary
  carrier, one auxiliary crosscut, and the local grid in a single exact segment overlay.
* `crosscutOverlay_pointSet` — its exact carrier.
* `crosscutOverlay_isDrawing`, `crosscutOverlay_pointSet_subset`, and
  `crosscutOverlay_edge_dichotomy` — the local plane and domain geometry needed by finite
  transfer.
-/

open Set
open scoped Graph

namespace Schoenflies

open _root_.Schoenflies.Graph

variable {γ : Type*} {S₀ : CellStructure γ}
  {srcOuter srcDom tgtOuter tgtDom : Set Plane}
  {P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom}

/-- Every source face of a generated pair lies in the prescribed open source domain. -/
theorem GeneratedPair.src_face_subset_interior {F : γ} (hF : F ∈ P.str.faces) :
    P.src.cell F ⊆ srcDom \ srcOuter := by
  intro x hx
  refine ⟨P.src_isCellDecomposition.cell_subset_domain
    (P.str.mem_cells_of_mem_faces hF) hx, ?_⟩
  intro hxOuter
  have hxSkel : x ∈ P.src.skeletonSet := by
    rw [← P.src_isWeaklyAdmissible.outerSet_eq] at hxOuter
    exact P.src.outerSet_subset_skeletonSet hxOuter
  exact Set.disjoint_left.1
    (P.src.disjoint_cell_skeletonSet P.src_isCellDecomposition hF) hx hxSkel

/-- The geometric output of cutting a bounded source face along the line carrying a selected
grid edge.  The closed crosscut swallows that edge; its open part lies in the face and both ends
lie on the old source skeleton. -/
structure SourceFaceCrosscutData (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (F : γ) (A : Piece) where
  face_mem : F ∈ P.str.faces
  crosscut : Piece
  nondeg : crosscut.Nondeg
  left_mem_frontier : crosscut.1 ∈ frontier (P.src.cell F)
  right_mem_frontier : crosscut.2 ∈ frontier (P.src.cell F)
  left_mem_skeleton : crosscut.1 ∈ P.src.skeletonSet
  right_mem_skeleton : crosscut.2 ∈ P.src.skeletonSet
  interior_subset_face : crosscut.interior ⊆ P.src.cell F
  grid_subset : A.seg ⊆ crosscut.seg

namespace SourceFaceCrosscutData

variable {F : γ} {A : Piece}

/-- If the selected face has no wild-boundary points on its frontier, the entire closed
crosscut lies in the open source domain. -/
theorem seg_subset_interior (d : SourceFaceCrosscutData P F A)
    (hfrontier : frontier (P.src.cell F) ⊆ srcDom \ srcOuter) :
    d.crosscut.seg ⊆ srcDom \ srcOuter := by
  intro x hx
  by_cases hxLeft : x = d.crosscut.1
  · exact hfrontier (hxLeft ▸ d.left_mem_frontier)
  by_cases hxRight : x = d.crosscut.2
  · exact hfrontier (hxRight ▸ d.right_mem_frontier)
  exact P.src_face_subset_interior d.face_mem (d.interior_subset_face
      (mem_openSegment_of_ne_left_right (Ne.symm hxLeft) (Ne.symm hxRight) hx))

end SourceFaceCrosscutData

/-- A line through the relative interior of a selected grid edge in a bounded source face
produces the exact auxiliary-crosscut data used by the mixed source overlay. -/
theorem GeneratedPair.exists_sourceFaceCrosscutData {F : γ} {A : Piece}
    (hF : F ∈ P.str.faces) (hFbdd : Bornology.IsBounded (P.src.cell F))
    {a b y : Plane} (hab : a ≠ b)
    (hAline : A.interior ⊆ Plane.line a b ∩ P.src.cell F)
    (hy : y ∈ A.interior) :
    Nonempty (SourceFaceCrosscutData P F A) := by
  obtain ⟨q₀, q₁, hne, hq₀, hq₁, hinterior, -, hswallow⟩ :=
    exists_crosscut hab (P.src_isFaceJordan.isOpen hF) hFbdd (hAline hy)
  have hfrontier :=
    P.src_isCellDecomposition.frontier_cell_subset_skeletonSet P.src_isFaceJordan hF
  exact ⟨{
    face_mem := hF
    crosscut := (q₀, q₁)
    nondeg := hne
    left_mem_frontier := hq₀
    right_mem_frontier := hq₁
    left_mem_skeleton := hfrontier hq₀
    right_mem_skeleton := hfrontier hq₁
    interior_subset_face := hinterior
    grid_subset := seg_subset_crosscut hswallow hAline hy
  }⟩

/-- The exact geometry needed to adjoin a straight crosscut to a source drawing.  Its interior
is disjoint from the wild boundary; an endpoint is allowed on that boundary precisely when it
is already a source vertex (as happens after subdividing the endpoint into the old skeleton). -/
structure SourceCrosscutGeometry
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (J : Piece) : Prop where
  seg_subset_domain : J.seg ⊆ srcDom
  interior_subset : J.interior ⊆ srcDom \ srcOuter
  left_vertex_of_mem_outer : J.1 ∈ srcOuter → J.1 ∈ V(P.src.graph)
  right_vertex_of_mem_outer : J.2 ∈ srcOuter → J.2 ∈ V(P.src.graph)

namespace SourceCrosscutGeometry

/-- A crosscut whose complete closed segment lies in the open domain automatically satisfies
the boundary-endpoint condition. -/
theorem of_seg_subset_interior {J : Piece} (hJopen : J.seg ⊆ srcDom \ srcOuter) :
    SourceCrosscutGeometry P J where
  seg_subset_domain := hJopen.trans sdiff_subset
  interior_subset := (openSegment_subset_segment ℝ _ _).trans hJopen
  left_vertex_of_mem_outer h :=
    ((hJopen (left_mem_segment ℝ _ _)).2 h).elim
  right_vertex_of_mem_outer h :=
    ((hJopen (right_mem_segment ℝ _ _)).2 h).elim

end SourceCrosscutGeometry

/-- A source vertex lying on the realized outer set is already a vertex of the mapped outer
graph. -/
theorem GeneratedPair.sourceVertex_mem_outerGraph {x : Plane}
    (hxV : x ∈ V(P.src.graph)) (hxOuter : x ∈ srcOuter) :
    x ∈ V(P.str.outerGraph.map P.src.pos) := by
  rw [← P.src_isWeaklyAdmissible.outerSet_eq] at hxOuter
  rcases hxOuter with hxOuterV | hxOuterE
  · exact hxOuterV
  · obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.1 hxOuterE
    obtain ⟨a, b, hab⟩ :=
      (P.str.outerGraph.map P.src.pos).exists_isLink_of_mem_edgeSet he
    have habSrc := (P.str.outerGraph_le.map P.src.pos).isLink_mono hab
    rcases P.src.isDrawing.vertex_mem_edgeArc habSrc hxV hxe with rfl | rfl
    · exact hab.left_mem
    · exact hab.right_mem

/-- A face crosscut together with the preliminary matched subdivision that makes both of its
endpoints old source vertices.  This is the representation needed when either endpoint lands
in the interior of a wild outer edge. -/
structure RefinedSourceFaceCrosscutData
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom) (F : γ) (A : Piece) where
  crosscutData : SourceFaceCrosscutData P F A
  subdivision : GeneratedPair.SubdivideSetData P
    ({crosscutData.crosscut.1, crosscutData.crosscut.2} : Set Plane)
  geometry : SourceCrosscutGeometry subdivision.pair crosscutData.crosscut

/-- Every source-face crosscut admits a matched preliminary subdivision at its two endpoints.
The construction is harmless when an endpoint was already a vertex and essential when it lies
inside a wild outer edge. -/
theorem SourceFaceCrosscutData.exists_refinement [Infinite γ]
    {F : γ} {A : Piece} (d : SourceFaceCrosscutData P F A) :
    Nonempty (RefinedSourceFaceCrosscutData P F A) := by
  have hendsFinite : ({d.crosscut.1, d.crosscut.2} : Set Plane).Finite :=
    Set.toFinite _
  have hendsSource : ({d.crosscut.1, d.crosscut.2} : Set Plane) ⊆
      P.src.skeletonSet := by
    intro x hx
    rcases hx with rfl | hx
    · exact d.left_mem_skeleton
    · simpa only [Set.mem_singleton_iff] using hx ▸ d.right_mem_skeleton
  obtain ⟨r⟩ := P.exists_subdivideSetData hendsFinite hendsSource
  have hgeom : SourceCrosscutGeometry r.pair d.crosscut := by
    refine {
      seg_subset_domain := ?_
      interior_subset := ?_
      left_vertex_of_mem_outer := fun _ => r.vertexSet_subset
        (Set.mem_insert d.crosscut.1 {d.crosscut.2})
      right_vertex_of_mem_outer := fun _ => r.vertexSet_subset
        (Set.mem_insert_of_mem d.crosscut.1 (Set.mem_singleton d.crosscut.2))
    }
    · intro x hx
      by_cases hxLeft : x = d.crosscut.1
      · exact P.src_isWeaklyAdmissible.skeletonSet_subset
          (hxLeft ▸ d.left_mem_skeleton)
      by_cases hxRight : x = d.crosscut.2
      · exact P.src_isWeaklyAdmissible.skeletonSet_subset
          (hxRight ▸ d.right_mem_skeleton)
      exact (P.src_face_subset_interior d.face_mem
        (d.interior_subset_face
          (mem_openSegment_of_ne_left_right (Ne.symm hxLeft) (Ne.symm hxRight) hx))).1
    · exact d.interior_subset_face |>.trans (P.src_face_subset_interior d.face_mem)
  exact ⟨{
    crosscutData := d
    subdivision := r
    geometry := hgeom
  }⟩

namespace SourceNonboundarySegmentCover

variable (Q : SourceNonboundarySegmentCover P)

/-- The source pieces after adjoining one auxiliary crosscut and one local grid. -/
noncomputable def crosscutPieces (J : Piece) (p : Plane) (s epsilon : ℝ) : List Piece :=
  (Q.pieces ++ [J]) ++ localGridEdges p s (localGridCount s epsilon)

/-- The finite straight-line overlay of the old compact source core, an auxiliary crosscut,
and the local grid.  Old nonboundary vertices and prescribed points are retained. -/
noncomputable def crosscutOverlay (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) : Graph Plane Piece :=
  attachGraph (Q.crosscutPieces J p s epsilon)
    (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)

instance crosscutOverlay_finite (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) : (Q.crosscutOverlay J p s epsilon extra).Finite :=
  attachGraph_finite _ _

/-- Every source piece in the crosscut overlay is nondegenerate. -/
theorem crosscutPieces_nondeg {J : Piece} {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (hJ : J.Nondeg) :
    ∀ R ∈ Q.crosscutPieces J p s epsilon, R.Nondeg := by
  intro R hR
  rcases List.mem_append.1 hR with hR | hR
  · rcases List.mem_append.1 hR with hR | hR
    · exact Q.nondeg R hR
    · rw [List.mem_singleton] at hR
      subst R
      exact hJ
  · exact localGridEdges_nondeg hs (one_le_localGridCount s epsilon) R hR

/-- The auxiliary-crosscut overlay is a finite straight-line plane graph. -/
theorem crosscutOverlay_isDrawing {J : Piece} {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (hJ : J.Nondeg) (extra : List Plane) :
    Graph.IsDrawing (Q.crosscutOverlay J p s epsilon extra) segmentDrawing :=
  attachGraph_isDrawing (Q.crosscutPieces_nondeg hs hJ) _

/-- The crosscut overlay occupies exactly the old compact source carrier, the auxiliary
segment, and the local grid. -/
theorem crosscutOverlay_pointSet (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) :
    Graph.pointSet (Q.crosscutOverlay J p s epsilon extra) segmentDrawing =
      (Graph.pointSet P.sourceNonboundaryGraph P.src.drawing ∪ J.seg) ∪
        cover (localGridEdges p s (localGridCount s epsilon)) := by
  rw [crosscutOverlay, attachGraph_pointSet, crosscutPieces, cover_append,
    cover_append, Q.cover_eq]
  simp only [cover_cons, cover_nil, Set.union_empty]

/-- The old compact source core survives in the auxiliary-crosscut overlay. -/
theorem sourceCore_subset_crosscutOverlay (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) :
    Graph.pointSet P.sourceNonboundaryGraph P.src.drawing ⊆
      Graph.pointSet (Q.crosscutOverlay J p s epsilon extra) segmentDrawing := by
  rw [Q.crosscutOverlay_pointSet]
  exact subset_union_left.trans subset_union_left

/-- The entire auxiliary segment survives in the overlay. -/
theorem crosscut_subset_crosscutOverlay (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) :
    J.seg ⊆ Graph.pointSet (Q.crosscutOverlay J p s epsilon extra) segmentDrawing := by
  rw [Q.crosscutOverlay_pointSet]
  exact subset_union_right.trans subset_union_left

/-- The entire local grid survives in the auxiliary-crosscut overlay. -/
theorem localGrid_subset_crosscutOverlay (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) :
    cover (localGridEdges p s (localGridCount s epsilon)) ⊆
      Graph.pointSet (Q.crosscutOverlay J p s epsilon extra) segmentDrawing := by
  rw [Q.crosscutOverlay_pointSet]
  exact subset_union_right

/-- Every old compact-core vertex is retained by the auxiliary-crosscut overlay. -/
theorem sourceCoreVertices_subset_crosscutOverlay {J : Piece} {p : Plane}
    {s epsilon : ℝ} (hs : 0 < s) (hJ : J.Nondeg) (extra : List Plane) :
    V(P.sourceNonboundaryGraph) ⊆ V(Q.crosscutOverlay J p s epsilon extra) := by
  intro x hx
  change x ∈ V(overlayGraph (Q.crosscutPieces J p s epsilon)
    (attachPoints (Q.crosscutPieces J p s epsilon)
      (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)))
  apply overlayGraph_mem_vertexSet_of_mem_cover (Q.crosscutPieces_nondeg hs hJ)
  · apply mem_attachPoints_of_mem
    exact List.mem_append_right extra (by
      rw [Finset.mem_toList, Graph.mem_vertexFinset]
      exact hx)
  · rw [crosscutPieces, cover_append, cover_append, Q.cover_eq]
    exact Or.inl (Or.inl (Graph.vertexSet_subset_pointSet hx))

/-- Both endpoints of the auxiliary crosscut are overlay vertices. -/
theorem crosscutEnds_subset_crosscutOverlay {J : Piece} {p : Plane}
    {s epsilon : ℝ} (hs : 0 < s) (hJ : J.Nondeg) (extra : List Plane) :
    ({J.1, J.2} : Set Plane) ⊆ V(Q.crosscutOverlay J p s epsilon extra) := by
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  change x ∈ V(overlayGraph (Q.crosscutPieces J p s epsilon)
    (attachPoints (Q.crosscutPieces J p s epsilon)
      (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)))
  apply overlayGraph_mem_vertexSet_of_mem_cover (Q.crosscutPieces_nondeg hs hJ)
  · exact attachPoints_endsAreCut _ _ J
      (List.mem_append_left _ (List.mem_append_right Q.pieces (List.mem_singleton_self J)))
      x hx
  · exact mem_cover_iff.2 ⟨J,
      List.mem_append_left _ (List.mem_append_right Q.pieces (List.mem_singleton_self J)), by
        rcases hx with rfl | rfl
        · exact left_mem_segment ℝ _ _
        · exact right_mem_segment ℝ _ _⟩

/-- Every raw local-grid vertex is retained by the auxiliary-crosscut overlay. -/
theorem localGridVertices_subset_crosscutOverlay {J : Piece} {p : Plane}
    {s epsilon : ℝ} (hs : 0 < s) (hJ : J.Nondeg) (extra : List Plane) :
    V(localGrid p s (localGridCount s epsilon)) ⊆
      V(Q.crosscutOverlay J p s epsilon extra) := by
  intro x hx
  rw [localGrid_eq, pieceListGraph_vertexSet] at hx
  simp only [endSet, Set.mem_ofPred_eq] at hx
  obtain ⟨R, hR, hxR⟩ := hx
  change x ∈ V(overlayGraph (Q.crosscutPieces J p s epsilon)
    (attachPoints (Q.crosscutPieces J p s epsilon)
      (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)))
  apply overlayGraph_mem_vertexSet_of_mem_cover (Q.crosscutPieces_nondeg hs hJ)
  · exact attachPoints_endsAreCut _ _ R
      (List.mem_append_right (Q.pieces ++ [J]) hR) x hxR
  · exact mem_cover_iff.2 ⟨R, List.mem_append_right (Q.pieces ++ [J]) hR, by
      rcases hxR with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _⟩

/-- Every overlay edge is cut from the old compact cover, the auxiliary crosscut, or the local
grid. -/
theorem crosscutOverlay_edge_source {J : Piece} {p : Plane} {s epsilon : ℝ}
    {extra : List Plane} {R : Piece} (hR : R ∈ E(Q.crosscutOverlay J p s epsilon extra)) :
    (∃ A ∈ Q.pieces, R.seg ⊆ A.seg) ∨
      R.seg ⊆ J.seg ∨
        ∃ A ∈ localGridEdges p s (localGridCount s epsilon), R.seg ⊆ A.seg := by
  change R ∈ overlayPieces (Q.crosscutPieces J p s epsilon)
    (attachPoints (Q.crosscutPieces J p s epsilon)
      (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList)) at hR
  obtain ⟨R₀, hR₀, rfl⟩ := mem_overlayPieces.1 hR
  obtain ⟨A, hA, hsub, -⟩ := subdivide_subset _ _ R₀ hR₀
  rw [orientPiece_seg]
  rcases List.mem_append.1 hA with hA | hGrid
  · rcases List.mem_append.1 hA with hOld | hCrosscut
    · exact Or.inl ⟨A, hOld, hsub⟩
    · rw [List.mem_singleton] at hCrosscut
      exact Or.inr (Or.inl (hCrosscut ▸ hsub))
  · exact Or.inr (Or.inr ⟨A, hGrid, hsub⟩)

/-- If both the crosscut and the window lie in the open source domain, the entire auxiliary
overlay lies in the closed source domain. -/
theorem crosscutOverlay_pointSet_subset {J : Piece} {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (hJdom : J.seg ⊆ srcDom)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) (extra : List Plane) :
    Graph.pointSet (Q.crosscutOverlay J p s epsilon extra) segmentDrawing ⊆ srcDom := by
  rw [Q.crosscutOverlay_pointSet]
  apply Set.union_subset
  · apply Set.union_subset
    · exact (Graph.pointSet_mono P.sourceNonboundaryGraph_le).trans
        P.src_isWeaklyAdmissible.skeletonSet_subset
    · exact hJdom
  · exact (cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon)).trans (hwindow.trans sdiff_subset)

/-- Every auxiliary-overlay edge is polygonal and has all nonvertex points in the open source
domain. -/
theorem crosscutOverlay_edge_dichotomy {J : Piece} {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (hJ : J.Nondeg) (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) (extra : List Plane) :
    ∀ {R : Piece}, R ∈ E(Q.crosscutOverlay J p s epsilon extra) →
      IsPolygonal (_root_.Graph.edgeArc segmentDrawing R) ∧
        _root_.Graph.edgeArc segmentDrawing R \ V(Q.crosscutOverlay J p s epsilon extra) ⊆
          srcDom \ srcOuter := by
  intro R hR
  refine ⟨by rw [edgeArc_segmentDrawing]; exact isPolygonal_segment _ _, ?_⟩
  intro x hx
  have hxSeg : x ∈ R.seg := by
    rw [← edgeArc_segmentDrawing]
    exact hx.1
  rcases Q.crosscutOverlay_edge_source hR with hOld | hCrosscut | hGrid
  · obtain ⟨A, hA, hRA⟩ := hOld
    obtain ⟨e, he, heNotOuter, hAe⟩ := Q.source A hA
    obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
    have hxe : x ∈ _root_.Graph.edgeArc P.src.drawing e := hAe (hRA hxSeg)
    have hxCell : x ∈ P.src.cell e := by
      rw [P.src.cell_edge hab]
      refine ⟨hxe, ?_⟩
      intro hxEnds
      have habSrc := hab.map P.src.pos
      rcases hxEnds with hxa | hxb
      · apply hx.2
        rw [hxa]
        apply Q.sourceCoreVertices_subset_crosscutOverlay hs hJ extra
        exact ⟨e, by rwa [P.src.edgeSet_graph], heNotOuter, habSrc.inc_left⟩
      · apply hx.2
        rw [hxb]
        apply Q.sourceCoreVertices_subset_crosscutOverlay hs hJ extra
        exact ⟨e, by rwa [P.src.edgeSet_graph], heNotOuter, habSrc.inc_right⟩
    exact P.src_isWeaklyAdmissible.cell_subset he heNotOuter hxCell
  · have hxLeft : x ≠ J.1 := by
      intro h
      apply hx.2
      rw [h]
      exact Q.crosscutEnds_subset_crosscutOverlay hs hJ extra
        (Set.mem_insert J.1 {J.2})
    have hxRight : x ≠ J.2 := by
      intro h
      apply hx.2
      rw [h]
      exact Q.crosscutEnds_subset_crosscutOverlay hs hJ extra
        (Set.mem_insert_of_mem J.1 (Set.mem_singleton J.2))
    exact hJgeom.interior_subset
      (mem_openSegment_of_ne_left_right (Ne.symm hxLeft) (Ne.symm hxRight)
        (hCrosscut hxSeg))
  · obtain ⟨A, hA, hRA⟩ := hGrid
    exact hwindow (cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon)
      (mem_cover_iff.2 ⟨A, hA, hRA hxSeg⟩))

/-- Away from overlay vertices, an auxiliary-overlay edge meeting an old open nonboundary edge
is one of that edge's subdivision pieces. -/
theorem crosscutOverlay_edge_subset {J : Piece} {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (hJ : J.Nondeg) (extra : List Plane) :
    ∀ {e : γ}, e ∈ E(P.str.skel) → e ∉ E(P.str.outerGraph) → ∀ {R : Piece},
      R ∈ E(Q.crosscutOverlay J p s epsilon extra) →
      (_root_.Graph.edgeArc segmentDrawing R ∩
        (P.src.cell e \ V(Q.crosscutOverlay J p s epsilon extra))).Nonempty →
      _root_.Graph.edgeArc segmentDrawing R ⊆
        _root_.Graph.edgeArc P.src.drawing e := by
  intro e he heOuter R hR hmeet
  obtain ⟨z, hzR, hzCell, hznotOverlay⟩ := hmeet
  obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
  have hzOldArc : z ∈ _root_.Graph.edgeArc P.src.drawing e := by
    rw [P.src.cell_edge hab] at hzCell
    exact hzCell.1
  have hzCore : z ∈ Graph.pointSet P.sourceNonboundaryGraph P.src.drawing :=
    Graph.edgeArc_subset_pointSet
      (sourceNonboundaryGraph_edge_mem (P := P) he heOuter) hzOldArc
  have hzCover : z ∈ cover Q.pieces := by rwa [Q.cover_eq]
  obtain ⟨A, hA, hzA⟩ := ClosedPolygon.exists_of_mem_cover hzCover
  obtain ⟨g, hg, -, hAg⟩ := Q.source A hA
  have hzg : z ∈ _root_.Graph.edgeArc P.src.drawing g := hAg hzA
  have hznotOldVertex : z ∉ V(P.src.graph) := by
    intro hzV
    rcases P.src.isDrawing.vertex_mem_edgeArc (hab.map P.src.pos) hzV hzOldArc with
      hza | hzb
    · rw [P.src.cell_edge hab] at hzCell
      exact hzCell.2 (by simp [hza])
    · rw [P.src.cell_edge hab] at hzCell
      exact hzCell.2 (by simp [hzb])
  have heg : e = g := P.src.isDrawing.unique_edge_at
    (by change e ∈ E(P.str.skel); exact he)
    (by change g ∈ E(P.str.skel); exact hg)
    hznotOldVertex hzOldArc hzg
  have hAold : A.seg ⊆ _root_.Graph.edgeArc P.src.drawing e := by rwa [heg]
  obtain ⟨R', hR', hzR', hR'A⟩ :=
    exists_overlayPiece_mem_subset
      (points := attachPoints (Q.crosscutPieces J p s epsilon)
        (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList))
      (P₀ := A)
      (List.mem_append_left _ (List.mem_append_left [J] hA)) hzA
  have hzR'Arc : z ∈ _root_.Graph.edgeArc segmentDrawing R' := by
    rwa [edgeArc_segmentDrawing]
  have hRR' : R = R' :=
    (Q.crosscutOverlay_isDrawing hs hJ extra).unique_edge_at
      hR hR' hznotOverlay hzR hzR'Arc
  rw [hRR', edgeArc_segmentDrawing]
  exact hR'A.trans hAold

/-- Away from overlay vertices, an auxiliary-overlay edge meeting a raw local-grid edge is one
of that edge's subdivision pieces. -/
theorem crosscutOverlay_grid_edge_subset {J : Piece} {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (hJ : J.Nondeg) (extra : List Plane) :
    ∀ {A : Piece}, A ∈ E(localGrid p s (localGridCount s epsilon)) → ∀ {R : Piece},
      R ∈ E(Q.crosscutOverlay J p s epsilon extra) →
      (_root_.Graph.edgeArc segmentDrawing R ∩
        (_root_.Graph.edgeArc segmentDrawing A \
          V(Q.crosscutOverlay J p s epsilon extra))).Nonempty →
      _root_.Graph.edgeArc segmentDrawing R ⊆
        _root_.Graph.edgeArc segmentDrawing A := by
  intro A hA R hR hmeet
  have hAList : A ∈ localGridEdges p s (localGridCount s epsilon) := by
    simpa only [localGrid_eq, pieceListGraph_mem_edgeSet] using hA
  obtain ⟨z, hzR, hzA, hznotOverlay⟩ := hmeet
  obtain ⟨R', hR', hzR', hR'A⟩ :=
    exists_overlayPiece_mem_subset
      (points := attachPoints (Q.crosscutPieces J p s epsilon)
        (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList))
      (P₀ := A) (List.mem_append_right (Q.pieces ++ [J]) hAList)
      (by rwa [edgeArc_segmentDrawing] at hzA)
  have hzR'Arc : z ∈ _root_.Graph.edgeArc segmentDrawing R' := by
    rwa [edgeArc_segmentDrawing]
  have hRR' : R = R' :=
    (Q.crosscutOverlay_isDrawing hs hJ extra).unique_edge_at
      hR hR' hznotOverlay hzR hzR'Arc
  rw [hRR', edgeArc_segmentDrawing, edgeArc_segmentDrawing]
  exact hR'A

/-- Away from overlay vertices, an edge meeting the auxiliary crosscut is one of the
crosscut's subdivision pieces. -/
theorem crosscutOverlay_crosscut_edge_subset {J : Piece} {p : Plane} {s epsilon : ℝ}
    (hs : 0 < s) (hJ : J.Nondeg) (extra : List Plane) :
    ∀ {R : Piece}, R ∈ E(Q.crosscutOverlay J p s epsilon extra) →
      (_root_.Graph.edgeArc segmentDrawing R ∩
        (_root_.Graph.edgeArc segmentDrawing J \
          V(Q.crosscutOverlay J p s epsilon extra))).Nonempty →
      _root_.Graph.edgeArc segmentDrawing R ⊆
        _root_.Graph.edgeArc segmentDrawing J := by
  intro R hR hmeet
  obtain ⟨z, hzR, hzJ, hznotOverlay⟩ := hmeet
  obtain ⟨R', hR', hzR', hR'J⟩ :=
    exists_overlayPiece_mem_subset
      (points := attachPoints (Q.crosscutPieces J p s epsilon)
        (extra ++ P.sourceNonboundaryGraph.vertexFinset.toList))
      (P₀ := J)
      (List.mem_append_left _
        (List.mem_append_right Q.pieces (List.mem_singleton_self J)))
      (by rwa [edgeArc_segmentDrawing] at hzJ)
  have hzR'Arc : z ∈ _root_.Graph.edgeArc segmentDrawing R' := by
    rwa [edgeArc_segmentDrawing]
  have hRR' : R = R' :=
    (Q.crosscutOverlay_isDrawing hs hJ extra).unique_edge_at
      hR hR' hznotOverlay hzR hzR'Arc
  rw [hRR', edgeArc_segmentDrawing, edgeArc_segmentDrawing]
  exact hR'J

/-- The auxiliary straight-line overlay contains a plane subdivision of the raw local grid. -/
theorem crosscutOverlay_localGrid_isPlaneSubdivisionExtension
    {J : Piece} {p : Plane} {s epsilon : ℝ} (hs : 0 < s) (hJ : J.Nondeg)
    (extra : List Plane) :
    IsPlaneSubdivisionExtension
      (localGrid p s (localGridCount s epsilon)) segmentDrawing
      (Q.crosscutOverlay J p s epsilon extra) segmentDrawing where
  finite := inferInstance
  oldIsDrawing := localGrid_isDrawing hs (one_le_localGridCount s epsilon)
  isDrawing := Q.crosscutOverlay_isDrawing hs hJ extra
  vertexSet_subset := Q.localGridVertices_subset_crosscutOverlay hs hJ extra
  pointSet_subset := by
    rw [localGrid_eq, pieceListGraph_pointSet]
    exact Q.localGrid_subset_crosscutOverlay J p s epsilon extra
  edge_subset := by
    intro A hA R hR hmeet
    exact Q.crosscutOverlay_grid_edge_subset hs hJ extra hA hR hmeet

/-- A single nondegenerate straight segment, with its two ends as vertices, is a plane
drawing. -/
theorem pieceListGraph_single_isDrawing {J : Piece} (hJ : J.Nondeg) :
    _root_.Graph.IsDrawing (pieceListGraph [J]) segmentDrawing where
  edge_param := by
    intro R hR
    rw [pieceListGraph_mem_edgeSet, List.mem_singleton] at hR
    subst R
    refine ⟨AffineMap.lineMap_continuous.continuousOn, injOn_lineMap hJ, ?_⟩
    simp [segmentDrawing]
  vertex_mem_edgeArc := by
    intro R x y v hR hv _
    rw [pieceListGraph_isLink] at hR
    obtain ⟨hRJ, hxy⟩ := hR
    rw [List.mem_singleton] at hRJ
    subst R
    rw [pieceListGraph_vertexSet] at hv
    obtain ⟨A, hAJ, hvA⟩ := hv
    rw [List.mem_singleton] at hAJ
    subst A
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hvA
    · exact hvA.symm
  edge_inter := by
    intro R A hR hA hne
    rw [pieceListGraph_mem_edgeSet, List.mem_singleton] at hR hA
    exact (hne (hR.trans hA.symm)).elim

/-! ### Fresh relabelling and the wild outer graph -/

/-- Fresh abstract edge names for an auxiliary-crosscut inner overlay. -/
structure CrosscutOverlayRelabeling (J : Piece) (p : Plane) (s epsilon : ℝ)
    (extra : List Plane) where
  name : Piece → γ
  name_inj : InjOn name E(Q.crosscutOverlay J p s epsilon extra)
  name_fresh : ∀ R ∈ E(Q.crosscutOverlay J p s epsilon extra), name R ∉ P.str.cells

/-- An infinite cell-name type supplies fresh names for the auxiliary-crosscut overlay. -/
theorem exists_crosscutOverlayRelabeling [Infinite γ]
    (J : Piece) (p : Plane) (s epsilon : ℝ) (extra : List Plane) :
    Nonempty (Q.CrosscutOverlayRelabeling J p s epsilon extra) := by
  obtain ⟨name, hname, hfresh⟩ := exists_finiteGraph_edgeRelabeling_avoiding γ
    (Q.crosscutOverlay J p s epsilon extra) P.str.cells P.str.finite_cells
  exact ⟨⟨name, hname, hfresh⟩⟩

namespace CrosscutOverlayRelabeling

variable {Q : SourceNonboundarySegmentCover P} {J : Piece} {p : Plane}
  {s epsilon : ℝ} {extra : List Plane}
  (w : Q.CrosscutOverlayRelabeling J p s epsilon extra)

/-- The old outer graph, still drawn on the wild source curve. -/
abbrev outerGraph (_w : Q.CrosscutOverlayRelabeling J p s epsilon extra) :
    _root_.Graph Plane γ := P.str.outerGraph.map P.src.pos

/-- The freshly relabelled auxiliary-crosscut inner overlay. -/
noncomputable abbrev innerGraph : _root_.Graph Plane γ :=
  (Q.crosscutOverlay J p s epsilon extra).relabelEdges w.name w.name_inj

/-- The mixed crosscut source graph. -/
noncomputable def graph : _root_.Graph Plane γ := w.outerGraph.union w.innerGraph

/-- The mixed drawing keeps the wild outer parametrizations and uses straight segments on all
fresh inner edges. -/
noncomputable def drawing : γ → ℝ → Plane := by
  classical
  exact fun e =>
    if e ∈ E(P.str.outerGraph) then P.src.drawing e
    else (Q.crosscutOverlay J p s epsilon extra).relabelDrawing
      w.name segmentDrawing e

/-- Old outer names and freshly allocated inner names are disjoint. -/
theorem compatible : w.outerGraph.Compatible w.innerGraph := by
  apply _root_.Graph.Compatible.of_disjoint_edgeSet
  rw [Set.disjoint_left, _root_.Graph.edgeSet_map, _root_.Graph.edgeSet_relabelEdges]
  intro e heOuter heInner
  obtain ⟨R, hR, hname⟩ := heInner
  rw [← hname] at heOuter
  exact w.name_fresh R hR
    (P.str.mem_cells_of_mem_edgeSet (P.str.outerGraph_le.edgeSet_mono heOuter))

/-- On an old outer edge the mixed drawing is the old source drawing. -/
theorem drawing_of_outer {e : γ} (he : e ∈ E(P.str.outerGraph)) :
    w.drawing e = P.src.drawing e := by simp [drawing, he]

/-- On a fresh inner edge the mixed drawing is its relabelled segment drawing. -/
theorem drawing_of_inner {e : γ} (he : e ∈ E(w.innerGraph)) :
    w.drawing e =
      (Q.crosscutOverlay J p s epsilon extra).relabelDrawing
        w.name segmentDrawing e := by
  rw [drawing, ite_eq_right]
  obtain ⟨R, hR, rfl⟩ := he
  exact fun heOuter => w.name_fresh R hR
    (P.str.mem_cells_of_mem_edgeSet (P.str.outerGraph_le.edgeSet_mono heOuter))

/-- The mixed drawing restricts to a drawing of the old wild outer graph. -/
theorem outer_isDrawing : w.outerGraph.IsDrawing w.drawing := by
  apply Schoenflies.Graph.isDrawing_congr_of_eqOn
    (P.src.isDrawing.mono (P.str.outerGraph_le.map P.src.pos))
  intro e he
  apply w.drawing_of_outer
  rwa [_root_.Graph.edgeSet_map] at he

/-- The mixed drawing restricts to the relabelled auxiliary-crosscut inner overlay. -/
theorem inner_isDrawing (hs : 0 < s) (hJ : J.Nondeg) :
    w.innerGraph.IsDrawing w.drawing := by
  apply Schoenflies.Graph.isDrawing_congr_of_eqOn
    ((Q.crosscutOverlay_isDrawing hs hJ extra).relabelEdges w.name_inj)
  intro e he
  exact w.drawing_of_inner he

/-- The outer part occupies exactly the wild source curve. -/
theorem outer_pointSet :
    _root_.Graph.pointSet w.outerGraph w.drawing = srcOuter := by
  calc
    _root_.Graph.pointSet w.outerGraph w.drawing =
        _root_.Graph.pointSet w.outerGraph P.src.drawing := by
      apply _root_.Graph.pointSet_congr
      intro e he
      simpa only [_root_.Graph.edgeArc] using congrArg
        (fun f : ℝ → Plane => f '' unitInterval)
        (w.drawing_of_outer (by rwa [_root_.Graph.edgeSet_map] at he))
    _ = P.src.outerSet := rfl
    _ = srcOuter := P.src_isWeaklyAdmissible.outerSet_eq

/-- The inner part occupies exactly the straight-line auxiliary-crosscut overlay. -/
theorem inner_pointSet :
    _root_.Graph.pointSet w.innerGraph w.drawing =
      _root_.Graph.pointSet (Q.crosscutOverlay J p s epsilon extra)
        segmentDrawing := by
  calc
    _root_.Graph.pointSet w.innerGraph w.drawing =
        _root_.Graph.pointSet w.innerGraph
          ((Q.crosscutOverlay J p s epsilon extra).relabelDrawing
            w.name segmentDrawing) := by
      apply _root_.Graph.pointSet_congr
      intro e he
      simpa only [_root_.Graph.edgeArc] using congrArg
        (fun f : ℝ → Plane => f '' unitInterval) (w.drawing_of_inner he)
    _ = _root_.Graph.pointSet (Q.crosscutOverlay J p s epsilon extra)
        segmentDrawing :=
      _root_.Graph.pointSet_relabelEdges w.name_inj

/-- The wild outer graph and the auxiliary-crosscut inner overlay form a plane drawing. -/
theorem graph_isDrawing (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    w.graph.IsDrawing w.drawing := by
  apply Schoenflies.Graph.isDrawing_union_of_common_vertices
    w.outer_isDrawing (w.inner_isDrawing hs hJ) w.compatible
  intro x hxOuter hxInner
  rw [w.outer_pointSet] at hxOuter
  rw [w.inner_pointSet, Q.crosscutOverlay_pointSet] at hxInner
  rcases hxInner with (hxCore | hxCrosscut) | hxGrid
  · obtain ⟨hxCoreV, hxOuterV⟩ :=
      sourceCore_inter_outer_vertices (P := P) hxCore hxOuter
    refine ⟨hxOuterV, ?_⟩
    rw [_root_.Graph.vertexSet_relabelEdges]
    exact Q.sourceCoreVertices_subset_crosscutOverlay hs hJ extra hxCoreV
  · by_cases hxLeft : x = J.1
    · subst x
      refine ⟨P.sourceVertex_mem_outerGraph
          (hJgeom.left_vertex_of_mem_outer hxOuter) hxOuter, ?_⟩
      rw [_root_.Graph.vertexSet_relabelEdges]
      exact Q.crosscutEnds_subset_crosscutOverlay hs hJ extra
        (Set.mem_insert J.1 {J.2})
    by_cases hxRight : x = J.2
    · subst x
      refine ⟨P.sourceVertex_mem_outerGraph
          (hJgeom.right_vertex_of_mem_outer hxOuter) hxOuter, ?_⟩
      rw [_root_.Graph.vertexSet_relabelEdges]
      exact Q.crosscutEnds_subset_crosscutOverlay hs hJ extra
        (Set.mem_insert_of_mem J.1 (Set.mem_singleton J.2))
    exact ((hJgeom.interior_subset
      (mem_openSegment_of_ne_left_right (Ne.symm hxLeft) (Ne.symm hxRight) hxCrosscut)).2
        hxOuter).elim
  · have hxWindow := cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon) hxGrid
    exact ((hwindow hxWindow).2 hxOuter).elim

/-- The mixed crosscut source graph is finite. -/
theorem graph_finite : w.graph.Finite where
  finite_vertexSet := by
    rw [graph, _root_.Graph.vertexSet_union, outerGraph, _root_.Graph.vertexSet_map,
      _root_.Graph.vertexSet_relabelEdges]
    exact ((P.str.finite_vertexSet.subset P.str.outerGraph_le.vertexSet_mono).image
      P.src.pos).union
      (_root_.Graph.finite_vertexSet (Q.crosscutOverlay J p s epsilon extra))
  finite_edgeSet := by
    rw [graph, _root_.Graph.edgeSet_union, outerGraph, _root_.Graph.edgeSet_map,
      _root_.Graph.edgeSet_relabelEdges]
    exact (P.str.finite_edgeSet.subset P.str.outerGraph_le.edgeSet_mono).union
      ((_root_.Graph.finite_edgeSet
        (Q.crosscutOverlay J p s epsilon extra)).image w.name)

/-- The mixed graph occupies the wild outer curve, old compact core, auxiliary crosscut, and
local grid. -/
theorem graph_pointSet :
    _root_.Graph.pointSet w.graph w.drawing =
      srcOuter ∪ ((
        _root_.Graph.pointSet P.sourceNonboundaryGraph P.src.drawing ∪ J.seg) ∪
          cover (localGridEdges p s (localGridCount s epsilon))) := by
  rw [graph, _root_.Graph.pointSet_union, w.outer_pointSet, w.inner_pointSet,
    Q.crosscutOverlay_pointSet]

/-- The complete old source skeleton is retained by the mixed crosscut graph. -/
theorem sourceSkeleton_subset_graph :
    P.src.skeletonSet ⊆ _root_.Graph.pointSet w.graph w.drawing := by
  rw [P.skeletonSet_eq_sourceNonboundaryGraph_union, w.graph_pointSet]
  intro x hx
  rcases hx with hxCore | hxOuter
  · exact Or.inr (Or.inl (Or.inl hxCore))
  · exact Or.inl hxOuter

/-- Every old source vertex is retained by the mixed crosscut graph. -/
theorem sourceVertices_subset_graph (hs : 0 < s) (hJ : J.Nondeg) :
    V(P.src.graph) ⊆ V(w.graph) := by
  intro x hx
  obtain ⟨z, hz, hzx, -⟩ :=
    P.src_isWeaklyAdmissible.isTwoConnected.hasThreeVertices.exists_ne_ne x x
  obtain ⟨D, hD⟩ :=
    P.src_isWeaklyAdmissible.isTwoConnected.connected.exists_isPath hx hz
  obtain ⟨e, heD, hinc⟩ :=
    hD.isWalk.exists_inc_source (hD.ne_nil (Ne.symm hzx))
  have heSrc : e ∈ E(P.src.graph) := hD.edge_mem heD
  by_cases heOuter : e ∈ E(P.str.outerGraph)
  · rw [graph, _root_.Graph.vertexSet_union]
    exact Or.inl
      (((P.str.outerGraph_le.map P.src.pos).inc_congr
        (by rwa [_root_.Graph.edgeSet_map])).2 hinc).vertex_mem
  · have hxCore : x ∈ V(P.sourceNonboundaryGraph) := by
      change x ∈ P.sourceNonboundaryVertices
      exact ⟨e, heSrc, heOuter, hinc⟩
    rw [graph, _root_.Graph.vertexSet_union]
    exact Or.inr (by
      rw [_root_.Graph.vertexSet_relabelEdges]
      exact Q.sourceCoreVertices_subset_crosscutOverlay hs hJ extra hxCore)

/-- Both ends of the auxiliary crosscut are vertices of the mixed graph. -/
theorem crosscutEnds_subset_graph (hs : 0 < s) (hJ : J.Nondeg) :
    ({J.1, J.2} : Set Plane) ⊆ V(w.graph) := by
  intro x hx
  rw [graph, _root_.Graph.vertexSet_union]
  exact Or.inr (by
    rw [_root_.Graph.vertexSet_relabelEdges]
    exact Q.crosscutEnds_subset_crosscutOverlay hs hJ extra hx)

/-- The mixed crosscut graph stays in the closed source domain. -/
theorem graph_pointSet_subset (hs : 0 < s)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    _root_.Graph.pointSet w.graph w.drawing ⊆ srcDom := by
  rw [graph, _root_.Graph.pointSet_union]
  apply Set.union_subset
  · rw [w.outer_pointSet, ← P.src_isWeaklyAdmissible.outerSet_eq]
    exact (_root_.Graph.pointSet_mono (P.str.outerGraph_le.map P.src.pos)).trans
      P.src_isWeaklyAdmissible.skeletonSet_subset
  · rw [w.inner_pointSet]
    exact Q.crosscutOverlay_pointSet_subset hs hJgeom.seg_subset_domain hwindow extra

/-- Every mixed edge is either on the wild outer curve or is a polygonal inner edge whose
nonvertex points lie in the open source domain. -/
theorem graph_edge_dichotomy (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    ∀ {e : γ}, e ∈ E(w.graph) → _root_.Graph.edgeArc w.drawing e ⊆ srcOuter ∨
      (IsPolygonal (_root_.Graph.edgeArc w.drawing e) ∧
        _root_.Graph.edgeArc w.drawing e \ V(w.graph) ⊆ srcDom \ srcOuter) := by
  intro e he
  rcases he with heOuter | heInner
  · exact Or.inl (by
      intro x hx
      rw [← w.outer_pointSet]
      exact _root_.Graph.edgeArc_subset_pointSet heOuter hx)
  · obtain ⟨R, hR, rfl⟩ := heInner
    have hname : w.name R ∈ E(w.innerGraph) := ⟨R, hR, rfl⟩
    have hdrawing := w.drawing_of_inner hname
    have harc : _root_.Graph.edgeArc w.drawing (w.name R) =
        _root_.Graph.edgeArc segmentDrawing R := by
      calc
        _root_.Graph.edgeArc w.drawing (w.name R) =
            _root_.Graph.edgeArc
              ((Q.crosscutOverlay J p s epsilon extra).relabelDrawing
                w.name segmentDrawing) (w.name R) := by
          simpa only [_root_.Graph.edgeArc] using congrArg
            (fun f : ℝ → Plane => f '' unitInterval) hdrawing
        _ = _root_.Graph.edgeArc segmentDrawing R :=
          _root_.Graph.edgeArc_relabelDrawing w.name_inj hR
    rw [harc]
    obtain ⟨hpoly, hinterior⟩ :=
      Q.crosscutOverlay_edge_dichotomy hs hJ hJgeom hwindow extra hR
    refine Or.inr ⟨hpoly, ?_⟩
    intro x hx
    apply hinterior
    refine ⟨hx.1, ?_⟩
    intro hxVertex
    apply hx.2
    rw [graph, _root_.Graph.vertexSet_union]
    exact Or.inr (by rwa [_root_.Graph.vertexSet_relabelEdges])

/-- An edge of the mixed crosscut graph meeting an old open source edge away from mixed
vertices is one of that edge's subdivision pieces. -/
theorem graph_edge_subset (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    ∀ {e : γ}, e ∈ E(P.str.skel) → ∀ {f : γ}, f ∈ E(w.graph) →
      (_root_.Graph.edgeArc w.drawing f ∩ (P.src.cell e \ V(w.graph))).Nonempty →
      _root_.Graph.edgeArc w.drawing f ⊆ _root_.Graph.edgeArc P.src.drawing e := by
  intro e he f hf hmeet
  obtain ⟨z, hzf, hzCell, hznotGraph⟩ := hmeet
  obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet he
  have hze : z ∈ _root_.Graph.edgeArc P.src.drawing e := by
    rw [P.src.cell_edge hab] at hzCell
    exact hzCell.1
  rcases hf with hfOuter | hfInner
  · have hfAbstract : f ∈ E(P.str.outerGraph) := by
      rwa [_root_.Graph.edgeSet_map] at hfOuter
    have hzfSrc : z ∈ _root_.Graph.edgeArc P.src.drawing f := by
      have hdraw := w.drawing_of_outer hfAbstract
      simpa only [_root_.Graph.edgeArc] using
        (congrArg (fun g : ℝ → Plane => g '' unitInterval) hdraw ▸ hzf)
    have hznotOld : z ∉ V(P.src.graph) := fun hzOld =>
      hznotGraph (w.sourceVertices_subset_graph hs hJ hzOld)
    have hef : e = f := P.src.isDrawing.unique_edge_at
      (by rw [_root_.Graph.edgeSet_map]; exact he)
      (by
        rw [_root_.Graph.edgeSet_map]
        exact P.str.outerGraph_le.edgeSet_mono hfAbstract)
      hznotOld hze hzfSrc
    subst f
    have hdraw := w.drawing_of_outer hfAbstract
    rw [_root_.Graph.edgeArc, hdraw]
    intro y hy
    exact hy
  · obtain ⟨R, hR, rfl⟩ := hfInner
    have hname : w.name R ∈ E(w.innerGraph) := ⟨R, hR, rfl⟩
    have hdrawing := w.drawing_of_inner hname
    have harc : _root_.Graph.edgeArc w.drawing (w.name R) =
        _root_.Graph.edgeArc segmentDrawing R := by
      calc
        _root_.Graph.edgeArc w.drawing (w.name R) =
            _root_.Graph.edgeArc
              ((Q.crosscutOverlay J p s epsilon extra).relabelDrawing
                w.name segmentDrawing) (w.name R) := by
          simpa only [_root_.Graph.edgeArc] using congrArg
            (fun g : ℝ → Plane => g '' unitInterval) hdrawing
        _ = _root_.Graph.edgeArc segmentDrawing R :=
          _root_.Graph.edgeArc_relabelDrawing w.name_inj hR
    by_cases heOuter : e ∈ E(P.str.outerGraph)
    · exfalso
      have heMixed : e ∈ E(w.graph) := Or.inl (by
        rw [_root_.Graph.edgeSet_map]
        exact heOuter)
      have hne : e ≠ w.name R := fun heq =>
        w.name_fresh R hR (heq ▸ P.str.mem_cells_of_mem_edgeSet he)
      have hzeMixed : z ∈ _root_.Graph.edgeArc w.drawing e := by
        have hdraw := w.drawing_of_outer heOuter
        simpa only [_root_.Graph.edgeArc] using
          (congrArg (fun g : ℝ → Plane => g '' unitInterval) hdraw ▸ hze)
      have hzVertex :=
        (w.graph_isDrawing hs hJ hJgeom hwindow).edge_inter
          heMixed (Or.inr hname) hne hzeMixed hzf |>.1
      exact hznotGraph hzVertex
    · rw [harc]
      apply Q.crosscutOverlay_edge_subset hs hJ extra he heOuter hR
      refine ⟨z, harc ▸ hzf, hzCell, ?_⟩
      intro hzLocal
      apply hznotGraph
      rw [graph, _root_.Graph.vertexSet_union]
      exact Or.inr (by rwa [_root_.Graph.vertexSet_relabelEdges])

/-- The mixed crosscut graph contains a plane subdivision of the complete old source drawing. -/
theorem source_isPlaneSubdivisionExtension (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    IsPlaneSubdivisionExtension P.src.graph P.src.drawing w.graph w.drawing where
  finite := w.graph_finite
  oldIsDrawing := P.src.isDrawing
  isDrawing := w.graph_isDrawing hs hJ hJgeom hwindow
  vertexSet_subset := w.sourceVertices_subset_graph hs hJ
  pointSet_subset := w.sourceSkeleton_subset_graph
  edge_subset := by
    intro e he f hf hmeet
    have heAbstract : e ∈ E(P.str.skel) := by
      simpa only [P.src.edgeSet_graph] using he
    obtain ⟨z, hzf, hze, hznot⟩ := hmeet
    obtain ⟨a, b, hab⟩ := P.str.skel.exists_isLink_of_mem_edgeSet heAbstract
    apply w.graph_edge_subset hs hJ hJgeom hwindow heAbstract hf
    refine ⟨z, hzf, ?_, hznot⟩
    rw [P.src.cell_edge hab]
    refine ⟨hze, ?_⟩
    rintro (rfl | rfl)
    · exact hznot (w.sourceVertices_subset_graph hs hJ (hab.map P.src.pos).left_mem)
    · exact hznot (w.sourceVertices_subset_graph hs hJ (hab.map P.src.pos).right_mem)

/-- The old-source trace inside the mixed crosscut graph remains 2-connected. -/
theorem sourceTrace_isTwoConnected (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    (_root_.Graph.traceGraph w.graph w.drawing P.src.skeletonSet).IsTwoConnected :=
  (w.source_isPlaneSubdivisionExtension hs hJ hJgeom hwindow).trace_isTwoConnected
    P.src_isWeaklyAdmissible.isTwoConnected

/-- Every raw local-grid vertex is retained by the mixed crosscut graph. -/
theorem localGridVertices_subset_graph (hs : 0 < s) (hJ : J.Nondeg) :
    V(localGrid p s (localGridCount s epsilon)) ⊆ V(w.graph) := by
  intro x hx
  rw [graph, _root_.Graph.vertexSet_union]
  exact Or.inr (by
    rw [_root_.Graph.vertexSet_relabelEdges]
    exact Q.localGridVertices_subset_crosscutOverlay hs hJ extra hx)

/-- The complete raw local-grid carrier is retained by the mixed crosscut graph. -/
theorem localGrid_subset_graph :
    _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing ⊆
      _root_.Graph.pointSet w.graph w.drawing := by
  rw [localGrid_eq, pieceListGraph_pointSet, w.graph_pointSet]
  intro x hx
  exact Or.inr (Or.inr hx)

/-- A mixed edge meeting a raw grid edge away from mixed vertices is a subdivision piece of
that grid edge. -/
theorem graph_grid_edge_subset (hs : 0 < s) (hJ : J.Nondeg)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    ∀ {A : Piece}, A ∈ E(localGrid p s (localGridCount s epsilon)) → ∀ {f : γ},
      f ∈ E(w.graph) →
      (_root_.Graph.edgeArc w.drawing f ∩
        (_root_.Graph.edgeArc segmentDrawing A \ V(w.graph))).Nonempty →
      _root_.Graph.edgeArc w.drawing f ⊆
        _root_.Graph.edgeArc segmentDrawing A := by
  intro A hA f hf hmeet
  obtain ⟨z, hzf, hzA, hznotGraph⟩ := hmeet
  have hAList : A ∈ localGridEdges p s (localGridCount s epsilon) := by
    simpa only [localGrid_eq, pieceListGraph_mem_edgeSet] using hA
  have hzWindow : z ∈ Plane.closedSquare p s :=
    cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon)
      (mem_cover_iff.2 ⟨A, hAList, by rwa [edgeArc_segmentDrawing] at hzA⟩)
  rcases hf with hfOuter | hfInner
  · exfalso
    have hzOuter : z ∈ srcOuter := by
      rw [← w.outer_pointSet]
      exact _root_.Graph.edgeArc_subset_pointSet hfOuter hzf
    exact (hwindow hzWindow).2 hzOuter
  · obtain ⟨R, hR, rfl⟩ := hfInner
    have hname : w.name R ∈ E(w.innerGraph) := ⟨R, hR, rfl⟩
    have hdrawing := w.drawing_of_inner hname
    have harc : _root_.Graph.edgeArc w.drawing (w.name R) =
        _root_.Graph.edgeArc segmentDrawing R := by
      calc
        _root_.Graph.edgeArc w.drawing (w.name R) =
            _root_.Graph.edgeArc
              ((Q.crosscutOverlay J p s epsilon extra).relabelDrawing
                w.name segmentDrawing) (w.name R) := by
          simpa only [_root_.Graph.edgeArc] using congrArg
            (fun g : ℝ → Plane => g '' unitInterval) hdrawing
        _ = _root_.Graph.edgeArc segmentDrawing R :=
          _root_.Graph.edgeArc_relabelDrawing w.name_inj hR
    rw [harc]
    apply Q.crosscutOverlay_grid_edge_subset hs hJ extra hA hR
    refine ⟨z, harc ▸ hzf, hzA, ?_⟩
    intro hzLocal
    apply hznotGraph
    rw [graph, _root_.Graph.vertexSet_union]
    exact Or.inr (by rwa [_root_.Graph.vertexSet_relabelEdges])

/-- A mixed edge meeting the auxiliary crosscut away from mixed vertices is one of the
crosscut's subdivision pieces. -/
theorem graph_crosscut_edge_subset (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J) :
    ∀ {f : γ}, f ∈ E(w.graph) →
      (_root_.Graph.edgeArc w.drawing f ∩
        (_root_.Graph.edgeArc segmentDrawing J \ V(w.graph))).Nonempty →
      _root_.Graph.edgeArc w.drawing f ⊆
        _root_.Graph.edgeArc segmentDrawing J := by
  intro f hf hmeet
  obtain ⟨z, hzf, hzJ, hznotGraph⟩ := hmeet
  rcases hf with hfOuter | hfInner
  · exfalso
    have hzOuter : z ∈ srcOuter := by
      rw [← w.outer_pointSet]
      exact _root_.Graph.edgeArc_subset_pointSet hfOuter hzf
    have hzSeg : z ∈ J.seg := by rwa [edgeArc_segmentDrawing] at hzJ
    have hzLeft : z ≠ J.1 := by
      intro h
      apply hznotGraph
      rw [h]
      exact w.crosscutEnds_subset_graph hs hJ (Set.mem_insert J.1 {J.2})
    have hzRight : z ≠ J.2 := by
      intro h
      apply hznotGraph
      rw [h]
      exact w.crosscutEnds_subset_graph hs hJ
        (Set.mem_insert_of_mem J.1 (Set.mem_singleton J.2))
    exact ((hJgeom.interior_subset
      (mem_openSegment_of_ne_left_right (Ne.symm hzLeft) (Ne.symm hzRight) hzSeg)).2
        hzOuter).elim
  · obtain ⟨R, hR, rfl⟩ := hfInner
    have hname : w.name R ∈ E(w.innerGraph) := ⟨R, hR, rfl⟩
    have hdrawing := w.drawing_of_inner hname
    have harc : _root_.Graph.edgeArc w.drawing (w.name R) =
        _root_.Graph.edgeArc segmentDrawing R := by
      calc
        _root_.Graph.edgeArc w.drawing (w.name R) =
            _root_.Graph.edgeArc
              ((Q.crosscutOverlay J p s epsilon extra).relabelDrawing
                w.name segmentDrawing) (w.name R) := by
          simpa only [_root_.Graph.edgeArc] using congrArg
            (fun g : ℝ → Plane => g '' unitInterval) hdrawing
        _ = _root_.Graph.edgeArc segmentDrawing R :=
          _root_.Graph.edgeArc_relabelDrawing w.name_inj hR
    rw [harc]
    apply Q.crosscutOverlay_crosscut_edge_subset hs hJ extra hR
    refine ⟨z, harc ▸ hzf, hzJ, ?_⟩
    intro hzLocal
    apply hznotGraph
    rw [graph, _root_.Graph.vertexSet_union]
    exact Or.inr (by rwa [_root_.Graph.vertexSet_relabelEdges])

/-- The mixed graph contains a plane subdivision of the one-edge auxiliary crosscut. -/
theorem crosscut_isPlaneSubdivisionExtension (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    IsPlaneSubdivisionExtension (pieceListGraph [J]) segmentDrawing
      w.graph w.drawing where
  finite := w.graph_finite
  oldIsDrawing := pieceListGraph_single_isDrawing hJ
  isDrawing := w.graph_isDrawing hs hJ hJgeom hwindow
  vertexSet_subset := by
    intro x hx
    rw [pieceListGraph_vertexSet] at hx
    simp only [endSet, Set.mem_ofPred_eq] at hx
    obtain ⟨R, hR, hxR⟩ := hx
    simp only [List.mem_singleton] at hR
    subst R
    exact w.crosscutEnds_subset_graph hs hJ hxR
  pointSet_subset := by
    rw [pieceListGraph_pointSet]
    intro x hx
    rw [w.graph_pointSet]
    exact Or.inr (Or.inl (Or.inr (by simpa using hx)))
  edge_subset := by
    intro R hR f hf hmeet
    simp only [pieceListGraph_mem_edgeSet, List.mem_singleton] at hR
    subst R
    exact w.graph_crosscut_edge_subset hs hJ hJgeom hf hmeet

/-- The mixed crosscut graph contains a plane subdivision of the raw local grid. -/
theorem localGrid_isPlaneSubdivisionExtension (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    IsPlaneSubdivisionExtension
      (localGrid p s (localGridCount s epsilon)) segmentDrawing
      w.graph w.drawing where
  finite := w.graph_finite
  oldIsDrawing := localGrid_isDrawing hs (one_le_localGridCount s epsilon)
  isDrawing := w.graph_isDrawing hs hJ hJgeom hwindow
  vertexSet_subset := w.localGridVertices_subset_graph hs hJ
  pointSet_subset := w.localGrid_subset_graph
  edge_subset := by
    intro A hA f hf hmeet
    exact w.graph_grid_edge_subset hs hJ hwindow hA hf hmeet

/-- The local-grid trace inside the mixed crosscut graph remains 2-connected. -/
theorem localGridTrace_isTwoConnected (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    (_root_.Graph.traceGraph w.graph w.drawing
      (_root_.Graph.pointSet (localGrid p s (localGridCount s epsilon))
        segmentDrawing)).IsTwoConnected :=
  (w.localGrid_isPlaneSubdivisionExtension hs hJ hJgeom hwindow).trace_isTwoConnected
    (localGrid_isTwoConnected hs (one_le_localGridCount s epsilon))

/-- The subdivided auxiliary segment is the exact carrier of a path in the mixed graph. -/
theorem exists_crosscut_trace (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter) :
    ∃ D : List γ, w.graph.IsPath J.1 D J.2 ∧
      _root_.Graph.edgesCover w.drawing D = J.seg := by
  obtain ⟨D, hD, hcover⟩ :=
    (w.crosscut_isPlaneSubdivisionExtension hs hJ hJgeom hwindow).exists_edge_trace
      (pieceListGraph_isLink_self (List.mem_singleton_self J))
  exact ⟨D, hD, by simpa only [edgeArc_segmentDrawing] using hcover⟩

/-- If a nondegenerate raw grid edge lies on the auxiliary segment and both crosscut ends lie
on the old source skeleton, the old trace, crosscut ear, and grid trace span a 2-connected
subgraph.  Consequently the complete mixed graph is 2-connected. -/
theorem graph_isTwoConnected_of_crosscut_grid_edge (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hJsource : J.1 ∈ P.src.skeletonSet ∧ J.2 ∈ P.src.skeletonSet)
    {A : Piece} (hA : A ∈ E(localGrid p s (localGridCount s epsilon)))
    (hAJ : A.seg ⊆ J.seg) :
    w.graph.IsTwoConnected := by
  obtain ⟨D, hD, hcover⟩ := w.exists_crosscut_trace hs hJ hJgeom hwindow
  let T := _root_.Graph.traceGraph w.graph w.drawing P.src.skeletonSet
  let C := w.graph.pathGraphOf J.1 D
  let K := _root_.Graph.traceGraph w.graph w.drawing
    (_root_.Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing)
  have hT2 : T.IsTwoConnected :=
    w.sourceTrace_isTwoConnected hs hJ hJgeom hwindow
  have hJ1Graph : J.1 ∈ V(w.graph) :=
    w.crosscutEnds_subset_graph hs hJ (Set.mem_insert J.1 {J.2})
  have hJ2Graph : J.2 ∈ V(w.graph) :=
    w.crosscutEnds_subset_graph hs hJ (Set.mem_insert_of_mem J.1 (Set.mem_singleton J.2))
  have hJ1T : J.1 ∈ V(T) := by
    rw [_root_.Graph.traceGraph_vertexSet]
    exact ⟨hJ1Graph, hJsource.1⟩
  have hJ2T : J.2 ∈ V(T) := by
    rw [_root_.Graph.traceGraph_vertexSet]
    exact ⟨hJ2Graph, hJsource.2⟩
  have hTC : T.Compatible C :=
    _root_.Graph.Compatible.of_le_le (_root_.Graph.traceGraph_le _)
      (_root_.Graph.pathGraphOf_le hD.isWalk)
  have hU2 : (T.union C).IsTwoConnected :=
    hT2.ear hTC hD.isPathGraph_pathGraphOf hJ hJ1T hJ2T
  have hK2 : K.IsTwoConnected :=
    w.localGridTrace_isTwoConnected hs hJ hJgeom hwindow
  have hAList : A ∈ localGridEdges p s (localGridCount s epsilon) := by
    simpa only [localGrid_eq, pieceListGraph_mem_edgeSet] using hA
  have hAlink :
      (localGrid p s (localGridCount s epsilon)).IsLink A A.1 A.2 := by
    rw [localGrid_eq]
    exact pieceListGraph_isLink_self hAList
  have hA1Graph : A.1 ∈ V(w.graph) :=
    w.localGridVertices_subset_graph hs hJ hAlink.left_mem
  have hA2Graph : A.2 ∈ V(w.graph) :=
    w.localGridVertices_subset_graph hs hJ hAlink.right_mem
  have hA1J : A.1 ∈ J.seg := hAJ (left_mem_segment ℝ _ _)
  have hA2J : A.2 ∈ J.seg := hAJ (right_mem_segment ℝ _ _)
  have hA1C : A.1 ∈ V(C) := by
    rw [_root_.Graph.pathGraphOf_vertexSet]
    apply (w.graph_isDrawing hs hJ hJgeom hwindow).mem_walkVertices_of_mem_edgesCover_walk
      hD.isWalk hA1Graph
    rw [hcover]
    exact hA1J
  have hA2C : A.2 ∈ V(C) := by
    rw [_root_.Graph.pathGraphOf_vertexSet]
    apply (w.graph_isDrawing hs hJ hJgeom hwindow).mem_walkVertices_of_mem_edgesCover_walk
      hD.isWalk hA2Graph
    rw [hcover]
    exact hA2J
  have hA1U : A.1 ∈ V(T.union C) := by
    rw [_root_.Graph.vertexSet_union]
    exact Or.inr hA1C
  have hA2U : A.2 ∈ V(T.union C) := by
    rw [_root_.Graph.vertexSet_union]
    exact Or.inr hA2C
  have hA1K : A.1 ∈ V(K) := by
    rw [_root_.Graph.traceGraph_vertexSet]
    exact ⟨hA1Graph,
      (_root_.Graph.edgeArc_subset_pointSet hA) (by
        rw [edgeArc_segmentDrawing]
        exact left_mem_segment ℝ _ _)⟩
  have hA2K : A.2 ∈ V(K) := by
    rw [_root_.Graph.traceGraph_vertexSet]
    exact ⟨hA2Graph,
      (_root_.Graph.edgeArc_subset_pointSet hA) (by
        rw [edgeArc_segmentDrawing]
        exact right_mem_segment ℝ _ _)⟩
  have hUKcompat : (T.union C).Compatible K :=
    _root_.Graph.Compatible.of_le_le
      (_root_.Graph.union_le (_root_.Graph.traceGraph_le _)
        (_root_.Graph.pathGraphOf_le hD.isWalk))
      (_root_.Graph.traceGraph_le _)
  have hAne : A.1 ≠ A.2 :=
    localGridEdges_nondeg hs (one_le_localGridCount s epsilon) A hAList
  have hAll2 : ((T.union C).union K).IsTwoConnected :=
    hU2.union hUKcompat hK2 hAne hA1U hA1K hA2U hA2K
  apply hAll2.of_le_of_vertexSet_subset
    (_root_.Graph.union_le
      (_root_.Graph.union_le (_root_.Graph.traceGraph_le _)
        (_root_.Graph.pathGraphOf_le hD.isWalk))
      (_root_.Graph.traceGraph_le _))
  intro x hx
  rw [_root_.Graph.vertexSet_union]
  have hxPoint : x ∈ _root_.Graph.pointSet w.graph w.drawing :=
    _root_.Graph.vertexSet_subset_pointSet hx
  rw [w.graph_pointSet] at hxPoint
  rcases hxPoint with hxOuter | hxRest
  · exact Or.inl (Or.inl (by
      rw [_root_.Graph.traceGraph_vertexSet]
      exact ⟨hx, by
        rw [P.skeletonSet_eq_sourceNonboundaryGraph_union]
        exact Or.inr hxOuter⟩))
  · rcases hxRest with hxCoreJ | hxGrid
    · rcases hxCoreJ with hxCore | hxJ
      · exact Or.inl (Or.inl (by
          rw [_root_.Graph.traceGraph_vertexSet]
          exact ⟨hx, by
            rw [P.skeletonSet_eq_sourceNonboundaryGraph_union]
            exact Or.inl hxCore⟩))
      · exact Or.inl (Or.inr (by
          rw [_root_.Graph.pathGraphOf_vertexSet]
          apply
            (w.graph_isDrawing hs hJ hJgeom hwindow).mem_walkVertices_of_mem_edgesCover_walk
              hD.isWalk hx
          rw [hcover]
          exact hxJ))
    · exact Or.inr (by
        rw [_root_.Graph.traceGraph_vertexSet]
        exact ⟨hx, by rwa [localGrid_eq, pieceListGraph_pointSet]⟩)

/-- If the old nonouter source carrier is connected, adjoining a crosscut whose first endpoint
lies on it and a grid edge carried by that crosscut preserves connectedness after removing the
wild outer curve. -/
theorem graph_isConnected_diff_of_crosscut_grid_edge (hs : 0 < s)
    (hJopen : J.seg ⊆ srcDom \ srcOuter)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected (P.src.skeletonSet \ srcOuter))
    (hJsource : J.1 ∈ P.src.skeletonSet)
    {A : Piece} (hA : A ∈ E(localGrid p s (localGridCount s epsilon)))
    (hAJ : A.seg ⊆ J.seg) :
    IsConnected (_root_.Graph.pointSet w.graph w.drawing \ srcOuter) := by
  let Kset := _root_.Graph.pointSet
    (localGrid p s (localGridCount s epsilon)) segmentDrawing
  have hJconn : IsConnected J.seg :=
    (convex_segment J.1 J.2).isConnected ⟨J.1, left_mem_segment ℝ _ _⟩
  have hKconn : IsConnected Kset :=
    Schoenflies.Graph.IsDrawing.isConnected_pointSet
      (localGrid_isDrawing hs (one_le_localGridCount s epsilon))
      (localGrid_isTwoConnected hs (one_le_localGridCount s epsilon)).connected
  have hJmiss : J.seg ⊆ srcOuterᶜ := fun x hxJ hxOuter => (hJopen hxJ).2 hxOuter
  have hKmiss : Kset ⊆ srcOuterᶜ := by
    intro x hxK hxOuter
    have hxCover : x ∈ cover (localGridEdges p s (localGridCount s epsilon)) := by
      simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxK
    have hxWindow := cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon) hxCover
    exact (hwindow hxWindow).2 hxOuter
  have hcarrier : _root_.Graph.pointSet w.graph w.drawing \ srcOuter =
      ((P.src.skeletonSet \ srcOuter) ∪ J.seg) ∪ Kset := by
    ext x
    rw [Set.mem_sdiff, Set.mem_union, Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro ⟨hxGraph, hxNotOuter⟩
      rw [w.graph_pointSet] at hxGraph
      rcases hxGraph with hxOuter | hxRest
      · exact (hxNotOuter hxOuter).elim
      · rcases hxRest with hxCoreJ | hxGrid
        · rcases hxCoreJ with hxCore | hxJ
          · exact Or.inl (Or.inl ⟨by
              rw [P.skeletonSet_eq_sourceNonboundaryGraph_union]
              exact Or.inl hxCore, hxNotOuter⟩)
          · exact Or.inl (Or.inr hxJ)
        · exact Or.inr (by
            simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxGrid)
    · rintro (⟨⟨hxSource, hxNotOuter⟩ | hxJ⟩ | hxK)
      · refine ⟨?_, hxNotOuter⟩
        rw [P.skeletonSet_eq_sourceNonboundaryGraph_union] at hxSource
        rw [w.graph_pointSet]
        rcases hxSource with hxCore | hxOuter
        · exact Or.inr (Or.inl (Or.inl hxCore))
        · exact Or.inl hxOuter
      · exact ⟨by
          rw [w.graph_pointSet]
          exact Or.inr (Or.inl (Or.inr hxJ)), hJmiss hxJ⟩
      · exact ⟨by
          rw [w.graph_pointSet]
          exact Or.inr (Or.inr (by
            simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxK)), hKmiss hxK⟩
  have hsourceJmeet : ((P.src.skeletonSet \ srcOuter) ∩ J.seg).Nonempty :=
    ⟨J.1, ⟨hJsource, (hJopen (left_mem_segment ℝ _ _)).2⟩,
      left_mem_segment ℝ _ _⟩
  have hsourceJconn : IsConnected ((P.src.skeletonSet \ srcOuter) ∪ J.seg) :=
    IsConnected.union hsourceJmeet hsource hJconn
  have hA1J : A.1 ∈ J.seg := hAJ (left_mem_segment ℝ _ _)
  have hA1K : A.1 ∈ Kset := by
    apply _root_.Graph.edgeArc_subset_pointSet hA
    rw [edgeArc_segmentDrawing]
    exact left_mem_segment ℝ _ _
  rw [hcarrier]
  exact IsConnected.union ⟨A.1, Or.inr hA1J, hA1K⟩ hsourceJconn hKconn

/-- The boundary-tolerant connectedness argument.  The crosscut with its wild-boundary
endpoints removed is still connected because it lies between its connected open segment and
that segment's closure.  Hence one surviving source endpoint joins it to the old nonboundary
carrier, while the swallowed grid edge joins it to the grid. -/
theorem graph_isConnected_diff_of_crosscut_grid_edge_of_end_not_outer (hs : 0 < s)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected (P.src.skeletonSet \ srcOuter))
    (hJsource : J.1 ∈ P.src.skeletonSet ∧ J.2 ∈ P.src.skeletonSet)
    (hJattach : J.1 ∉ srcOuter ∨ J.2 ∉ srcOuter)
    {A : Piece} (hA : A ∈ E(localGrid p s (localGridCount s epsilon)))
    (hAJ : A.seg ⊆ J.seg) :
    IsConnected (_root_.Graph.pointSet w.graph w.drawing \ srcOuter) := by
  let Jset := J.seg \ srcOuter
  let Kset := _root_.Graph.pointSet
    (localGrid p s (localGridCount s epsilon)) segmentDrawing
  have hJinteriorConn : IsConnected J.interior :=
    (convex_openSegment J.1 J.2).isConnected
      ⟨midpoint ℝ J.1 J.2, midpoint_mem_openSegment J.1 J.2⟩
  have hJconn : IsConnected Jset := by
    apply hJinteriorConn.subset_closure
    · intro x hx
      exact ⟨openSegment_subset_segment ℝ _ _ hx, (hJgeom.interior_subset hx).2⟩
    · change J.seg \ srcOuter ⊆ closure (openSegment ℝ J.1 J.2)
      rw [closure_openSegment]
      exact sdiff_subset
  have hKconn : IsConnected Kset :=
    Schoenflies.Graph.IsDrawing.isConnected_pointSet
      (localGrid_isDrawing hs (one_le_localGridCount s epsilon))
      (localGrid_isTwoConnected hs (one_le_localGridCount s epsilon)).connected
  have hKmiss : Kset ⊆ srcOuterᶜ := by
    intro x hxK hxOuter
    have hxCover : x ∈ cover (localGridEdges p s (localGridCount s epsilon)) := by
      simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxK
    have hxWindow := cover_localGridEdges_subset_closedSquare hs
      (one_le_localGridCount s epsilon) hxCover
    exact (hwindow hxWindow).2 hxOuter
  have hcarrier : _root_.Graph.pointSet w.graph w.drawing \ srcOuter =
      ((P.src.skeletonSet \ srcOuter) ∪ Jset) ∪ Kset := by
    ext x
    rw [Set.mem_sdiff, Set.mem_union, Set.mem_union, Set.mem_sdiff, Set.mem_sdiff]
    constructor
    · rintro ⟨hxGraph, hxNotOuter⟩
      rw [w.graph_pointSet] at hxGraph
      rcases hxGraph with hxOuter | hxRest
      · exact (hxNotOuter hxOuter).elim
      · rcases hxRest with hxCoreJ | hxGrid
        · rcases hxCoreJ with hxCore | hxJ
          · exact Or.inl (Or.inl ⟨by
              rw [P.skeletonSet_eq_sourceNonboundaryGraph_union]
              exact Or.inl hxCore, hxNotOuter⟩)
          · exact Or.inl (Or.inr ⟨hxJ, hxNotOuter⟩)
        · exact Or.inr (by
            simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxGrid)
    · rintro (⟨⟨hxSource, hxNotOuter⟩ | ⟨hxJ, hxNotOuter⟩⟩ | hxK)
      · refine ⟨?_, hxNotOuter⟩
        rw [P.skeletonSet_eq_sourceNonboundaryGraph_union] at hxSource
        rw [w.graph_pointSet]
        rcases hxSource with hxCore | hxOuter
        · exact Or.inr (Or.inl (Or.inl hxCore))
        · exact Or.inl hxOuter
      · exact ⟨by
          rw [w.graph_pointSet]
          exact Or.inr (Or.inl (Or.inr hxJ)), hxNotOuter⟩
      · exact ⟨by
          rw [w.graph_pointSet]
          exact Or.inr (Or.inr (by
            simpa only [Kset, localGrid_eq, pieceListGraph_pointSet] using hxK)), hKmiss hxK⟩
  have hsourceJmeet : ((P.src.skeletonSet \ srcOuter) ∩ Jset).Nonempty := by
    rcases hJattach with hleft | hright
    · exact ⟨J.1, ⟨hJsource.1, hleft⟩, ⟨left_mem_segment ℝ _ _, hleft⟩⟩
    · exact ⟨J.2, ⟨hJsource.2, hright⟩, ⟨right_mem_segment ℝ _ _, hright⟩⟩
  have hsourceJconn : IsConnected ((P.src.skeletonSet \ srcOuter) ∪ Jset) :=
    IsConnected.union hsourceJmeet hsource hJconn
  have hA1J : A.1 ∈ J.seg := hAJ (left_mem_segment ℝ _ _)
  have hA1K : A.1 ∈ Kset := by
    apply _root_.Graph.edgeArc_subset_pointSet hA
    rw [edgeArc_segmentDrawing]
    exact left_mem_segment ℝ _ _
  have hA1NotOuter : A.1 ∉ srcOuter := hKmiss hA1K
  rw [hcarrier]
  exact IsConnected.union
    ⟨A.1, Or.inr ⟨hA1J, hA1NotOuter⟩, hA1K⟩ hsourceJconn hKconn

/-- Once its two global attachment properties are known, the mixed crosscut graph is a complete
source extension. -/
theorem isSourceExtension (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (htwo : w.graph.IsTwoConnected)
    (hconnected : IsConnected
      (_root_.Graph.pointSet w.graph w.drawing \ srcOuter)) :
    IsSourceExtension P.src srcOuter srcDom w.graph w.drawing where
  finite := w.graph_finite
  isDrawing := w.graph_isDrawing hs hJ hJgeom hwindow
  isTwoConnected := htwo
  vertexSet_subset := w.sourceVertices_subset_graph hs hJ
  skeletonSet_subset := w.sourceSkeleton_subset_graph
  edge_subset := by
    intro e he f hf hmeet
    exact w.graph_edge_subset hs hJ hJgeom hwindow he hf hmeet
  pointSet_subset := w.graph_pointSet_subset hs hJgeom hwindow
  edge_dichotomy := by
    intro f hf
    exact w.graph_edge_dichotomy hs hJ hJgeom hwindow hf
  isConnected := hconnected

/-- The crosscut construction is a source extension once its concrete geometric attachment
data are supplied; no separate graph-theoretic 2-connectivity or carrier-connectedness
hypotheses remain. -/
theorem isSourceExtension_of_crosscut_grid_edge (hs : 0 < s) (hJ : J.Nondeg)
    (hJopen : J.seg ⊆ srcDom \ srcOuter)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected (P.src.skeletonSet \ srcOuter))
    (hJsource : J.1 ∈ P.src.skeletonSet ∧ J.2 ∈ P.src.skeletonSet)
    {A : Piece} (hA : A ∈ E(localGrid p s (localGridCount s epsilon)))
    (hAJ : A.seg ⊆ J.seg) :
    IsSourceExtension P.src srcOuter srcDom w.graph w.drawing := by
  let hJgeom : SourceCrosscutGeometry P J :=
    SourceCrosscutGeometry.of_seg_subset_interior hJopen
  exact w.isSourceExtension hs hJ hJgeom hwindow
    (w.graph_isTwoConnected_of_crosscut_grid_edge hs hJ hJgeom hwindow
      hJsource hA hAJ)
    (w.graph_isConnected_diff_of_crosscut_grid_edge hs hJopen hwindow
      hsource hJsource.1 hA hAJ)

/-- Boundary-tolerant packaging: once one crosscut endpoint survives deletion of the wild outer
curve, the generalized crosscut geometry gives the complete source extension. -/
theorem isSourceExtension_of_crosscut_grid_edge_of_end_not_outer
    (hs : 0 < s) (hJ : J.Nondeg)
    (hJgeom : SourceCrosscutGeometry P J)
    (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected (P.src.skeletonSet \ srcOuter))
    (hJsource : J.1 ∈ P.src.skeletonSet ∧ J.2 ∈ P.src.skeletonSet)
    (hJattach : J.1 ∉ srcOuter ∨ J.2 ∉ srcOuter)
    {A : Piece} (hA : A ∈ E(localGrid p s (localGridCount s epsilon)))
    (hAJ : A.seg ⊆ J.seg) :
    IsSourceExtension P.src srcOuter srcDom w.graph w.drawing :=
  w.isSourceExtension hs hJ hJgeom hwindow
    (w.graph_isTwoConnected_of_crosscut_grid_edge hs hJ hJgeom hwindow
      hJsource hA hAJ)
    (w.graph_isConnected_diff_of_crosscut_grid_edge_of_end_not_outer hs hJgeom hwindow
      hsource hJsource hJattach hA hAJ)

end CrosscutOverlayRelabeling

end SourceNonboundarySegmentCover

/-- The concrete output required from a local-grid source attachment: a finite source extension
whose carrier contains the complete raw local grid. -/
structure LocalGridSourceExtensionData
    (P : GeneratedPair S₀ srcOuter srcDom tgtOuter tgtDom)
    (p : Plane) (s epsilon : ℝ) where
  graph : _root_.Graph Plane γ
  drawing : γ → ℝ → Plane
  isSourceExtension : IsSourceExtension P.src srcOuter srcDom graph drawing
  localGrid_subset :
    _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing ⊆
      _root_.Graph.pointSet graph drawing

/-- The boundary-touching crosscut construction after its two endpoint subdivisions.  This
packages every global graph property except connectedness after deleting the wild outer curve;
that last property is exactly what the blueprint's finite component-joining loop supplies. -/
structure RefinedCrosscutOverlayData
    {F : γ} {A : Piece} (r : RefinedSourceFaceCrosscutData P F A)
    (p : Plane) (s epsilon : ℝ) where
  cover : SourceNonboundarySegmentCover r.subdivision.pair
  relabeling : cover.CrosscutOverlayRelabeling r.crosscutData.crosscut p s epsilon []
  isDrawing : relabeling.graph.IsDrawing relabeling.drawing
  isTwoConnected : relabeling.graph.IsTwoConnected
  sourceSkeleton_subset :
    r.subdivision.pair.src.skeletonSet ⊆
      _root_.Graph.pointSet relabeling.graph relabeling.drawing
  pointSet_subset :
    _root_.Graph.pointSet relabeling.graph relabeling.drawing ⊆ srcDom
  localGrid_subset :
    _root_.Graph.pointSet (localGrid p s (localGridCount s epsilon)) segmentDrawing ⊆
      _root_.Graph.pointSet relabeling.graph relabeling.drawing

namespace RefinedCrosscutOverlayData

/-- A refined crosscut overlay is already a complete local-grid source extension whenever at
least one crosscut endpoint is not on the wild outer curve. -/
noncomputable def toLocalGridSourceExtensionData
    {F : γ} {A : Piece} {p : Plane} {s epsilon : ℝ}
    {r : RefinedSourceFaceCrosscutData P F A}
    (o : RefinedCrosscutOverlayData r p s epsilon)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected r.subdivision.pair.src.nonboundary)
    (hattach : r.crosscutData.crosscut.1 ∉ srcOuter ∨
      r.crosscutData.crosscut.2 ∉ srcOuter)
    (hA : A ∈ E(localGrid p s (localGridCount s epsilon))) :
    LocalGridSourceExtensionData r.subdivision.pair p s epsilon := by
  have hsource' : IsConnected
      (r.subdivision.pair.src.skeletonSet \ srcOuter) := by
    rwa [r.subdivision.pair.src_nonboundary_eq] at hsource
  have hJsource :
      r.crosscutData.crosscut.1 ∈ r.subdivision.pair.src.skeletonSet ∧
        r.crosscutData.crosscut.2 ∈ r.subdivision.pair.src.skeletonSet := by
    rw [r.subdivision.skeletonSet_eq]
    exact ⟨r.crosscutData.left_mem_skeleton, r.crosscutData.right_mem_skeleton⟩
  exact {
    graph := o.relabeling.graph
    drawing := o.relabeling.drawing
    isSourceExtension :=
      o.relabeling.isSourceExtension_of_crosscut_grid_edge_of_end_not_outer
        hs r.crosscutData.nondeg r.geometry hwindow hsource' hJsource hattach
        hA r.crosscutData.grid_subset
    localGrid_subset := o.localGrid_subset
  }

end RefinedCrosscutOverlayData

/-- The boundary-touching branch now constructs a plane, 2-connected, domain-contained mixed
overlay after a matched subdivision at the two crosscut endpoints.  The construction also
retains the entire refined source skeleton and the raw local grid. -/
theorem GeneratedPair.exists_refinedCrosscutOverlayData
    [Infinite γ] {F : γ} {A : Piece} {p : Plane} {s epsilon : ℝ}
    (hF : F ∈ P.str.faces) (hFbdd : Bornology.IsBounded (P.src.cell F))
    {a b y : Plane} (hab : a ≠ b)
    (hAline : A.interior ⊆ Plane.line a b ∩ P.src.cell F)
    (hy : y ∈ A.interior)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hA : A ∈ E(localGrid p s (localGridCount s epsilon))) :
    Nonempty (Σ r : RefinedSourceFaceCrosscutData P F A,
      RefinedCrosscutOverlayData r p s epsilon) := by
  obtain ⟨d⟩ := P.exists_sourceFaceCrosscutData hF hFbdd hab hAline hy
  obtain ⟨r⟩ := d.exists_refinement
  obtain ⟨Q⟩ := r.subdivision.pair.exists_sourceNonboundarySegmentCover
  obtain ⟨w⟩ := Q.exists_crosscutOverlayRelabeling
    r.crosscutData.crosscut p s epsilon []
  have hJsource :
      r.crosscutData.crosscut.1 ∈ r.subdivision.pair.src.skeletonSet ∧
        r.crosscutData.crosscut.2 ∈ r.subdivision.pair.src.skeletonSet := by
    rw [r.subdivision.skeletonSet_eq]
    exact ⟨r.crosscutData.left_mem_skeleton, r.crosscutData.right_mem_skeleton⟩
  exact ⟨⟨r, {
    cover := Q
    relabeling := w
    isDrawing := w.graph_isDrawing hs r.crosscutData.nondeg r.geometry hwindow
    isTwoConnected := w.graph_isTwoConnected_of_crosscut_grid_edge
      hs r.crosscutData.nondeg r.geometry hwindow hJsource hA r.crosscutData.grid_subset
    sourceSkeleton_subset := w.sourceSkeleton_subset_graph
    pointSet_subset := w.graph_pointSet_subset hs r.geometry hwindow
    localGrid_subset := w.localGrid_subset_graph
  }⟩⟩

/-- Complete local-grid source attachment for the crosscut case in which the selected source
face has no wild-boundary points on its frontier.  The face crosscut swallows the chosen raw
grid edge, its traced subdivision is attached as an ear, and the grid trace is then glued along
the two distinct ends of that edge. -/
theorem GeneratedPair.exists_localGridSourceExtension_of_face_frontier
    [Infinite γ] {F : γ} {A : Piece} {p : Plane} {s epsilon : ℝ}
    (hF : F ∈ P.str.faces) (hFbdd : Bornology.IsBounded (P.src.cell F))
    {a b y : Plane} (hab : a ≠ b)
    (hAline : A.interior ⊆ Plane.line a b ∩ P.src.cell F)
    (hy : y ∈ A.interior)
    (hfrontier : frontier (P.src.cell F) ⊆ srcDom \ srcOuter)
    (hs : 0 < s) (hwindow : Plane.closedSquare p s ⊆ srcDom \ srcOuter)
    (hsource : IsConnected P.src.nonboundary)
    (hA : A ∈ E(localGrid p s (localGridCount s epsilon))) :
    Nonempty (LocalGridSourceExtensionData P p s epsilon) := by
  obtain ⟨d⟩ := P.exists_sourceFaceCrosscutData hF hFbdd hab hAline hy
  obtain ⟨Q⟩ := P.exists_sourceNonboundarySegmentCover
  obtain ⟨w⟩ := Q.exists_crosscutOverlayRelabeling d.crosscut p s epsilon []
  have hsource' : IsConnected (P.src.skeletonSet \ srcOuter) := by
    rwa [P.src_nonboundary_eq] at hsource
  exact ⟨{
    graph := w.graph
    drawing := w.drawing
    isSourceExtension :=
      w.isSourceExtension_of_crosscut_grid_edge hs d.nondeg
        (d.seg_subset_interior hfrontier) hwindow hsource'
        ⟨d.left_mem_skeleton, d.right_mem_skeleton⟩ hA d.grid_subset
    localGrid_subset := w.localGrid_subset_graph
  }⟩

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/SourceAttachment.lean ======

-- ====== begin DifferentialGeometry/External/Schoenflies/OverlayExtension.lean ======
section


/-!
# Extending an existing straight overlay

The final component-joining step of the local-grid construction starts from an already
subdivided straight inner overlay and appends one polygonal joining arc.  Reusing the original
source pieces would lose the old cut points.  Instead, this module lists the *current overlay
edges* as the new source pieces and retains every current vertex as a prescribed cut point.

The resulting overlay is automatically a plane subdivision of the old overlay.  This is the
finite straight-line engine needed before the wild outer graph and the joining ear are glued.
-/

open Set
open scoped Graph

namespace Schoenflies

open _root_.Schoenflies.Graph

namespace IsPlaneSubdivisionExtension

variable {β δ κ : Type*}
  {G : Graph Plane β} {Gdraw : β → ℝ → Plane}
  {H : Graph Plane δ} {Hdraw : δ → ℝ → Plane}
  {K : Graph Plane κ} {Kdraw : κ → ℝ → Plane}

/-- Plane subdivision extensions compose.  At a point of an old edge away from final vertices,
the intermediate carrier supplies an intermediate edge; both absorption clauses then apply. -/
theorem trans (hGH : IsPlaneSubdivisionExtension G Gdraw H Hdraw)
    (hHK : IsPlaneSubdivisionExtension H Hdraw K Kdraw) :
    IsPlaneSubdivisionExtension G Gdraw K Kdraw where
  finite := hHK.finite
  oldIsDrawing := hGH.oldIsDrawing
  isDrawing := hHK.isDrawing
  vertexSet_subset := hGH.vertexSet_subset.trans hHK.vertexSet_subset
  pointSet_subset := hGH.pointSet_subset.trans hHK.pointSet_subset
  edge_subset := by
    intro e he f hf hmeet
    obtain ⟨z, hzf, hze, hznotK⟩ := hmeet
    have hzH : z ∈ Graph.pointSet H Hdraw :=
      hGH.pointSet_subset (Graph.edgeArc_subset_pointSet he hze)
    rcases hzH with hzHV | hzHE
    · exact (hznotK (hHK.vertexSet_subset hzHV)).elim
    · obtain ⟨g, hg, hzg⟩ := Set.mem_iUnion₂.1 hzHE
      have hznotH : z ∉ V(H) := fun hzV => hznotK (hHK.vertexSet_subset hzV)
      exact (hHK.edge_subset hg hf ⟨z, hzf, hzg, hznotK⟩).trans
        (hGH.edge_subset he hg ⟨z, hzg, hze, hznotH⟩)

end IsPlaneSubdivisionExtension

/-- The already-subdivided edges of a finite straight overlay, listed as pieces. -/
noncomputable def currentOverlayPieces (pieces : List Piece) (extra : List Plane) : List Piece :=
  (attachGraph pieces extra).edgeFinset.toList

@[simp] theorem mem_currentOverlayPieces {pieces : List Piece} {extra : List Plane} {R : Piece} :
    R ∈ currentOverlayPieces pieces extra ↔ R ∈ E(attachGraph pieces extra) := by
  rw [currentOverlayPieces, Finset.mem_toList, Graph.mem_edgeFinset]

/-- Append further straight pieces to the current overlay edge list. -/
noncomputable def extendedOverlayPieces
    (pieces : List Piece) (extra : List Plane) (joins : List Piece) : List Piece :=
  currentOverlayPieces pieces extra ++ joins

/-- Re-overlay the current straight graph together with the joining pieces, retaining every
old vertex as a cut point. -/
noncomputable def extendOverlay
    (pieces : List Piece) (extra : List Plane) (joins : List Piece) : Graph Plane Piece :=
  attachGraph (extendedOverlayPieces pieces extra joins)
    (attachGraph pieces extra).vertexFinset.toList

instance extendOverlay_finite (pieces : List Piece) (extra : List Plane) (joins : List Piece) :
    (extendOverlay pieces extra joins).Finite := attachGraph_finite _ _

/-- Every current overlay edge is nondegenerate. -/
theorem currentOverlayPieces_nondeg {pieces : List Piece} {extra : List Plane}
    (hpieces : ∀ R ∈ pieces, R.Nondeg) :
    ∀ R ∈ currentOverlayPieces pieces extra, R.Nondeg := by
  intro R hR
  have hRedge : R ∈ E(attachGraph pieces extra) := mem_currentOverlayPieces.1 hR
  change R ∈ overlayPieces pieces (attachPoints pieces extra) at hRedge
  exact overlayPieces_nondeg _ hpieces R hRedge

/-- The edge list of the current overlay has exactly the current overlay's carrier. -/
theorem cover_currentOverlayPieces (pieces : List Piece) (extra : List Plane) :
    cover (currentOverlayPieces pieces extra) =
      Graph.pointSet (attachGraph pieces extra) segmentDrawing := by
  ext x
  constructor
  · intro hx
    obtain ⟨R, hR, hxR⟩ := mem_cover_iff.1 hx
    exact Graph.edgeArc_subset_pointSet (mem_currentOverlayPieces.1 hR) (by
      rwa [edgeArc_segmentDrawing])
  · intro hx
    rcases hx with hxV | hxE
    · change x ∈ V(overlayGraph pieces (attachPoints pieces extra)) at hxV
      obtain ⟨R, hR, hxR⟩ := hxV
      apply mem_cover_iff.2
      refine ⟨R, mem_currentOverlayPieces.2 hR, ?_⟩
      rcases hxR with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
    · obtain ⟨R, hR, hxR⟩ := Set.mem_iUnion₂.1 hxE
      exact mem_cover_iff.2 ⟨R, mem_currentOverlayPieces.2 hR, by
        rwa [edgeArc_segmentDrawing] at hxR⟩

/-- The extended overlay occupies exactly the old carrier together with the joining carrier. -/
theorem extendOverlay_pointSet
    (pieces : List Piece) (extra : List Plane) (joins : List Piece) :
    Graph.pointSet (extendOverlay pieces extra joins) segmentDrawing =
      Graph.pointSet (attachGraph pieces extra) segmentDrawing ∪ cover joins := by
  rw [extendOverlay, attachGraph_pointSet, extendedOverlayPieces, cover_append,
    cover_currentOverlayPieces]

/-- The extended overlay is a finite straight-line plane graph. -/
theorem extendOverlay_isDrawing
    {pieces : List Piece} {extra : List Plane} {joins : List Piece}
    (hpieces : ∀ R ∈ pieces, R.Nondeg) (hjoins : ∀ R ∈ joins, R.Nondeg) :
    Graph.IsDrawing (extendOverlay pieces extra joins) segmentDrawing := by
  apply attachGraph_isDrawing
  intro R hR
  rcases List.mem_append.1 hR with hR | hR
  · exact currentOverlayPieces_nondeg hpieces R hR
  · exact hjoins R hR

/-- Every old overlay vertex is retained by the extended overlay. -/
theorem attachGraphVertices_subset_extendOverlay
    {pieces : List Piece} {extra : List Plane} {joins : List Piece}
    (hpieces : ∀ R ∈ pieces, R.Nondeg) (hjoins : ∀ R ∈ joins, R.Nondeg) :
    V(attachGraph pieces extra) ⊆ V(extendOverlay pieces extra joins) := by
  intro x hx
  change x ∈ V(overlayGraph (extendedOverlayPieces pieces extra joins)
    (attachPoints (extendedOverlayPieces pieces extra joins)
      (attachGraph pieces extra).vertexFinset.toList))
  apply overlayGraph_mem_vertexSet_of_mem_cover
  · intro R hR
    rcases List.mem_append.1 hR with hR | hR
    · exact currentOverlayPieces_nondeg hpieces R hR
    · exact hjoins R hR
  · apply mem_attachPoints_of_mem
    rw [Finset.mem_toList, Graph.mem_vertexFinset]
    exact hx
  · rw [extendedOverlayPieces, cover_append, cover_currentOverlayPieces]
    exact Or.inl (Graph.vertexSet_subset_pointSet hx)

/-- A new overlay edge meeting an old straight edge away from new vertices is one of its
subdivision pieces. -/
theorem extendOverlay_edge_subset
    {pieces : List Piece} {extra : List Plane} {joins : List Piece}
    (hpieces : ∀ R ∈ pieces, R.Nondeg) (hjoins : ∀ R ∈ joins, R.Nondeg) :
    ∀ {A : Piece}, A ∈ E(attachGraph pieces extra) → ∀ {R : Piece},
      R ∈ E(extendOverlay pieces extra joins) →
      (Graph.edgeArc segmentDrawing R ∩
        (Graph.edgeArc segmentDrawing A \ V(extendOverlay pieces extra joins))).Nonempty →
      Graph.edgeArc segmentDrawing R ⊆ Graph.edgeArc segmentDrawing A := by
  intro A hA R hR hmeet
  obtain ⟨z, hzR, hzA, hznot⟩ := hmeet
  obtain ⟨R', hR', hzR', hR'A⟩ :=
    exists_overlayPiece_mem_subset
      (points := attachPoints (extendedOverlayPieces pieces extra joins)
        (attachGraph pieces extra).vertexFinset.toList)
      (P₀ := A)
      (List.mem_append_left joins (mem_currentOverlayPieces.2 hA))
      (by rwa [edgeArc_segmentDrawing] at hzA)
  have hzR'Arc : z ∈ Graph.edgeArc segmentDrawing R' := by
    rwa [edgeArc_segmentDrawing]
  have hRR' : R = R' :=
    (extendOverlay_isDrawing hpieces hjoins).unique_edge_at
      hR hR' hznot hzR hzR'Arc
  rw [hRR', edgeArc_segmentDrawing, edgeArc_segmentDrawing]
  exact hR'A

/-- Every edge of the extended overlay is cut either from a current overlay edge or from one
of the newly appended pieces. -/
theorem extendOverlay_edge_source
    {pieces : List Piece} {extra : List Plane} {joins : List Piece}
    {R : Piece} (hR : R ∈ E(extendOverlay pieces extra joins)) :
    (∃ A ∈ E(attachGraph pieces extra), R.seg ⊆ A.seg) ∨
      ∃ A ∈ joins, R.seg ⊆ A.seg := by
  change R ∈ overlayPieces (extendedOverlayPieces pieces extra joins)
    (attachPoints (extendedOverlayPieces pieces extra joins)
      (attachGraph pieces extra).vertexFinset.toList) at hR
  obtain ⟨R₀, hR₀, rfl⟩ := mem_overlayPieces.1 hR
  obtain ⟨A, hA, hsub, -⟩ := subdivide_subset _ _ R₀ hR₀
  rw [orientPiece_seg]
  rcases List.mem_append.1 hA with hA | hA
  · exact Or.inl ⟨A, mem_currentOverlayPieces.1 hA, hsub⟩
  · exact Or.inr ⟨A, hA, hsub⟩

/-- Re-overlaying after adjoining joining pieces is a plane subdivision extension of the
current straight overlay. -/
theorem attachGraph_isPlaneSubdivisionExtension_extendOverlay
    {pieces : List Piece} {extra : List Plane} {joins : List Piece}
    (hpieces : ∀ R ∈ pieces, R.Nondeg) (hjoins : ∀ R ∈ joins, R.Nondeg) :
    IsPlaneSubdivisionExtension (attachGraph pieces extra) segmentDrawing
      (extendOverlay pieces extra joins) segmentDrawing where
  finite := inferInstance
  oldIsDrawing := attachGraph_isDrawing hpieces extra
  isDrawing := extendOverlay_isDrawing hpieces hjoins
  vertexSet_subset := attachGraphVertices_subset_extendOverlay hpieces hjoins
  pointSet_subset := by
    rw [extendOverlay_pointSet]
    exact subset_union_left
  edge_subset := by
    intro A hA R hR hmeet
    exact extendOverlay_edge_subset hpieces hjoins hA hR hmeet

/-- In particular, a 2-connected current overlay remains 2-connected on its exact traced
carrier after adjoining and subdividing the joining pieces. -/
theorem attachGraphTrace_isTwoConnected_extendOverlay
    {pieces : List Piece} {extra : List Plane} {joins : List Piece}
    (hpieces : ∀ R ∈ pieces, R.Nondeg) (hjoins : ∀ R ∈ joins, R.Nondeg)
    (htwo : (attachGraph pieces extra).IsTwoConnected) :
    (Graph.traceGraph (extendOverlay pieces extra joins) segmentDrawing
      (Graph.pointSet (attachGraph pieces extra) segmentDrawing)).IsTwoConnected :=
  (attachGraph_isPlaneSubdivisionExtension_extendOverlay hpieces hjoins).trace_isTwoConnected
    htwo

end Schoenflies
end
-- ====== end DifferentialGeometry/External/Schoenflies/OverlayExtension.lean ======
