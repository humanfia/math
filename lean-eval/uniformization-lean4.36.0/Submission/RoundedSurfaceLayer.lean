import Submission.RoundedBoundaryStructure
import Submission.RoundedFullSurfaceExhaustion

noncomputable section


open LeanEval.Geometry
open scoped Manifold ContDiff Topology

namespace Submission

open Set
open ComplexCoordinateDisk

/-- The closed region between two nested rounded/full ambient C¹ surfaces. -/
def ambientC1SurfaceLayer {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (K L : AmbientC1CompactSurface X) : Set X :=
  L.carrier \ interior K.carrier

namespace AmbientC1SurfaceLayer

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]

variable (K L : AmbientC1CompactSurface X)

omit [T2Space X] in
theorem subset_outer : ambientC1SurfaceLayer K L ⊆ L.carrier :=
  sdiff_subset

omit [T2Space X] in
theorem disjoint_inner_interior :
    Disjoint (ambientC1SurfaceLayer K L) (interior K.carrier) := by
  rw [Set.disjoint_left]
  exact fun _ hp hpInterior => hp.2 hpInterior

theorem isClosed : IsClosed (ambientC1SurfaceLayer K L) := by
  rw [ambientC1SurfaceLayer, sdiff_eq]
  exact L.isCompact_carrier.isClosed.inter isOpen_interior.isClosed_compl

omit [T2Space X] in
theorem isCompact : IsCompact (ambientC1SurfaceLayer K L) := by
  rw [ambientC1SurfaceLayer, sdiff_eq]
  exact L.isCompact_carrier.inter_right isOpen_interior.isClosed_compl

/-- Nested-through-interior compact surfaces have disjoint frontiers. -/
theorem disjoint_frontiers (hKL : K.carrier ⊆ interior L.carrier) :
    Disjoint (frontier K.carrier) (frontier L.carrier) := by
  rw [Set.disjoint_left]
  intro p hpK hpL
  have hpKC : p ∈ K.carrier :=
    K.isCompact_carrier.isClosed.frontier_subset hpK
  have hpLI : p ∈ interior L.carrier := hKL hpKC
  exact ((mem_frontier_iff_notMem_interior
    (L.isCompact_carrier.isClosed.frontier_subset hpL)).mp hpL) hpLI

/-- The boundary of a closed layer is exactly its incoming and outgoing stage frontiers. -/
theorem frontier_eq_union (hKL : K.carrier ⊆ interior L.carrier) :
    frontier (ambientC1SurfaceLayer K L) =
      frontier K.carrier ∪ frontier L.carrier := by
  apply Set.Subset.antisymm
  · intro p hp
    have hpLayer : p ∈ ambientC1SurfaceLayer K L :=
      (isClosed K L).frontier_subset hp
    by_cases hpK : p ∈ K.carrier
    · left
      exact (mem_frontier_iff_notMem_interior hpK).mpr hpLayer.2
    · right
      apply (mem_frontier_iff_notMem_interior hpLayer.1).mpr
      intro hpLInterior
      have hpKcompl : p ∈ K.carrierᶜ := hpK
      have hpInteriorLayer : p ∈ interior (ambientC1SurfaceLayer K L) := by
        apply interior_maximal
          (t := interior L.carrier ∩ K.carrierᶜ)
        · intro q hq
          exact ⟨interior_subset hq.1,
            fun hqKI => hq.2 (interior_subset hqKI)⟩
        · exact isOpen_interior.inter K.isCompact_carrier.isClosed.isOpen_compl
        · exact ⟨hpLInterior, hpKcompl⟩
      exact ((mem_frontier_iff_notMem_interior hpLayer).mp hp) hpInteriorLayer
  · intro p hp
    rcases hp with hpK | hpL
    · have hpKC : p ∈ K.carrier :=
        K.isCompact_carrier.isClosed.frontier_subset hpK
      have hpLayer : p ∈ ambientC1SurfaceLayer K L := by
        exact ⟨interior_subset (hKL hpKC),
          (mem_frontier_iff_notMem_interior hpKC).mp hpK⟩
      apply (mem_frontier_iff_notMem_interior hpLayer).mpr
      intro hpLayerInterior
      have hpClosure : p ∈ closure (interior K.carrier) := by
        rw [K.closure_interior_carrier]
        exact hpKC
      have hmeet : (interior (ambientC1SurfaceLayer K L) ∩
          interior K.carrier).Nonempty :=
        mem_closure_iff.mp hpClosure
          (interior (ambientC1SurfaceLayer K L)) isOpen_interior hpLayerInterior
      have hmeet' : (ambientC1SurfaceLayer K L ∩
          interior K.carrier).Nonempty :=
        hmeet.mono (inter_subset_inter_left _ interior_subset)
      rw [Set.disjoint_iff_inter_eq_empty.mp
        (disjoint_inner_interior K L)] at hmeet'
      exact Set.not_nonempty_empty hmeet'
    · have hpLC : p ∈ L.carrier :=
        L.isCompact_carrier.isClosed.frontier_subset hpL
      have hpNotK : p ∉ K.carrier := by
        intro hpK
        exact ((mem_frontier_iff_notMem_interior hpLC).mp hpL) (hKL hpK)
      have hpLayer : p ∈ ambientC1SurfaceLayer K L :=
        ⟨hpLC, fun hpKI => hpNotK (interior_subset hpKI)⟩
      apply (mem_frontier_iff_notMem_interior hpLayer).mpr
      intro hpLayerInterior
      have hpLInterior : p ∈ interior L.carrier :=
        interior_mono (subset_outer K L) hpLayerInterior
      exact ((mem_frontier_iff_notMem_interior hpLC).mp hpL) hpLInterior

/-- Reflection of the first coordinate as a globally C¹ coordinate-plane chart. -/
noncomputable def reflectFirstRealProdC1 :
    OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
  SurfaceLayer.reflectFirstRealProd.toOpenPartialHomeomorph

theorem contDiff_reflectFirstRealProdC1 :
    ContDiff ℝ 1 (reflectFirstRealProdC1 : (ℝ × ℝ) → ℝ × ℝ) := by
  change ContDiff ℝ 1 (fun q : ℝ × ℝ => (-q.1, q.2))
  fun_prop

theorem contDiff_reflectFirstRealProdC1_symm :
    ContDiff ℝ 1 (reflectFirstRealProdC1.symm : (ℝ × ℝ) → ℝ × ℝ) := by
  change ContDiff ℝ 1 (fun q : ℝ × ℝ => (-q.1, q.2))
  fun_prop

/-- The inner frontier obtains its C¹ layer chart by restricting to the outer interior and
reflecting the exterior side of the incoming boundary. -/
theorem exists_inner_ambientC1_halfPlane_model
    (hKL : K.carrier ⊆ interior L.carrier)
    {p : X} (hp : p ∈ frontier K.carrier) :
    ∃ e : AmbientRealC1OpenPartialHomeomorph X,
      p ∈ e.toOpenPartialHomeomorph.source ∧
        e.toOpenPartialHomeomorph.IsImage
          (ambientC1SurfaceLayer K L) coordinateHalfPlane := by
  obtain ⟨e, hpE, himage⟩ := K.exists_ambient_halfPlane_model hp
  let er := e.restrOpen (interior L.carrier) isOpen_interior
  have hpK : p ∈ K.carrier :=
    K.isCompact_carrier.isClosed.frontier_subset hp
  have hpLInterior : p ∈ interior L.carrier := hKL hpK
  have hpEr : p ∈ er.toOpenPartialHomeomorph.source := by
    change p ∈ e.toOpenPartialHomeomorph.source ∩ interior L.carrier
    exact ⟨hpE, hpLInterior⟩
  have hlocalImage : er.toOpenPartialHomeomorph.IsImage
      (ambientC1SurfaceLayer K L)
      ((interior coordinateHalfPlane)ᶜ : Set (ℝ × ℝ)) := by
    apply ComplexCoordinateDisk.isImage_restrOpen_of_local_iff
      e.toOpenPartialHomeomorph himage.interior.compl
        (interior L.carrier) isOpen_interior
    intro q hqL
    constructor
    · intro hqNotInterior
      exact ⟨interior_subset hqL, hqNotInterior⟩
    · intro hqLayer hqInterior
      exact hqLayer.2 hqInterior
  let e' := er.transPlane reflectFirstRealProdC1
    contDiff_reflectFirstRealProdC1.contDiffOn
    contDiff_reflectFirstRealProdC1_symm.contDiffOn
  refine ⟨e', ?_, ?_⟩
  · change p ∈ (er.toOpenPartialHomeomorph.trans reflectFirstRealProdC1).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hpEr, mem_univ _⟩
  · intro q hq
    change q ∈ (er.toOpenPartialHomeomorph.trans reflectFirstRealProdC1).source at hq
    rw [OpenPartialHomeomorph.trans_source] at hq
    change SurfaceLayer.reflectFirstRealProd (er.toOpenPartialHomeomorph q) ∈
      coordinateHalfPlane ↔ q ∈ ambientC1SurfaceLayer K L
    rw [SurfaceLayer.reflectFirstRealProd_mem_halfPlane_iff]
    exact hlocalImage hq.1

/-- The outer frontier retains its C¹ half-plane chart after restriction away from the inner
compact carrier. -/
theorem exists_outer_ambientC1_halfPlane_model
    (hKL : K.carrier ⊆ interior L.carrier)
    {p : X} (hp : p ∈ frontier L.carrier) :
    ∃ e : AmbientRealC1OpenPartialHomeomorph X,
      p ∈ e.toOpenPartialHomeomorph.source ∧
        e.toOpenPartialHomeomorph.IsImage
          (ambientC1SurfaceLayer K L) coordinateHalfPlane := by
  obtain ⟨e, hpE, himage⟩ := L.exists_ambient_halfPlane_model hp
  have hpL : p ∈ L.carrier :=
    L.isCompact_carrier.isClosed.frontier_subset hp
  have hpNotK : p ∉ K.carrier := by
    intro hpK
    exact (mem_interior_iff_notMem_frontier hpL).mp (hKL hpK) hp
  let er := e.restrOpen K.carrierᶜ K.isCompact_carrier.isClosed.isOpen_compl
  refine ⟨er, ?_, ?_⟩
  · change p ∈ e.toOpenPartialHomeomorph.source ∩ K.carrierᶜ
    exact ⟨hpE, hpNotK⟩
  · apply ComplexCoordinateDisk.isImage_restrOpen_of_local_iff
      e.toOpenPartialHomeomorph himage K.carrierᶜ
        K.isCompact_carrier.isClosed.isOpen_compl
    intro q hqNotK
    constructor
    · intro hqL
      exact ⟨hqL, fun hqKI => hqNotK (interior_subset hqKI)⟩
    · exact fun hqLayer => hqLayer.1

theorem mem_interior_of_not_mem_frontiers
    {p : X} (hp : p ∈ ambientC1SurfaceLayer K L)
    (hpInner : p ∉ frontier K.carrier)
    (hpOuter : p ∉ frontier L.carrier) :
    p ∈ interior (ambientC1SurfaceLayer K L) := by
  have hpLInterior : p ∈ interior L.carrier :=
    (mem_interior_iff_notMem_frontier hp.1).mpr hpOuter
  have hpNotK : p ∉ K.carrier := by
    intro hpK
    have hpKFrontier : p ∈ frontier K.carrier :=
      (mem_frontier_iff_notMem_interior hpK).mpr hp.2
    exact hpInner hpKFrontier
  apply interior_maximal (t := interior L.carrier ∩ K.carrierᶜ)
  · intro q hq
    exact ⟨interior_subset hq.1,
      fun hqInterior => hq.2 (interior_subset hqInterior)⟩
  · exact isOpen_interior.inter K.isCompact_carrier.isClosed.isOpen_compl
  · exact ⟨hpLInterior, hpNotK⟩

/-- Every point of a rounded C¹ surface layer has a topological half-space chart; its boundary
charts are the underlying homeomorphisms of the genuine ambient C¹ models above. -/
theorem exists_halfSpaceChart
    (hKL : K.carrier ⊆ interior L.carrier)
    (p : ambientC1SurfaceLayer K L) :
    ∃ e : OpenPartialHomeomorph
      (ambientC1SurfaceLayer K L) (EuclideanHalfSpace 2),
      p ∈ e.source := by
  by_cases hpInner : p.1 ∈ frontier K.carrier
  · obtain ⟨e, hpE, himage⟩ :=
      exists_inner_ambientC1_halfPlane_model K L hKL hpInner
    exact ⟨halfPlaneSubtypeLocalChart e.toOpenPartialHomeomorph himage p hpE,
      mem_halfPlaneSubtypeLocalChart_source
        e.toOpenPartialHomeomorph himage p hpE⟩
  by_cases hpOuter : p.1 ∈ frontier L.carrier
  · obtain ⟨e, hpE, himage⟩ :=
      exists_outer_ambientC1_halfPlane_model K L hKL hpOuter
    exact ⟨halfPlaneSubtypeLocalChart e.toOpenPartialHomeomorph himage p hpE,
      mem_halfPlaneSubtypeLocalChart_source
        e.toOpenPartialHomeomorph himage p hpE⟩
  · have hpInterior : p.1 ∈ interior (ambientC1SurfaceLayer K L) :=
      mem_interior_of_not_mem_frontiers K L p.2 hpInner hpOuter
    exact ⟨interiorHalfSpaceChart (ambientC1SurfaceLayer K L) p hpInterior,
      mem_interiorHalfSpaceChart_source
        (ambientC1SurfaceLayer K L) p hpInterior⟩

@[instance_reducible]
noncomputable def chartedSpaceEuclideanHalfSpace
    (hKL : K.carrier ⊆ interior L.carrier) :
    ChartedSpace (EuclideanHalfSpace 2) (ambientC1SurfaceLayer K L) := by
  let chosenChart : ambientC1SurfaceLayer K L →
      OpenPartialHomeomorph
        (ambientC1SurfaceLayer K L) (EuclideanHalfSpace 2) :=
    fun p => Classical.choose (exists_halfSpaceChart K L hKL p)
  exact
    { atlas := Set.range chosenChart
      chartAt := chosenChart
      mem_chart_source := fun p =>
        Classical.choose_spec (exists_halfSpaceChart K L hKL p)
      chart_mem_atlas := fun p => Set.mem_range_self p }

theorem isManifold_zero_euclideanHalfSpace
    (hKL : K.carrier ⊆ interior L.carrier) :
    letI := chartedSpaceEuclideanHalfSpace K L hKL
    IsManifold (modelWithCornersEuclideanHalfSpace 2) 0
      (ambientC1SurfaceLayer K L) := by
  infer_instance

/-- Each relative component is simultaneously the intersection of the layer with an ambient
open set and with an ambient closed set. -/
theorem exists_open_closed_component_eq
    (hKL : K.carrier ⊆ interior L.carrier)
    (q : ambientC1SurfaceLayer K L) :
    ∃ O F : Set X, IsOpen O ∧ IsClosed F ∧
      connectedComponentIn (ambientC1SurfaceLayer K L) q =
        O ∩ ambientC1SurfaceLayer K L ∧
      connectedComponentIn (ambientC1SurfaceLayer K L) q =
        F ∩ ambientC1SurfaceLayer K L := by
  let _ := chartedSpaceEuclideanHalfSpace K L hKL
  let _ : LocallyPathConnectedSpace (ambientC1SurfaceLayer K L) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2)
      (ambientC1SurfaceLayer K L)
  let _ : LocallyConnectedSpace (ambientC1SurfaceLayer K L) := inferInstance
  have hqImage : connectedComponentIn (ambientC1SurfaceLayer K L) q =
      ((↑) : ambientC1SurfaceLayer K L → X) '' connectedComponent q :=
    connectedComponentIn_eq_image q.property
  obtain ⟨O, hOopen, hO⟩ :=
    (isOpen_connectedComponent (x := q)).image_val
  obtain ⟨F, hFclosed, hF⟩ :=
    (isClosed_connectedComponent (x := q)).image_val
  exact ⟨O, F, hOopen, hFclosed, hqImage.trans hO, hqImage.trans hF⟩

theorem isClosed_connectedComponentIn
    (hKL : K.carrier ⊆ interior L.carrier)
    (q : ambientC1SurfaceLayer K L) :
    IsClosed (connectedComponentIn (ambientC1SurfaceLayer K L) q) := by
  obtain ⟨_O, F, _hOopen, hFclosed, _hO, hF⟩ :=
    exists_open_closed_component_eq K L hKL q
  rw [hF]
  exact hFclosed.inter (isClosed K L)

theorem isCompact_connectedComponentIn
    (hKL : K.carrier ⊆ interior L.carrier)
    (q : ambientC1SurfaceLayer K L) :
    IsCompact (connectedComponentIn (ambientC1SurfaceLayer K L) q) :=
  (isCompact K L).of_isClosed_subset
    (isClosed_connectedComponentIn K L hKL q)
    (connectedComponentIn_subset (ambientC1SurfaceLayer K L) q)

/-- Every relative layer component meets its incoming frontier. -/
theorem component_inter_inner_frontier_nonempty
    (hKL : K.carrier ⊆ interior L.carrier)
    (q : ambientC1SurfaceLayer K L) :
    (connectedComponentIn (ambientC1SurfaceLayer K L) q ∩
      frontier K.carrier).Nonempty := by
  let C : Set X := connectedComponentIn (ambientC1SurfaceLayer K L) q
  have hqC : (q : X) ∈ C := mem_connectedComponentIn q.property
  have hCsubsetLayer : C ⊆ ambientC1SurfaceLayer K L :=
    connectedComponentIn_subset (ambientC1SurfaceLayer K L) q
  obtain ⟨O, _F, hOopen, _hFclosed, hCO, _hCF⟩ :=
    exists_open_closed_component_eq K L hKL q
  have hCOC : C = O ∩ ambientC1SurfaceLayer K L := by
    simpa only [C] using hCO
  have hCclosed : IsClosed C := by
    simpa only [C] using isClosed_connectedComponentIn K L hKL q
  by_contra hmeet
  have hCsubsetKcompl : C ⊆ K.carrierᶜ := by
    intro z hzC hzK
    have hzLayer := hCsubsetLayer hzC
    have hzFrontier : z ∈ frontier K.carrier :=
      (mem_frontier_iff_notMem_interior hzK).mpr hzLayer.2
    exact hmeet ⟨z, hzC, hzFrontier⟩
  have hCopenForm : C = (O ∩ K.carrierᶜ) ∩ L.carrier := by
    apply Set.Subset.antisymm
    · intro z hzC
      have hzLayer := hCsubsetLayer hzC
      have hzO : z ∈ O := (hCOC ▸ hzC).1
      exact ⟨⟨hzO, hCsubsetKcompl hzC⟩, hzLayer.1⟩
    · intro z hz
      have hzLayer : z ∈ ambientC1SurfaceLayer K L :=
        ⟨hz.2, fun hzInterior => hz.1.2 (interior_subset hzInterior)⟩
      rw [hCOC]
      exact ⟨hz.1.1, hzLayer⟩
  let S : Set L.carrier := ((↑) : L.carrier → X) ⁻¹' C
  have hSclosed : IsClosed S := hCclosed.preimage continuous_subtype_val
  have hSopen : IsOpen S := by
    have hEq : S = ((↑) : L.carrier → X) ⁻¹' (O ∩ K.carrierᶜ) := by
      ext z
      simp only [S, Set.mem_preimage, hCopenForm, Set.mem_inter_iff,
        z.property, and_true]
    rw [hEq]
    exact (hOopen.inter K.isCompact_carrier.isClosed.isOpen_compl).preimage
      continuous_subtype_val
  have hSnonempty : S.Nonempty := ⟨⟨q, q.property.1⟩, hqC⟩
  obtain ⟨k, hkInterior⟩ := K.isConnected_interior.nonempty
  have hkK : k ∈ K.carrier := interior_subset hkInterior
  have hkL : k ∈ L.carrier := interior_subset (hKL hkK)
  let _ : PreconnectedSpace L.carrier :=
    Subtype.preconnectedSpace L.isConnected_carrier.isPreconnected
  have hSuniv : S = univ :=
    IsClopen.eq_univ ⟨hSclosed, hSopen⟩ hSnonempty
  have hkS : (⟨k, hkL⟩ : L.carrier) ∈ S := by
    rw [hSuniv]
    exact mem_univ _
  exact hCsubsetKcompl hkS hkK

/-- Every relative layer component meets its outgoing frontier, using fullness of the inner
stage to exclude a compact trapped complementary component. -/
theorem component_inter_outer_frontier_nonempty
    (hKL : K.carrier ⊆ interior L.carrier)
    (hKFull : IsFull K.carrier)
    (q : ambientC1SurfaceLayer K L) :
    (connectedComponentIn (ambientC1SurfaceLayer K L) q ∩
      frontier L.carrier).Nonempty := by
  let C : Set X := connectedComponentIn (ambientC1SurfaceLayer K L) q
  have hCsubsetLayer : C ⊆ ambientC1SurfaceLayer K L :=
    connectedComponentIn_subset (ambientC1SurfaceLayer K L) q
  obtain ⟨O, _F, hOopen, _hFclosed, hCO, _hCF⟩ :=
    exists_open_closed_component_eq K L hKL q
  have hCOC : C = O ∩ ambientC1SurfaceLayer K L := by
    simpa only [C] using hCO
  have hCclosed : IsClosed C := by
    simpa only [C] using isClosed_connectedComponentIn K L hKL q
  obtain ⟨p, hpC, hpInner⟩ :=
    component_inter_inner_frontier_nonempty K L hKL q
  by_contra hmeet
  have hCsubsetInteriorL : C ⊆ interior L.carrier := by
    intro z hzC
    have hzL : z ∈ L.carrier := (hCsubsetLayer hzC).1
    apply (mem_interior_iff_notMem_frontier hzL).mpr
    intro hzFrontier
    exact hmeet ⟨z, hzC, hzFrontier⟩
  have hpO : p ∈ O := (hCO ▸ hpC).1
  have hpInteriorL : p ∈ interior L.carrier := hCsubsetInteriorL hpC
  have hpClosureKcompl : p ∈ closure K.carrierᶜ := by
    rw [frontier_eq_closure_inter_closure] at hpInner
    exact hpInner.2
  obtain ⟨r, hrOpen, hrKcompl⟩ := mem_closure_iff.mp hpClosureKcompl
    (O ∩ interior L.carrier) (hOopen.inter isOpen_interior)
      ⟨hpO, hpInteriorL⟩
  have hrLayer : r ∈ ambientC1SurfaceLayer K L :=
    ⟨interior_subset hrOpen.2,
      fun hrInterior => hrKcompl (interior_subset hrInterior)⟩
  have hrC : r ∈ C := by
    rw [hCOC]
    exact ⟨hrOpen.1, hrLayer⟩
  let cK : ConnectedComponents (K.carrierᶜ : Set X) :=
    ConnectedComponents.mk ⟨r, hrKcompl⟩
  let R : Set X := complementComponent K.carrier cK
  have hrR : r ∈ R := by
    apply (ComplementComponent.mem_iff_mk_eq hrKcompl cK).mpr
    rfl
  have hRsubsetKcompl : R ⊆ K.carrierᶜ :=
    ComplementComponent.subset_compl cK
  have hRconnected : IsConnected R := ComplementComponent.isConnected cK
  have hCopenOnR : ∀ z ∈ R,
      z ∈ C ↔ z ∈ O ∩ interior L.carrier := by
    intro z hzR
    constructor
    · intro hzC
      exact ⟨(hCOC ▸ hzC).1, hCsubsetInteriorL hzC⟩
    · intro hz
      have hzLayer : z ∈ ambientC1SurfaceLayer K L :=
        ⟨interior_subset hz.2,
          fun hzInterior => hRsubsetKcompl hzR (interior_subset hzInterior)⟩
      rw [hCOC]
      exact ⟨hz.1, hzLayer⟩
  let S : Set R := ((↑) : R → X) ⁻¹' C
  have hSclosed : IsClosed S := hCclosed.preimage continuous_subtype_val
  have hSopen : IsOpen S := by
    have hEq : S = ((↑) : R → X) ⁻¹' (O ∩ interior L.carrier) := by
      ext z
      exact hCopenOnR z z.property
    rw [hEq]
    exact (hOopen.inter isOpen_interior).preimage continuous_subtype_val
  have hSnonempty : S.Nonempty := ⟨⟨r, hrR⟩, hrC⟩
  let _ : PreconnectedSpace R :=
    Subtype.preconnectedSpace hRconnected.isPreconnected
  have hSuniv : S = univ :=
    IsClopen.eq_univ ⟨hSclosed, hSopen⟩ hSnonempty
  have hRsubsetC : R ⊆ C := by
    intro z hzR
    have hzS : (⟨z, hzR⟩ : R) ∈ S := by
      rw [hSuniv]
      exact mem_univ _
    exact hzS
  have hCcompact : IsCompact C := by
    simpa only [C] using isCompact_connectedComponentIn K L hKL q
  have hclosureRcompact : IsCompact (closure R) :=
    hCcompact.of_isClosed_subset isClosed_closure
      (closure_minimal hRsubsetC hCclosed)
  exact hKFull cK hclosureRcompact

/-- Exact accepted two-sided layer package: compactness, disjoint boundary decomposition, and
intersection of every relative component with both stage frontiers. -/
theorem compact_boundary_decomposition_and_components_meet_both
    (hKL : K.carrier ⊆ interior L.carrier)
    (hKFull : IsFull K.carrier) :
    IsCompact (ambientC1SurfaceLayer K L) ∧
    Disjoint (frontier K.carrier) (frontier L.carrier) ∧
    frontier (ambientC1SurfaceLayer K L) =
      frontier K.carrier ∪ frontier L.carrier ∧
    ∀ q : ambientC1SurfaceLayer K L,
      (connectedComponentIn (ambientC1SurfaceLayer K L) q ∩
        frontier K.carrier).Nonempty ∧
      (connectedComponentIn (ambientC1SurfaceLayer K L) q ∩
        frontier L.carrier).Nonempty := by
  refine ⟨isCompact K L, disjoint_frontiers K L hKL,
    frontier_eq_union K L hKL, ?_⟩
  intro q
  exact ⟨component_inter_inner_frontier_nonempty K L hKL q,
    component_inter_outer_frontier_nonempty K L hKL hKFull q⟩

/-- Every connected component of the layer boundary lies wholly in exactly one of the two
disjoint stage frontiers. -/
theorem boundary_component_lies_in_one_frontier
    (hKL : K.carrier ⊆ interior L.carrier)
    (q : frontier (ambientC1SurfaceLayer K L)) :
    connectedComponentIn (frontier (ambientC1SurfaceLayer K L)) q ⊆
        frontier K.carrier ∨
      connectedComponentIn (frontier (ambientC1SurfaceLayer K L)) q ⊆
        frontier L.carrier := by
  let C := connectedComponentIn (frontier (ambientC1SurfaceLayer K L)) q
  have hCconnected : IsConnected C :=
    isConnected_connectedComponentIn_iff.mpr q.property
  have hCcover : C ⊆ frontier K.carrier ∪ frontier L.carrier := by
    intro p hp
    rw [← frontier_eq_union K L hKL]
    exact connectedComponentIn_subset
      (frontier (ambientC1SurfaceLayer K L)) q hp
  have hCdisjoint : C ∩ (frontier K.carrier ∩ frontier L.carrier) = ∅ := by
    rw [Set.disjoint_iff_inter_eq_empty.mp (disjoint_frontiers K L hKL),
      inter_empty]
  exact (isPreconnected_iff_subset_of_disjoint_closed.mp
    hCconnected.isPreconnected) (frontier K.carrier) (frontier L.carrier)
      isClosed_frontier isClosed_frontier hCcover hCdisjoint

end AmbientC1SurfaceLayer

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

/-- The exact two-sided layer package specialized to consecutive stages of the canonical
rounded/full C¹ exhaustion. -/
theorem roundedFullSurfaceStage_layer_package
    (E : CompactExhaustion X) (y : X) (n : ℕ) :
    IsCompact (ambientC1SurfaceLayer
      (roundedFullSurfaceStage E y n) (roundedFullSurfaceStage E y (n + 1))) ∧
    Disjoint (frontier (roundedFullSurfaceStage E y n).carrier)
      (frontier (roundedFullSurfaceStage E y (n + 1)).carrier) ∧
    frontier (ambientC1SurfaceLayer
      (roundedFullSurfaceStage E y n) (roundedFullSurfaceStage E y (n + 1))) =
      frontier (roundedFullSurfaceStage E y n).carrier ∪
        frontier (roundedFullSurfaceStage E y (n + 1)).carrier ∧
    ∀ q : ambientC1SurfaceLayer
        (roundedFullSurfaceStage E y n) (roundedFullSurfaceStage E y (n + 1)),
      (connectedComponentIn
          (ambientC1SurfaceLayer
            (roundedFullSurfaceStage E y n) (roundedFullSurfaceStage E y (n + 1))) q ∩
        frontier (roundedFullSurfaceStage E y n).carrier).Nonempty ∧
      (connectedComponentIn
          (ambientC1SurfaceLayer
            (roundedFullSurfaceStage E y n) (roundedFullSurfaceStage E y (n + 1))) q ∩
        frontier (roundedFullSurfaceStage E y (n + 1)).carrier).Nonempty :=
  AmbientC1SurfaceLayer.compact_boundary_decomposition_and_components_meet_both
    (roundedFullSurfaceStage E y n) (roundedFullSurfaceStage E y (n + 1))
    (roundedFullSurfaceStage_subset_interior_succ E y n)
    (roundedFullSurfaceStage_isFull E y n)

end Submission
