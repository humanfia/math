import Submission.ConnectedInterior

noncomputable section


open LeanEval.Geometry
open scoped Manifold

namespace Submission

open Set
open ComplexCoordinateDisk

/-- The closed layer between a compact surface `K` and a larger compact surface `L`. -/
def surfaceLayer {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (K L : FilledRegularizedCompactSurface X) : Set X :=
  L.carrier \ interior K.carrier

namespace SurfaceLayer

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

variable (K L : FilledRegularizedCompactSurface X)

omit [T2Space X] [ConnectedSpace X] [IsManifold mℂ 1 X] in
theorem subset_outer : surfaceLayer K L ⊆ L.carrier :=
  sdiff_subset

omit [T2Space X] [ConnectedSpace X] [IsManifold mℂ 1 X] in
theorem disjoint_inner_interior :
    Disjoint (surfaceLayer K L) (interior K.carrier) := by
  rw [Set.disjoint_left]
  exact fun _ hp hpInterior => hp.2 hpInterior

theorem isClosed : IsClosed (surfaceLayer K L) := by
  rw [surfaceLayer, sdiff_eq]
  exact L.isCompact_carrier.isClosed.inter isOpen_interior.isClosed_compl

theorem isCompact : IsCompact (surfaceLayer K L) := by
  rw [surfaceLayer, sdiff_eq]
  exact L.isCompact_carrier.inter_right isOpen_interior.isClosed_compl

/-- Reflection in the second coordinate axis, used to turn the exterior side of an inner
boundary chart into the standard right half-plane. -/
noncomputable def reflectFirstRealProd : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun q := (-q.1, q.2)
  invFun q := (-q.1, q.2)
  left_inv := by
    intro q
    simp
  right_inv := by
    intro q
    simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem reflectFirstRealProd_apply (q : ℝ × ℝ) :
    reflectFirstRealProd q = (-q.1, q.2) :=
  rfl

theorem interior_coordinateHalfPlane_eq :
    interior coordinateHalfPlane = {q : ℝ × ℝ | 0 < q.1} := by
  rw [show coordinateHalfPlane =
      Set.Ici (0 : ℝ) ×ˢ (univ : Set ℝ) by
    ext q
    simp only [coordinateHalfPlane, Set.mem_ofPred_eq, Set.mem_prod,
      Set.mem_Ici, Set.mem_univ, and_true]]
  rw [interior_prod_eq, interior_Ici, interior_univ]
  ext q
  simp

theorem reflectFirstRealProd_mem_halfPlane_iff
    (q : ℝ × ℝ) :
    reflectFirstRealProd q ∈ coordinateHalfPlane ↔
      q ∈ (interior coordinateHalfPlane)ᶜ := by
  rw [interior_coordinateHalfPlane_eq]
  simp [reflectFirstRealProd, coordinateHalfPlane]

/-- An inner-boundary point has a layer chart obtained by restricting the inner surface chart
to the larger surface and reflecting its exterior side. -/
theorem exists_inner_ambient_halfPlane_model
    (hKL : K.carrier ⊆ interior L.carrier)
    {p : X} (hp : p ∈ frontier K.carrier) :
    ∃ e : OpenPartialHomeomorph X (ℝ × ℝ),
      p ∈ e.source ∧ e.IsImage (surfaceLayer K L) coordinateHalfPlane := by
  obtain ⟨e, hpE, himage⟩ := K.exists_ambient_halfPlane_model hp
  let er := e.restrOpen (interior L.carrier) isOpen_interior
  have hpK : p ∈ K.carrier :=
    K.isCompact_carrier.isClosed.frontier_subset hp
  have hpLInterior : p ∈ interior L.carrier := hKL hpK
  have hpEr : p ∈ er.source := by
    change p ∈ e.source ∩ interior L.carrier
    exact ⟨hpE, hpLInterior⟩
  have hlocalImage : er.IsImage (surfaceLayer K L)
      ((interior coordinateHalfPlane)ᶜ : Set (ℝ × ℝ)) := by
    apply isImage_restrOpen_of_local_iff e himage.interior.compl
      (interior L.carrier) isOpen_interior
    intro q hqL
    constructor
    · intro hqNotInterior
      exact ⟨interior_subset hqL, hqNotInterior⟩
    · intro hqLayer hqInterior
      exact hqLayer.2 hqInterior
  let e' := er.transHomeomorph reflectFirstRealProd
  refine ⟨e', ?_, ?_⟩
  · change p ∈ (er.transHomeomorph reflectFirstRealProd).source
    rw [OpenPartialHomeomorph.transHomeomorph_source]
    exact hpEr
  · intro q hqSource
    rw [OpenPartialHomeomorph.transHomeomorph_source] at hqSource
    change reflectFirstRealProd (er q) ∈ coordinateHalfPlane ↔
      q ∈ surfaceLayer K L
    rw [reflectFirstRealProd_mem_halfPlane_iff]
    exact hlocalImage hqSource

/-- An outer-boundary point retains the ambient half-plane chart of the outer surface after
restriction away from the inner compact surface. -/
theorem exists_outer_ambient_halfPlane_model
    (hKL : K.carrier ⊆ interior L.carrier)
    {p : X} (hp : p ∈ frontier L.carrier) :
    ∃ e : OpenPartialHomeomorph X (ℝ × ℝ),
      p ∈ e.source ∧ e.IsImage (surfaceLayer K L) coordinateHalfPlane := by
  obtain ⟨e, hpE, himage⟩ := L.exists_ambient_halfPlane_model hp
  have hpL : p ∈ L.carrier :=
    L.isCompact_carrier.isClosed.frontier_subset hp
  have hpNotK : p ∉ K.carrier := by
    intro hpK
    exact (mem_interior_iff_notMem_frontier hpL).mp (hKL hpK) hp
  let er := e.restrOpen K.carrierᶜ K.isCompact_carrier.isClosed.isOpen_compl
  refine ⟨er, ?_, ?_⟩
  · change p ∈ e.source ∩ K.carrierᶜ
    exact ⟨hpE, hpNotK⟩
  · apply isImage_restrOpen_of_local_iff e himage K.carrierᶜ
      K.isCompact_carrier.isClosed.isOpen_compl
    intro q hqNotK
    constructor
    · intro hqL
      exact ⟨hqL, fun hqInterior => hqNotK (interior_subset hqInterior)⟩
    · exact fun hqLayer => hqLayer.1

theorem mem_interior_of_not_mem_frontiers
    {p : X} (hp : p ∈ surfaceLayer K L)
    (hpInner : p ∉ frontier K.carrier)
    (hpOuter : p ∉ frontier L.carrier) :
    p ∈ interior (surfaceLayer K L) := by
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

/-- Every point of a compact surface layer admits a half-space chart. -/
theorem exists_halfSpaceChart
    (hKL : K.carrier ⊆ interior L.carrier)
    (p : surfaceLayer K L) :
    ∃ e : OpenPartialHomeomorph (surfaceLayer K L) (EuclideanHalfSpace 2),
      p ∈ e.source := by
  by_cases hpInner : p.1 ∈ frontier K.carrier
  · obtain ⟨e, hpE, himage⟩ :=
      exists_inner_ambient_halfPlane_model K L hKL hpInner
    exact ⟨halfPlaneSubtypeLocalChart e himage p hpE,
      mem_halfPlaneSubtypeLocalChart_source e himage p hpE⟩
  by_cases hpOuter : p.1 ∈ frontier L.carrier
  · obtain ⟨e, hpE, himage⟩ :=
      exists_outer_ambient_halfPlane_model K L hKL hpOuter
    exact ⟨halfPlaneSubtypeLocalChart e himage p hpE,
      mem_halfPlaneSubtypeLocalChart_source e himage p hpE⟩
  · have hpInterior : p.1 ∈ interior (surfaceLayer K L) :=
      mem_interior_of_not_mem_frontiers K L p.2 hpInner hpOuter
    exact ⟨interiorHalfSpaceChart (surfaceLayer K L) p hpInterior,
      mem_interiorHalfSpaceChart_source (surfaceLayer K L) p hpInterior⟩

/-- The topological half-space atlas on a compact surface layer. -/
@[instance_reducible]
noncomputable def chartedSpaceEuclideanHalfSpace
    (hKL : K.carrier ⊆ interior L.carrier) :
    ChartedSpace (EuclideanHalfSpace 2) (surfaceLayer K L) := by
  let chosenChart : surfaceLayer K L →
      OpenPartialHomeomorph (surfaceLayer K L) (EuclideanHalfSpace 2) :=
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
      (surfaceLayer K L) := by
  infer_instance

/-- A relative layer component is the intersection of the layer with both an ambient open set
and an ambient closed set. -/
theorem exists_open_closed_component_eq
    (hKL : K.carrier ⊆ interior L.carrier)
    (q : surfaceLayer K L) :
    ∃ O F : Set X, IsOpen O ∧ IsClosed F ∧
      connectedComponentIn (surfaceLayer K L) q = O ∩ surfaceLayer K L ∧
      connectedComponentIn (surfaceLayer K L) q = F ∩ surfaceLayer K L := by
  let _ := chartedSpaceEuclideanHalfSpace K L hKL
  let _ : LocallyPathConnectedSpace (surfaceLayer K L) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2)
      (surfaceLayer K L)
  let _ : LocallyConnectedSpace (surfaceLayer K L) := inferInstance
  have hqImage : connectedComponentIn (surfaceLayer K L) q =
      ((↑) : surfaceLayer K L → X) '' connectedComponent q :=
    connectedComponentIn_eq_image q.property
  obtain ⟨O, hOopen, hO⟩ :=
    (isOpen_connectedComponent (x := q)).image_val
  obtain ⟨F, hFclosed, hF⟩ :=
    (isClosed_connectedComponent (x := q)).image_val
  exact ⟨O, F, hOopen, hFclosed, hqImage.trans hO, hqImage.trans hF⟩

/-- A relative layer component is ambiently closed. -/
theorem isClosed_connectedComponentIn
    (hKL : K.carrier ⊆ interior L.carrier)
    (q : surfaceLayer K L) :
    IsClosed (connectedComponentIn (surfaceLayer K L) q) := by
  obtain ⟨O, F, hOopen, hFclosed, _hO, hF⟩ :=
    exists_open_closed_component_eq K L hKL q
  rw [hF]
  exact hFclosed.inter (isClosed K L)

/-- A relative layer component is compact. -/
theorem isCompact_connectedComponentIn
    (hKL : K.carrier ⊆ interior L.carrier)
    (q : surfaceLayer K L) :
    IsCompact (connectedComponentIn (surfaceLayer K L) q) :=
  (isCompact K L).of_isClosed_subset
    (isClosed_connectedComponentIn K L hKL q)
    (connectedComponentIn_subset (surfaceLayer K L) q)

/-- Every connected component of a layer reaches its incoming boundary. -/
theorem component_inter_inner_frontier_nonempty
    (hKL : K.carrier ⊆ interior L.carrier)
    (q : surfaceLayer K L) :
    (connectedComponentIn (surfaceLayer K L) q ∩
      frontier K.carrier).Nonempty := by
  let C : Set X := connectedComponentIn (surfaceLayer K L) q
  have hqC : (q : X) ∈ C := mem_connectedComponentIn q.property
  have hCsubsetLayer : C ⊆ surfaceLayer K L :=
    connectedComponentIn_subset (surfaceLayer K L) q
  obtain ⟨O, _F, hOopen, _hFclosed, hCO, _hCF⟩ :=
    exists_open_closed_component_eq K L hKL q
  have hCOC : C = O ∩ surfaceLayer K L := by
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
      have hzLayer : z ∈ surfaceLayer K L :=
        ⟨hz.2, fun hzInterior => hz.1.2 (interior_subset hzInterior)⟩
      rw [hCOC]
      exact ⟨hz.1.1, hzLayer⟩
  let S : Set L.carrier :=
    ((↑) : L.carrier → X) ⁻¹' C
  have hSclosed : IsClosed S := hCclosed.preimage continuous_subtype_val
  have hSopen : IsOpen S := by
    have hEq : S = ((↑) : L.carrier → X) ⁻¹' (O ∩ K.carrierᶜ) := by
      ext z
      simp only [S, Set.mem_preimage, hCopenForm, Set.mem_inter_iff,
        z.property, and_true]
    rw [hEq]
    exact (hOopen.inter K.isCompact_carrier.isClosed.isOpen_compl).preimage
      continuous_subtype_val
  have hSnonempty : S.Nonempty := by
    exact ⟨⟨q, q.property.1⟩, hqC⟩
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

/-- Every connected component of a layer reaches its outgoing boundary.  Otherwise, after
crossing the incoming boundary, that component would contain an entire complementary component
of the full inner surface while remaining trapped in the compact outer surface. -/
theorem component_inter_outer_frontier_nonempty
    (hKL : K.carrier ⊆ interior L.carrier)
    (q : surfaceLayer K L) :
    (connectedComponentIn (surfaceLayer K L) q ∩
      frontier L.carrier).Nonempty := by
  let C : Set X := connectedComponentIn (surfaceLayer K L) q
  have hCsubsetLayer : C ⊆ surfaceLayer K L :=
    connectedComponentIn_subset (surfaceLayer K L) q
  obtain ⟨O, _F, hOopen, _hFclosed, hCO, _hCF⟩ :=
    exists_open_closed_component_eq K L hKL q
  have hCOC : C = O ∩ surfaceLayer K L := by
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
  have hrLayer : r ∈ surfaceLayer K L := by
    exact ⟨interior_subset hrOpen.2,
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
      have hzLayer : z ∈ surfaceLayer K L := by
        exact ⟨interior_subset hz.2,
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
  exact K.isFull_carrier cK hclosureRcompact

/-- The two-sided layer property: every relative connected component meets both its incoming
and outgoing boundary. -/
theorem component_meets_both_boundaries
    (hKL : K.carrier ⊆ interior L.carrier)
    (q : surfaceLayer K L) :
    (connectedComponentIn (surfaceLayer K L) q ∩
      frontier K.carrier).Nonempty ∧
    (connectedComponentIn (surfaceLayer K L) q ∩
      frontier L.carrier).Nonempty :=
  ⟨component_inter_inner_frontier_nonempty K L hKL q,
    component_inter_outer_frontier_nonempty K L hKL q⟩

end SurfaceLayer

end Submission
