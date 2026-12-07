import Submission.SurfaceRounding
import Submission.SurfaceFilling

open LeanEval.Geometry
open scoped Manifold ContDiff Topology

namespace Submission

open Set
open ComplexCoordinateDisk

namespace AmbientC1CompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X]

omit [T2Space X] [ConnectedSpace X] in
/-- The C¹ half-plane charts give connected exterior germs at every boundary point. -/
theorem hasLocallyPreconnectedExterior (K : AmbientC1CompactSurface X) :
    HasLocallyPreconnectedExterior K.carrier := by
  intro p hp
  obtain ⟨e, hpE, himage⟩ := K.exists_ambient_halfPlane_model hp
  exact exists_local_preconnected_exterior_of_isImage
    e.toOpenPartialHomeomorph hpE hp himage convex_compl_coordinateHalfPlane

/-- A compact ambient C¹ surface has only finitely many complementary components. -/
theorem finite_connectedComponents_compl (K : AmbientC1CompactSurface X) :
    Finite (ConnectedComponents (K.carrierᶜ : Set X)) := by
  let _ : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace ℂ X
  let _ : LocallyConnectedSpace X := inferInstance
  exact HasLocallyPreconnectedExterior.finite_connectedComponents_compl
    K.isCompact_carrier K.isConnected_carrier.nonempty
      K.hasLocallyPreconnectedExterior

/-- Fill all relatively compact complementary components of an ambient C¹ compact surface. -/
noncomputable def filledCarrier (K : AmbientC1CompactSurface X) : Set X :=
  Submission.filledCarrier K.carrier

omit [T2Space X] [ConnectedSpace X] in
theorem subset_filledCarrier (K : AmbientC1CompactSurface X) :
    K.carrier ⊆ K.filledCarrier :=
  FilledCarrier.subset

omit [T2Space X] [ConnectedSpace X] in
theorem interior_subset_interior_filledCarrier (K : AmbientC1CompactSurface X) :
    interior K.carrier ⊆ interior K.filledCarrier :=
  interior_mono K.subset_filledCarrier

theorem isCompact_filledCarrier (K : AmbientC1CompactSurface X) :
    IsCompact K.filledCarrier := by
  let _ : Finite (ConnectedComponents (K.carrierᶜ : Set X)) :=
    K.finite_connectedComponents_compl
  exact FilledCarrier.isCompact K.isCompact_carrier

theorem isConnected_filledCarrier (K : AmbientC1CompactSurface X) :
    IsConnected K.filledCarrier := by
  let _ : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace ℂ X
  let _ : LocallyConnectedSpace X := inferInstance
  exact FilledCarrier.isConnected K.isCompact_carrier K.isConnected_carrier

omit [T2Space X] [ConnectedSpace X] in
theorem isFull_filledCarrier (K : AmbientC1CompactSurface X) :
    IsFull K.filledCarrier :=
  FilledCarrier.isFull

omit [ConnectedSpace X] in
/-- A complementary component of the rounded C¹ core is ambiently open. -/
theorem isOpen_complementComponent (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (K.carrierᶜ : Set X)) :
    IsOpen (complementComponent K.carrier c) := by
  let _ : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace ℂ X
  let _ : LocallyConnectedSpace X := inferInstance
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [ComplementComponent.apply_mk_eq_connectedComponentIn]
  exact K.isCompact_carrier.isClosed.isOpen_compl.connectedComponentIn

/-- Filling removes frontier points but cannot create a new frontier away from the core. -/
theorem frontier_filledCarrier_subset_frontier (K : AmbientC1CompactSurface X) :
    frontier K.filledCarrier ⊆ frontier K.carrier := by
  intro p hp
  have hpFilled : p ∈ K.filledCarrier :=
    K.isCompact_filledCarrier.isClosed.frontier_subset hp
  have hpCore : p ∈ K.carrier := by
    by_contra hpCore
    have hpFilled' := hpFilled
    rcases hpFilled' with hpCore' | hpComponents
    · exact hpCore hpCore'
    · obtain ⟨c, hpcClosure⟩ := Set.mem_iUnion.mp hpComponents
      have hpc : p ∈ complementComponent K.carrier c.1 :=
        ComplementComponent.closure_inter_compl_subset c.1
          ⟨hpcClosure, hpCore⟩
      have hcomponentSubset :
          complementComponent K.carrier c.1 ⊆ K.filledCarrier := by
        intro q hq
        exact Or.inr (Set.mem_iUnion_of_mem c (subset_closure hq))
      have hpInterior : p ∈ interior K.filledCarrier :=
        interior_maximal hcomponentSubset (K.isOpen_complementComponent c.1) hpc
      exact (mem_frontier_iff_notMem_interior hpFilled).mp hp hpInterior
  apply (mem_frontier_iff_notMem_interior hpCore).mpr
  intro hpCoreInterior
  exact (mem_frontier_iff_notMem_interior hpFilled).mp hp
    (K.interior_subset_interior_filledCarrier hpCoreInterior)

/-- Restrict a C¹ core chart to a neighborhood on which filling does not change the carrier. -/
theorem exists_filled_ambientC1_model_of_core_model
    (K : AmbientC1CompactSurface X)
    {p : X} (hpFilled : p ∈ frontier K.filledCarrier)
    (e : AmbientRealC1OpenPartialHomeomorph X)
    (hpE : p ∈ e.toOpenPartialHomeomorph.source)
    (himage : e.toOpenPartialHomeomorph.IsImage K.carrier coordinateHalfPlane) :
    ∃ e' : AmbientRealC1OpenPartialHomeomorph X,
      p ∈ e'.toOpenPartialHomeomorph.source ∧
        e'.toOpenPartialHomeomorph.IsImage
          K.filledCarrier coordinateHalfPlane := by
  have hpCore : p ∈ frontier K.carrier :=
    K.frontier_filledCarrier_subset_frontier hpFilled
  obtain ⟨U, hUopen, hpU, _hUsource, hUoutsideConnected⟩ :=
    exists_local_connected_exterior_of_isImage
      e.toOpenPartialHomeomorph hpE hpCore himage
        convex_compl_coordinateHalfPlane
  obtain ⟨q, hqU, hqCore⟩ := hUoutsideConnected.nonempty
  let c : ConnectedComponents (K.carrierᶜ : Set X) :=
    ConnectedComponents.mk ⟨q, hqCore⟩
  have hUoutsideSubset : U \ K.carrier ⊆
      complementComponent K.carrier c := by
    rw [ComplementComponent.apply_mk_eq_connectedComponentIn]
    exact hUoutsideConnected.isPreconnected.subset_connectedComponentIn
      ⟨hqU, hqCore⟩ (fun z hz => hz.2)
  have hcNoncompact :
      ¬ IsCompact (closure (complementComponent K.carrier c)) := by
    intro hc
    let d : CompactComplementComponent K.carrier := ⟨c, hc⟩
    have hUsubsetFilled : U ⊆ K.filledCarrier := by
      intro z hz
      by_cases hzCore : z ∈ K.carrier
      · exact K.subset_filledCarrier hzCore
      · exact Or.inr (Set.mem_iUnion_of_mem d
          (subset_closure (hUoutsideSubset ⟨hz, hzCore⟩)))
    have hpInterior : p ∈ interior K.filledCarrier :=
      interior_maximal hUsubsetFilled hUopen hpU
    have hpCarrier : p ∈ K.filledCarrier :=
      K.isCompact_filledCarrier.isClosed.frontier_subset hpFilled
    exact (mem_frontier_iff_notMem_interior hpCarrier).mp hpFilled hpInterior
  have hUoutsideFilled : U \ K.carrier ⊆ K.filledCarrierᶜ :=
    hUoutsideSubset.trans
      (FilledCarrier.complementComponent_subset_compl_of_not_compact hcNoncompact)
  have hlocalIff : ∀ z ∈ U, z ∈ K.carrier ↔ z ∈ K.filledCarrier := by
    intro z hz
    constructor
    · exact fun hzCore => K.subset_filledCarrier hzCore
    · intro hzFilled
      by_contra hzCore
      exact hUoutsideFilled ⟨hz, hzCore⟩ hzFilled
  let e' := e.restrOpen U hUopen
  have himage' : e'.toOpenPartialHomeomorph.IsImage
      K.filledCarrier coordinateHalfPlane := by
    apply ComplexCoordinateDisk.isImage_restrOpen_of_local_iff
      e.toOpenPartialHomeomorph himage U hUopen
    exact hlocalIff
  have hpE' : p ∈ e'.toOpenPartialHomeomorph.source := by
    change p ∈ (e.toOpenPartialHomeomorph.restrOpen U hUopen).source
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hpE, hpU⟩
  exact ⟨e', hpE', himage'⟩

/-- Every surviving frontier point after filling retains a genuine ambient C¹ half-plane
chart from the rounded core. -/
theorem exists_filled_ambient_halfPlane_model
    (K : AmbientC1CompactSurface X)
    {p : X} (hp : p ∈ frontier K.filledCarrier) :
    ∃ e : AmbientRealC1OpenPartialHomeomorph X,
      p ∈ e.toOpenPartialHomeomorph.source ∧
        e.toOpenPartialHomeomorph.IsImage
          K.filledCarrier coordinateHalfPlane := by
  obtain ⟨e, hpE, himage⟩ :=
    K.exists_ambient_halfPlane_model
      (K.frontier_filledCarrier_subset_frontier hp)
  exact K.exists_filled_ambientC1_model_of_core_model hp e hpE himage

/-- Filling a compact ambient C¹ surface preserves regular closedness. -/
theorem closure_interior_filledCarrier (K : AmbientC1CompactSurface X) :
    closure (interior K.filledCarrier) = K.filledCarrier := by
  apply Subset.antisymm
  · exact closure_minimal interior_subset K.isCompact_filledCarrier.isClosed
  · intro p hp
    by_cases hpInterior : p ∈ interior K.filledCarrier
    · exact subset_closure hpInterior
    · have hpFrontier : p ∈ frontier K.filledCarrier :=
        (mem_frontier_iff_notMem_interior hp).mpr hpInterior
      obtain ⟨e, hpE, himage⟩ :=
        K.exists_filled_ambient_halfPlane_model hpFrontier
      apply (himage.interior.closure.apply_mem_iff hpE).mp
      rw [Submission.ComplexCoordinateDisk.RegularizedFamily.closure_interior_coordinateHalfPlane_for_rounding]
      exact (himage hpE).mpr hp

/-- Fill all compact holes after C¹ rounding, retaining the full ambient C¹ surface package. -/
noncomputable def filled (K : AmbientC1CompactSurface X) :
    AmbientC1CompactSurface X where
  carrier := K.filledCarrier
  isCompact_carrier := K.isCompact_filledCarrier
  isConnected_carrier := K.isConnected_filledCarrier
  closure_interior_carrier := K.closure_interior_filledCarrier
  exists_ambient_halfPlane_model := K.exists_filled_ambient_halfPlane_model

@[simp]
theorem carrier_filled (K : AmbientC1CompactSurface X) :
    K.filled.carrier = K.filledCarrier :=
  rfl

theorem isFull_filled (K : AmbientC1CompactSurface X) :
    IsFull K.filled.carrier :=
  K.isFull_filledCarrier

theorem carrier_subset_filled (K : AmbientC1CompactSurface X) :
    K.carrier ⊆ K.filled.carrier :=
  K.subset_filledCarrier

theorem interior_subset_interior_filled (K : AmbientC1CompactSurface X) :
    interior K.carrier ⊆ interior K.filled.carrier :=
  K.interior_subset_interior_filledCarrier

end AmbientC1CompactSurface

namespace RegularizedCompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

/-- Round a finite regularized disk union first, then fill its compact complementary
components. -/
noncomputable def roundedFilledC1Surface (K : RegularizedCompactSurface X) :
    AmbientC1CompactSurface X :=
  K.roundedAmbientC1Surface.filled

theorem carrier_subset_roundedFilledC1Surface (K : RegularizedCompactSurface X) :
    K.carrier ⊆ K.roundedFilledC1Surface.carrier :=
  (K.carrier_subset_roundedAmbientC1Surface).trans
    K.roundedAmbientC1Surface.carrier_subset_filled

theorem interior_subset_interior_roundedFilledC1Surface
    (K : RegularizedCompactSurface X) :
    interior K.carrier ⊆ interior K.roundedFilledC1Surface.carrier :=
  interior_mono K.carrier_subset_roundedFilledC1Surface

theorem isFull_roundedFilledC1Surface (K : RegularizedCompactSurface X) :
    IsFull K.roundedFilledC1Surface.carrier :=
  K.roundedAmbientC1Surface.isFull_filled

/-- A chosen rounded-then-filled C¹ compact surface containing `A` and `y` in its interior. -/
noncomputable def containingRoundedFilledC1Surface
    (A : Set X) (hA : IsCompact A) (y : X) : AmbientC1CompactSurface X :=
  (RegularizedCompactSurface.containingCompact A hA y).roundedFilledC1Surface

theorem subset_interior_containingRoundedFilledC1Surface
    (A : Set X) (hA : IsCompact A) (y : X) :
    A ∪ {y} ⊆ interior (containingRoundedFilledC1Surface A hA y).carrier := by
  exact (RegularizedCompactSurface.subset_interior_containingCompact A hA y).trans
    (interior_subset_interior_roundedFilledC1Surface
      (RegularizedCompactSurface.containingCompact A hA y))

theorem isFull_containingRoundedFilledC1Surface
    (A : Set X) (hA : IsCompact A) (y : X) :
    IsFull (containingRoundedFilledC1Surface A hA y).carrier :=
  isFull_roundedFilledC1Surface
    (RegularizedCompactSurface.containingCompact A hA y)

end RegularizedCompactSurface

end Submission
