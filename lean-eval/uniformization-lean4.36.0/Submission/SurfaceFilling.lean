import Submission.SurfaceExteriorLocal

noncomputable section


open LeanEval.Geometry
open scoped Manifold

namespace Submission

open Set

/-- The ambient subset represented by one connected component of `Kᶜ`. -/
noncomputable def complementComponent {X : Type*} [TopologicalSpace X]
    (K : Set X) (c : ConnectedComponents (Kᶜ : Set X)) : Set X :=
  Quotient.liftOn' c
    (fun q : (Kᶜ : Set X) =>
      ((↑) : (Kᶜ : Set X) → X) '' connectedComponent q)
    (by
      intro a b hab
      rw [hab])

namespace ComplementComponent

variable {X : Type*} [TopologicalSpace X] {K : Set X}

@[simp]
theorem apply_mk (q : (Kᶜ : Set X)) :
    complementComponent K (ConnectedComponents.mk q) =
      ((↑) : (Kᶜ : Set X) → X) '' connectedComponent q :=
  rfl

theorem apply_mk_eq_connectedComponentIn (q : (Kᶜ : Set X)) :
    complementComponent K (ConnectedComponents.mk q) =
      connectedComponentIn Kᶜ q := by
  rw [apply_mk, connectedComponentIn_eq_image q.property]

theorem subset_compl (c : ConnectedComponents (Kᶜ : Set X)) :
    complementComponent K c ⊆ Kᶜ := by
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [apply_mk_eq_connectedComponentIn]
  exact connectedComponentIn_subset Kᶜ q

theorem isConnected (c : ConnectedComponents (Kᶜ : Set X)) :
    IsConnected (complementComponent K c) := by
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [apply_mk]
  exact isConnected_connectedComponent.image _
    continuous_subtype_val.continuousOn

theorem nonempty (c : ConnectedComponents (Kᶜ : Set X)) :
    (complementComponent K c).Nonempty :=
  (isConnected c).nonempty

theorem mem_iff_mk_eq {q : X} (hq : q ∈ Kᶜ)
    (c : ConnectedComponents (Kᶜ : Set X)) :
    q ∈ complementComponent K c ↔ ConnectedComponents.mk ⟨q, hq⟩ = c := by
  obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [apply_mk]
  constructor
  · rintro ⟨q', hq'Component, hq'⟩
    have hq'Eq : q' = (⟨q, hq⟩ : (Kᶜ : Set X)) := by
      apply Subtype.ext
      exact hq'
    subst q'
    rw [ConnectedComponents.coe_eq_coe]
    exact (connectedComponent_eq hq'Component).symm
  · intro hqa
    rw [ConnectedComponents.coe_eq_coe] at hqa
    refine ⟨⟨q, hq⟩, ?_, rfl⟩
    rw [← hqa]
    exact mem_connectedComponent

theorem eq_of_mem {q : X} (hq : q ∈ Kᶜ)
    {c : ConnectedComponents (Kᶜ : Set X)}
    (hqc : q ∈ complementComponent K c) :
    ConnectedComponents.mk ⟨q, hq⟩ = c :=
  (mem_iff_mk_eq hq c).mp hqc

theorem pairwise_disjoint :
    ∀ ⦃c d : ConnectedComponents (Kᶜ : Set X)⦄, c ≠ d →
      Disjoint (complementComponent K c) (complementComponent K d) := by
  intro c d hcd
  rw [Set.disjoint_left]
  intro q hqc hqd
  have hqKcompl : q ∈ Kᶜ := subset_compl c hqc
  exact hcd ((eq_of_mem hqKcompl hqc).symm.trans
    (eq_of_mem hqKcompl hqd))

/-- The ambient closure of one complementary component can gain points only on `K`. -/
theorem closure_subset_union (c : ConnectedComponents (Kᶜ : Set X)) :
    closure (complementComponent K c) ⊆ K ∪ complementComponent K c := by
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [apply_mk_eq_connectedComponentIn]
  have hqImage :
      connectedComponentIn Kᶜ q =
        ((↑) : (Kᶜ : Set X) → X) '' connectedComponent q :=
    connectedComponentIn_eq_image q.property
  obtain ⟨F, hFclosed, hF⟩ :=
    (isClosed_connectedComponent (x := q)).image_val
  have hcomponentEq : connectedComponentIn Kᶜ q = F ∩ Kᶜ :=
    hqImage.trans hF
  intro p hp
  by_cases hpK : p ∈ K
  · exact Or.inl hpK
  · right
    rw [hcomponentEq]
    refine ⟨?_, hpK⟩
    apply closure_minimal _ hFclosed hp
    rw [hcomponentEq]
    exact inter_subset_left

theorem closure_inter_compl_subset
    (c : ConnectedComponents (Kᶜ : Set X)) :
    closure (complementComponent K c) ∩ Kᶜ ⊆ complementComponent K c := by
  intro p hp
  rcases closure_subset_union c hp.1 with hpK | hpC
  · exact (hp.2 hpK).elim
  · exact hpC

/-- Every complementary component accumulates on `K`. -/
theorem closure_inter_nonempty [ConnectedSpace X] [LocallyConnectedSpace X]
    (hKclosed : IsClosed K) (hKnonempty : K.Nonempty)
    (c : ConnectedComponents (Kᶜ : Set X)) :
    (K ∩ closure (complementComponent K c)).Nonempty := by
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨p, hpFrontier, hpClosure⟩ :=
    HasLocallyPreconnectedExterior.exists_frontier_mem_closure_connectedComponentIn
      hKclosed hKnonempty q.property
  refine ⟨p, hKclosed.frontier_subset hpFrontier, ?_⟩
  rwa [apply_mk_eq_connectedComponentIn]

end ComplementComponent

/-- A compact subset is full when no component of its complement has compact ambient closure. -/
def IsFull {X : Type*} [TopologicalSpace X] (K : Set X) : Prop :=
  ∀ c : ConnectedComponents (Kᶜ : Set X),
    ¬ IsCompact (closure (complementComponent K c))

/-- The complementary components selected for filling. -/
def CompactComplementComponent {X : Type*} [TopologicalSpace X] (K : Set X) :=
  {c : ConnectedComponents (Kᶜ : Set X) //
    IsCompact (closure (complementComponent K c))}

/-- Fill the closures of all compact complementary components of `K`. -/
noncomputable def filledCarrier {X : Type*} [TopologicalSpace X] (K : Set X) : Set X :=
  K ∪ ⋃ c : CompactComplementComponent K,
    closure (complementComponent K c.1)

namespace FilledCarrier

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ConnectedSpace X] [LocallyConnectedSpace X]
  {K : Set X}

omit [T2Space X] [ConnectedSpace X] [LocallyConnectedSpace X] in
theorem subset : K ⊆ filledCarrier K :=
  subset_union_left

omit [T2Space X] [ConnectedSpace X] [LocallyConnectedSpace X] in
theorem isCompact (hKcompact : IsCompact K)
    [Finite (ConnectedComponents (Kᶜ : Set X))] :
    IsCompact (filledCarrier K) := by
  let _ : Finite (CompactComplementComponent K) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  apply hKcompact.union
  exact isCompact_iUnion fun c : CompactComplementComponent K => c.property

theorem isConnected (hKcompact : IsCompact K) (hKconnected : IsConnected K) :
    IsConnected (filledCarrier K) := by
  obtain ⟨k, hk⟩ := hKconnected.nonempty
  refine ⟨⟨k, subset hk⟩, isPreconnected_of_forall k ?_⟩
  intro p hp
  rcases hp with hpK | hpComponents
  · exact ⟨K, subset_union_left, hk, hpK, hKconnected.isPreconnected⟩
  · obtain ⟨c, hpc⟩ := Set.mem_iUnion.mp hpComponents
    obtain ⟨z, hzK, hzClosure⟩ :=
      ComplementComponent.closure_inter_nonempty hKcompact.isClosed
        hKconnected.nonempty c.1
    have hpieceConnected :
        IsConnected (K ∪ closure (complementComponent K c.1)) :=
      IsConnected.union ⟨z, hzK, hzClosure⟩ hKconnected
        (ComplementComponent.isConnected c.1).closure
    refine ⟨K ∪ closure (complementComponent K c.1), ?_, Or.inl hk,
      Or.inr hpc, hpieceConnected.isPreconnected⟩
    exact union_subset subset_union_left
      ((subset_iUnion (fun d : CompactComplementComponent K =>
        closure (complementComponent K d.1)) c).trans subset_union_right)

omit [T2Space X] [ConnectedSpace X] [LocallyConnectedSpace X] in
/-- An unfilled component of `Kᶜ` is entirely disjoint from the filled carrier. -/
theorem complementComponent_subset_compl_of_not_compact
    {c : ConnectedComponents (Kᶜ : Set X)}
    (hc : ¬ IsCompact (closure (complementComponent K c))) :
    complementComponent K c ⊆ (filledCarrier K)ᶜ := by
  intro q hqc hqFilled
  rcases hqFilled with hqK | hqCompact
  · exact ComplementComponent.subset_compl c hqc hqK
  · obtain ⟨d, hqdClosure⟩ := Set.mem_iUnion.mp hqCompact
    have hqKcompl : q ∈ Kᶜ := ComplementComponent.subset_compl c hqc
    have hqd : q ∈ complementComponent K d.1 :=
      ComplementComponent.closure_inter_compl_subset d.1
        ⟨hqdClosure, hqKcompl⟩
    have hcd : c = d.1 :=
      (ComplementComponent.eq_of_mem hqKcompl hqc).symm.trans
        (ComplementComponent.eq_of_mem hqKcompl hqd)
    exact hc (hcd ▸ d.2)

omit [T2Space X] [ConnectedSpace X] [LocallyConnectedSpace X] in
/-- Relative components are unchanged after all the other compact components are filled. -/
theorem connectedComponentIn_compl_filledCarrier_eq
    {q : X} (hq : q ∈ (filledCarrier K)ᶜ) :
    connectedComponentIn (filledCarrier K)ᶜ q =
      complementComponent K
        (ConnectedComponents.mk ⟨q, by
          intro hqK
          exact hq (subset hqK)⟩) := by
  have hqKcompl : q ∈ Kᶜ := by
    intro hqK
    exact hq (subset hqK)
  let c : ConnectedComponents (Kᶜ : Set X) :=
    ConnectedComponents.mk ⟨q, hqKcompl⟩
  have hqComponent : q ∈ complementComponent K c :=
    (ComplementComponent.mem_iff_mk_eq hqKcompl c).mpr rfl
  have hcNoncompact :
      ¬ IsCompact (closure (complementComponent K c)) := by
    intro hc
    let d : CompactComplementComponent K := ⟨c, hc⟩
    apply hq
    exact Or.inr (Set.mem_iUnion_of_mem d (subset_closure hqComponent))
  have hcomponentSubset :
      complementComponent K c ⊆ (filledCarrier K)ᶜ :=
    complementComponent_subset_compl_of_not_compact hcNoncompact
  change connectedComponentIn (filledCarrier K)ᶜ q =
    complementComponent K c
  apply Set.Subset.antisymm
  · rw [ComplementComponent.apply_mk_eq_connectedComponentIn]
    apply connectedComponentIn_mono
    intro z hz hzk
    exact hz (subset hzk)
  · exact (ComplementComponent.isConnected c).isPreconnected.subset_connectedComponentIn
      hqComponent hcomponentSubset

omit [T2Space X] [ConnectedSpace X] [LocallyConnectedSpace X] in
/-- Filling all compact complementary components produces a full set. -/
theorem isFull : IsFull (filledCarrier K) := by
  intro c
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [ComplementComponent.apply_mk_eq_connectedComponentIn,
    connectedComponentIn_compl_filledCarrier_eq q.property]
  have hqKcompl : (q : X) ∈ Kᶜ := by
    intro hqK
    exact q.property (subset hqK)
  let cK : ConnectedComponents (Kᶜ : Set X) :=
    ConnectedComponents.mk ⟨q, hqKcompl⟩
  have hqComponent : (q : X) ∈ complementComponent K cK :=
    (ComplementComponent.mem_iff_mk_eq hqKcompl cK).mpr rfl
  intro hcompact
  let d : CompactComplementComponent K := ⟨cK, hcompact⟩
  exact q.property (Or.inr
    (Set.mem_iUnion_of_mem d (subset_closure hqComponent)))

end FilledCarrier

/-- A regularized finite-disk core together with all of its compact complementary components.
The carrier is compact, connected, and full; its boundary is inherited from the unfilled part of
the core boundary. -/
structure FilledRegularizedCompactSurface (X : Type*) [TopologicalSpace X]
    [ChartedSpace ℂ X] where
  core : RegularizedCompactSurface X

namespace FilledRegularizedCompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

noncomputable def carrier (L : FilledRegularizedCompactSurface X) : Set X :=
  filledCarrier L.core.carrier

omit [T2Space X] [ConnectedSpace X] [IsManifold mℂ 1 X] in
theorem core_subset (L : FilledRegularizedCompactSurface X) :
    L.core.carrier ⊆ L.carrier :=
  FilledCarrier.subset

omit [T2Space X] [ConnectedSpace X] [IsManifold mℂ 1 X] in
theorem core_interior_subset_interior (L : FilledRegularizedCompactSurface X) :
    interior L.core.carrier ⊆ interior L.carrier :=
  interior_mono L.core_subset

theorem isCompact_carrier (L : FilledRegularizedCompactSurface X) :
    IsCompact L.carrier := by
  let _ : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace ℂ X
  let _ : LocallyConnectedSpace X := inferInstance
  let _ : Finite (ConnectedComponents (L.core.carrierᶜ : Set X)) :=
    L.core.finite_connectedComponents_compl
  exact FilledCarrier.isCompact L.core.isCompact_carrier

omit [IsManifold mℂ 1 X] in
theorem isConnected_carrier (L : FilledRegularizedCompactSurface X) :
    IsConnected L.carrier := by
  let _ : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace ℂ X
  let _ : LocallyConnectedSpace X := inferInstance
  exact FilledCarrier.isConnected L.core.isCompact_carrier
    L.core.isConnected_carrier

omit [IsManifold mℂ 1 X] in
theorem carrier_nonempty (L : FilledRegularizedCompactSurface X) :
    L.carrier.Nonempty :=
  L.isConnected_carrier.nonempty

omit [T2Space X] [ConnectedSpace X] [IsManifold mℂ 1 X] in
theorem isFull_carrier (L : FilledRegularizedCompactSurface X) :
    IsFull L.carrier :=
  FilledCarrier.isFull

theorem frontier_nonempty (L : FilledRegularizedCompactSurface X)
    (_hX : ¬ CompactSpace X) : (frontier L.carrier).Nonempty := by
  rw [nonempty_frontier_iff]
  refine ⟨L.carrier_nonempty, ?_⟩
  intro hcarrier
  apply _hX
  apply isCompact_univ_iff.mp
  simpa [← hcarrier] using L.isCompact_carrier

/-- A chosen filled regularized surface whose core contains `A` and `y` in its interior. -/
noncomputable def containingCompact (A : Set X) (hA : IsCompact A) (y : X) :
    FilledRegularizedCompactSurface X :=
  ⟨RegularizedCompactSurface.containingCompact A hA y⟩

theorem subset_interior_containingCompact (A : Set X) (hA : IsCompact A) (y : X) :
    A ∪ {y} ⊆ interior (containingCompact A hA y).carrier := by
  apply (RegularizedCompactSurface.subset_interior_containingCompact A hA y).trans
  exact (containingCompact A hA y).core_interior_subset_interior

end FilledRegularizedCompactSurface

end Submission
