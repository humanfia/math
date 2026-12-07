import Submission.Helpers
import Submission.Rado.Primitive

namespace Submission.Rado

open Complex Filter Metric Set TopologicalSpace Topology

noncomputable section

universe u v

variable {S : Type u} {T : Type v} [TopologicalSpace S] [TopologicalSpace T]

def poincareVolterraBasis (f : S → T) (codomainBasis : Set (Set T)) : Set (Set S) :=
  {component | component.Nonempty ∧ IsOpen component ∧ IsPreconnected component ∧
    SecondCountableTopology component ∧
    ∃ target ∈ codomainBasis, ∃ x ∈ f ⁻¹' target,
      component = connectedComponentIn (f ⁻¹' target) x}

omit [TopologicalSpace T] in
theorem poincareVolterraBasis_nonempty {f : S → T} {codomainBasis : Set (Set T)}
    {component : Set S} (hcomponent : component ∈ poincareVolterraBasis f codomainBasis) :
    component.Nonempty :=
  hcomponent.1

omit [TopologicalSpace T] in
theorem poincareVolterraBasis_isOpen {f : S → T} {codomainBasis : Set (Set T)}
    {component : Set S} (hcomponent : component ∈ poincareVolterraBasis f codomainBasis) :
    IsOpen component :=
  hcomponent.2.1

theorem poincareVolterraBasis_isTopologicalBasis
    [T2Space S] [LocallyCompactSpace S] [LocallyConnectedSpace S] [T2Space T]
    {f : S → T} (hcontinuous : Continuous f) (hfiber : ∀ y, IsDiscrete (f ⁻¹' {y}))
    {codomainBasis : Set (Set T)} (hcodomainBasis : IsTopologicalBasis codomainBasis)
    (hlocallySecondCountable : ∀ x : S, ∃ neighborhood : Set S,
      IsOpen neighborhood ∧ x ∈ neighborhood ∧ SecondCountableTopology neighborhood) :
    IsTopologicalBasis (poincareVolterraBasis f codomainBasis) := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · intro component hcomponent
    exact hcomponent.2.1
  · intro x neighborhood hx hneighborhood
    rcases (isDiscrete_iff_forall_mem_exists_isOpen.mp (hfiber (f x))) x (by simp) with
      ⟨fiberNeighborhood, hopenFiberNeighborhood, hfiberNeighborhood⟩
    rcases hlocallySecondCountable x with
      ⟨secondCountableNeighborhood, hopenSecondCountableNeighborhood,
        hxSecondCountableNeighborhood, hsecondCountableNeighborhood⟩
    let targetNeighborhood :=
      neighborhood ∩ fiberNeighborhood ∩ secondCountableNeighborhood
    have hopenTargetNeighborhood : IsOpen targetNeighborhood :=
      (hneighborhood.inter hopenFiberNeighborhood).inter hopenSecondCountableNeighborhood
    have hxTargetNeighborhood : x ∈ targetNeighborhood :=
      ⟨⟨hx, by
        have : x ∈ fiberNeighborhood ∩ f ⁻¹' {f x} := by
          rw [hfiberNeighborhood]
          exact mem_singleton x
        exact this.1⟩, hxSecondCountableNeighborhood⟩
    obtain ⟨V, hopenV, hxV, hclosureV, hcompactClosureV⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton
        hopenTargetNeighborhood (singleton_subset_iff.mpr hxTargetNeighborhood)
    have hxV' : x ∈ V := hxV (mem_singleton x)
    have hfrontierFiber : Disjoint (frontier V) (f ⁻¹' {f x}) := by
      rw [Set.disjoint_left]
      intro p hpFrontier hpFiber
      have hpClosure : p ∈ closure V := frontier_subset_closure hpFrontier
      have hpTarget := hclosureV hpClosure
      have hpFiberNeighborhood : p ∈ fiberNeighborhood := hpTarget.1.2
      have hpIntersection : p ∈ fiberNeighborhood ∩ f ⁻¹' {f x} :=
        ⟨hpFiberNeighborhood, hpFiber⟩
      have hpx : p = x := by
        simpa only [hfiberNeighborhood, mem_singleton_iff] using hpIntersection
      subst p
      exact (hopenV.inter_frontier_eq ▸ notMem_empty x) ⟨hxV', hpFrontier⟩
    have hcompactFrontier : IsCompact (frontier V) :=
      hcompactClosureV.of_isClosed_subset isClosed_frontier frontier_subset_closure
    have hclosedImage : IsClosed (f '' frontier V) :=
      (hcompactFrontier.image hcontinuous).isClosed
    have hfxImage : f x ∉ f '' frontier V := by
      rintro ⟨p, hpFrontier, hpfx⟩
      apply Set.disjoint_left.mp hfrontierFiber hpFrontier
      simpa only [mem_preimage, mem_singleton_iff] using hpfx
    obtain ⟨target, htargetBasis, hfxTarget, htargetSubset⟩ :=
      hcodomainBasis.exists_subset_of_mem_open
        (show f x ∈ (f '' frontier V)ᶜ from hfxImage)
        hclosedImage.isOpen_compl
    let component := connectedComponentIn (f ⁻¹' target) x
    have hxPreimage : x ∈ f ⁻¹' target := hfxTarget
    have hxComponent : x ∈ component := mem_connectedComponentIn hxPreimage
    have hopenPreimage : IsOpen (f ⁻¹' target) :=
      (hcodomainBasis.isOpen htargetBasis).preimage hcontinuous
    have hopenComponent : IsOpen component := hopenPreimage.connectedComponentIn
    have hcomponentFrontier : Disjoint (frontier V) component := by
      rw [Set.disjoint_left]
      intro p hpFrontier hpComponent
      have hpPreimage : p ∈ f ⁻¹' target := by
        apply connectedComponentIn_subset (f ⁻¹' target) x
        exact hpComponent
      have hpTarget : f p ∈ target := hpPreimage
      have hpImage : f p ∈ f '' frontier V := ⟨p, hpFrontier, rfl⟩
      exact htargetSubset hpTarget hpImage
    have hcomponentSubsetV : component ⊆ V := by
      letI : PreconnectedSpace component :=
        Subtype.preconnectedSpace isPreconnected_connectedComponentIn
      have hclopen : IsClopen {p : component | p.1 ∈ V} :=
        isClopen_preimage_val hopenV hcomponentFrontier
      have hnonempty : ({p : component | p.1 ∈ V} : Set component).Nonempty :=
        ⟨⟨x, hxComponent⟩, hxV'⟩
      have huniv : {p : component | p.1 ∈ V} = Set.univ := hclopen.eq_univ hnonempty
      intro p hpComponent
      have hp : (⟨p, hpComponent⟩ : component) ∈ {p : component | p.1 ∈ V} := by
        rw [huniv]
        exact mem_univ _
      exact hp
    have hcomponentSubsetSecondCountable : component ⊆ secondCountableNeighborhood :=
      hcomponentSubsetV.trans (subset_closure.trans (hclosureV.trans inter_subset_right))
    letI : SecondCountableTopology secondCountableNeighborhood :=
      hsecondCountableNeighborhood
    have hsecondCountableComponent : SecondCountableTopology component :=
      (Topology.IsEmbedding.inclusion hcomponentSubsetSecondCountable).secondCountableTopology
    refine ⟨component, ?_, hxComponent, ?_⟩
    · exact ⟨⟨x, hxComponent⟩, hopenComponent,
        isPreconnected_connectedComponentIn, hsecondCountableComponent,
        target, htargetBasis, x, hxPreimage, rfl⟩
    · exact hcomponentSubsetV.trans
        (subset_closure.trans (hclosureV.trans (inter_subset_left.trans inter_subset_left)))

def componentsMeeting (f : S → T) (source : Set S) (target : Set T) : Set (Set S) :=
  {component | (source ∩ component).Nonempty ∧
    ∃ x ∈ f ⁻¹' target, component = connectedComponentIn (f ⁻¹' target) x}

theorem componentsMeeting_countable [LocallyConnectedSpace S]
    {f : S → T} {source : Set S} (hsourceSecondCountable : SecondCountableTopology source)
    (hcontinuous : Continuous f) {target : Set T} (htarget : IsOpen target) :
    (componentsMeeting f source target).Countable := by
  letI : SecondCountableTopology source := hsourceSecondCountable
  let pieces : Set S → Set source := fun component => {p | p.1 ∈ component}
  have hpairwise : (componentsMeeting f source target).PairwiseDisjoint pieces := by
    intro first hfirst second hsecond hne
    change Disjoint (pieces first) (pieces second)
    rw [Set.disjoint_left]
    intro p hpFirst hpSecond
    rcases hfirst.2 with ⟨firstPoint, hfirstPoint, hfirstComponent⟩
    rcases hsecond.2 with ⟨secondPoint, hsecondPoint, hsecondComponent⟩
    have hpFirst' : p.1 ∈ connectedComponentIn (f ⁻¹' target) firstPoint := by
      rwa [← hfirstComponent]
    have hpSecond' : p.1 ∈ connectedComponentIn (f ⁻¹' target) secondPoint := by
      rwa [← hsecondComponent]
    have heq : first = second := by
      rw [hfirstComponent, hsecondComponent]
      exact (connectedComponentIn_eq hpFirst').trans
        (connectedComponentIn_eq hpSecond').symm
    exact hne heq
  have hopenPieces : ∀ component ∈ componentsMeeting f source target,
      IsOpen (pieces component) := by
    intro component hcomponent
    rcases hcomponent.2 with ⟨point, hpoint, rfl⟩
    exact (htarget.preimage hcontinuous).connectedComponentIn.preimage
      continuous_subtype_val
  have hnonemptyPieces : ∀ component ∈ componentsMeeting f source target,
      (pieces component).Nonempty := by
    intro component hcomponent
    rcases hcomponent.1 with ⟨p, hpSource, hpComponent⟩
    exact ⟨⟨p, hpSource⟩, hpComponent⟩
  exact hpairwise.countable_of_isOpen hopenPieces hnonemptyPieces

theorem poincareVolterraBasis_countable_intersections [LocallyConnectedSpace S]
    {f : S → T} (hcontinuous : Continuous f) {codomainBasis : Set (Set T)}
    (hcodomainBasis : IsTopologicalBasis codomainBasis)
    (hcodomainCountable : codomainBasis.Countable)
    (source : Set S) (hsource : source ∈ poincareVolterraBasis f codomainBasis) :
    {component ∈ poincareVolterraBasis f codomainBasis |
      (source ∩ component).Nonempty}.Countable := by
  have hcountableUnion :
      (⋃ target ∈ codomainBasis, componentsMeeting f source target).Countable :=
    hcodomainCountable.biUnion fun target htarget =>
      (componentsMeeting_countable (f := f) hsource.2.2.2.1 hcontinuous
        (hcodomainBasis.isOpen htarget))
  apply hcountableUnion.mono
  intro component hcomponent
  rcases hcomponent.1.2.2.2.2 with
    ⟨target, htarget, point, hpoint, hcomponentEq⟩
  refine mem_iUnion.mpr ⟨target, mem_iUnion.mpr ⟨htarget, ?_⟩⟩
  exact ⟨hcomponent.2, point, hpoint, hcomponentEq⟩

theorem secondCountableTopology_of_continuous_discrete_map
    [T2Space S] [ConnectedSpace S] [LocallyCompactSpace S] [LocallyConnectedSpace S]
    [T2Space T] [SecondCountableTopology T]
    {f : S → T} (hcontinuous : Continuous f) (hfiber : ∀ y, IsDiscrete (f ⁻¹' {y}))
    (hlocallySecondCountable : ∀ x : S, ∃ neighborhood : Set S,
      IsOpen neighborhood ∧ x ∈ neighborhood ∧ SecondCountableTopology neighborhood) :
    SecondCountableTopology S := by
  rcases TopologicalSpace.exists_countable_basis T with
    ⟨codomainBasis, hcodomainCountable, hempty, hcodomainBasis⟩
  let basis := poincareVolterraBasis f codomainBasis
  have hbasis : IsTopologicalBasis basis :=
    poincareVolterraBasis_isTopologicalBasis hcontinuous hfiber hcodomainBasis
      hlocallySecondCountable
  apply Submission.Helpers.secondCountableTopology_of_basis_countable_intersections hbasis
  · intro component hcomponent
    exact poincareVolterraBasis_nonempty hcomponent
  · intro component hcomponent
    exact poincareVolterraBasis_countable_intersections hcontinuous hcodomainBasis
      hcodomainCountable component hcomponent

namespace TwoBoundaryDirichletSolution

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]
  {data : TwoDisksData X}

theorem secondCountableTopology_universalCover
    (solution : TwoBoundaryDirichletSolution data) :
    SecondCountableTopology data.UniversalCoverSpace := by
  letI : LocallyCompactSpace data.UniversalCoverSpace :=
    ChartedSpace.locallyCompactSpace ℂ data.UniversalCoverSpace
  letI : LocallyConnectedSpace data.UniversalCoverSpace :=
    ChartedSpace.locallyConnectedSpace ℂ data.UniversalCoverSpace
  apply secondCountableTopology_of_continuous_discrete_map
    (S := data.UniversalCoverSpace) (T := ℂ)
    (f := Primitive.holomorphicPrimitivePullback solution)
    (Primitive.holomorphicPrimitive_pullback_continuous solution)
    (Primitive.holomorphicPrimitive_pullback_isDiscrete_fiber solution)
  intro q
  exact ⟨q.coverChart.source, q.coverChart.open_source,
    q.mem_pathChartSource_self, q.coverChart.secondCountableTopology_source⟩

theorem secondCountableTopology_Y (solution : TwoBoundaryDirichletSolution data) :
    SecondCountableTopology data.Y := by
  letI : SecondCountableTopology data.UniversalCoverSpace :=
    secondCountableTopology_universalCover solution
  exact Submission.Helpers.secondCountableTopology_of_continuous_open_surjective
    TwoDisksData.UniversalCoverSpace.continuous_proj
    TwoDisksData.UniversalCoverSpace.isOpenMap_proj
    TwoDisksData.UniversalCoverSpace.surjective_proj

end TwoBoundaryDirichletSolution

end
end Submission.Rado
