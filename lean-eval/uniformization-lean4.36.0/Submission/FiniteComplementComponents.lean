import Submission.SurfaceExhaustion
import Mathlib.Topology.Connected.LocallyConnected

noncomputable section


namespace Submission

open Set

/-- Every frontier point has an open neighborhood whose part outside `K` is nonempty and
preconnected.  This is the local hypothesis needed to enumerate complementary components by a
finite frontier cover. -/
def HasLocallyPreconnectedExterior {X : Type*} [TopologicalSpace X] (K : Set X) : Prop :=
  ∀ p ∈ frontier K, ∃ U : Set X,
    IsOpen U ∧ p ∈ U ∧ (U \ K).Nonempty ∧ IsPreconnected (U \ K)

namespace HasLocallyPreconnectedExterior

variable {X : Type*} [TopologicalSpace X]

/-- Membership in one relative connected component identifies the corresponding points of the
connected-components quotient of the subtype. -/
theorem connectedComponents_subtype_eq_of_mem_connectedComponentIn
    {F : Set X} {a b : X} (ha : a ∈ F) (hb : b ∈ F)
    (hab : b ∈ connectedComponentIn F a) :
    (ConnectedComponents.mk ⟨a, ha⟩ : ConnectedComponents F) =
      ConnectedComponents.mk ⟨b, hb⟩ := by
  rw [connectedComponentIn_eq_image ha] at hab
  obtain ⟨b', hb'Component, hb'⟩ := hab
  have hb'Eq : b' = (⟨b, hb⟩ : F) := by
    apply Subtype.ext
    exact hb'
  subst b'
  rw [ConnectedComponents.coe_eq_coe]
  exact connectedComponent_eq hb'Component

/-- A relative connected component of the complement of a nonempty closed set accumulates on
the frontier of that set. -/
theorem exists_frontier_mem_closure_connectedComponentIn
    [ConnectedSpace X] [LocallyConnectedSpace X]
    {K : Set X} (hKclosed : IsClosed K) (hKnonempty : K.Nonempty)
    {q : X} (hq : q ∈ Kᶜ) :
    ∃ p ∈ frontier K, p ∈ closure (connectedComponentIn Kᶜ q) := by
  let C : Set X := connectedComponentIn Kᶜ q
  have hCsubset : C ⊆ Kᶜ := connectedComponentIn_subset Kᶜ q
  have hCnonempty : C.Nonempty :=
    connectedComponentIn_nonempty_iff.mpr hq
  have hCopen : IsOpen C :=
    hKclosed.isOpen_compl.connectedComponentIn
  have hCneUniv : C ≠ (univ : Set X) := by
    intro hC
    obtain ⟨k, hk⟩ := hKnonempty
    have hkC : k ∈ C := by
      rw [hC]
      exact mem_univ k
    exact hCsubset hkC hk
  obtain ⟨p, hpCfrontier⟩ : (frontier C).Nonempty :=
    nonempty_frontier_iff.mpr ⟨hCnonempty, hCneUniv⟩
  have hpK : p ∈ K := by
    by_contra hpK
    have hpKcompl : p ∈ Kᶜ := hpK
    have hqImage :
        C = ((↑) : (Kᶜ : Set X) → X) ''
          connectedComponent (⟨q, hq⟩ : (Kᶜ : Set X)) :=
      connectedComponentIn_eq_image hq
    obtain ⟨F, hFclosed, hF⟩ :=
      (isClosed_connectedComponent
        (x := (⟨q, hq⟩ : (Kᶜ : Set X)))).image_val
    have hCF : C = F ∩ Kᶜ := hqImage.trans hF
    have hCsubsetF : C ⊆ F := by
      rw [hCF]
      exact inter_subset_left
    have hpF : p ∈ F :=
      closure_minimal hCsubsetF hFclosed
        (frontier_subset_closure hpCfrontier)
    have hpC : p ∈ C := by
      rw [hCF]
      exact ⟨hpF, hpKcompl⟩
    have hpInterior : p ∈ interior C := by
      rw [hCopen.interior_eq]
      exact hpC
    exact (mem_frontier_iff_notMem_interior hpC).mp hpCfrontier hpInterior
  refine ⟨p, ?_, frontier_subset_closure hpCfrontier⟩
  rw [frontier_eq_closure_inter_closure]
  exact ⟨subset_closure hpK,
    closure_mono hCsubset (frontier_subset_closure hpCfrontier)⟩

/-- Compactness of the frontier turns connected exterior germs into a finite list of all
complementary components. -/
theorem finite_connectedComponents_compl
    [T2Space X] [ConnectedSpace X] [LocallyConnectedSpace X]
    {K : Set X} (hKcompact : IsCompact K) (hKnonempty : K.Nonempty)
    (hlocal : HasLocallyPreconnectedExterior K) :
    Finite (ConnectedComponents (Kᶜ : Set X)) := by
  classical
  have hKclosed : IsClosed K := hKcompact.isClosed
  choose U hUopen hpU hUoutside hUpreconnected using
    fun p : frontier K => hlocal p p.property
  have hfrontierCompact : IsCompact (frontier K) :=
    hKcompact.of_isClosed_subset isClosed_frontier hKclosed.frontier_subset
  obtain ⟨t, ht⟩ := hfrontierCompact.elim_finite_subcover
    (fun p : frontier K => U p) (fun p => hUopen p)
      (fun p hp => Set.mem_iUnion_of_mem (⟨p, hp⟩ : frontier K)
        (hpU ⟨p, hp⟩))
  let outsidePoint : (p : frontier K) → X :=
    fun p => Classical.choose (hUoutside p)
  have outsidePoint_mem (p : frontier K) : outsidePoint p ∈ U p \ K :=
    Classical.choose_spec (hUoutside p)
  let componentOf : {p : frontier K // p ∈ t} →
      ConnectedComponents (Kᶜ : Set X) :=
    fun p => ConnectedComponents.mk
      ⟨outsidePoint p.1, (outsidePoint_mem p.1).2⟩
  apply Finite.of_surjective componentOf
  intro c
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨p, hpFrontier, hpClosure⟩ :=
    exists_frontier_mem_closure_connectedComponentIn
      hKclosed hKnonempty q.property
  obtain ⟨z, hzt, hpUz⟩ := Set.mem_iUnion₂.mp (ht hpFrontier)
  obtain ⟨r, hrUz, hrComponent⟩ :=
    (mem_closure_iff.mp hpClosure (U z) (hUopen z) hpUz)
  let zt : {p : frontier K // p ∈ t} := ⟨z, hzt⟩
  have hrKcompl : r ∈ Kᶜ :=
    connectedComponentIn_subset Kᶜ q hrComponent
  have hrOutside : r ∈ U z \ K := ⟨hrUz, hrKcompl⟩
  have houtsideComponent : outsidePoint z ∈ connectedComponentIn Kᶜ r := by
    apply (hUpreconnected z).subset_connectedComponentIn hrOutside
    · intro w hw
      exact hw.2
    · exact outsidePoint_mem z
  have hqr :
      (ConnectedComponents.mk q : ConnectedComponents (Kᶜ : Set X)) =
        ConnectedComponents.mk ⟨r, hrKcompl⟩ :=
    connectedComponents_subtype_eq_of_mem_connectedComponentIn
      q.property hrKcompl hrComponent
  have hrs :
      (ConnectedComponents.mk ⟨r, hrKcompl⟩ :
        ConnectedComponents (Kᶜ : Set X)) =
        ConnectedComponents.mk
          ⟨outsidePoint z, (outsidePoint_mem z).2⟩ :=
    connectedComponents_subtype_eq_of_mem_connectedComponentIn
      hrKcompl (outsidePoint_mem z).2 houtsideComponent
  refine ⟨zt, ?_⟩
  change ConnectedComponents.mk
      ⟨outsidePoint z, (outsidePoint_mem z).2⟩ = ConnectedComponents.mk q
  exact (hqr.trans hrs).symm

end HasLocallyPreconnectedExterior

end Submission
