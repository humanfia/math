import Mathlib

namespace Submission.Helpers

open Set TopologicalSpace Topology

theorem countable_basis_of_countable_intersections {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] {basis : Set (Set X)} (h_basis : IsTopologicalBasis basis)
    (h_nonempty : ∀ U ∈ basis, U.Nonempty)
    (h_countable : ∀ U ∈ basis, {V ∈ basis | (U ∩ V).Nonempty}.Countable) :
    basis.Countable := by
  classical
  let x₀ : X := Classical.choice (inferInstance : Nonempty X)
  obtain ⟨U₀, hU₀_basis, hx₀_U₀, -⟩ :=
    h_basis.exists_subset_of_mem_open (Set.mem_univ x₀) isOpen_univ
  let neighbors (U : Set X) : Set (Set X) := {V ∈ basis | (U ∩ V).Nonempty}
  let layers : ℕ → Set (Set X) := fun n =>
    Nat.rec {U₀} (fun _ previous => ⋃ U ∈ previous, neighbors U) n
  have layers_subset : ∀ n, layers n ⊆ basis := by
    intro n
    induction n with
    | zero => simpa [layers] using hU₀_basis
    | succ n induction_hypothesis =>
        intro V hV
        simp only [layers, mem_iUnion] at hV
        obtain ⟨U, -, hV⟩ := hV
        exact hV.1
  have layers_countable : ∀ n, (layers n).Countable := by
    intro n
    induction n with
    | zero => simp [layers]
    | succ n induction_hypothesis =>
        change (⋃ U ∈ layers n, neighbors U).Countable
        exact induction_hypothesis.biUnion fun U hU =>
          h_countable U (layers_subset n hU)
  let reachable : Set (Set X) := ⋃ n, layers n
  have reachable_countable : reachable.Countable := by
    exact countable_iUnion layers_countable
  have reachable_subset : reachable ⊆ basis := by
    intro U hU
    simp only [reachable, mem_iUnion] at hU
    obtain ⟨n, hU⟩ := hU
    exact layers_subset n hU
  let covered : Set X := ⋃ U ∈ reachable, U
  have covered_open : IsOpen covered := by
    exact isOpen_biUnion fun U hU => h_basis.isOpen (reachable_subset hU)
  have covered_nonempty : covered.Nonempty := by
    obtain ⟨x, hx⟩ := h_nonempty U₀ hU₀_basis
    refine ⟨x, ?_⟩
    refine mem_iUnion.mpr ⟨U₀, ?_⟩
    refine mem_iUnion.mpr ⟨mem_iUnion.mpr ⟨0, by simp [layers]⟩, hx⟩
  have covered_compl_open : IsOpen coveredᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, hU_basis, hxU, -⟩ :=
      h_basis.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    refine Filter.mem_of_superset ((h_basis.isOpen hU_basis).mem_nhds hxU) ?_
    intro y hyU hyCovered
    simp only [covered, mem_iUnion] at hyCovered
    obtain ⟨V, hV_reachable, hyV⟩ := hyCovered
    simp only [reachable, mem_iUnion] at hV_reachable
    obtain ⟨n, hV_layer⟩ := hV_reachable
    have hU_neighbor : U ∈ neighbors V :=
      ⟨hU_basis, ⟨y, hyV, hyU⟩⟩
    have hU_layer : U ∈ layers (n + 1) := by
      change U ∈ ⋃ V ∈ layers n, neighbors V
      exact mem_iUnion.mpr ⟨V, mem_iUnion.mpr ⟨hV_layer, hU_neighbor⟩⟩
    apply hx
    refine mem_iUnion.mpr ⟨U, ?_⟩
    refine mem_iUnion.mpr ⟨mem_iUnion.mpr ⟨n + 1, hU_layer⟩, hxU⟩
  have covered_closed : IsClosed covered := by
    simpa using covered_compl_open.isClosed_compl
  have covered_univ : covered = Set.univ :=
    IsClopen.eq_univ ⟨covered_closed, covered_open⟩ covered_nonempty
  refine reachable_countable.mono ?_
  intro U hU_basis
  obtain ⟨x, hxU⟩ := h_nonempty U hU_basis
  have hxCovered : x ∈ covered := covered_univ.symm ▸ Set.mem_univ x
  simp only [covered, mem_iUnion] at hxCovered
  obtain ⟨V, hV_reachable, hxV⟩ := hxCovered
  simp only [reachable, mem_iUnion] at hV_reachable
  obtain ⟨n, hV_layer⟩ := hV_reachable
  have hU_neighbor : U ∈ neighbors V :=
    ⟨hU_basis, ⟨x, hxV, hxU⟩⟩
  refine mem_iUnion.mpr ⟨n + 1, ?_⟩
  change U ∈ ⋃ V ∈ layers n, neighbors V
  exact mem_iUnion.mpr ⟨V, mem_iUnion.mpr ⟨hV_layer, hU_neighbor⟩⟩

theorem secondCountableTopology_of_basis_countable_intersections
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] {basis : Set (Set X)}
    (h_basis : IsTopologicalBasis basis) (h_nonempty : ∀ U ∈ basis, U.Nonempty)
    (h_countable : ∀ U ∈ basis, {V ∈ basis | (U ∩ V).Nonempty}.Countable) :
    SecondCountableTopology X :=
  h_basis.secondCountableTopology
    (countable_basis_of_countable_intersections h_basis h_nonempty h_countable)

theorem secondCountableTopology_of_continuous_open_surjective
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology X] {f : X → Y} (h_continuous : Continuous f)
    (h_open : IsOpenMap f) (h_surjective : Function.Surjective f) :
    SecondCountableTopology Y :=
  (h_open.isQuotientMap h_continuous h_surjective).secondCountableTopology h_open

theorem secondCountableTopology_of_two_open_sets
    {X : Type*} [TopologicalSpace X] {U V : Set X}
    [hU_secondCountable : SecondCountableTopology U]
    [hV_secondCountable : SecondCountableTopology V]
    (hU : IsOpen U) (hV : IsOpen V) (h_cover : U ∪ V = Set.univ) :
    SecondCountableTopology X := by
  let inclusion : U ⊕ V → X := Sum.elim (↑) (↑)
  apply secondCountableTopology_of_continuous_open_surjective
      (f := inclusion)
  · exact continuous_subtype_val.sumElim continuous_subtype_val
  · exact hU.isOpenMap_subtype_val.sumElim hV.isOpenMap_subtype_val
  · intro x
    have hx : x ∈ U ∪ V := h_cover.symm ▸ Set.mem_univ x
    rcases hx with hxU | hxV
    · exact ⟨Sum.inl ⟨x, hxU⟩, rfl⟩
    · exact ⟨Sum.inr ⟨x, hxV⟩, rfl⟩

end Submission.Helpers
