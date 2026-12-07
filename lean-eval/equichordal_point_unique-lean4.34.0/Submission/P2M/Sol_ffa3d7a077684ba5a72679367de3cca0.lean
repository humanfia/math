import Submission.P2M.Context_be8b94abc09d40dbae06d9771f682793
import Mathlib.Topology.Maps.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.NhdsWithin
                                  
                                       
                                  
                                  

open Set Filter Topology

set_option autoImplicit false

theorem _root_.P2M_Sol_ffa3d7a077684ba5a72679367de3cca0.solution {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M → N) (hf : IsClosedMap f) (y₀ : N)
    (hfinite : (f ⁻¹' {y₀}).Finite) (U : M → Set M) (e : M → ℕ)
    (hUopen : ∀ a ∈ f ⁻¹' {y₀}, IsOpen (U a))
    (hUa : ∀ a ∈ f ⁻¹' {y₀}, a ∈ U a)
    (hdisj : (f ⁻¹' {y₀}).PairwiseDisjoint U)
    (hlocal : ∀ a ∈ f ⁻¹' {y₀}, ∀ᶠ y in 𝓝[≠] y₀,
      (U a ∩ f ⁻¹' {y}).Finite ∧ (U a ∩ f ⁻¹' {y}).ncard = e a) :
    ∀ᶠ y in 𝓝[≠] y₀, (f ⁻¹' {y}).Finite ∧
      (f ⁻¹' {y}).ncard = ∑ᶠ a ∈ f ⁻¹' {y₀}, e a := by
  let W : Set M := ⋃ a ∈ f ⁻¹' {y₀}, U a
  have hWo : IsOpen W := isOpen_biUnion hUopen
  have hyW : y₀ ∉ f '' Wᶜ := by
    rintro ⟨a, ha, hfa⟩
    exact ha (mem_iUnion₂.mpr ⟨a, hfa, hUa a hfa⟩)
  have hconfine : ∀ᶠ y in 𝓝[≠] y₀, f ⁻¹' {y} ⊆ W := by
    have hnb := (hf _ hWo.isClosed_compl).isOpen_compl.mem_nhds hyW
    filter_upwards [nhdsWithin_le_nhds hnb] with y hy a ha
    by_contra hnot
    exact hy ⟨a, hnot, ha⟩
  have hall : ∀ᶠ y in 𝓝[≠] y₀, ∀ a ∈ f ⁻¹' {y₀},
      (U a ∩ f ⁻¹' {y}).Finite ∧ (U a ∩ f ⁻¹' {y}).ncard = e a :=
    (eventually_all_finite hfinite).mpr hlocal
  filter_upwards [hconfine, hall] with y hy hylocal
  have hparts : f ⁻¹' {y} = ⋃ a ∈ f ⁻¹' {y₀}, U a ∩ f ⁻¹' {y} := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hy hx)
      exact mem_iUnion₂.mpr ⟨a, ha, hxa, hx⟩
    · intro hx
      obtain ⟨a, _, hxa⟩ := mem_iUnion₂.mp hx
      exact hxa.2
  have hfin : ∀ a ∈ f ⁻¹' {y₀}, (U a ∩ f ⁻¹' {y}).Finite :=
    fun a ha => (hylocal a ha).1
  have hpd : (f ⁻¹' {y₀}).PairwiseDisjoint (fun a => U a ∩ f ⁻¹' {y}) := by
    intro a ha b hb hab
    exact (hdisj ha hb hab).mono inter_subset_left inter_subset_left
  refine ⟨hparts ▸ hfinite.biUnion hfin, ?_⟩
  rw [hparts, hfinite.ncard_biUnion hfin hpd]
  exact finsum_congr fun a => finsum_congr fun ha => (hylocal a ha).2

