-- Adapted from: here:o028
import Submission.Lib.HS304SimplicialFibreGeometry.GoodCoverFinite

/-!
# A degree bound from a finite good cover

A good cover with `m` members has zero integral homology in degrees at least
`m`. This coarse bound includes the empty-cover case.
-/

noncomputable section

namespace Submission.Lib.HS304SimplicialFibreGeometry.GoodCover

open Mathoverflow1973

/-- Integral singular homology vanishes in all degrees at least `d`. -/
def VanishingAbove (X : Type) [TopologicalSpace X] (d : ℕ) : Prop :=
  ∀ n : ℕ, d ≤ n → Subsingleton (SingularMayerVietoris.SingularHomology X n)

theorem vanishingAbove_of_isEmpty (X : Type) [TopologicalSpace X] [IsEmpty X] :
    VanishingAbove X 0 :=
  fun n _ => subsingleton_homology_of_isEmpty X n

theorem vanishingAbove_of_contractible (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] : VanishingAbove X 1 :=
  fun n hn => contractible_homology_subsingleton X n (by omega)

theorem VanishingAbove.of_homeomorph {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {d : ℕ}
    (hX : VanishingAbove X d) (e : X ≃ₜ Y) : VanishingAbove Y d := by
  intro n hn
  have := hX n hn
  exact (homologyHomeomorphEquiv e n).symm.injective.subsingleton

/-- Adding one acyclic open set raises the bound by at most one, provided
the intersection has the old bound. -/
theorem vanishingAbove_union {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (d : ℕ)
    (hZU : VanishingAbove U d) (hZV : VanishingAbove V 1)
    (hZI : VanishingAbove (U ∩ V : Set X) d) :
    VanishingAbove (U ∪ V : Set X) (d + 1) := by
  let U' : Set (U ∪ V : Set X) := Subtype.val ⁻¹' U
  let V' : Set (U ∪ V : Set X) := Subtype.val ⁻¹' V
  have hU' : IsOpen U' := hU.preimage continuous_subtype_val
  have hV' : IsOpen V' := hV.preimage continuous_subtype_val
  have hcover : U' ∪ V' = Set.univ := by
    ext x
    change (x.val ∈ U ∨ x.val ∈ V) ↔ True
    exact ⟨fun _ => True.intro, fun _ => x.2⟩
  have hZU' : VanishingAbove U' d :=
    hZU.of_homeomorph (preimageHomeomorph Set.subset_union_left).symm
  have hZV' : VanishingAbove V' 1 :=
    hZV.of_homeomorph (preimageHomeomorph Set.subset_union_right).symm
  have hZI' : VanishingAbove (U' ∩ V' : Set (U ∪ V : Set X)) d :=
    hZI.of_homeomorph (preimageHomeomorph
      (show U ∩ V ⊆ U ∪ V from fun _ hx => Or.inl hx.1)).symm
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    have := hZU' (n + 1) (by omega)
    have := hZV' (n + 1) (by omega)
    have := hZI' n (by omega)
    exact subsingleton_of_open_cover_succ U' V' hU' hV' hcover n

/-- A finite union of opens with acyclic finite nonempty intersections has
a bound given by the number of members. -/
theorem vanishingAbove_biUnion {X ι : Type} [TopologicalSpace X]
    (s : Finset ι) (U : ι → Set X)
    (hopen : ∀ i ∈ s, IsOpen (U i))
    (hvanish : ∀ t : Finset ι, t ⊆ s → t.Nonempty →
      VanishingAbove (⋂ i ∈ t, U i) 1) :
    VanishingAbove (⋃ i ∈ s, U i) s.card := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    have hEq : (⋃ i ∈ (∅ : Finset ι), U i) = ∅ := by ext x; simp
    rw [hEq, Finset.card_empty]
    exact vanishingAbove_of_isEmpty (∅ : Set X)
  | @insert a s ha ih =>
    have hZs := ih U (fun i hi => hopen i (Finset.mem_insert_of_mem hi))
      (fun t hts ht => hvanish t (hts.trans (Finset.subset_insert a s)) ht)
    have hZa : VanishingAbove (U a) 1 := by
      have hEq : (⋂ i ∈ ({a} : Finset ι), U i) = U a := by ext x; simp
      have hz := hvanish {a} (by simp) (by simp)
      rw [hEq] at hz
      exact hz
    have hZI : VanishingAbove ((⋃ i ∈ s, U i) ∩ U a : Set X) s.card := by
      have hZ := ih (fun i => U i ∩ U a)
        (fun i hi => (hopen i (Finset.mem_insert_of_mem hi)).inter (hopen a (by simp)))
        (by
          intro t hts ht
          have hEq : (⋂ i ∈ t, U i ∩ U a) = ⋂ i ∈ insert a t, U i := by
            ext x
            simp only [Set.mem_iInter, Set.mem_inter_iff]
            obtain ⟨i, hi⟩ := ht
            constructor
            · intro hx j hj
              rcases Finset.mem_insert.mp hj with rfl | hj
              · exact (hx i hi).2
              · exact (hx j hj).1
            · intro hx j hj
              exact ⟨hx j (Finset.mem_insert_of_mem hj), hx a (Finset.mem_insert_self a t)⟩
          rw [hEq]
          exact hvanish (insert a t) (Finset.insert_subset_insert a hts) (by simp))
      have hEq : (⋃ i ∈ s, U i ∩ U a) = (⋃ i ∈ s, U i) ∩ U a := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_iUnion]
        aesop
      rw [hEq] at hZ
      exact hZ
    have hOU : IsOpen (⋃ i ∈ s, U i) :=
      isOpen_iUnion (fun i => isOpen_iUnion (fun hi => hopen i (Finset.mem_insert_of_mem hi)))
    have hEq : (⋃ i ∈ insert a s, U i) = (⋃ i ∈ s, U i) ∪ U a := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_insert]
      aesop
    rw [hEq, Finset.card_insert_of_notMem ha]
    exact vanishingAbove_union (⋃ i ∈ s, U i) (U a) hOU (hopen a (by simp)) s.card hZs hZa hZI

/-- A good cover with `m` members gives zero integral homology in all degrees
at least `m`, with no nonemptiness assumption on the space. -/
theorem vanishingAbove_of_good_cover {X ι : Type} [TopologicalSpace X]
    (s : Finset ι) (U : ι → Set X)
    (hopen : ∀ i ∈ s, IsOpen (U i)) (hcover : (⋃ i ∈ s, U i) = Set.univ)
    (hgood : ∀ t : Finset ι, t ⊆ s → t.Nonempty →
      IsEmpty (⋂ i ∈ t, U i) ∨ ContractibleSpace (⋂ i ∈ t, U i)) :
    VanishingAbove X s.card := by
  apply VanishingAbove.of_homeomorph (X := (⋃ i ∈ s, U i))
    (e := (Homeomorph.setCongr hcover).trans (Homeomorph.Set.univ X))
  apply vanishingAbove_biUnion s U hopen
  intro t hts ht n hn
  rcases hgood t hts ht with h | h
  · letI := h
    exact subsingleton_homology_of_isEmpty _ n
  · letI := h
    exact contractible_homology_subsingleton _ n (by omega)

end Submission.Lib.HS304SimplicialFibreGeometry.GoodCover
