import Mathlib
import Submission.Lib.BR3TwoSided.Tree.Combinatorics

namespace Submission.Obl.br3_regular_small_sum_tree_inverse

open Finset

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- The children of one cell. -/
def children (S : Finset α) (parent : α → β) (child : α → γ) (z : β) : Finset γ :=
  (S.filter (fun x => parent x = z)).image child

theorem children_mono {S T : Finset α} (hTS : T ⊆ S)
    (parent : α → β) (child : α → γ) (z : β) :
    children T parent child z ⊆ children S parent child z :=
  image_subset_image (filter_subset_filter _ hTS)

/-- In each parent retain a largest child. No nesting or regularity is needed. -/
theorem prune_one_level (S : Finset α) (parent : α → β) (child : α → γ) (D : ℕ)
    (hD : ∀ z, (children S parent child z).card ≤ D) :
    ∃ T : Finset α, T ⊆ S ∧ S.card ≤ D * T.card ∧
      ∀ z, (children T parent child z).card ≤ 1 := by
  classical
  have hex : ∀ z ∈ S.image parent, ∃ T : Finset α,
      T ⊆ S.filter (fun x => parent x = z) ∧
      (S.filter (fun x => parent x = z)).card ≤ D * T.card ∧
      (T.image child).card ≤ 1 := by
    intro z hz
    obtain ⟨a, ha, hpa⟩ := mem_image.mp hz
    let U := S.filter (fun x => parent x = z)
    have hU : U.Nonempty := ⟨a, mem_filter.mpr ⟨ha, hpa⟩⟩
    obtain ⟨b, hb, hlarge⟩ := Submission.Lib.BR3TwoSided.Tree.large_fiber U child hU
    refine ⟨U.filter (fun x => child x = child b), filter_subset _ _, ?_, ?_⟩
    · exact hlarge.trans (Nat.mul_le_mul_right _ (hD z))
    · apply (card_le_card ?_).trans_eq (card_singleton (child b))
      intro w hw
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
      exact mem_singleton.mpr (mem_filter.mp hx).2
  choose T hT using hex
  let V : β → Finset α := fun z => if hz : z ∈ S.image parent then T z hz else ∅
  have hV (z : β) (hz : z ∈ S.image parent) :
      V z ⊆ S.filter (fun x => parent x = z) ∧
      (S.filter (fun x => parent x = z)).card ≤ D * (V z).card ∧
      ((V z).image child).card ≤ 1 := by
    simpa only [V, dite_eq_left hz] using hT z hz
  let U := (S.image parent).biUnion V
  have hUS : U ⊆ S := by
    intro x hx
    obtain ⟨z, hz, hx⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp ((hV z hz).1 hx)).1
  have hfiber (z : β) (hz : z ∈ S.image parent) :
      U.filter (fun x => parent x = z) = V z := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxu, hpx⟩ := mem_filter.mp hx
      obtain ⟨w, hw, hxw⟩ := mem_biUnion.mp hxu
      have hpw := (mem_filter.mp ((hV w hw).1 hxw)).2
      have hwz : w = z := hpw.symm.trans hpx
      simpa only [hwz] using hxw
    · intro hx
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨z, hz, hx⟩,
        (mem_filter.mp ((hV z hz).1 hx)).2⟩
  have hcard : U.card = ∑ z ∈ S.image parent, (V z).card := by
    rw [card_eq_sum_card_fiberwise (t := S.image parent)
      (fun x hx => mem_image_of_mem parent (hUS hx))]
    exact sum_congr rfl (fun z hz => congrArg card (hfiber z hz))
  refine ⟨U, hUS, ?_, ?_⟩
  · calc
      S.card = ∑ z ∈ S.image parent, (S.filter (fun x => parent x = z)).card :=
        card_eq_sum_card_image parent S
      _ ≤ ∑ z ∈ S.image parent, D * (V z).card :=
        sum_le_sum (fun z hz => (hV z hz).2.1)
      _ = D * U.card := by rw [hcard, mul_sum]
  · intro z
    by_cases hz : z ∈ S.image parent
    · simpa only [children, hfiber z hz] using (hV z hz).2.2
    · have he : U.filter (fun x => parent x = z) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro x hx hpx
        exact hz (hpx ▸ mem_image_of_mem parent (hUS hx))
      simp only [children, he, image_empty, card_empty, zero_le]

/-- Pruning several specified levels costs at most one full branching factor per level. -/
theorem prune_levels {ι : Type*} [DecidableEq ι] (E : Finset ι)
    (S : Finset α) (parent : ι → α → β) (child : ι → α → γ) (D : ℕ)
    (hD : ∀ j ∈ E, ∀ z, (children S (parent j) (child j) z).card ≤ D) :
    ∃ T : Finset α, T ⊆ S ∧ S.card ≤ D ^ E.card * T.card ∧
      ∀ j ∈ E, ∀ z, (children T (parent j) (child j) z).card ≤ 1 := by
  classical
  induction E using Finset.induction_on generalizing S with
  | empty =>
    exact ⟨S, Subset.rfl, by simp, by simp⟩
  | @insert j E hj ih =>
    obtain ⟨U, hUS, hret, hsingle⟩ :=
      prune_one_level S (parent j) (child j) D (hD j (mem_insert_self j E))
    have hDU : ∀ k ∈ E, ∀ z, (children U (parent k) (child k) z).card ≤ D := by
      intro k hk z
      exact (card_le_card (children_mono hUS _ _ _)).trans (hD k (mem_insert_of_mem hk) z)
    obtain ⟨T, hTU, hTret, hTsingle⟩ := ih U hDU
    refine ⟨T, hTU.trans hUS, ?_, ?_⟩
    · calc
        S.card ≤ D * U.card := hret
        _ ≤ D * (D ^ E.card * T.card) := Nat.mul_le_mul_left _ hTret
        _ = D ^ (insert j E).card * T.card := by
          rw [card_insert_of_notMem hj, pow_succ]
          ac_rfl
    · intro k hk z
      rcases mem_insert.mp hk with rfl | hk
      · exact (card_le_card (children_mono hTU _ _ _)).trans (hsingle z)
      · exact hTsingle k hk z

end Submission.Obl.br3_regular_small_sum_tree_inverse
