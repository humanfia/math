import Submission.Obl.br3_weighted_graph_separation.Graph

namespace Submission.Obl.br3_regular_common_graph_convolution

open Finset

/-- A row restriction is counted by the original populations of the retained rows. -/
theorem card_filter_rows {α β : Type*} [DecidableEq α]
    (T : Finset (α × β)) (U : Finset α) :
    (T.filter (fun p => p.1 ∈ U)).card =
      ∑ u ∈ U, (T.filter (fun p => p.1=u)).card := by
  classical
  rw [card_eq_sum_card_fiberwise (s := T.filter (fun p => p.1 ∈ U))
    (f := Prod.fst) (t := U) (fun p hp => (mem_filter.mp hp).2)]
  apply sum_congr rfl
  intro u hu
  congr 1
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hp, _⟩, h⟩; exact ⟨hp,h⟩
  · rintro ⟨hp,h⟩; exact ⟨⟨hp,h ▸ hu⟩,h⟩

/-- Removing rows of population at most `t` costs at most `t` per original row. -/
theorem rich_rows {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset (α × β)) (F : Finset α) (B : Finset β)
    (hT : T ⊆ F.product B) (t : ℝ) (ht : 0 ≤ t) :
    ∃ U : Finset α, ∃ G : Finset (α × β), U ⊆ F ∧ G ⊆ T ∧
      G ⊆ U.product B ∧
      (T.card : ℝ) - t*F.card ≤ G.card ∧
      (∀ u ∈ U, t ≤ ((G.filter (fun p => p.1=u)).card : ℝ)) ∧
      (G.card : ℝ) ≤ U.card * (B.card : ℝ) := by
  classical
  let deg (u : α) : ℝ := (T.filter (fun p => p.1=u)).card
  let U := F.filter (fun u => t < deg u)
  let G := T.filter (fun p => p.1 ∈ U)
  have hUF : U ⊆ F := filter_subset _ _
  have hGT : G ⊆ T := filter_subset _ _
  have hGUB : G ⊆ U.product B := by
    intro p hp
    exact mem_product.mpr ⟨(mem_filter.mp hp).2, (mem_product.mp (hT (hGT hp))).2⟩
  have hsplit : (∑ u ∈ F, deg u) = T.card := by
    have hf : T.filter (fun p => p.1 ∈ F) = T := by
      apply filter_eq_self.mpr
      intro p hp
      exact (mem_product.mp (hT hp)).1
    simpa only [deg, ← Nat.cast_sum, ← card_filter_rows, hf] using
      (rfl : (T.card : ℝ) = T.card)
  have hgood : (∑ u ∈ U, deg u) = G.card := by
    unfold deg
    rw [← Nat.cast_sum, ← card_filter_rows]
  have htrim := Submission.Obl.br3_weighted_graph_separation.trim_score F deg deg ht
    (fun u _ => le_refl (deg u))
  rw [hsplit, ← show U = F.filter (fun u => t < deg u) from rfl, hgood] at htrim
  refine ⟨U,G,hUF,hGT,hGUB,by linarith,?_,?_⟩
  · intro u hu
    have hrow : G.filter (fun p => p.1=u) = T.filter (fun p => p.1=u) := by
      ext p
      simp only [G, mem_filter]
      constructor
      · rintro ⟨⟨hp,_⟩,he⟩; exact ⟨hp,he⟩
      · rintro ⟨hp,he⟩; exact ⟨⟨hp,he ▸ hu⟩,he⟩
    rw [hrow]
    exact (mem_filter.mp hu).2.le
  · exact_mod_cast (card_le_card hGUB).trans_eq (card_product U B)

end Submission.Obl.br3_regular_common_graph_convolution
