import Submission.Obl.RankMarkedCut.Rows
import Submission.Obl.RankMarkedCut.Blocks

namespace Submission.Obl.RankMarkedCut

variable {D : Type*} {α : Type} [DecidableEq α]

/-- A port decomposition of a mixed row has at least ninety-one ports. -/
theorem row_port_degree (A : Finset α) (c : Fin 100 → α) (b : Bool)
    (l : D → α × Bool) (g : D → List (α × Bool)) (L : List D)
    (hl : ∀ a, (l a).1 ∉ A) (hg : ∀ a, ∀ u ∈ g a, u.1 ∈ A)
    (hw : blocks l g L ~r signedRow c b)
    (hc : 91 ≤ ((Finset.univ.image c) \ A).card) : 91 ≤ L.length := by
  let E : α × Bool → Bool := fun u => decide (u.1 ∉ A)
  have hl' : ∀ a, E (l a) = true := by intro a; simpa [E] using hl a
  have hg' : ∀ a, ∀ u ∈ g a, E u = false := by intro a u hu; simp [E, hg a u hu]
  have hh := (hw.perm.filter E).length_eq
  calc
    91 ≤ ((signedRow c b).filter E).length := exterior_signedRow_length A c hc b
    _ = ((blocks l g L).filter E).length := hh.symm
    _ = L.length := by rw [filter_blocks E l g hl' hg']; simp

/-- All elementary data of a rotated injective mixed row, in the port spelling. -/
theorem row_port_facts {G : Type} [Group G] (x : α → G) (A : Finset α)
    (c : Fin 100 → α) (b : Bool)
    (l : D → α × Bool) (g : D → List (α × Bool)) (L : List D)
    (hl : ∀ a, (l a).1 ∉ A) (hg : ∀ a, ∀ u ∈ g a, u.1 ∈ A)
    (hw : blocks l g L ~r signedRow c b)
    (hc : Function.Injective c) (hcard : 91 ≤ ((Finset.univ.image c) \ A).card)
    (hvalue : Submission.Obl.RankMinimalGraph.wordValue x (row c) = 1) :
    91 ≤ L.length ∧ (blocks l g L).length = 100 ∧
      Submission.Obl.RankMinimalGraph.wordValue x (blocks l g L) = 1 ∧
      ((blocks l g L).map Prod.fst).Nodup := by
  refine ⟨row_port_degree A c b l g L hl hg hw hcard, ?_, ?_, ?_⟩
  · simpa only [length_signedRow] using hw.perm.length_eq
  · exact value_one_of_rotated x hw.symm (value_signedRow x c hvalue b)
  · exact (hw.map Prod.fst).nodup_iff.mpr (indices_signedRow_nodup c hc b)

end Submission.Obl.RankMarkedCut
