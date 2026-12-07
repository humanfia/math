import Submission.Obl.Piccirillo__braidReadingOfGridMove.Basic

namespace Submission.Obl.Piccirillo__braidReadingOfGridMove

open Submission.Lib.RectangularDiagrams Submission.Lib.ArtinMarkov

private theorem grid_value_word (G : Grid) (n : ℕ+) (hi : G.index = n.val) :
    G.value = ⟨n, word n.val G.diagram.word⟩ := by
  rw [grid_value G n hi]
  congr 1
  change (factors n.val G).prod = word n.val ((List.finRange _).flatMap G.columnWord)
  rw [word_flatMap, factors, List.ofFn_eq_map]

private theorem word_append (n : ℕ) (p q : List ℤ) :
    word n (p ++ q) = word n p * word n q := by simp [word, List.prod_append]

private theorem word_widen (n : ℕ) (w : List ℤ)
    (hw : ∀ g ∈ w, 0 < g.natAbs ∧ g.natAbs < n) :
    word (n+1) w = addStrand (word n w) := by
  induction w with
  | nil => simp [word]
  | cons g w ih =>
    have h := hw g List.mem_cons_self
    have h' : 0 < g.natAbs ∧ g.natAbs < n+1 := ⟨h.1, h.2.trans (Nat.lt_succ_self _)⟩
    have hw' := ih (fun a ha => hw a (List.mem_cons_of_mem _ ha))
    change letter (n+1) g * word (n+1) w = addStrand (letter n g * word n w)
    rw [hw', map_mul, letter, dite_eq_left h', letter, dite_eq_left h]
    rw [addStrand_crossing]
    rfl

/-- Insert a signed last generator at the given cut in a valid reading. -/
theorem related_of_corner_words (G H : Grid)
    (h : G.diagram = H.diagram ∨ (H.index = G.index + 1 ∧ ∃ (p q : List ℤ) (g : ℤ),
      g.natAbs = G.index ∧ G.diagram.word = p ++ q ∧ H.diagram.word = p ++ g :: q)) :
    Related G.value H.value := by
  rcases h with he | ⟨hi,p,q,g,hg,hp,hq⟩
  · have e : G.value = H.value := by unfold Grid.value; congr 1
    rw [e]
    exact .refl _
  let n : ℕ+ := ⟨G.index,G.index_pos⟩
  have bound : 0 < g.natAbs ∧ g.natAbs < G.index + 1 := by
    rw [hg]
    exact ⟨G.index_pos,Nat.lt_succ_self _⟩
  let last : Letter (G.index+1) := ⟨g,bound⟩
  have valid := G.diagram_valid.2
  rw [hp] at valid
  have wp := word_widen G.index p (fun a ha => valid a (List.mem_append_left _ ha))
  have wq := word_widen G.index q (fun a ha => valid a (List.mem_append_right _ ha))
  have chain := markov_of_band_stabilization n (word G.index p) (word G.index q) 1 last hg
  have lift := Relation.EqvGen.mono (fun _ _ h => BraidMove.markov h) _ _ chain
  rw [grid_value_word G n rfl, grid_value_word H ⟨G.index+1,Nat.succ_pos _⟩ hi,
    hp, hq, word_append, word_append]
  change Related ⟨n, word G.index p * word G.index q⟩
    ⟨⟨G.index+1,Nat.succ_pos _⟩, word (G.index+1) p * (letter (G.index+1) g * word (G.index+1) q)⟩
  rw [wp, wq, letter, dite_eq_left bound]
  simp only [map_one, one_mul, inv_one, mul_one, mul_assoc] at lift
  exact lift

end Submission.Obl.Piccirillo__braidReadingOfGridMove
