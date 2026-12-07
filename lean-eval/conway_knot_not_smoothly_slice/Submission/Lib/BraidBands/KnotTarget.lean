-- Adapted from: here:o011
import Submission.Lib.BraidBands.BandWords

namespace Submission.Lib.BraidBands

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.RibbonPresentation Submission.Lib.BraidLee

private theorem append_crossing (s : State) (g : ℤ) (top bot : ℝ) :
    s.vertices.length ≤ (applyCrossing s g top bot).vertices.length := by
  delta applyCrossing
  dsimp only
  split_ifs <;> simp

private theorem append_word (s : State) (w : List ℤ) (k : ℕ) :
    s.vertices.length ≤ (applyWord s w k).vertices.length := by
  induction w generalizing s k with
  | nil => rfl
  | cons g w ih => exact (append_crossing s g _ _).trans (ih _ _)

private theorem append_pass (s : State) (w : List ℤ) :
    s.vertices.length + 2 ≤ (onePass w s).vertices.length := by
  have h := append_word s w 0
  delta onePass
  dsimp only
  split <;> simp <;> omega

private theorem iterate_succ (w : List ℤ) (s : State) (k : ℕ) :
    iterate w (k+1) s =
      if (onePass w s).pos = 1 then onePass w s else iterate w k (onePass w s) := rfl

private theorem append_iterate (s : State) (w : List ℤ) (k : ℕ) :
    s.vertices.length ≤ (iterate w k s).vertices.length := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have h := append_pass s w
    rw [iterate_succ]
    split
    · omega
    · exact (by omega : s.vertices.length ≤ (onePass w s).vertices.length).trans (ih _)

theorem three_le_closure {n : ℕ} (hn : 0 < n) (w : List ℤ) :
    3 ≤ (braidClosure n w).length := by
  delta braidClosure
  split
  · decide
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let s : State := ⟨1, [mkR3 1 0 0]⟩
    have h : 1 + 2 ≤ (onePass w s).vertices.length := append_pass s w
    change 3 ≤ (iterate w (k+1) s).vertices.length
    rw [iterate_succ]
    split
    · exact h
    · exact h.trans (append_iterate _ _ _)

private def stabilizedUnknot : KnotBraid where
  strands := 2
  word := [1]
  nonempty := by decide
  valid := by simp
  oneComponent := by
    intro p hp hq
    interval_cases p
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  three_le := three_le_closure (by decide) _

/-- Any valid one-component diagram gives a target of the required structure.
The crossingless case uses a single Markov stabilization. -/
theorem knot_target (d : Diagram) (hd : d.Valid)
    (hc : ∀ p : ℕ, 1 ≤ p → p ≤ d.strands → ∃ k, (endPos d.word)^[k] 1 = p) :
    ∃ j : KnotBraid, Movie d ⟨j.strands, j.word⟩ 0 := by
  obtain ⟨n, w⟩ := d
  change ∀ p : ℕ, 1 ≤ p → p ≤ n → ∃ k : ℕ, (endPos w)^[k] 1 = p at hc
  by_cases he : w = []
  · subst w
    have hn : n = 1 := by
      obtain ⟨k, hk⟩ := hc n hd.1 le_rfl
      have h : endPos [] = id := rfl
      simpa [h] using hk.symm
    subst n
    exact ⟨stabilizedUnknot, (Movie.refl _ hd).snoc (Or.inl (Move.stabilize 1 [] 1 rfl))
      ⟨by decide, by simp⟩⟩
  · exact ⟨⟨n, w, he, hd.2, hc, three_le_closure hd.1 w⟩, Movie.refl _ hd⟩

end Submission.Lib.BraidBands
