import Submission.Obl.Piccirillo__rankOneOfSliceBraid.UnknotRanks
import Submission.Obl.Piccirillo__leeRankStabilization
import Submission.Obl.Piccirillo__leeRankCrossingSmoothing
import Submission.Obl.Piccirillo__leeRankUnusedStrand
import Submission.Lib.BraidBands

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid

open Submission.Lib Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank

/-- Invariance of the orientation ranks under relations on a fixed set of strands. -/
def SameStrandRanks : Prop := ∀ (a b : Diagram), Move a b 0 → a.strands = b.strands →
  a.Valid → b.Valid → ∀ dual k, rank a dual k = rank b dual k

private theorem move_zero_rank (hartin : SameStrandRanks) {a b : Diagram} (hm : Move a b 0)
    (ha : a.Valid) (hb : b.Valid) (dual : Bool) (k : ℤ) : rank a dual k = rank b dual k := by
  by_cases hs : a.strands = b.strands
  · exact hartin a b hm hs ha hb dual k
  · cases hm <;> try exact (hs rfl).elim
    exact Submission.Piccirillo.leeRankStabilization _ _ ha (by assumption) dual k

private theorem move_rank_loss (hartin : SameStrandRanks) {a b : Diagram} {t : ℕ}
    (hm : Move a b t) (ha : a.Valid) (hb : b.Valid) (dual : Bool) (k : ℤ) :
    rank a dual k ≤ rank b dual (k - t) ∧ rank b dual k ≤ rank a dual (k - t) := by
  by_cases ht : t = 0
  · subst t
    simpa only [Nat.cast_zero, sub_zero, le_antisymm_iff] using
      (le_antisymm_iff.mp (move_zero_rank hartin hm ha hb dual k))
  · have ht' : t = 1 := by cases hm <;> simp_all
    subst t
    exact Submission.Piccirillo.leeRankCrossingSmoothing a b hm ha hb dual k

/-- Each band costs at most one unit of quantum filtration in an arbitrary
sequence of signed band surgeries and braid moves. -/
theorem movie_rank_loss (hartin : SameStrandRanks) {a b : Diagram} {s : ℕ}
    (hm : Movie a b s) (dual : Bool) (k : ℤ) : rank a dual k ≤ rank b dual (k - s) := by
  induction hm with
  | refl => simp
  | @snoc v w p t movie step hw ih =>
    have hv := BraidBands.movie_target_valid movie
    have hs : rank v dual (k - p) ≤ rank w dual ((k - p) - t) := by
      rcases step with hf | hr
      · exact (move_rank_loss hartin hf hv hw dual _).1
      · exact (move_rank_loss hartin hr hw hv dual _).2
    exact (ih.trans hs).trans_eq (by push_cast; congr 1; omega)

private theorem add_unused_rank {d : Diagram} (hd : d.Valid) (m : ℕ) (dual : Bool) (k : ℤ) :
    rank d dual k ≤ rank ⟨d.strands + m, d.word⟩ dual (k + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hv : (Diagram.mk (d.strands + m) d.word).Valid :=
      ⟨Nat.add_pos_left hd.1 _, fun i hi =>
        ⟨(hd.2 i hi).1, (hd.2 i hi).2.trans_le (Nat.le_add_right _ _)⟩⟩
    exact (ih.trans (Submission.Piccirillo.leeRankUnusedStrand _ hv dual _)).trans_eq
      (by push_cast; simp only [add_assoc])

private theorem end_valid (e : KnotEnd) : e.diagram.Valid := by
  cases e with
  | unknot => exact ⟨by decide, by simp [KnotEnd.diagram]⟩
  | braid b => exact braidDiagram_valid b

theorem fusion_rank_mono (hartin : SameStrandRanks) {e : KnotEnd} {j : BraidLee.KnotBraid}
    (hf : Fusion e j) (dual : Bool) (k : ℤ) : rank e.diagram dual k ≤ rank (braidDiagram j) dual k := by
  obtain ⟨m, hm⟩ := hf
  have h₁ := add_unused_rank (end_valid e) m dual k
  have h₂ := movie_rank_loss hartin hm dual (k + m)
  rw [add_sub_cancel_right] at h₂
  exact h₁.trans h₂

/-- Common fusion forces equality of both endpoint ranks. Each source is bounded
by the common knot in both complementary tests, whose ranks add to two. -/
theorem rankOne_of_rank_movies (hartin : SameStrandRanks) {b j : BraidLee.KnotBraid}
    (hb : Fusion (.braid b) j) (hu : Fusion .unknot j) : BraidLee.rankAtOne b = 1 := by
  obtain ⟨hr, hc⟩ := braid_endpoint_ranks b
  have hj := (braid_endpoint_ranks j).2
  have hp := fusion_rank_mono hartin hb false 1
  have hq := fusion_rank_mono hartin hb true 0
  change rank (braidDiagram b) false 1 ≤ _ at hp
  change rank (braidDiagram b) true 0 ≤ _ at hq
  have up := fusion_rank_mono hartin hu false 1
  have uq := fusion_rank_mono hartin hu true 0
  rw [show rank KnotEnd.unknot.diagram false 1 = 1 from unknot_endpoint_rank false] at up
  rw [show rank KnotEnd.unknot.diagram true 0 = 1 from unknot_endpoint_rank true] at uq
  omega

end Submission.Obl.Piccirillo__rankOneOfSliceBraid
