import Mathlib
import ChallengeDeps
import Submission.Lib.LeeMovieRank
import Submission.Lib.RibbonPresentation
import Submission.Obl.Piccirillo__leeRankBraidRelation.Commute
import Submission.Obl.Piccirillo__leeRankCancelFront
import Submission.Obl.Piccirillo__leeRankPositiveTripleFront

set_option linter.unusedVariables false

/-! Cyclic reindexing places the inverse pair or the positive braid block
at the start of the word, followed by the entire exterior. -/

namespace Submission.Obl.Piccirillo__leeRankBraidRelation

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank

private theorem valid_exterior {n : ℕ} {u p v : List ℤ}
    (h : (diag n (u ++ p ++ v)).Valid) : (diag n (v ++ u)).Valid := by
  refine ⟨h.1, ?_⟩
  intro g hg
  apply h.2
  change g ∈ v ++ u at hg
  change g ∈ (u ++ p) ++ v
  simp only [List.mem_append] at hg ⊢
  tauto

/-- Move the cut to the local block and return it to its original position. -/
private theorem rank_in_context (n : ℕ) (u v p q : List ℤ) (dual : Bool) (k : ℤ)
    (front : rank (diag n (p ++ (v ++ u))) dual k = rank (diag n (q ++ (v ++ u))) dual k) :
    rank (diag n (u ++ p ++ v)) dual k = rank (diag n (u ++ q ++ v)) dual k := by
  simp only [List.append_assoc]
  rw [rank_cyclic n u (p ++ v) dual k, rank_cyclic n u (q ++ v) dual k]
  simpa only [List.append_assoc] using front

end Submission.Obl.Piccirillo__leeRankBraidRelation

open Submission.Obl.Piccirillo__leeRankBraidRelation in
theorem Submission.Piccirillo.leeRankBraidRelation : ∀ (a b : Submission.Lib.RibbonPresentation.Diagram), Submission.Lib.RibbonPresentation.Move a b 0 → a.strands = b.strands → Submission.Lib.RibbonPresentation.Diagram.Valid a → Submission.Lib.RibbonPresentation.Diagram.Valid b → ∀ (dual : Bool) (k : ℤ), Submission.Lib.LeeMovieRank.rank a dual k = Submission.Lib.LeeMovieRank.rank b dual k := by
  intro a b move hs ha hb dual k
  cases move with
  | cancel n u v g =>
    have hg := ha.2 g (by simp)
    have front := Submission.Piccirillo.leeRankCancelFront n (v ++ u) g
      (valid_exterior ha) hg.1 hg.2 dual k
    simpa only [List.append_nil] using rank_in_context n u v [g, -g] [] dual k front
  | commute n u v g h far =>
    exact rank_commute n u v g h far dual k
  | braid n u v i =>
    have hi := ha.2 (i : ℤ) (by simp)
    have hj := ha.2 ((i : ℤ) + 1) (by simp)
    apply rank_in_context n u v _ _ dual k
    exact Submission.Piccirillo.leeRankPositiveTripleFront n (v ++ u) i
      (valid_exterior ha) hi.1 hj.2 dual k
  | cyclic n u v =>
    exact rank_cyclic n u v dual k
  | stabilize n w g last =>
    change n = n + 1 at hs
    omega
