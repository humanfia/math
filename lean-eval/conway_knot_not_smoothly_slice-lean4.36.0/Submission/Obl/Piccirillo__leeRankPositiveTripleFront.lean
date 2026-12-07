import Mathlib
import ChallengeDeps
import Submission.Lib.LeeMovieRank
import Submission.Lib.RibbonPresentation
import Submission.Obl.Piccirillo__leeRankPositiveTripleFront.Reduction
import Submission.Obl.Piccirillo__leeTriplePivotCoefficients
import Submission.Obl.Piccirillo__leeTripleRetainedSaddles

open Submission.Lib.LeeTriple
open Submission.Obl.Piccirillo__leeRankPositiveTripleFront

set_option linter.unusedVariables false

/-!
# `Submission.Piccirillo.leeRankPositiveTripleFront`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Piccirillo__leeRankPositiveTripleFront`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Piccirillo__leeRankPositiveTripleFront/`
belong to this obligation.
-/

theorem Submission.Piccirillo.leeRankPositiveTripleFront : ∀ (n : ℕ) (w : List ℤ) (i : ℕ), Submission.Lib.RibbonPresentation.Diagram.Valid ⟨n, w⟩ → 0 < i → i + 1 < n → ∀ (dual : Bool) (k : ℤ), Submission.Lib.LeeMovieRank.rank ⟨n, (i : ℤ) :: ((i : ℤ) + 1) :: (i : ℤ) :: w⟩ dual k = Submission.Lib.LeeMovieRank.rank ⟨n, ((i : ℤ) + 1) :: (i : ℤ) :: ((i : ℤ) + 1) :: w⟩ dual k := by
  intro n w i hw hi hn dual k
  let b : Front := ⟨n, w, ⟨i, by omega⟩, ⟨i + 1, hn⟩⟩
  have hb : b.Valid := ⟨hw, hi, by dsimp [b]; omega, Or.inl rfl⟩
  have hs : b.swap.Valid := ⟨hw, hb.2.2.1, hi, Or.inr rfl⟩
  obtain ⟨p⟩ := Submission.Piccirillo.leeTriplePivotCoefficients b hb
  obtain ⟨q⟩ := Submission.Piccirillo.leeTriplePivotCoefficients b.swap hs
  obtain ⟨e⟩ := Submission.Piccirillo.leeTripleRetainedSaddles b hb
  simpa [b, Front.diagram, Front.swap] using rank_eq_of_triple_data hb p q e dual k
