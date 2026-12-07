import Mathlib
import ChallengeDeps
import Submission.Lib.ArtinMarkov
import Submission.Lib.OrientedPolygonMoves
import Submission.Lib.RibbonPresentation
import Submission.Lib.RectangularDiagrams
import Submission.Obl.Piccirillo__markovChainOfOrientedTriangleMoves.Exchange
import Submission.Obl.Piccirillo__gridReadingRealizesWord
import Submission.Obl.Piccirillo__rectangularLinkOfGridReading
import Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
import Submission.Obl.Piccirillo__braidReadingOfGridMove

open Relation Submission.Piccirillo
open Submission.Lib.ArtinMarkov Submission.Lib.OrientedPolygonMoves
open Submission.Lib.RectangularDiagrams

namespace Submission.Obl.Piccirillo__markovChainOfOrientedTriangleMoves

private theorem braidMove_markov {a b : BraidAtIndex} (h : BraidMove a b) :
    EqvGen MarkovStep a b := by
  cases h with
  | markov step => exact .rel _ _ step
  | exchange n p q => exact markov_exchange n p q

theorem markov_of_grid_chain {G H : Grid} (h : EqvGen Move G H) :
    EqvGen MarkovStep G.value H.value := by
  induction h with
  | rel G H step =>
    exact EqvGen.eqvGen_le (r := BraidMove) (r' := EqvGen MarkovStep)
      (fun _ _ => braidMove_markov) _ _ (braidReadingOfGridMove G H step)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private theorem moves_to_grid (G : Grid) (L : Set LeanEval.KnotTheory.PLKnot)
    (link : IsLink L) (rep : Represents G.diagram L) : EqvGen Step L G.link := by
  obtain ⟨gridLink, g, pl, carries⟩ := rectangularLinkOfGridReading G L link rep
  exact triangleMovesOfFinitePLLinkMap L G.link g link gridLink pl carries

end Submission.Obl.Piccirillo__markovChainOfOrientedTriangleMoves

open Submission.Obl.Piccirillo__markovChainOfOrientedTriangleMoves

/-- Read the polygonal equivalence through rectangular diagrams and eliminate
the exchanges in the resulting braid chain. -/
theorem Submission.Piccirillo.markovChainOfOrientedTriangleMoves : ∀ (a z : Submission.Lib.RibbonPresentation.Diagram) (ha : Submission.Lib.RibbonPresentation.Diagram.Valid a) (hz : Submission.Lib.RibbonPresentation.Diagram.Valid z) (L M : Set LeanEval.KnotTheory.PLKnot), (a.word ≠ [] ∨ z.word ≠ []) → Submission.Lib.OrientedPolygonMoves.IsLink L → Submission.Lib.OrientedPolygonMoves.IsLink M → Submission.Lib.OrientedPolygonMoves.Represents a L → Submission.Lib.OrientedPolygonMoves.Represents z M → Relation.EqvGen Submission.Lib.OrientedPolygonMoves.Step L M → Relation.EqvGen Submission.Lib.ArtinMarkov.MarkovStep (Submission.Lib.ArtinMarkov.toBraid a ha) (Submission.Lib.ArtinMarkov.toBraid z hz) := by
  intro a z ha hz L M _ hL hM repL repM chain
  obtain ⟨G, rfl⟩ := gridReadingRealizesWord a ha
  obtain ⟨H, rfl⟩ := gridReadingRealizesWord z hz
  have fromGrid := EqvGen.symm _ _ (moves_to_grid G L hL repL)
  have toGrid := moves_to_grid H M hM repM
  have gridChain := gridMovesOfPolygonMoves G H (.trans _ _ _ fromGrid (.trans _ _ _ chain toGrid))
  exact markov_of_grid_chain gridChain
