import Mathlib
import ChallengeDeps
import Submission.Lib.PolygonalMoves
import Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL.Transport
set_option linter.unusedVariables false

/-!
# `Submission.Piccirillo.mapTriangleMoveThroughFinitePL`

A collinear expansion preserves the image. For a noncollinear expansion,
subdivide its disk into triangles on which the homeomorphism is affine and
sweep each triangle while retaining a simple polygonal complementary arc.
-/

open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

theorem Submission.Piccirillo.mapTriangleMoveThroughFinitePL : ∀ (f : LeanEval.KnotTheory.R3 ≃ₜ LeanEval.KnotTheory.R3), Submission.Lib.PolygonalMoves.FinitePL f → ∀ A B : Set LeanEval.KnotTheory.R3, Submission.Lib.PolygonalMoves.TriangleMove A B → Relation.EqvGen Submission.Lib.PolygonalMoves.TriangleMove (f '' A) (f '' B) := by
  intro f hf S T h
  rcases move_data h with rfl | ⟨a,b,c,C,hi,hC,hclear,rfl,rfl⟩
  · exact .refl _
  · exact sweep_finitePL f hf hi C hC hclear
