import Mathlib
import ChallengeDeps
import Submission.Lib.PolygonalMoves
import Submission.Lib.PolygonRibbon
import Submission.Obl.Piccirillo__displacePolygonByTriangleMoves.Sweep

open LeanEval.KnotTheory Submission.Lib.PolygonalMoves
open Submission.Lib.PolygonPresentations Submission.Lib.PolygonRibbon
open Submission.Obl.Piccirillo__displacePolygonByTriangleMoves

theorem Submission.Piccirillo.displacePolygonByTriangleMoves :
    ∀ (P : PLKnot) (K : Set R3), P.IsSimple → IsCompact K →
      ∃ v : R3, Disjoint ((fun x : R3 => x + v) '' P.image) K ∧
        Relation.EqvGen TriangleMove P.image ((fun x : R3 => x + v) '' P.image) := by
  intro P K hP hK
  obtain ⟨v,hv,hi⟩ := exists_injective_translation_strip P
  exact displace_of_one_translation P hv (translate_by_triangles P hP hi) K hK
