import Mathlib
import ChallengeDeps
import Submission.Lib.OrientedBraidClosure
import Submission.Lib.RibbonBoundary
import Submission.Obl.Piccirillo__roundUnusedRectangles.RoundRectangles

theorem Submission.Piccirillo.roundUnusedRectangles :
    ∀ (n m d q : ℕ), 0 < m → n ≤ q →
      ∃ G : LeanEval.KnotTheory.TopAmbientIsotopy,
        Set.EqOn (G.H 1) id {x : LeanEval.KnotTheory.R3 | x 0 ≤ (n : ℝ)} ∧
        ∀ i : Fin d, Submission.Lib.OrientedBraidClosure.Carries (G.H 1)
          (fun t : ℝ => LeanEval.KnotTheory.plCurve
            (Submission.Lib.RibbonBoundary.rectangleVertices (n+i.val+1) m)
            (t*(Submission.Lib.RibbonBoundary.rectangleVertices (n+i.val+1) m).length))
          (fun t : ℝ => LeanEval.KnotTheory.BraidClosure.mkR3 ((q+i.val+1 : ℕ):ℝ)
            (Submission.Lib.RibbonBoundary.unitCircle t).1 (Submission.Lib.RibbonBoundary.unitCircle t).2) :=
  Submission.Obl.Piccirillo__roundUnusedRectangles.round_rectangles
