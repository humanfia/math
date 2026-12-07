import Mathlib
import ChallengeDeps
import Submission.Lib.BraidBands
import Submission.Lib.BraidedSurface
import Submission.Lib.DiskMeridians
import Submission.Lib.OrientedBraidClosure
import Submission.Lib.RibbonBoundary
import Submission.Lib.RibbonPresentation
import Submission.Lib.RibbonSurface
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.PolygonPages
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.EmptyRectangle
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.PolygonCircuits
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.PageTransport
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.RimStrands

open Submission.Lib.BraidedSurface Submission.Lib.ClosedBraidTrace
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass

theorem Submission.Piccirillo.polygonalClosureOfBoundaryClass : ∀ (d n : ℕ) (P : Submission.Lib.BraidedSurface.Projection d n) (q : Submission.Lib.RibbonSurface.Plane → ℂ), 0 < n → Submission.Lib.BraidedSurface.FiberEmbedding P q → ∀ (A : Submission.Lib.DiskMeridians.PositiveLoops n) (w : List ℤ), Submission.Lib.BraidBands.WordValid n w → Submission.Lib.DiskMeridians.BoundaryClass P q (Submission.Lib.DiskMeridians.PositiveLoops.wordClass A w) → Submission.Lib.RibbonBoundary.LinkIsotopic (Submission.Lib.RibbonBoundary.rims d (Submission.Lib.BraidedSurface.torusMap (Submission.Lib.BraidedSurface.Projection.base P) q) false) (Submission.Lib.OrientedBraidClosure.component (Submission.Lib.RibbonPresentation.Diagram.mk n w)) := by
  intro d n P q hn hq A w hw hb
  obtain ⟨K, tail, p, hp, boundaryClass⟩ := hb
  have disk : InDisk p := by
    intro t z hz
    obtain ⟨x, hx, rfl⟩ := hp t ▸ hz
    exact hq.2.1 x hx.1
  obtain ⟨c, L, access, r, hc, hr, pages, wordClass⟩ :=
    exists_polygon_pages A w hw
  apply (linkIsotopic_rim_strands hq hp).trans
  apply (linkIsotopic_of_marked_loops tail access disk hr (boundaryClass.symm.trans wordClass)).trans
  by_cases h : w = []
  · subst w
    exact empty_oriented_circuits hc pages
  · exact nonempty_oriented_circuits w hn hw h hc hr pages
