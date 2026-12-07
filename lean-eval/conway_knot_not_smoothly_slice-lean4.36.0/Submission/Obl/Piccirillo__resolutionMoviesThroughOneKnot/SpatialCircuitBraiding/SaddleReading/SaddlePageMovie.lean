-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleReading/SaddlePageMovie.lean.
-- Adapted from o004/x0003 ce9c957, Submission/Obl/Piccirillo__rankOneOfSliceBraid/SaddleReading/SaddlePageMovie.lean.
-- From this LOT tree, o011/x0019, SaddlePageMovie.lean at ae59e0d (x0085).
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleTransfer
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.UnlabeledSites

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleSites

open Function Set Submission.Lib.DiskMeridians Submission.Lib.BraidBands
open Submission.Lib.RibbonPresentation Submission.Lib.ClosedBraidTrace Submission.Lib.RibbonBoundary
open Submission.Obl.Piccirillo__halfTwistOfBranchMeridian
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass (mapConfigurations)
open scoped unitInterval
noncomputable section

def phaseAt (reverse : Bool) (t : I) : ExchangePhase :=
  if reverse then parabolicPhase (σ t) else parabolicPhase t

/-- Supply the exact point sets and a common coordinate chart on the local
interval. No labeling of the external strands is required. -/
theorem page_set_movie {m : ℕ} {a b : Conf (m+2)} (p₀ p₁ : Path a b)
    (r : Path b a) (tail : Path (standardConf _) a) (reverse : Bool)
    (D : FiberChart) (E : I → Set ℂ) (gap : ∀ t, ∀ z ∈ E t, 1 < ‖z‖)
    (sm : ∀ t : I, D.move 1 t '' ((p₀ t).val : Set ℂ) = insert 1 (insert (-1) (E t)))
    (sw : ∀ t : I, D.move 1 t '' ((p₁ t).val : Set ℂ) =
        insert (phaseAt reverse t).val (insert (-(phaseAt reverse t).val) (E t)))
    (h₀ : InDisk (p₀.trans r)) (h₁ : InDisk (p₁.trans r)) :
    ∃ (w : List ℤ) (B : Band), WordValid (m+2) w ∧ B.Valid (m+2) ∧
      Movie ⟨m+2,w⟩ ⟨m+2,B.word++w⟩ 1 ∧
      LinkIsotopic (component (p₀.trans r)) (Submission.Lib.OrientedBraidClosure.component ⟨m+2,w⟩) ∧
      LinkIsotopic (component (p₁.trans r)) (Submission.Lib.OrientedBraidClosure.component ⟨m+2,B.word++w⟩) := by
  let K := mapConfigurations p₀.toContinuousMap (D.move 1)
    (D.cont.comp (((continuous_const (y := (1:I))).prodMk continuous_fst).prodMk continuous_snd))
    (D.inj 1)
  obtain ⟨x,y,s,points⟩ := site_of_page_sets K E sm gap
  apply chart_movie p₀ p₁ r tail s reverse D _ _ h₀ h₁
  · intro t
    exact (sm t).trans (points t phaseOne).symm
  · intro t
    cases reverse <;> exact (sw t).trans (points t _).symm

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleSites
