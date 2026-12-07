import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RecoveredDiskMotion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PhysicalDiskCharts
import Submission.Obl.Piccirillo__traceOfKirbyReductions.ImmersedCurves

open Set Function Metric LeanEval.KnotTheory
open Submission.Lib.KnotMotion Submission.Lib.PolygonalMoves
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open scoped Topology ContDiff

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section

/-- An arbitrarily localized rounding of a simple polygon transfers every
locally smooth neat spanning disk with a compatible smooth boundary motion
to a finite simplicial disk spanning the identical polygon. -/
theorem polygon_neat_disk_in_open (P : PLKnot) (simple : P.IsSimple) {W : Set R3}
    (ow : IsOpen W) (pw : P.image ⊆ W) :
    ∃ (J : Knot) (H : TopAmbientIsotopy) (K : Set R3), IsCompact K ∧ K ⊆ W ∧ EqOn (H.H 1) id Kᶜ ∧
      (∀ s, H.H 1 (parameter P s) = J.curve s) ∧ P.HasSmoothRepresentative J ∧
      ∀ (d : ↥(closedBall (0:ℂ) 1) → R3) (ρ : R3 → ℝ), Continuous d → Injective d →
        ContDiff ℝ ∞ ρ → (∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) → (∀ z, ρ (d z) = 0 ↔ ‖z.val‖ = 1) →
        NeatDiskCharts d ρ → range d ⊆ W → ∀ M : unitInterval → Knot,
          Continuous (fun u : unitInterval × ℝ => (M u.1).curve u.2) →
          Continuous (fun u : unitInterval × ℝ => deriv (M u.1).curve u.2) →
          range (M 0).curve = d '' {z | ‖z.val‖ = 1} → range (M 1).curve = range J.curve →
          (∀ t s, (M t).curve s ∈ W) → TriangulatedDiskIn P W := by
  obtain ⟨K,ck,kw,b,hb,round⟩ := compactly_supported_rounding P simple ow pw
  let φ : ContDiffBump (0:ℝ) := ⟨b/4,b/2,by positivity,by linarith⟩
  obtain ⟨J,H,j,off,move,_,rep,cf,slices,inside,a,ha,secants⟩ := round φ (half_lt_self hb)
  refine ⟨J,H,K,ck,kw,off,move,rep,fun d ρ cd inj sρ regular edge charts disk M c der rim last swept => ?_⟩
  exact triangulated_disk_of_rim_motion P (ProjectedFamily.of_secants cf slices ha secants)
    (roundingPath_zero ..) M c der (last.trans (congrArg range ((roundingPath_one ..).trans j.symm)).symm)
    (Submission.Obl.Piccirillo__traceOfKirbyReductions.regular_parameter_of_knot (M 0))
    cd inj sρ regular edge charts rim ow disk (fun t s => kw (interior_subset (inside t s))) swept

/-- The unrestricted disk transfer takes the smooth-motion relation
satisfied by the recovered longitude, with arbitrary boundary clocks. -/
theorem polygon_neat_disk_of_smooth_motion (P : PLKnot) (simple : P.IsSimple) :
    ∃ J : Knot, P.HasSmoothRepresentative J ∧
      ∀ (d : ↥(closedBall (0:ℂ) 1) → R3) (ρ : R3 → ℝ), Continuous d → Injective d →
        ContDiff ℝ ∞ ρ → (∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) → (∀ z, ρ (d z) = 0 ↔ ‖z.val‖ = 1) →
        NeatDiskCharts d ρ → SmoothMotion (d '' {z | ‖z.val‖ = 1}) (range J.curve) →
          TriangulatedDiskIn P univ := by
  obtain ⟨J,_,_,_,_,_,_,rep,h⟩ := polygon_neat_disk_in_open P simple isOpen_univ (subset_univ _)
  refine ⟨J,rep,fun d ρ cd inj sρ regular edge charts motion => ?_⟩
  obtain ⟨M,c,der,rim,last⟩ := motion
  exact h d ρ cd inj sρ regular edge charts (subset_univ _) M c der rim last (fun _ _ => trivial)

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
