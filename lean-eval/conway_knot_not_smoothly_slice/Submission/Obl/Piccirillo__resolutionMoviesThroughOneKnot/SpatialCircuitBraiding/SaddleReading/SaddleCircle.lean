-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleReading/SaddleCircle.lean.
-- Adapted from o004/x0003 ce9c957, Submission/Obl/Piccirillo__rankOneOfSliceBraid/SaddleReading/SaddleCircle.lean.
-- From this LOT tree, o011/x0019, SaddleCircle.lean at ae59e0d (x0085).
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleClock
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddlePageMovie

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleSites

open Function Set Submission.Lib.DiskMeridians Submission.Lib.BraidBands
open Submission.Lib.RibbonPresentation Submission.Lib.ClosedBraidTrace Submission.Lib.RibbonBoundary
open scoped unitInterval
noncomputable section

/-- One physical saddle in a pair of actual closed braids. The input uses
their full periodic configurations, any forward angular window on the circle,
and the unordered complement of the two local sheets. -/
theorem periodic_saddle_movie {m : ℕ} (F G : C(ℝ,Conf (m+2)))
    (pf : Periodic F 1) (pg : Periodic G 1) {a b : ℝ} (loc : Path a b) (outside : Path b (a+1))
    (agree : ∀ t, F (outside t) = G (outside t)) (reverse : Bool)
    (D : FiberChart) (E : I → Set ℂ) (gap : ∀ t, ∀ z ∈ E t, 1 < ‖z‖)
    (sm : ∀ t : I, D.move 1 t '' ((F (loc t)).val : Set ℂ) = insert 1 (insert (-1) (E t)))
    (sw : ∀ t : I, D.move 1 t '' ((G (loc t)).val : Set ℂ) =
        insert (phaseAt reverse t).val (insert (-(phaseAt reverse t).val) (E t)))
    (hf : ∀ u, ∀ z ∈ ((F u).val : Set ℂ), ‖z‖ < 1)
    (hg : ∀ u, ∀ z ∈ ((G u).val : Set ℂ), ‖z‖ < 1) :
    ∃ (w : List ℤ) (B : Band), WordValid (m+2) w ∧ B.Valid (m+2) ∧
      Movie ⟨m+2,w⟩ ⟨m+2,B.word++w⟩ 1 ∧
      LinkIsotopic (component (periodicLoop F pf)) (Submission.Lib.OrientedBraidClosure.component ⟨m+2,w⟩) ∧
      LinkIsotopic (component (periodicLoop G pg)) (Submission.Lib.OrientedBraidClosure.component ⟨m+2,B.word++w⟩) := by
  have ha : F a = G a := by simpa only [Path.target,pf a,pg a] using agree 1
  have hb : F b = G b := by simpa only [Path.source] using agree 0
  let p₀ := loc.map F.continuous
  let p₁ := (loc.map G.continuous).cast ha hb
  let r := (outside.map F.continuous).cast rfl (pf a).symm
  let c := loc.trans outside
  have eval₀ (t : I) : (p₀.trans r) t = F (c t) := by
    dsimp only [c]
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs <;> rfl
  have eval₁ (t : I) : (p₁.trans r) t = G (c t) := by
    dsimp only [c]
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs
    · rfl
    · exact agree _
  have in₀ : InDisk (p₀.trans r) := fun t z h => hf _ z (eval₀ t ▸ h)
  have in₁ : InDisk (p₁.trans r) := fun t z h => hg _ z (eval₁ t ▸ h)
  obtain ⟨w,B,hw,hB,mov,l₀,l₁⟩ := page_set_movie p₀ p₁ r (standardTail _) reverse D E gap sm sw in₀ in₁
  exact ⟨w,B,hw,hB,mov,(physical_clock F pf c _ eval₀ (fun t => hf t) in₀).trans l₀,
    (physical_clock G pg c _ eval₁ (fun t => hg t) in₁).trans l₁⟩

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleSites
