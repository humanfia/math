import Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.RailGrid
import Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.LocalExchange

namespace Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames

open Submission.Lib Submission.Lib.KirbyBands Submission.Lib.KirbySplice
open Submission.Lib.AnnularClaspData Submission.Lib.AnnularClaspData.Hopf Submission.Lib.KirbyPictures
open Submission.Obl.Piccirillo__pantsOfLongitudeSplice (balancedCone_swap detour_balanced_stationary)

private theorem final_valid {d e : Diagram} (hd : d.Valid) (path : AnnularClaspData.Path d e) :
    e.Valid := by
  cases path with
  | refl => exact hd
  | tail _ step => exact step.2

/-- Compose checked reversible edits in chronological order. -/
private theorem accumulate (f : ℕ → Diagram) (initial : (f 0).Valid) (n : ℕ)
    (step : ∀ j < n, (f j).Valid →
      AnnularClaspData.Path (f j) (f (j+1)) ∧ AnnularClaspData.Path (f (j+1)) (f j)) :
    (f n).Valid ∧ AnnularClaspData.Path (f 0) (f n) ∧ AnnularClaspData.Path (f n) (f 0) := by
  induction n with
  | zero => exact ⟨initial,.refl,.refl⟩
  | succ n ih =>
    obtain ⟨hv, fwd, back⟩ := ih (fun j hj => step j (Nat.lt_succ_of_lt hj))
    obtain ⟨next, prev⟩ := step n n.lt_succ_self hv
    exact ⟨final_valid hv next, fwd.trans next, prev.trans back⟩

private def blueFrame (d : Clearing) (n : ℕ) : Diagram := ⟨red,d.survivor n,d.fixed⟩
private def greenFrame (d : Clearing) (n : ℕ) : Diagram := ⟨red,d.fixed,d.survivor n⟩

/-- Carry validity and a linking witness from a stage to its successor. -/
private theorem check_chain (d : Clearing) (n : ℕ) (v0 : (blueFrame d 0).Valid)
    (b0 : BalancedCone (d.survivor 0) d.fixed) (stages : ∀ j < n, LocalStage d j) :
    (blueFrame d n).Valid ∧ BalancedCone (d.survivor n) d.fixed ∧
      ∀ j < n, CheckedExchange d (d.cut j (d.survivor j)) (d.survivor j) := by
  induction n with
  | zero => exact ⟨v0,b0,by omega⟩
  | succ n ih =>
    obtain ⟨hv,link,old⟩ := ih (fun j hj => stages j (Nat.lt_succ_of_lt hj))
    have ex := (stages n n.lt_succ_self).sound hv link
    have next := balancedCone_swap (detour_balanced_stationary ex.valid ex.forward)
    refine ⟨ex.valid,next,?_⟩
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with prev | rfl
    · exact old j prev
    · exact ex

private theorem blue_step (d : Clearing) (j : ℕ) (exchange : CheckedExchange d (d.cut j (d.survivor j)) (d.survivor j))
    (hv : (blueFrame d j).Valid) :
    AnnularClaspData.Path (blueFrame d j) (blueFrame d (j+1)) ∧
      AnnularClaspData.Path (blueFrame d (j+1)) (blueFrame d j) := by
  obtain ⟨out, back⟩ := blue_paths hv exchange.bend
  exact ⟨out.tail ⟨.exchangeBlue exchange.forward, exchange.valid⟩,
    back.head ⟨.exchangeBlue exchange.backward, final_valid hv out⟩⟩

private theorem green_step (d : Clearing) (j : ℕ) (exchange : CheckedExchange d (d.cut j (d.survivor j)) (d.survivor j))
    (hv : (greenFrame d j).Valid) :
    AnnularClaspData.Path (greenFrame d j) (greenFrame d (j+1)) ∧
      AnnularClaspData.Path (greenFrame d (j+1)) (greenFrame d j) := by
  obtain ⟨out, back⟩ := green_paths hv exchange.bend
  exact ⟨out.tail ⟨.exchangeGreen exchange.forward, swap_valid exchange.valid⟩,
    back.head ⟨.exchangeGreen exchange.backward, final_valid hv out⟩⟩

theorem assembleWithLocalChecks (v0 : (frame 0).Valid) (rail : ∀ i < 33, railTest i = true)
    (bc : (blueFrame onConwaySide 0).Valid → BalancedCone (onConwaySide.survivor 0) onConwaySide.fixed)
    (bt : (blueFrame onTwistedSide 0).Valid → BalancedCone (onTwistedSide.survivor 0) onTwistedSide.fixed)
    (blue : ∀ j < 9, LocalStage onConwaySide j) (green : ∀ j < 9, LocalStage onTwistedSide j) :
    (blueFrame onConwaySide 9).Valid ∧
      AnnularClaspData.Path (blueFrame onConwaySide 9) (greenFrame onTwistedSide 9) := by
  obtain ⟨v33, _, railBack⟩ := accumulate frame v0 33
    (fun i hi hv => rail_paths hv (rail i hi))
  have crows := (check_chain onConwaySide 9 v33 (bc v33) blue).2.2
  have trows := (check_chain onTwistedSide 9 (swap_valid v0) (bt (swap_valid v0)) green).2.2
  obtain ⟨vC, _, to33⟩ := accumulate (blueFrame onConwaySide) v33 9
    (fun j hj => blue_step _ j (crows j hj))
  obtain ⟨_, from0, _⟩ := accumulate (greenFrame onTwistedSide) v0 9
    (fun j hj => green_step _ j (trows j hj))
  exact ⟨vC, to33.trans (railBack.trans from0)⟩

end Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
