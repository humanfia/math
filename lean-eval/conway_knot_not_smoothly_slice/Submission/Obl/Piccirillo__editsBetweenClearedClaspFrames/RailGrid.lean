import Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.MarkedGridEdits
import Submission.Lib.AnnularClaspData.Stage

namespace Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames

open Submission.Lib.KirbyBands Submission.Lib.KirbyMovieChecks Submission.Lib.ConwayKirbyCompact
open Submission.Lib.AnnularClaspData Submission.Lib.AnnularClaspData.Hopf

def railTest (i : ℕ) : Bool :=
  MarkedGridEdits.check (edges red ++ edges (green i)) (blue i) (extendBlue i) &&
    decide (endpoint (blue i) (extendBlue i) = blue (i+1)) &&
  MarkedGridEdits.check (edges red ++ edges (blue (i+1))) (green i) (contractGreen i) &&
    decide (endpoint (green i) (contractGreen i) = green (i+1))

theorem rail_paths {i : ℕ} (hv : (frame i).Valid) (h : railTest i = true) :
    Path (frame i) (frame (i+1)) ∧ Path (frame (i+1)) (frame i) := by
  simp only [railTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨b, be⟩, g⟩, ge⟩ := h
  have bm := be ▸ MarkedGridEdits.section_of_test b
  have gm := ge ▸ MarkedGridEdits.section_of_test g
  obtain ⟨bf,bb⟩ := blue_paths hv bm
  obtain ⟨gf,gb⟩ := green_paths (marked_blue_movie hv bm).1 gm
  exact ⟨bf.trans gf, gb.trans bb⟩

end Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
