import Mathlib
import ChallengeDeps
import Submission.Lib.KirbyBands
import Submission.Lib.KirbyPictures
import Submission.Obl.Piccirillo__zeroLinkOfBalancedCone.Piercing

/-! The punctures of the cone faces represent signed multiples of the same
oriented meridian class. Their total vanishes in the quotient by complementary
triangle boundaries. -/

open Submission.Lib.KirbyBands Submission.Lib.KirbyPictures
open Submission.Obl.Piccirillo__zeroLinkOfBalancedCone

theorem Submission.Piccirillo.zeroLinkOfBalancedCone : ∀ p q : Submission.Lib.KirbyBands.Loop, Submission.Lib.KirbyPictures.BalancedCone p q → Submission.Lib.KirbyBands.ZeroLink p q := by
  intro p q h
  obtain ⟨_,hq,_,o,_,hits,total⟩ := h
  obtain ⟨G,hG⟩ := polygon_localClass hq
  apply zeroLink_of_face_sum o
  have faces := List.map_congr_left (fun e he => face_piercing_sum hq hG o e (hits e he))
  rw [faces]
  have sum := List.sum_smul (l := (edges p).map (fun e => ((edges q).map (piercing o e)).sum)) (x := G)
  rw [total,zero_smul] at sum
  simpa only [List.map_map,Function.comp_def] using sum.symm
