import Mathlib
import ChallengeDeps

open Function Set
open LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__smoothAmbientOfRepresentatives

/-- Follow one family by the inverse of the other at the same time. -/
def compareFamilies (J K : TopAmbientIsotopy) : TopAmbientIsotopy where
  H t x := K.Hinv t (J.H t x)
  Hinv t x := J.Hinv t (K.H t x)
  continuous := K.continuous_inv.comp (continuous_fst.prodMk J.continuous)
  continuous_inv := J.continuous_inv.comp (continuous_fst.prodMk K.continuous)
  inv_left t x := by rw [K.inv_right, J.inv_left]
  inv_right t x := by rw [J.inv_right, K.inv_left]
  start := by
    funext x
    simpa [J.start, K.start] using K.inv_left 0 x

/-- Two representatives of a common image are topologically ambient isotopic. -/
theorem topAmbientOfRepresentatives {P : PLKnot} {J K : Knot}
    (hJ : P.HasSmoothRepresentative J) (hK : P.HasSmoothRepresentative K) :
    LeanEval.KnotTheory.Set.UnorientedTopAmbIsotopic (range J.curve) (range K.curve) := by
  obtain ⟨F, hF⟩ := hJ
  obtain ⟨G, hG⟩ := hK
  refine ⟨compareFamilies F G, ?_⟩
  change (fun x => G.Hinv 1 (F.H 1 x)) '' range J.curve = range K.curve
  rw [← image_image (G.Hinv 1) (F.H 1), hF, ← hG, image_image]
  simp [G.inv_left]

end Submission.Obl.Piccirillo__smoothAmbientOfRepresentatives
