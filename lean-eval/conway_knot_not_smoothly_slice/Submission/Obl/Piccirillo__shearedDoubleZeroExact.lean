import Mathlib
import ChallengeDeps
import Submission.Lib.LeeMovieRank
import Submission.Lib.RibbonPresentation
import Submission.Obl.Piccirillo__shearedDoubleZeroExact.Complete
import Submission.Obl.Piccirillo__shearedDoubleZeroExact.Exact
set_option linter.unusedVariables false

/-! Exactness in bidegree (0,1) of the face in which crossings 51 and 58
are both zero. The resolution tree supplies the two complementary rank
bounds, and the square-zero identity identifies the kernel with the image. -/

open Submission.Obl.Piccirillo__shearedDoubleZeroExact in
theorem Submission.Piccirillo.shearedDoubleZeroExact : ∀ (d : Submission.Lib.RibbonPresentation.Diagram) (i j : Submission.Lib.LeeMovieRank.Crossing d), d = Submission.Lib.RibbonPresentation.Diagram.mk 9 [-6, -7, -8, 5, 4, 3, -2, -3, -4, 3, 2, -1, -2, -3, 2, 1, 2, 7, 6, 5, 4, 7, 6, 5, 4, -3, -4, -5, -6, -7, 6, 5, 4, 3, -2, -3, -4, -5, -6, 5, 4, -1, 8, 7, -6, -7, -8, 7, 6, -2, 3, -4, -5, -6, -7, -4, -5, -6, -3, -4, -5, -5] → i.val = 51 → j.val = 58 → (fun B : ℤ → Set (Submission.Lib.LeeMovieRank.Enhancement d) => ∀ x : B 0 → ℚ, (fun z : B 1 => ∑ a ∈ @Finset.univ (B 0) (Fintype.ofFinite _), Submission.Lib.LeeMovieRank.coefficient a.val z.val * x a) = 0 → ∃ y : B (-1) → ℚ, (fun z : B 0 => ∑ a ∈ @Finset.univ (B (-1)) (Fintype.ofFinite _), Submission.Lib.LeeMovieRank.coefficient a.val z.val * y a) = x) (fun h => {a | (a.1 i = false ∧ a.1 j = false) ∧ Submission.Lib.LeeMovieRank.homDegree a = h ∧ Submission.Lib.LeeMovieRank.quantumDegree a = 1}) := by
  intro d i j hd hi hj
  subst d
  have ei : i = crossing 51 := Fin.ext hi
  have ej : j = crossing 58 := Fin.ext hj
  subst i; subst j
  let P (a : Submission.Lib.BraidLee.Enhancement braid) :=
    a.1 (crossing 51) = false ∧ a.1 (crossing 58) = false
  have part : startFace.Mem = P := by
    funext a
    apply propext
    simp [startFace, Face.Mem, Face.Fits, Face.Pinned,P]
  have clean : startFace.Clean := ⟨by simp [startFace],by simp [startFace]⟩
  have enough := start_good clean
  rw [part] at enough
  have sq := zeroFaceSquare (b := braid) (crossing 51) (crossing 58) P (fun _ => Iff.rfl)
  intro x hx
  exact GradedMatrix.exact_of_enough enough sq x hx
