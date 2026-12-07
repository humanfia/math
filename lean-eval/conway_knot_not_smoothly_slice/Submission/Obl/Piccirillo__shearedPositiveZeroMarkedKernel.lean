import Mathlib
import ChallengeDeps
import Submission.Lib.LeeMovieRank
import Submission.Lib.LeeResolutionBlock
import Submission.Lib.RibbonPresentation
import Submission.Obl.Piccirillo__shearedPositiveZeroMarkedKernel.Ranks
import Submission.Obl.Piccirillo__shearedPositiveZeroMarkedKernel.Kernel
set_option linter.unusedVariables false

/-! The upper region with a raised positive crossing is exact in bidegree
(0,1). On the complementary resolutions the sole basis element in that
bidegree is the vertical all-unit enhancement. -/

open Submission.Obl.Piccirillo__shearedDoubleZeroExact
open Submission.Obl.Piccirillo__shearedPositiveZeroMarkedKernel

theorem Submission.Piccirillo.shearedPositiveZeroMarkedKernel : ∀ (d : Submission.Lib.RibbonPresentation.Diagram) (i j : Submission.Lib.LeeMovieRank.Crossing d), d = Submission.Lib.RibbonPresentation.Diagram.mk 9 [-6, -7, -8, 5, 4, 3, -2, -3, -4, 3, 2, -1, -2, -3, 2, 1, 2, 7, 6, 5, 4, 7, 6, 5, 4, -3, -4, -5, -6, -7, 6, 5, 4, 3, -2, -3, -4, -5, -6, 5, 4, -1, 8, 7, -6, -7, -8, 7, 6, -2, 3, -4, -5, -6, -7, -4, -5, -6, -3, -4, -5, -5] → i.val = 51 → j.val = 58 → (fun (H P : Set (Submission.Lib.LeeMovieRank.Resolution d)) => (fun L : Set (Submission.Lib.LeeMovieRank.Resolution d) => ∀ u : Submission.Lib.LeeResolutionBlock.Basis d L 0 1, u.val = ⟨Submission.Lib.LeeMovieRank.oriented d, fun _ => false⟩ → ∀ v : Submission.Lib.LeeResolutionBlock.Basis d L 0 1 → ℚ, Submission.Lib.LeeResolutionBlock.differential d L 0 1 v = 0 → v u = 0 → ∃ t : Submission.Lib.LeeResolutionBlock.Basis d L (-1) 1 → ℚ, Submission.Lib.LeeResolutionBlock.differential d L (-1) 1 t = v) (H ∩ P)) {s | ¬ (s i = false ∧ s j = false)} ({s | ∀ k : Submission.Lib.LeeMovieRank.Crossing d, k.val ∈ ([3, 4, 5, 14, 15, 50] : List ℕ) → s k = false}) := by
  intro d i j hd hi hj
  subst d
  have ei : i = crossing 51 := Fin.ext hi
  have ej : j = crossing 58 := Fin.ext hj
  subst i
  subst j
  exact fill upper_enough
