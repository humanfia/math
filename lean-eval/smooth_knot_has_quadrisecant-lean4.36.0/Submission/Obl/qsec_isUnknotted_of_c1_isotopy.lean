import Mathlib
import ChallengeDeps
import Submission.Seed.Quadrisecant.ChildA
set_option linter.unusedVariables false

/-!
# `Submission.qsec_isUnknotted_of_c1_isotopy`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.qsec_isUnknotted_of_c1_isotopy`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/qsec_isUnknotted_of_c1_isotopy/`
belong to this obligation.

The statement is exactly that of the seed theorem
`Submission.Seed.Quadrisecant.isUnknotted_of_c1_isotopy` (module
`Submission.Seed.Quadrisecant.ChildA`): uniform chord–arc bound and C¹ stability, analytic
(trigonometric-polynomial) approximation of `∂ₜH`, and endpoint correction.
-/

theorem Submission.qsec_isUnknotted_of_c1_isotopy : ∀ (r : ℝ → LeanEval.KnotTheory.Quadrisecant.Space) (hr : LeanEval.KnotTheory.Quadrisecant.IsSmoothKnot r) (H : ℝ → ℝ → LeanEval.KnotTheory.Quadrisecant.Space) (hH : Continuous (fun p : ℝ × ℝ => H p.1 p.2)) (hd : ∀ s : ℝ, Differentiable ℝ (fun t : ℝ => H t s)) (hdH : Continuous (fun p : ℝ × ℝ => deriv (fun t : ℝ => H t p.2) p.1)) (hs : ∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Periodic (fun t : ℝ => H t s) LeanEval.KnotTheory.Quadrisecant.period ∧ Set.InjOn (fun t : ℝ => H t s) (Set.Ico (0 : ℝ) LeanEval.KnotTheory.Quadrisecant.period) ∧ ∀ t : ℝ, deriv (fun t : ℝ => H t s) t ≠ 0) (h0 : ∀ t : ℝ, H t 0 = r t) (h1 : ∀ t : ℝ, H t 1 = LeanEval.KnotTheory.Quadrisecant.standardCircle t), LeanEval.KnotTheory.Quadrisecant.IsUnknotted r :=
  fun r hr H hH hd hdH hs h0 h1 =>
    Submission.Seed.Quadrisecant.isUnknotted_of_c1_isotopy r hr H hH hd hdH hs h0 h1
