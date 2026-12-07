import Submission.P2M.Sol_77aed74465e142109392fac24cfe7f65
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Meromorphic.Order

open Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.meromorphicAt_quadratic_pullback_square_root (f : ℂ → ℂ) (a : ℂ) (m : ℤ)
    (hf : MeromorphicAt f a) (hm : meromorphicOrderAt f a = (m : WithTop ℤ)) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      (∀ z, u (-z) = u z) ∧
      MeromorphicAt (fun z => z ^ m * u z) 0 ∧
      meromorphicOrderAt (fun z => z ^ m * u z) 0 = (m : WithTop ℤ) ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), (z ^ m * u z) ^ 2 = f (a + z ^ 2) := by
  first
    | (revert f a m hf hm; exact @_root_.P2M_Sol_77aed74465e142109392fac24cfe7f65.solution)
    | (revert f a m hf hm; exact no_implicit_lambda% _root_.P2M_Sol_77aed74465e142109392fac24cfe7f65.solution)
    | (revert f a m hf hm; exact _root_.P2M_Sol_77aed74465e142109392fac24cfe7f65.solution)
    | (apply _root_.P2M_Sol_77aed74465e142109392fac24cfe7f65.solution <;> assumption)
    | exact _root_.P2M_Sol_77aed74465e142109392fac24cfe7f65.solution
    | (intros; apply _root_.P2M_Sol_77aed74465e142109392fac24cfe7f65.solution <;> assumption)
