import Submission.P2M.Sol_e6c9943ebb74441abc7a50755bd5d73e
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Data.Fin.VecNotation

open Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.meromorphic_pair_exists_analytic_homogeneous_lift (f g : ℂ → ℂ) (a : ℂ)
    (hf : MeromorphicAt f a) (hg : MeromorphicAt g a) :
    ∃ v : ℂ → Fin 3 → ℂ, AnalyticAt ℂ v a ∧ v a ≠ 0 ∧
      (∀ᶠ z in 𝓝 a, v z ≠ 0) ∧
      ∀ᶠ z in 𝓝[≠] a,
        v z 2 ≠ 0 ∧ f z = v z 0 / v z 2 ∧ g z = v z 1 / v z 2 := by
  first
    | (revert f g a hf hg; exact @_root_.P2M_Sol_e6c9943ebb74441abc7a50755bd5d73e.solution)
    | (revert f g a hf hg; exact no_implicit_lambda% _root_.P2M_Sol_e6c9943ebb74441abc7a50755bd5d73e.solution)
    | (revert f g a hf hg; exact _root_.P2M_Sol_e6c9943ebb74441abc7a50755bd5d73e.solution)
    | (apply _root_.P2M_Sol_e6c9943ebb74441abc7a50755bd5d73e.solution <;> assumption)
    | exact _root_.P2M_Sol_e6c9943ebb74441abc7a50755bd5d73e.solution
    | (intros; apply _root_.P2M_Sol_e6c9943ebb74441abc7a50755bd5d73e.solution <;> assumption)
