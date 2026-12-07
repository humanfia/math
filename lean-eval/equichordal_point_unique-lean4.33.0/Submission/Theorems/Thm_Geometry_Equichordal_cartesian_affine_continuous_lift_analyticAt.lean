import Submission.P2M.Sol_9481a6b9b95a4f33b4470327de9f9fce
import Submission.Definitions.Def_Geometry_Equichordal_AffineCovering
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Complex.Basic

open Geometry.Equichordal Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_affine_continuous_lift_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (b : ℂ) (p q : E → ℂ × ℂ) (x : E)
    (hp : AnalyticAt ℂ p x) (hq : ContinuousAt q x)
    (hrel : ∀ᶠ y in 𝓝 x, CartesianAffineRelation b (p y) (q y))
    (hD : affineDiscriminant b (p x) ≠ 0) : AnalyticAt ℂ q x := by
  first
    | (revert E b p q x hp hq hrel hD; exact @_root_.P2M_Sol_9481a6b9b95a4f33b4470327de9f9fce.solution)
    | (revert E b p q x hp hq hrel hD; exact no_implicit_lambda% _root_.P2M_Sol_9481a6b9b95a4f33b4470327de9f9fce.solution)
    | (revert E b p q x hp hq hrel hD; exact _root_.P2M_Sol_9481a6b9b95a4f33b4470327de9f9fce.solution)
    | (apply _root_.P2M_Sol_9481a6b9b95a4f33b4470327de9f9fce.solution <;> assumption)
    | exact _root_.P2M_Sol_9481a6b9b95a4f33b4470327de9f9fce.solution
    | (intros; apply _root_.P2M_Sol_9481a6b9b95a4f33b4470327de9f9fce.solution <;> assumption)
