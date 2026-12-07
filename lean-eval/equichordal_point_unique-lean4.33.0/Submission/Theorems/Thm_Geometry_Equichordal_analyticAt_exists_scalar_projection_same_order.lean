import Submission.P2M.Sol_a0c42b960aa643778e39333d0a19914d
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.LocallyConvex.SeparatingDual

open Topology Filter
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticAt_exists_scalar_projection_same_order {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (a : ℂ) (hf : AnalyticAt ℂ f a)
    (hnonconst : ¬ ∀ᶠ z in 𝓝 a, f z = f a) :
    ∃ L : E →L[ℂ] ℂ,
      (¬ ∀ᶠ z in 𝓝 a, L (f z) = L (f a)) ∧
      analyticOrderAt (fun z => L (f z) - L (f a)) a =
        analyticOrderAt (fun z => f z - f a) a := by
  first
    | (revert E f a hf hnonconst; exact @_root_.P2M_Sol_a0c42b960aa643778e39333d0a19914d.solution)
    | (revert E f a hf hnonconst; exact no_implicit_lambda% _root_.P2M_Sol_a0c42b960aa643778e39333d0a19914d.solution)
    | (revert E f a hf hnonconst; exact _root_.P2M_Sol_a0c42b960aa643778e39333d0a19914d.solution)
    | (apply _root_.P2M_Sol_a0c42b960aa643778e39333d0a19914d.solution <;> assumption)
    | exact _root_.P2M_Sol_a0c42b960aa643778e39333d0a19914d.solution
    | (intros; apply _root_.P2M_Sol_a0c42b960aa643778e39333d0a19914d.solution <;> assumption)
