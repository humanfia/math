import Submission.P2M.Sol_18769a7e796346e9b842ab0e6f2e34dd
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Complex.Basic

open Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticAt_fiber_product_primitive_projection_orders (f g : ℂ → ℂ) (x y : ℂ)
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g y) (hxy : f x = g y)
    (hfn : ¬ ∀ᶠ z in 𝓝 x, f z = f x) (hgn : ¬ ∀ᶠ z in 𝓝 y, g z = g y)
    (q : ℂ → ℂ × ℂ) (a : ℂ) (hq : AnalyticAt ℂ q a) (hqa : q a = (x, y))
    (hrel : ∀ᶠ z in 𝓝 a, f (q z).1 = g (q z).2)
    (V : Set ℂ) (hV : V ∈ 𝓝 a) (hinj : InjOn q V) :
    let m := (analyticOrderAt (fun z => f z - f x) x).toNat
    let n := (analyticOrderAt (fun z => g z - g y) y).toNat
    0 < m ∧ 0 < n ∧
      analyticOrderAt (fun z => (q z).1 - x) a = (n / m.gcd n : ℕ) ∧
      analyticOrderAt (fun z => (q z).2 - y) a = (m / m.gcd n : ℕ) := by
  first
    | (revert f g x y hf hg hxy hfn hgn q a hq hqa hrel V hV hinj; exact @_root_.P2M_Sol_18769a7e796346e9b842ab0e6f2e34dd.solution)
    | (revert f g x y hf hg hxy hfn hgn q a hq hqa hrel V hV hinj; exact no_implicit_lambda% _root_.P2M_Sol_18769a7e796346e9b842ab0e6f2e34dd.solution)
    | (revert f g x y hf hg hxy hfn hgn q a hq hqa hrel V hV hinj; exact _root_.P2M_Sol_18769a7e796346e9b842ab0e6f2e34dd.solution)
    | (apply _root_.P2M_Sol_18769a7e796346e9b842ab0e6f2e34dd.solution <;> assumption)
    | exact _root_.P2M_Sol_18769a7e796346e9b842ab0e6f2e34dd.solution
    | (intros; apply _root_.P2M_Sol_18769a7e796346e9b842ab0e6f2e34dd.solution <;> assumption)
