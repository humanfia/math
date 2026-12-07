import Submission.P2M.Sol_aa9c8d23fc994bd48deb859822c38ebe
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic

open Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticAt_eq_rootOfUnity_mul_of_pow_eq (f g : ℂ → ℂ) (a : ℂ) (d : ℕ) (hd : 0 < d)
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (hpow : ∀ᶠ z in 𝓝 a, f z ^ d = g z ^ d) :
    ∃ ζ : ℂ, ζ ^ d = 1 ∧ (∀ᶠ z in 𝓝 a, f z = ζ * g z) ∧
      ((¬ ∀ᶠ z in 𝓝 a, g z = 0) →
        ∀ η : ℂ, (∀ᶠ z in 𝓝 a, f z = η * g z) → η = ζ) := by
  first
    | (revert f g a d hd hf hg hpow; exact @_root_.P2M_Sol_aa9c8d23fc994bd48deb859822c38ebe.solution)
    | (revert f g a d hd hf hg hpow; exact no_implicit_lambda% _root_.P2M_Sol_aa9c8d23fc994bd48deb859822c38ebe.solution)
    | (revert f g a d hd hf hg hpow; exact _root_.P2M_Sol_aa9c8d23fc994bd48deb859822c38ebe.solution)
    | (apply _root_.P2M_Sol_aa9c8d23fc994bd48deb859822c38ebe.solution <;> assumption)
    | exact _root_.P2M_Sol_aa9c8d23fc994bd48deb859822c38ebe.solution
    | (intros; apply _root_.P2M_Sol_aa9c8d23fc994bd48deb859822c38ebe.solution <;> assumption)
