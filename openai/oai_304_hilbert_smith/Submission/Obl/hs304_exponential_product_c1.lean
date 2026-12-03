import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_exponential_product_c1.Complete
set_option linter.unusedVariables false

/-!
# `Submission.hs304_exponential_product_c1`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_exponential_product_c1`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_exponential_product_c1/`
belong to this obligation.
-/

theorem Submission.hs304_exponential_product_c1 : ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] (k : ℕ) (γ : (EuclideanSpace ℝ (Fin k)) → ℝ → G) (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin k)) G) (r B : ℝ), Continuous (fun p : (EuclideanSpace ℝ (Fin k)) × ℝ => γ p.1 p.2) → (∀ v s t, γ v (s + t) = γ v s * γ v t) → (∀ t, γ 0 t = 1) → (∀ v s t, γ (s • v) t = γ v (s * t)) → (∀ φ : ℝ → G, Continuous φ → (∀ s t, φ (s + t) = φ s * φ t) → ∃! v : (EuclideanSpace ℝ (Fin k)), ∀ t, φ t = γ v t) → (∀ v w t, Filter.Tendsto (fun n : ℕ => (γ v (t / ((n + 1 : ℕ) : ℝ)) * γ w (t / ((n + 1 : ℕ) : ℝ))) ^ (n + 1)) Filter.atTop (nhds (γ (v + w) t))) → 0 ∈ e.source → (∀ v ∈ e.source, e v = γ v 1) → 0 < r → Metric.ball 0 r ⊆ e.source → 0 ≤ B → (∀ v w : (EuclideanSpace ℝ (Fin k)), ‖v‖ < r → ‖w‖ < r → e v * e w ∈ e.target ∧ ‖e.symm (e v * e w) - (v + w)‖ ≤ B * ‖v‖ * ‖w‖) → ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ ContDiffOn ℝ (1 : WithTop ℕ∞) (fun p : (EuclideanSpace ℝ (Fin k)) × (EuclideanSpace ℝ (Fin k)) => e.symm (e p.1 * e p.2)) (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) s ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) s) := by
  intro G _ _ _ _ _ _ k γ e r B hγ hadd hzero hsmul hclass htrotter h0 he hr hball hB hprod
  let d : Submission.Obl.hs304_exponential_product_c1.OneParameterSystem
      (EuclideanSpace ℝ (Fin k)) G :=
    ⟨γ, hγ, hadd, hzero, hsmul, hclass, htrotter⟩
  let c : Submission.Obl.hs304_exponential_product_c1.ExpChart d :=
    ⟨e, r, B, he, hr, hball, hB, hprod⟩
  exact c.exists_c1_product
