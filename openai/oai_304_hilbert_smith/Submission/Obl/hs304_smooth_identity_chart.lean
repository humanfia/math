import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_smooth_identity_chart.ExpCoord.IdentityChart

/-!
# `Submission.hs304_smooth_identity_chart`

Offered by session x0046 (working on the parent o014). The chart is `log` on a small ball of
exponential coordinates; the local group law `mu X Y = log (exp X * exp Y)` is shown `C^∞` by
the derivative-of-`exp` formula (Trotter + the product estimate), `Ad (exp W) = exp (ad W)` and a
bootstrap (files under `Submission/Obl/hs304_smooth_identity_chart/ExpCoord/`).
-/

theorem Submission.hs304_smooth_identity_chart : ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] (k : ℕ), (∃ (γ : (EuclideanSpace ℝ (Fin k)) → ℝ → G) (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin k)) G) (r B : ℝ), Continuous (fun p : (EuclideanSpace ℝ (Fin k)) × ℝ => γ p.1 p.2) ∧ (∀ v s t, γ v (s + t) = γ v s * γ v t) ∧ (∀ t, γ 0 t = 1) ∧ (∀ v s t, γ (s • v) t = γ v (s * t)) ∧ (∀ φ : ℝ → G, Continuous φ → (∀ s t, φ (s + t) = φ s * φ t) → ∃! v : (EuclideanSpace ℝ (Fin k)), ∀ t, φ t = γ v t) ∧ (∀ v w t, Filter.Tendsto (fun n : ℕ => (γ v (t / ((n + 1 : ℕ) : ℝ)) * γ w (t / ((n + 1 : ℕ) : ℝ))) ^ (n + 1)) Filter.atTop (nhds (γ (v + w) t))) ∧ 0 ∈ e.source ∧ (∀ v ∈ e.source, e v = γ v 1) ∧ 0 < r ∧ Metric.ball 0 r ⊆ e.source ∧ 0 ≤ B ∧ (∀ v w : (EuclideanSpace ℝ (Fin k)), ‖v‖ < r → ‖w‖ < r → e v * e w ∈ e.target ∧ ‖e.symm (e v * e w) - (v + w)‖ ≤ B * ‖v‖ * ‖w‖)) → (∃ c : OpenPartialHomeomorph G (EuclideanSpace ℝ (Fin k)), 1 ∈ c.source ∧ c 1 = 0 ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : (EuclideanSpace ℝ (Fin k)) × (EuclideanSpace ℝ (Fin k)) => c (c.symm p.1 * c.symm p.2)) {p | p.1 ∈ c.target ∧ p.2 ∈ c.target ∧ c.symm p.1 * c.symm p.2 ∈ c.source} ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v : (EuclideanSpace ℝ (Fin k)) => c ((c.symm v)⁻¹)) {v | v ∈ c.target ∧ (c.symm v)⁻¹ ∈ c.source} ∧ (∀ g : G, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v : (EuclideanSpace ℝ (Fin k)) => c (g * c.symm v * g⁻¹)) 0)) := by
  intro G _ _ _ _ _ _ k h
  obtain ⟨γ, e, r, B, hγc, hγadd, hγ0, hγsmul, hclass, htrotter, -, heγ, hr, hball, -, hprod⟩ := h
  exact Submission.Obl.hs304_smooth_identity_chart.smooth_identity_chart_of_curves γ e r B hγc
    hγadd hγ0 hγsmul hclass htrotter heγ hr hball hprod
