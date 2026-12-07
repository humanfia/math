import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_exponential_trotter_defect
import Submission.Obl.hs304_exponential_local_homeomorph.Finish
import Submission.Obl.hs304_exponential_local_homeomorph.PowerPathCompact
set_option linter.unusedVariables false

/-!
# `Submission.hs304_exponential_local_homeomorph`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_exponential_local_homeomorph`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_exponential_local_homeomorph/`
belong to this obligation.
-/

theorem Submission.hs304_exponential_local_homeomorph : ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] (l : GroupNorm G) (R C : ℝ) (k : ℕ) (γ : (EuclideanSpace ℝ (Fin k)) → ℝ → G), (Continuous l ∧ (∀ U : Set G, U ∈ nhds (1 : G) → ∃ ε : ℝ, 0 < ε ∧ {x : G | l x < ε} ⊆ U) ∧ 0 < R ∧ 1 ≤ C ∧ (∀ (x : G) (n : ℕ), (∀ i : ℕ, i ≤ n → l (x ^ i) < R) → (n : ℝ) * l x ≤ C * l (x ^ n)) ∧ (∀ x y : G, l x < R → l y < R → l (x * y * x⁻¹ * y⁻¹) ≤ C * l x * l y)) → (Continuous (fun p : (EuclideanSpace ℝ (Fin k)) × ℝ => γ p.1 p.2) ∧ (∀ v s t, γ v (s + t) = γ v s * γ v t) ∧ (∀ t, γ 0 t = 1) ∧ (∀ v s t, γ (s • v) t = γ v (s * t)) ∧ (∀ φ : ℝ → G, Continuous φ → (∀ s t, φ (s + t) = φ s * φ t) → ∃! v : (EuclideanSpace ℝ (Fin k)), ∀ t, φ t = γ v t) ∧ (∀ v w t, Filter.Tendsto (fun n : ℕ => (γ v (t / ((n + 1 : ℕ) : ℝ)) * γ w (t / ((n + 1 : ℕ) : ℝ))) ^ (n + 1)) Filter.atTop (nhds (γ (v + w) t)))) → ∃ (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin k)) G) (a ρ : ℝ), 0 ∈ e.source ∧ (∀ v ∈ e.source, e v = γ v 1) ∧ 0 < a ∧ 0 < ρ ∧ Metric.ball 0 ρ ⊆ e.source ∧ (∀ v w : (EuclideanSpace ℝ (Fin k)), ‖v‖ < ρ → ‖w‖ < ρ → a * ‖v - w‖ ≤ l ((γ v 1)⁻¹ * γ w 1)) := by
  intro G instG instTop instTopG instLC instSC instT2 l R C k γ hl hγ
  rcases hl with ⟨hl, hsmall, hR, hC, hesc, hcomm⟩
  rcases hγ with ⟨hcont, hadd, hzero, hsmul, hall, htrotter⟩
  have hgauge : Submission.Obl.hs304_exponential_local_homeomorph.GaugeData l R C :=
    ⟨hl, hsmall, hR, hC, hesc, hcomm⟩
  have hcurves : Submission.Obl.hs304_exponential_local_homeomorph.CurveData γ :=
    ⟨hcont, hadd, hzero, hsmul, hall, htrotter⟩
  exact Submission.Obl.hs304_exponential_local_homeomorph.exponential_chart_of_normalized_limits
    hgauge hcurves
    (Submission.Obl.hs304_exponential_local_homeomorph.normalized_power_limits l hl hsmall)
