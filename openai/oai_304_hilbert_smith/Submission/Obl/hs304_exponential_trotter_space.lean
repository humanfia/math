import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_exponential_trotter_space.Construction
import Submission.Obl.hs304_exponential_trotter_space.Structure

open Submission.Obl.hs304_exponential_trotter_space
set_option linter.unusedVariables false

/-!
# `Submission.hs304_exponential_trotter_space`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_exponential_trotter_space`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_exponential_trotter_space/`
belong to this obligation.
-/

theorem Submission.hs304_exponential_trotter_space : ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] (l : GroupNorm G) (R C : ℝ), (Continuous l ∧ (∀ U : Set G, U ∈ nhds (1 : G) → ∃ ε : ℝ, 0 < ε ∧ {x : G | l x < ε} ⊆ U) ∧ 0 < R ∧ 1 ≤ C ∧ (∀ (x : G) (n : ℕ), (∀ i : ℕ, i ≤ n → l (x ^ i) < R) → (n : ℝ) * l x ≤ C * l (x ^ n)) ∧ (∀ x y : G, l x < R → l y < R → l (x * y * x⁻¹ * y⁻¹) ≤ C * l x * l y)) → ∃ (_ : AddCommGroup (ContinuousMonoidHom (Multiplicative ℝ) G)) (_ : Module ℝ (ContinuousMonoidHom (Multiplicative ℝ) G)), IsTopologicalAddGroup (ContinuousMonoidHom (Multiplicative ℝ) G) ∧ ContinuousSMul ℝ (ContinuousMonoidHom (Multiplicative ℝ) G) ∧ (∀ t : ℝ, (0 : (ContinuousMonoidHom (Multiplicative ℝ) G)) (Multiplicative.ofAdd t) = 1) ∧ (∀ (v : (ContinuousMonoidHom (Multiplicative ℝ) G)) (s t : ℝ), (s • v) (Multiplicative.ofAdd t) = v (Multiplicative.ofAdd (s * t))) ∧ (∀ (v w : (ContinuousMonoidHom (Multiplicative ℝ) G)) (t : ℝ), Filter.Tendsto (fun n : ℕ => (v (Multiplicative.ofAdd (t / ((n + 1 : ℕ) : ℝ))) * w (Multiplicative.ofAdd (t / ((n + 1 : ℕ) : ℝ)))) ^ (n + 1)) Filter.atTop (nhds ((v + w) (Multiplicative.ofAdd t)))) := by
  intro G _ _ _ _ _ _ l R C h
  let hg : GaugeHyp l R C := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  obtain ⟨A, hA, hassoc, hcomm, hc⟩ := hg.exists_trotter_addition
  letI := additiveGroup A hA hassoc hcomm
  letI := realModule A hA hassoc hcomm
  refine ⟨inferInstance, inferInstance,
    topological_additiveGroup A hA hassoc hcomm hc,
    continuous_realModule A hA hassoc hcomm, ?_, ?_, ?_⟩
  · intro t
    rfl
  · intro v s t
    rfl
  · exact hA
