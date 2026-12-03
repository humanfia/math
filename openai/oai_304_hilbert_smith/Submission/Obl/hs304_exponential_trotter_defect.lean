import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_exponential_trotter_defect.Limit
set_option linter.unusedVariables false

/-!
# `Submission.hs304_exponential_trotter_defect`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_exponential_trotter_defect`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_exponential_trotter_defect/`
belong to this obligation.
-/

theorem Submission.hs304_exponential_trotter_defect : ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] (l : GroupNorm G) (R C : ℝ) (k : ℕ) (γ : (EuclideanSpace ℝ (Fin k)) → ℝ → G), (Continuous l ∧ (∀ U : Set G, U ∈ nhds (1 : G) → ∃ ε : ℝ, 0 < ε ∧ {x : G | l x < ε} ⊆ U) ∧ 0 < R ∧ 1 ≤ C ∧ (∀ (x : G) (n : ℕ), (∀ i : ℕ, i ≤ n → l (x ^ i) < R) → (n : ℝ) * l x ≤ C * l (x ^ n)) ∧ (∀ x y : G, l x < R → l y < R → l (x * y * x⁻¹ * y⁻¹) ≤ C * l x * l y)) → (Continuous (fun p : (EuclideanSpace ℝ (Fin k)) × ℝ => γ p.1 p.2) ∧ (∀ v s t, γ v (s + t) = γ v s * γ v t) ∧ (∀ t, γ 0 t = 1) ∧ (∀ v s t, γ (s • v) t = γ v (s * t)) ∧ (∀ φ : ℝ → G, Continuous φ → (∀ s t, φ (s + t) = φ s * φ t) → ∃! v : (EuclideanSpace ℝ (Fin k)), ∀ t, φ t = γ v t) ∧ (∀ v w t, Filter.Tendsto (fun n : ℕ => (γ v (t / ((n + 1 : ℕ) : ℝ)) * γ w (t / ((n + 1 : ℕ) : ℝ))) ^ (n + 1)) Filter.atTop (nhds (γ (v + w) t)))) → ∃ δ D : ℝ, 0 < δ ∧ 0 ≤ D ∧ ∀ v w : (EuclideanSpace ℝ (Fin k)), ‖v‖ < δ → ‖w‖ < δ → l ((γ (v + w) 1)⁻¹ * (γ v 1 * γ w 1)) ≤ D * ‖v‖ * ‖w‖ := by
  intro G _ _ _ _ _ _ l R C k γ hl hγ
  rcases hl with ⟨hlcont, hlnhds, hR, hC, hesc, hcomm⟩
  rcases hγ with ⟨hcont, hadd, hzero, hsmul, hexhaust, htrot⟩
  obtain ⟨r, M, hr, hM, hspeed⟩ :=
    Submission.Obl.hs304_exponential_trotter_defect.speed_bound
      l R C γ hlcont hR hC hesc hcont hadd hzero hsmul
  exact Submission.Obl.hs304_exponential_trotter_defect.trotter_defect_of_speed
    l γ hlcont hR (by linarith) hr hM hcomm hadd
    (fun v t h => (hspeed v t h).2) htrot
