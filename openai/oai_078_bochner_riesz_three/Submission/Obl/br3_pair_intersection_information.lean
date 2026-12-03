import Mathlib
import ChallengeDeps
import Submission.Obl.br3_pair_intersection_information.IntersectionInformation

set_option linter.unusedVariables false

theorem Submission.br3_pair_intersection_information : ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ κ E : ℝ, 0 < κ → 0 ≤ E → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 → ∀ a : ℝ, 0 ≤ a → a ≤ E → ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) (V A₀ : Fin n → ℂ) (c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) → (∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) → (∀ i j, 0 < p i j → |((V i - z j) * r j).re| ≤ 1 ∧ |((V i - z j) * r j).im| ≤ ρ ^ a ∧ |((A₀ i + c j • V i - w j) * r j).re| ≤ ρ ∧ |((A₀ i + c j • V i - w j) * r j).im| ≤ ρ ^ (a + 1)) → (∀ B A : ℝ, ∀ R Z W : ℂ, 0 ≤ B → B ≤ A → A ≤ 1 + a → ‖R‖ = 1 → ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z) * R).re| ≤ ρ ^ B ∧ |((V i - Z) * R).im| ≤ ρ ^ A ∧ |((A₀ i - W) * R).re| ≤ ρ ^ B ∧ |((A₀ i - W) * R).im| ≤ ρ ^ A), μ i ≤ ρ ^ ((1 + γ) * B + (1 - γ) * A - h)) → ∀ v : Fin m → Fin m → ℝ, (∀ j k, 0 ≤ v j k ∧ v j k ≤ a ∧ ρ ^ (v j k) = max (ρ ^ a) |(r k * star (r j)).im|) → ∀ P : Fin m → Fin m → ℝ, (∀ j k, P j k = ∑ i, p i j * p i k / μ i) → 2 * a - (1 + γ) * (∑ j, ∑ k, P j k * v j k) - h - κ ≤ (∑ i, ∑ j, ∑ k, (p i j * p i k / μ i) * Real.log ((p i j * p i k / μ i) / (μ i * P j k))) / Real.log (1 / ρ) := by
  intro γ hγ hγ1 κ E hκ hE
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := Submission.Obl.br3_pair_intersection_information.pair_intersection_information_uniform γ κ hκ
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hρsmall a ha haE n m p μ ν V A₀ c r z w h
    hp hprob hrow hcol htime hcompat hcap v hv P hP
  let F : Submission.Obl.br3_pair_intersection_information.PairCapData γ ρ a :=
    ⟨n, m, p, μ, ν, V, A₀, c, r, z, w, h,
      hp, hprob, hrow, hcol, htime, hcompat, hcap⟩
  have hh := Hρ ρ hρ hρsmall a ha F v hv
  have hPeq : P = Submission.Obl.br3_pair_intersection_information.pairLaw p μ :=
    funext fun j => funext fun k => hP j k
  subst P
  change 2 * a - (1 + γ) *
      (∑ j, ∑ k, Submission.Obl.br3_pair_intersection_information.pairLaw p μ j k * v j k) - h - κ ≤
    Submission.Obl.br3_pair_intersection_information.pairParticleInfo p μ / Real.log (1 / ρ) at hh
  simpa only [Submission.Obl.br3_pair_intersection_information.pairLaw, Submission.Obl.br3_pair_intersection_information.copyMass,
    Submission.Obl.br3_pair_intersection_information.pairParticleInfo] using hh
