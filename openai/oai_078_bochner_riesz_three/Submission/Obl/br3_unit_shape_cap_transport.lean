import Mathlib
import ChallengeDeps
import Submission.Obl.br3_isotropic_uniform_rate_gap
import Submission.Obl.br3_positive_aspect_rate_improvement
import Submission.Obl.br3_unit_shape_cap_transport.Provisional

namespace Submission.Obl.br3_unit_shape_cap_transport

open Finset

/-- The cap weights use `γ`; `β` occurs only as the additive growth rate. -/
def UniformRate (γ β E : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 → ∀ a : ℝ, 0 ≤ a → a ≤ E → ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) (V A₀ : Fin n → ℂ) (c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) → (∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) → (∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) → (∀ j k, c j ≠ c k → ρ ≤ |c j - c k|) → (∀ i j, 0 < p i j → |((V i - z j) * r j).re| ≤ 1 ∧ |((V i - z j) * r j).im| ≤ ρ ^ a ∧ |((A₀ i + c j • V i - w j) * r j).re| ≤ ρ ∧ |((A₀ i + c j • V i - w j) * r j).im| ≤ ρ ^ (a + 1)) → (∀ B A : ℝ, ∀ R Z W : ℂ, 0 ≤ B → B ≤ A → A ≤ 1 + a → ‖R‖ = 1 → ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z) * R).re| ≤ ρ ^ B ∧ |((V i - Z) * R).im| ≤ ρ ^ A ∧ |((A₀ i - W) * R).re| ≤ ρ ^ B ∧ |((A₀ i - W) * R).im| ≤ ρ ^ A), μ i ≤ ρ ^ ((1 + γ) * B + (1 - γ) * A - h)) → (1 - γ) * a - (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) / Real.log (1 / ρ) ≤ h + β + κ

/-- A rate valid on every compact range of endpoint aspects. -/
def ValidRate (γ β : ℝ) : Prop := ∀ E : ℝ, 0 ≤ E → UniformRate γ β E

/-- Increasing only the final additive rate preserves the finite estimate. -/
theorem UniformRate.mono {γ β β' E : ℝ} (h : UniformRate γ β E)
    (hβ : β ≤ β') : UniformRate γ β' E := by
  intro κ hκ
  obtain ⟨ρ₀, hρ₀, hb⟩ := h κ hκ
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hρsmall a ha haE n m p μ ν V A₀ c r z w h
    hp hprob hrow hcol hnorm hframe hsep hcompat hcap
  have hbound := hb ρ hρ hρsmall a ha haE n m p μ ν V A₀ c r z w h
    hp hprob hrow hcol hnorm hframe hsep hcompat hcap
  linarith

/-- The loss in the definition absorbs the distance to a nearby valid rate.
No threshold uniform over the approximating rates is needed. -/
theorem UniformRate.of_approximants {γ β E : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, b < β + ε ∧ UniformRate γ b E) :
    UniformRate γ β E := by
  intro κ hκ
  have hkhalf : 0 < κ / 2 := half_pos hκ
  obtain ⟨b, hb, hvalid⟩ := h (κ / 2) hkhalf
  obtain ⟨ρ₀, hρ₀, hbound⟩ := hvalid (κ / 2) hkhalf
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hρsmall a ha haE n m p μ ν V A₀ c r z w h
    hp hprob hrow hcol hnorm hframe hsep hcompat hcap
  have hfinite := hbound ρ hρ hρsmall a ha haE n m p μ ν V A₀ c r z w h
    hp hprob hrow hcol hnorm hframe hsep hcompat hcap
  linarith

/-- The accepted rectangle and entropy bounds supply a universal rate two. -/
theorem provisional_valid_rate (γ : ℝ) : ValidRate γ 2 := by
  intro E _hE κ hκ
  obtain ⟨ρ₀, hρ₀, hsmall⟩ :=
    Submission.Lib.BR3Transport.exists_precision_threshold
      (C := Real.log 4 + 2 * Real.log 2) hκ
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hρsmall a ha _haE n m p μ ν V A₀ c r z w h
    hp hprob hrow hcol _hnorm hframe hsep hcompat hcap
  have hρone : ρ < 1 := lt_of_lt_of_le hρsmall (min_le_right _ _)
  have hb := normalized_provisional_bound hρ hρone ha hp hprob hrow hcol
    hframe hsep hcompat hcap
  have herr := hsmall ρ hρ hρsmall
  linarith

/-- Minimize the universal rate before applying either geometric child. -/
theorem sharp_rate_of_improvements (γ : ℝ) (hγone : γ < 1)
    (hiso : ∀ β : ℝ, γ < β → β ≤ 2 → ValidRate γ β →
      ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ UniformRate γ (β - δ) A)
    (hpos : ∀ β : ℝ, γ < β → β ≤ 2 → ValidRate γ β →
      (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ UniformRate γ (β - δ) A) →
      ∃ δ : ℝ, 0 < δ ∧ ValidRate γ (β - δ)) :
    ValidRate γ γ := by
  classical
  let S : Set ℝ := {β | γ ≤ β ∧ ValidRate γ β}
  have hγtwo : γ ≤ 2 := by linarith
  have htwo : (2 : ℝ) ∈ S := ⟨hγtwo, provisional_valid_rate γ⟩
  have hnonempty : S.Nonempty := ⟨2, htwo⟩
  have hbelow : BddBelow S := ⟨γ, fun _ hb => hb.1⟩
  let β := sInf S
  have hγβ : γ ≤ β := le_csInf hnonempty (fun _ hb => hb.1)
  have hβtwo : β ≤ 2 := csInf_le hbelow htwo
  have hvalid : ValidRate γ β := by
    intro E hE
    apply UniformRate.of_approximants
    intro ε hε
    have hinf : sInf S < β + ε := by dsimp only [β]; linarith
    obtain ⟨b, hbS, hb⟩ := exists_lt_of_csInf_lt hnonempty hinf
    exact ⟨b, hb, hbS.2 E hE⟩
  by_cases hβγ : β ≤ γ
  · intro E hE
    exact (hvalid E hE).mono hβγ
  have hγβstrict : γ < β := lt_of_not_ge hβγ
  obtain ⟨δ, hδ, himproved⟩ :=
    hpos β hγβstrict hβtwo hvalid (hiso β hγβstrict hβtwo hvalid)
  have hsmaller : max γ (β - δ) < β :=
    max_lt hγβstrict (sub_lt_self β hδ)
  have hmember : max γ (β - δ) ∈ S := by
    refine ⟨le_max_left _ _, ?_⟩
    intro E hE
    exact (himproved E hE).mono (le_max_right _ _)
  have hminimal : β ≤ max γ (β - δ) := csInf_le hbelow hmember
  exact False.elim ((not_le_of_gt hsmaller) hminimal)

end Submission.Obl.br3_unit_shape_cap_transport

/-- The sharp normalized estimate follows by minimizing the universal rate,
then using the isotropic gap and positive-aspect improvement at that rate. -/
theorem Submission.br3_unit_shape_cap_transport : (∀ d s α : ℝ, 0 < d → d ≤ 2 → 0 < s → s ≤ 1 → 0 < α → ∃ η ρ₁ : ℝ, 0 < η ∧ 0 < ρ₁ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₁ → ∀ (X : Finset (EuclideanSpace ℝ (Fin 2))) (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (B : Finset ℕ) (ν a : ℕ → ℝ) (G : Finset (EuclideanSpace ℝ (Fin 2) × ℕ)) (M : ℕ), (∀ x ∈ X, 0 ≤ μ x ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1) → ∑ x ∈ X, μ x = 1 → (∀ b ∈ B, 0 ≤ ν b ∧ |a b| ≤ 1) → ∑ b ∈ B, ν b = 1 → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ∑ x ∈ X.filter (fun x => dist x z ≤ r), μ x ≤ ρ ^ (-η) * r ^ d) → (∀ t r : ℝ, ρ ≤ r → r ≤ 1 → ∑ b ∈ B.filter (fun b => |a b - t| ≤ r), ν b ≤ ρ ^ (-η) * r ^ s) → ρ ^ η ≤ ∑ p ∈ G.filter (fun p => p.1 ∈ X ∧ p.2 ∈ B), μ p.1 * ν p.2 → (∀ b ∈ B, ∃ S : Finset ℝ, S.card ≤ M ∧ ∀ x ∈ X, (x, b) ∈ G → ∃ c ∈ S, |x 1 - a b * x 0 - c| ≤ ρ) → ρ ^ (-(min 1 (min d ((d + s) / 2))) + α) ≤ (M : ℝ)) → (∀ γ κ E : ℝ, 0 < γ → γ < 1 → 0 < κ → 0 ≤ E → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 → ∀ a : ℝ, 0 ≤ a → a ≤ E → ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) (V A₀ : Fin n → ℂ) (c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) → (∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) → (∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) → (∀ j k, c j ≠ c k → ρ ≤ |c j - c k|) → (∀ i j, 0 < p i j → |((V i - z j) * r j).re| ≤ 1 ∧ |((V i - z j) * r j).im| ≤ ρ ^ a ∧ |((A₀ i + c j • V i - w j) * r j).re| ≤ ρ ∧ |((A₀ i + c j • V i - w j) * r j).im| ≤ ρ ^ (a + 1)) → (∀ B A : ℝ, ∀ R Z W : ℂ, 0 ≤ B → B ≤ A → A ≤ 1 + a → ‖R‖ = 1 → ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z) * R).re| ≤ ρ ^ B ∧ |((V i - Z) * R).im| ≤ ρ ^ A ∧ |((A₀ i - W) * R).re| ≤ ρ ^ B ∧ |((A₀ i - W) * R).im| ≤ ρ ^ A), μ i ≤ ρ ^ ((1 + γ) * B + (1 - γ) * A - h)) → (1 - γ) * a - (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) / Real.log (1 / ρ) ≤ h + γ + κ) := by
  intro hPROJ γ κ E hγ hγ1 hκ hE
  let U := Submission.Obl.br3_unit_shape_cap_transport.UniformRate γ
  have hiso := Submission.br3_isotropic_uniform_rate_gap γ hγ hγ1 U
    (fun _ _ => Iff.rfl)
  have hpos := Submission.br3_positive_aspect_rate_improvement hPROJ γ hγ hγ1 U
    (fun _ _ => Iff.rfl)
  have hsharp := Submission.Obl.br3_unit_shape_cap_transport.sharp_rate_of_improvements
    γ hγ1 hiso hpos
  exact hsharp E hE κ hκ
