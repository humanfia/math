import Submission.Obl.br3_near_extremizer_coarse_angle_selection.Retention

namespace Submission.Obl.br3_near_extremizer_coarse_angle_selection

open Submission.Lib.BR3RateModel

/-- The geometric input needed by the near-extremizer selection theorem. -/
def PairConcentration (γ K : ℝ) : Prop :=
  ∀ E : ℝ, 0 ≤ E → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 → ∀ a : ℝ, 0 ≤ a → a ≤ E →
    ∀ F : FiniteCapData γ ρ a, -1 < F.excess → 1 / 2 ≤ pairNear F K

theorem selection_on_compact {γ β K E η : ℝ}
    (hpair : PairConcentration γ K) (H : FiniteBound γ β E)
    (hβ : 0 ≤ β) (hE : 0 ≤ E) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 →
      ∀ a : ℝ, 0 ≤ a → a ≤ E → ∀ F : FiniteCapData γ ρ a,
      β - η < F.excess → ∃ S : SelectedLaw F K, β - 6 * η < S.excess := by
  obtain ⟨ρ₁, hρ₁, Hρ⟩ := selection_of_half_pair H hη
  obtain ⟨ρ₂, hρ₂, Hp⟩ := hpair E hE
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, ?_⟩
  intro ρ hρ hρsmall a ha haE F hnear
  have hρ1 : ρ < 1 := hρsmall.trans_le (min_le_right _ _)
  have hs₁ : ρ < min ρ₁ 1 :=
    lt_min (hρsmall.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hρ1
  have hs₂ : ρ < min ρ₂ 1 :=
    lt_min (hρsmall.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hρ1
  have hnear' : -1 < F.excess := by linarith
  exact Hρ ρ hρ hs₁ a ha haE F hnear K (Hp ρ hρ hs₂ a ha haE F hnear')

/-- The complete frozen conclusion follows from conditional-pair concentration.
All entropy retention and precision choices are proved in this reduction. -/
theorem coarse_selection_of_pair_concentration
    (hcore : ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ K : ℝ, 1 ≤ K ∧ PairConcentration γ K) : ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ K C : ℝ, 1 ≤ K ∧ 1 ≤ C ∧ ∀ U : ℝ → ℝ → Prop, (∀ β E : ℝ, U β E ↔ ∀ κ : ℝ, 0 < κ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 → ∀ a : ℝ, 0 ≤ a → a ≤ E → ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) (V A₀ : Fin n → ℂ) (c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) → (∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) → (∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) → (∀ j k, c j ≠ c k → ρ ≤ |c j - c k|) → (∀ i j, 0 < p i j → |((V i - z j) * r j).re| ≤ 1 ∧ |((V i - z j) * r j).im| ≤ ρ ^ a ∧ |((A₀ i + c j • V i - w j) * r j).re| ≤ ρ ∧ |((A₀ i + c j • V i - w j) * r j).im| ≤ ρ ^ (a + 1)) → (∀ B A : ℝ, ∀ R Z W : ℂ, 0 ≤ B → B ≤ A → A ≤ 1 + a → ‖R‖ = 1 → ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z) * R).re| ≤ ρ ^ B ∧ |((V i - Z) * R).im| ≤ ρ ^ A ∧ |((A₀ i - W) * R).re| ≤ ρ ^ B ∧ |((A₀ i - W) * R).im| ≤ ρ ^ A), μ i ≤ ρ ^ ((1 + γ) * B + (1 - γ) * A - h)) → (1 - γ) * a - (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) / Real.log (1 / ρ) ≤ h + β + κ) → ∀ β : ℝ, 0 ≤ β → β ≤ 2 → (∀ E : ℝ, 0 ≤ E → U β E) → ∀ η E : ℝ, 0 < η → η ≤ 1 → 0 ≤ E → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 → ∀ a : ℝ, 0 ≤ a → a ≤ E → ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) (V A₀ : Fin n → ℂ) (c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) → (∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) → (∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) → (∀ j k, c j ≠ c k → ρ ≤ |c j - c k|) → (∀ i j, 0 < p i j → |((V i - z j) * r j).re| ≤ 1 ∧ |((V i - z j) * r j).im| ≤ ρ ^ a ∧ |((A₀ i + c j • V i - w j) * r j).re| ≤ ρ ∧ |((A₀ i + c j • V i - w j) * r j).im| ≤ ρ ^ (a + 1)) → (∀ B A : ℝ, ∀ R Z W : ℂ, 0 ≤ B → B ≤ A → A ≤ 1 + a → ‖R‖ = 1 → ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z) * R).re| ≤ ρ ^ B ∧ |((V i - Z) * R).im| ≤ ρ ^ A ∧ |((A₀ i - W) * R).re| ≤ ρ ^ B ∧ |((A₀ i - W) * R).im| ≤ ρ ^ A), μ i ≤ ρ ^ ((1 + γ) * B + (1 - γ) * A - h)) → h + β - η < (1 - γ) * a - (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) / Real.log (1 / ρ) → ∃ (q : Fin n → Fin m → ℝ) (μ₁ : Fin n → ℝ) (ν₁ : Fin m → ℝ) (h₁ : ℝ) (u : Fin n → ℂ), (∀ i j, 0 ≤ q i j) ∧ (∑ i, ∑ j, q i j) = 1 ∧ (∀ i, μ₁ i = ∑ j, q i j) ∧ (∀ j, ν₁ j = ∑ i, q i j) ∧ (∀ i j, 0 < q i j → 0 < p i j) ∧ (∀ i, ‖u i‖ = 1) ∧ (∀ i j, 0 < q i j → |(r j * star (u i)).im| ≤ 16 * ρ ^ (max (a - K) 0)) ∧ (∀ B A : ℝ, ∀ R Z W : ℂ, 0 ≤ B → B ≤ A → A ≤ 1 + a → ‖R‖ = 1 → ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z) * R).re| ≤ ρ ^ B ∧ |((V i - Z) * R).im| ≤ ρ ^ A ∧ |((A₀ i - W) * R).re| ≤ ρ ^ B ∧ |((A₀ i - W) * R).im| ≤ ρ ^ A), μ₁ i ≤ ρ ^ ((1 + γ) * B + (1 - γ) * A - h₁)) ∧ h₁ + β - C * η < (1 - γ) * a - (∑ i, ∑ j, q i j * (Real.log (q i j / (μ₁ i * ν₁ j)) + 2 * Real.log ((∑ k, if c k = c j then q i k else 0) / μ₁ i))) / Real.log (1 / ρ) := by
  intro γ hγ hγ1
  obtain ⟨K, hK, hpair⟩ := hcore γ hγ hγ1
  refine ⟨K, 6, hK, by norm_num, ?_⟩
  intro U hU β hβ hβ2 Hβ η E hη hη1 hE
  have HB : FiniteBound γ β E :=
    (finiteBound_iff_expanded γ β E).mpr ((hU β E).mp (Hβ E hE))
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := selection_on_compact hpair HB hβ hE hη hη1
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hρsmall a ha haE n m p μ ν V A₀ c r z w h
    hp hprob hrow hcol hnorm htime hsep hcompat hcap hnear
  let F : FiniteCapData γ ρ a :=
    ⟨n, m, p, μ, ν, V, A₀, c, r, z, w, h,
      hp, hprob, hrow, hcol, hnorm, htime, hsep, hcompat, hcap⟩
  have hnear' : β - η < F.excess := by
    change h + β - η < (1 - γ) * a - logTransport p μ ν c / Real.log (1 / ρ) at hnear
    change β - η < (1 - γ) * a - logTransport p μ ν c / Real.log (1 / ρ) - h
    linarith
  obtain ⟨S, hS⟩ := Hρ ρ hρ hρsmall a ha haE F hnear'
  refine ⟨S.q, S.μ, S.ν, S.h, S.u, S.nonneg, S.prob, S.row, S.col,
    S.support, S.unit, S.angle, S.cap, ?_⟩
  change S.h + β - 6 * η < (1 - γ) * a -
    logTransport S.q S.μ S.ν c / Real.log (1 / ρ)
  change β - 6 * η < (1 - γ) * a -
    logTransport S.q S.μ S.ν c / Real.log (1 / ρ) - S.h at hS
  linarith

end Submission.Obl.br3_near_extremizer_coarse_angle_selection
