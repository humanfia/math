import Mathlib
import ChallengeDeps
import Submission.Lib.BR3RateModel
import Submission.Obl.br3_near_extremizer_coarse_angle_selection
import Submission.Obl.br3_particle_predictable_angle_localization

set_option linter.unusedVariables false

open Submission.Lib.BR3RateModel

/-!
The two geometric children select particle-predictable coarse orientations
and localize their cap estimates. The remaining argument extracts one
finite violation and chooses its precision below both children's thresholds.
-/

theorem Submission.br3_bounded_aspect_detects_rate_improvement : ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ K : ℝ, 1 ≤ K ∧ ∀ U : ℝ → ℝ → Prop, (∀ β E : ℝ, U β E ↔ ∀ κ : ℝ, 0 < κ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 → ∀ a : ℝ, 0 ≤ a → a ≤ E → ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) (V A₀ : Fin n → ℂ) (c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) → (∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) → (∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) → (∀ j k, c j ≠ c k → ρ ≤ |c j - c k|) → (∀ i j, 0 < p i j → |((V i - z j) * r j).re| ≤ 1 ∧ |((V i - z j) * r j).im| ≤ ρ ^ a ∧ |((A₀ i + c j • V i - w j) * r j).re| ≤ ρ ∧ |((A₀ i + c j • V i - w j) * r j).im| ≤ ρ ^ (a + 1)) → (∀ B A : ℝ, ∀ R Z W : ℂ, 0 ≤ B → B ≤ A → A ≤ 1 + a → ‖R‖ = 1 → ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z) * R).re| ≤ ρ ^ B ∧ |((V i - Z) * R).im| ≤ ρ ^ A ∧ |((A₀ i - W) * R).re| ≤ ρ ^ B ∧ |((A₀ i - W) * R).im| ≤ ρ ^ A), μ i ≤ ρ ^ ((1 + γ) * B + (1 - γ) * A - h)) → (1 - γ) * a - (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) / Real.log (1 / ρ) ≤ h + β + κ) → ∀ β : ℝ, γ < β → β ≤ 2 → (∀ E : ℝ, 0 ≤ E → U β E) → (∃ δ : ℝ, 0 < δ ∧ U (β - δ) K) → ∃ δ : ℝ, 0 < δ ∧ ∀ E : ℝ, 0 ≤ E → U (β - δ) E := by
  classical
  intro γ hγ hγ1
  obtain ⟨K, C, hK, hC, Hselect⟩ :=
    Submission.br3_near_extremizer_coarse_angle_selection γ hγ hγ1
  refine ⟨K + 1, by linarith, ?_⟩
  intro U hU β hγβ hβ2 Hbase Hgap
  obtain ⟨δ, hδ, Hδ⟩ := Hgap
  by_contra Hno
  have Hno' : ¬ ∃ δ' : ℝ, 0 < δ' ∧
      ∀ E : ℝ, 0 ≤ E → FiniteBound γ (β - δ') E := by
    rintro ⟨δ', hδ', Hδ'⟩
    apply Hno
    refine ⟨δ', hδ', fun E hE => ?_⟩
    exact (hU (β - δ') E).mpr
      ((finiteBound_iff_expanded γ (β - δ') E).mp (Hδ' E hE))
  have hCpos : 0 < C := by linarith
  let η : ℝ := min (1 / 2) (δ / (4 * C))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hCη : C * η ≤ δ / 4 := by
    calc
      C * η ≤ C * (δ / (4 * C)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hCpos.le
      _ = δ / 4 := by field_simp
  obtain ⟨E, hE, HE⟩ := not_universal_improvement_iff.mp Hno' η hη
  obtain ⟨κ₀, hκ₀, Hviolate⟩ := not_finiteBound_iff.mp HE
  obtain ⟨ρs, hρs, Hs⟩ :=
    Hselect U hU β (by linarith) hβ2 Hbase η E hη hη1 hE
  obtain ⟨ρl, hρl, Hl⟩ :=
    Submission.br3_particle_predictable_angle_localization γ hγ hγ1 K hK U hU
      (β - δ) Hδ (δ / 4) E (by positivity) hE
  obtain ⟨F⟩ := Hviolate (min ρs ρl) (lt_min hρs hρl)
  have hρmin : F.ρ < min ρs ρl :=
    F.precision_lt.trans_le (min_le_left _ _)
  have hρ1 : F.ρ < 1 := F.precision_lt.trans_le (min_le_right _ _)
  have hρs' : F.ρ < min ρs 1 :=
    lt_min (hρmin.trans_le (min_le_left _ _)) hρ1
  have hρl' : F.ρ < min ρl 1 :=
    lt_min (hρmin.trans_le (min_le_right _ _)) hρ1
  have hscore : F.data.h + β - η < (1 - γ) * F.a -
      logTransport F.data.p F.data.μ F.data.ν F.data.c / Real.log (1 / F.ρ) := by
    have hh := F.score_gt
    dsimp only [FiniteCapData.excess] at hh
    linarith
  obtain ⟨q, μ₁, ν₁, h₁, u, hq, hprob, hrow, hcol,
      hsupp, hu, hangle, hcap, hlower⟩ :=
    Hs F.ρ F.precision_pos hρs' F.a F.aspect_nonneg F.aspect_le
      F.data.n F.data.m F.data.p F.data.μ F.data.ν F.data.V F.data.A₀ F.data.c
      F.data.r F.data.z F.data.w F.data.h F.data.nonneg F.data.prob
      F.data.row F.data.col F.data.norm F.data.time F.data.sep F.data.compat F.data.cap
      hscore
  have hupper := Hl F.ρ F.precision_pos hρl' F.a F.aspect_nonneg F.aspect_le
    F.data.n F.data.m q μ₁ ν₁ F.data.V F.data.A₀ F.data.c
    F.data.r F.data.z F.data.w h₁ hq hprob hrow hcol
    F.data.norm F.data.time F.data.sep
    (fun i j hij => F.data.compat i j (hsupp i j hij)) hcap u hu hangle
  linarith
