import Mathlib
import ChallengeDeps
import Submission.Lib.BR3RateModel
import Submission.Obl.br3_characteristic_plane_affine_decomposition
import Submission.Obl.br3_positive_least_critical_aspect_exclusion

set_option maxRecDepth 8192

/-!
The independent characteristic-plane principle is passed to
critical-aspect exclusion. Accepted rate-model order theory supplies its
least positive critical aspect from failure at a fixed compact range.
-/

theorem Submission.br3_compact_positive_aspect_rate_improvement : (∀ d s α : ℝ, 0 < d → d ≤ 2 → 0 < s → s ≤ 1 → 0 < α → ∃ η ρ₁ : ℝ, 0 < η ∧ 0 < ρ₁ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₁ → ∀ (X : Finset (EuclideanSpace ℝ (Fin 2))) (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (B : Finset ℕ) (ν a : ℕ → ℝ) (G : Finset (EuclideanSpace ℝ (Fin 2) × ℕ)) (M : ℕ), (∀ x ∈ X, 0 ≤ μ x ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1) → ∑ x ∈ X, μ x = 1 → (∀ b ∈ B, 0 ≤ ν b ∧ |a b| ≤ 1) → ∑ b ∈ B, ν b = 1 → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ∑ x ∈ X.filter (fun x => dist x z ≤ r), μ x ≤ ρ ^ (-η) * r ^ d) → (∀ t r : ℝ, ρ ≤ r → r ≤ 1 → ∑ b ∈ B.filter (fun b => |a b - t| ≤ r), ν b ≤ ρ ^ (-η) * r ^ s) → ρ ^ η ≤ ∑ p ∈ G.filter (fun p => p.1 ∈ X ∧ p.2 ∈ B), μ p.1 * ν p.2 → (∀ b ∈ B, ∃ S : Finset ℝ, S.card ≤ M ∧ ∀ x ∈ X, (x, b) ∈ G → ∃ c ∈ S, |x 1 - a b * x 0 - c| ≤ ρ) → ρ ^ (-(min 1 (min d ((d + s) / 2))) + α) ≤ (M : ℝ)) → ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ U : ℝ → ℝ → Prop, (∀ β E : ℝ, U β E ↔ ∀ κ : ℝ, 0 < κ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 → ∀ a : ℝ, 0 ≤ a → a ≤ E → ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) (V A₀ : Fin n → ℂ) (c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) → (∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) → (∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) → (∀ j k, c j ≠ c k → ρ ≤ |c j - c k|) → (∀ i j, 0 < p i j → |((V i - z j) * r j).re| ≤ 1 ∧ |((V i - z j) * r j).im| ≤ ρ ^ a ∧ |((A₀ i + c j • V i - w j) * r j).re| ≤ ρ ∧ |((A₀ i + c j • V i - w j) * r j).im| ≤ ρ ^ (a + 1)) → (∀ B A : ℝ, ∀ R Z W : ℂ, 0 ≤ B → B ≤ A → A ≤ 1 + a → ‖R‖ = 1 → ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z) * R).re| ≤ ρ ^ B ∧ |((V i - Z) * R).im| ≤ ρ ^ A ∧ |((A₀ i - W) * R).re| ≤ ρ ^ B ∧ |((A₀ i - W) * R).im| ≤ ρ ^ A), μ i ≤ ρ ^ ((1 + γ) * B + (1 - γ) * A - h)) → (1 - γ) * a - (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) / Real.log (1 / ρ) ≤ h + β + κ) → ∀ β : ℝ, γ < β → β ≤ 2 → (∀ E : ℝ, 0 ≤ E → U β E) → (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ U (β - δ) A) → ∀ E : ℝ, 0 ≤ E → ∃ δ : ℝ, 0 < δ ∧ U (β - δ) E := by
  intro hproj γ hγ hγ1 U hU β hβ hβ2 hbase hgap E hE
  have hUF (b e : ℝ) : U b e ↔ Submission.Lib.BR3RateModel.FiniteBound γ b e :=
    (hU b e).trans (Submission.Lib.BR3RateModel.finiteBound_iff_expanded γ b e).symm
  have Hbase : ∀ e : ℝ, 0 ≤ e → Submission.Lib.BR3RateModel.FiniteBound γ β e :=
    fun e he => (hUF β e).mp (hbase e he)
  obtain ⟨A, δ, hA, hδ, Hgap⟩ := hgap
  by_contra Hfail
  have Hcritical : Submission.Lib.BR3RateModel.CriticalAspect γ β E := by
    refine ⟨hE, ?_⟩
    intro d hd Hbound
    exact Hfail ⟨d, hd, (hUF (β - d) E).mpr Hbound⟩
  obtain ⟨m, hm, _hAm, _hmE, Hm, Hbelow, _Hwitnesses⟩ :=
    Submission.Lib.BR3RateModel.least_aspect_finite_witnesses hγ1 hA hδ
      Hbase ((hUF (β - δ) A).mp Hgap) Hcritical
  apply Submission.br3_positive_least_critical_aspect_exclusion
    Submission.br3_characteristic_plane_affine_decomposition
    hproj γ hγ hγ1 U hU β hβ hβ2 hbase m hm
  · intro d hd Hbound
    exact Hm.2 d hd ((hUF (β - d) m).mp Hbound)
  · intro e he hem
    obtain ⟨d, hd, Hbound⟩ := Hbelow e he hem
    exact ⟨d, hd, (hUF (β - d) e).mpr Hbound⟩
