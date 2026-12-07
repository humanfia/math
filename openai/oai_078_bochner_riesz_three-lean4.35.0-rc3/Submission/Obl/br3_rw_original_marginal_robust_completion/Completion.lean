import Submission.Obl.br3_rw_original_marginal_robust_completion.Assembly
import Submission.Obl.br3_rw_original_marginal_robust_completion.Parameters

namespace Submission.Obl.br3_rw_original_marginal_robust_completion

open Finset

/-- Fixed-pair weighted projection estimates complete the chart while keeping
its original marginals and choosing zeta before the later density loss. -/
theorem completion : ∀ s d a b g : ℝ, 0 < s → s ≤ 1 → 0 < d → d ≤ 2 →
    0 < a → a < 1 → Weighted s d a → ∀ h : ℝ, 0 < h →
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ ε : ℝ, 0 < ε → ∃ θ D : ℝ, 0 < θ ∧ 0 < D ∧
    ∀ r : ℝ, 0 < r → r < D → r < 1 →
    ∀ (X : Finset Plane) (μ : Plane → ℝ) (B : Finset ℕ) (w ω : ℕ → ℝ)
      (F : ℕ → Finset Plane),
    Chart a b g (h / 2) θ r X μ B w ω F → NC s d θ r X μ B w ω →
    ∃ G : ℕ → Finset Plane, (∀ k ∈ B, G k ⊆ F k) ∧
      Chart a b g h ε r X μ B w ω G ∧ Robust a h ζ r X μ B w ω G := by
  intro s d a b g hs hs1 hd hd2 ha ha1 HW h hh
  obtain ⟨η, DW, hη, hDW, H⟩ := HW (h / 4) (by positivity)
  let ζ := η / 8
  have hζ : 0 < ζ := by dsimp only [ζ]; positivity
  have hζη : 4 * ζ ≤ η := by dsimp only [ζ]; linarith
  refine ⟨ζ, hζ, ?_⟩
  intro ε hε
  obtain ⟨θ, D₁, hθ, hD₁, hθε, hθη, hsmall⟩ :=
    exists_completion_parameters η h ζ ε hη hh hζ hε hζη
  refine ⟨θ, min DW D₁, hθ, lt_min hDW hD₁, ?_⟩
  intro r hr hrD hr1 X μ B w ω F HF HN
  obtain ⟨hbudget, hproj⟩ := hsmall r hr (lt_of_lt_of_le hrD (min_le_right _ _)) hr1
  have hcost : (r * r) ^ (-θ) ≤ r ^ (-η) := by
    rw [Real.mul_rpow hr.le hr.le, ← Real.rpow_add hr]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1.le (by linarith)
  have hpower : (r * r) ^ ζ = r ^ (2 * ζ) := by
    rw [Real.mul_rpow hr.le hr.le, ← Real.rpow_add hr]
    congr 1
    ring
  have hWbudget : r ^ η ≤ ((r * r) ^ ζ) * ((r * r) ^ ζ) := by
    rw [hpower, ← Real.rpow_add hr]
    apply Real.rpow_le_rpow_of_exponent_ge hr hr1.le
    linarith
  exact complete_at_parameters hr hr1 hh.le hθε hbudget hWbudget (hproj a) hcost
    (H r hr (lt_of_lt_of_le hrD (min_le_left _ _))) X μ B w ω F HF HN

end Submission.Obl.br3_rw_original_marginal_robust_completion
