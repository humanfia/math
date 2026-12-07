import Submission.Obl.br3_fixed_shape_cap_standardization.Estimates

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset
open Submission.Lib.BR3Transport

namespace Shape

abbrev UnitCase := Submission.Obl.br3_fixed_shape_cap_standardization.UnitCase

end Shape

/-- The rate parameter changes only the additive conclusion, with the cap
weights still fixed at `γ`. -/
def UniformRate (γ β E : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 → Shape.UnitCase γ (β - γ + κ) E ρ

/-- Coarsening a terminal aperture to aspect zero loses exactly its aspect
weight. The same precision threshold works throughout the aspect interval. -/
theorem zero_aspect_extension {γ β E : ℝ} (hγ : γ ≤ 1)
    (H : UniformRate γ β 0) : UniformRate γ (β + (1 - γ) * E) E := by
  intro κ hκ
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := H κ hκ
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hρsmall
  have hρ1 : ρ ≤ 1 := (hρsmall.trans_le (min_le_right _ _)).le
  intro a ha haE n m p μ ν V A₀ c r z w h hp hprob hrow hcol hnorm hc hsep hcompat hroot
  have hcomp : ∀ i j, 0 < p i j →
      |((V i - z j) * r j).re| ≤ 1 ∧
      |((V i - z j) * r j).im| ≤ ρ ^ (0 : ℝ) ∧
      |((A₀ i + c j • V i - w j) * r j).re| ≤ ρ ∧
      |((A₀ i + c j • V i - w j) * r j).im| ≤ ρ ^ ((0 : ℝ) + 1) := by
    intro i j hij
    obtain ⟨hv₁, hv₂, hx₁, hx₂⟩ := hcompat i j hij
    refine ⟨hv₁, hv₂.trans ?_, hx₁, hx₂.trans ?_⟩
    · exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1 ha
    · exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  have hroot₀ : ∀ B A : ℝ, ∀ R Z W : ℂ, 0 ≤ B → B ≤ A → A ≤ 1 + (0 : ℝ) →
      ‖R‖ = 1 →
      ∑ i ∈ univ.filter (fun i =>
        |((V i - Z) * R).re| ≤ ρ ^ B ∧ |((V i - Z) * R).im| ≤ ρ ^ A ∧
        |((A₀ i - W) * R).re| ≤ ρ ^ B ∧ |((A₀ i - W) * R).im| ≤ ρ ^ A), μ i ≤
          ρ ^ ((1 + γ) * B + (1 - γ) * A - h) := by
    intro B A R Z W hB hBA hA hR
    exact hroot B A R Z W hB hBA (by linarith) hR
  have hh := Hρ ρ hρ hρsmall 0 le_rfl le_rfl n m p μ ν V A₀ c r z w h
    hp hprob hrow hcol hnorm hc hsep hcomp hroot₀
  have haweight := mul_le_mul_of_nonneg_left haE (sub_nonneg.mpr hγ)
  nlinarith only [hh, haweight]

/-- A strict improvement at aspect zero already supplies a strict improvement
on a positive aspect interval. -/
theorem small_aspect_gap_of_zero_gap {γ β : ℝ} (hγ : γ < 1)
    (H : ∃ δ : ℝ, 0 < δ ∧ UniformRate γ (β - δ) 0) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ UniformRate γ (β - δ) A := by
  obtain ⟨δ, hδ, Hδ⟩ := H
  let A := δ / (2 * (1 - γ))
  have hA : 0 < A := div_pos hδ (by linarith)
  refine ⟨A, δ / 2, hA, half_pos hδ, ?_⟩
  have H' := zero_aspect_extension (E := A) hγ.le Hδ
  have heq : β - δ + (1 - γ) * A = β - δ / 2 := by
    dsimp [A]
    field_simp [ne_of_gt (sub_pos.mpr hγ)]
    ring
  rwa [heq] at H'

end Submission.Obl.br3_isotropic_uniform_rate_gap
