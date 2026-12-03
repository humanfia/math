import Mathlib
import ChallengeDeps
import Submission.Obl.br3_endpoint_expansion.SymbolBounds
set_option linter.unusedVariables false

/-!
# `Submission.br3_endpoint_expansion`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_endpoint_expansion`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_endpoint_expansion/`
belong to this obligation.
-/

open Submission.Obl.br3_endpoint_expansion in
theorem Submission.br3_endpoint_expansion : ∀ δ : ℝ, 0 < δ → ∃ bp bm : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) bp ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) bm ∧ (∀ R : ℝ, (∫ z in (-1 : ℝ)..1, (((1 - z ^ 2) ^ (δ + 1) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((R * z : ℝ) : ℂ))) = Complex.exp (2 * Real.pi * Complex.I * (R : ℂ)) * bp R + Complex.exp (-(2 * Real.pi * Complex.I * (R : ℂ))) * bm R) ∧ ∀ j : ℕ, ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ‖iteratedDeriv j bp R‖ ≤ C * R ^ (-2 - δ - (j : ℝ)) ∧ ‖iteratedDeriv j bm R‖ ≤ C * R ^ (-2 - δ - (j : ℝ)) := by
  intro δ hδ
  have hβ : 0 ≤ δ + 1 := by linarith
  have hcm : (-(2 * Real.pi * Complex.I : ℂ)).re = 0 := by simp
  have hcnm : 1 ≤ ‖(-(2 * Real.pi * Complex.I : ℂ))‖ := by
    simpa only [norm_neg] using one_le_norm_two_pi_I
  refine ⟨endpointAmplitude (δ + 1) (-(2 * Real.pi * Complex.I)),
    endpointAmplitude (δ + 1) (2 * Real.pi * Complex.I),
    contDiff_endpointAmplitude hβ _ hcm,
    contDiff_endpointAmplitude hβ _ two_pi_I_re, ?_, ?_⟩
  · intro R
    exact endpointAmplitude_decomposition hβ (2 * Real.pi * Complex.I) R
  · intro j
    obtain ⟨Cp, hCp, hbp⟩ := endpointAmplitude_symbol_bound hβ
      (-(2 * Real.pi * Complex.I)) hcm hcnm j
    obtain ⟨Cm, hCm, hbm⟩ := endpointAmplitude_symbol_bound hβ
      (2 * Real.pi * Complex.I) two_pi_I_re one_le_norm_two_pi_I j
    refine ⟨max Cp Cm, ?_⟩
    intro R hR
    have he : -(δ + 1) - 1 - (j : ℝ) = -2 - δ - (j : ℝ) := by ring
    have hp := hbp R hR
    have hm := hbm R hR
    rw [he] at hp hm
    have hpow : 0 ≤ R ^ (-2 - δ - (j : ℝ)) := Real.rpow_nonneg (by linarith) _
    exact ⟨hp.trans (mul_le_mul_of_nonneg_right (le_max_left Cp Cm) hpow),
      hm.trans (mul_le_mul_of_nonneg_right (le_max_right Cp Cm) hpow)⟩
