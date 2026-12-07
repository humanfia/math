/-
Adapted from: here:o204
Original file: Submission/Obl/k4_uniform_sampled_isotropic_branches/Native/NativePreGeometryUniform.lean.
Any earlier attribution is retained below.
-/
import Submission.Lib.K4NativePreparationNumerics.NativeValueCapNumerics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The original source subpower factor and every future path factor fit
one geometry exponent, with a cutoff before the path and any later data.
The density tolerance can still be chosen after this exponent is fixed. -/

namespace Submission.Lib.K4NativePreparationNumerics

open Filter

theorem native_uniform_pre_geometry_envelope {N source : ℕ → ℝ}
    (hN : Tendsto N atTop atTop)
    (hsource : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, source k ≤ N k ^ δ)
    {budget : ℝ} (hbudget : 0 < budget) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ tolerance : ℝ, 0 ≤ tolerance → tolerance ≤ budget / 4 →
      ∀ᶠ k in atTop, ∀ κ : ℝ, 1 ≤ κ → κ ≤ N k ^ σ →
        2 ≤ nativePreGeometryEnvelope κ (source k) (N k) tolerance ∧
        3 * κ ≤ nativePreGeometryEnvelope κ (source k) (N k) tolerance ∧
        nativePreGeometryEnvelope κ (source k) (N k) tolerance ≤ N k ^ budget := by
  let σ := budget / 4
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hconstant : ∀ᶠ k in atTop, 2304 ≤ N k ^ σ :=
    ((tendsto_rpow_atTop hσ).comp hN).eventually (eventually_ge_atTop 2304)
  refine ⟨σ, hσ, ?_⟩
  intro tolerance htolerance htolUpper
  filter_upwards [hconstant, hsource σ hσ, hN.eventually (eventually_ge_atTop (1 : ℝ))]
    with k hconst hsourcek hNk
  intro κ hκ hκpower
  obtain ⟨hlarge, hκE, _, _⟩ := native_pre_geometry_envelope_bounds hκ hNk htolerance
  refine ⟨by linarith, hκE, ?_⟩
  apply native_pre_geometry_envelope_power hNk hκpower hsourcek hconst
  dsimp only [σ] at htolUpper ⊢
  linarith

end Submission.Lib.K4NativePreparationNumerics
