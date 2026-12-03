/-
Adapted from: here:o204
Native/NativeOutputUniform.lean, session x0749,
commit72fba89e. Uniform original-reference pruning and sampling cutoffs.
-/
import Submission.Lib.K4NativePreparationNumerics.NativePreGeometryUniform
import Submission.Lib.K4NativePreparationNumerics.NativeOutputBudgets

/-! One cutoff, before every supplied path, pays final original-reference
pruning and the seven-direction union bound. -/

namespace Submission.Lib.K4NativePreparationNumerics

open Filter

theorem native_uniform_output_budgets {N source : ℕ → ℝ}
    (hN : Tendsto N atTop atTop)
    (hsource : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, source k ≤ N k ^ δ)
    {ε α : ℝ} (hε : 0 < ε) (hα : α ≤ ε / 4) (q : ℕ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ tolerance : ℝ, 0 ≤ tolerance → tolerance ≤ ε / 320 →
      ∀ᶠ k in atTop, ∀ κ : ℝ, 1 ≤ κ → κ ≤ N k ^ σ →
        let K := nativePreGeometryEnvelope κ (source k) (N k) tolerance
        2304 ≤ K ∧ 3 * κ ≤ K ∧ K ≤ N k ^ (ε / 80) ∧
          nativeOutputStateFloor (N k) K α * nativeOutputReferenceCount (N k) K α +
            (K ^ 20)⁻¹ ≤ κ⁻¹ / 1024 ∧
          686 * ((ENNReal.ofReal (nativeOutputStateFloor (N k) K α))⁻¹ *
            ENNReal.ofReal (16 * (100000 * (κ ^ q * N k ^ ε))⁻¹)) ≤
              (1 / 4 : ENNReal) := by
  obtain ⟨σ, hσ, hgeo⟩ := native_uniform_pre_geometry_envelope hN hsource
    (show 0 < ε / 80 by positivity)
  refine ⟨σ, hσ, ?_⟩
  intro tolerance htolerance htoleranceUpper
  have htol : tolerance ≤ (ε / 80) / 4 := by linarith
  filter_upwards [hgeo tolerance htolerance htol,
    hN.eventually (eventually_ge_atTop (1 : ℝ))] with k hgeok hNk
  intro κ hκ hκpower
  have hNpos : 0 < N k := zero_lt_one.trans_le hNk
  have hκpos : 0 < κ := zero_lt_one.trans_le hκ
  obtain ⟨_, hκK, hKpower⟩ := hgeok κ hκ hκpower
  have hKlarge : 2304 ≤ nativePreGeometryEnvelope κ (source k) (N k) tolerance :=
    (native_pre_geometry_envelope_bounds hκ hNk htolerance).1
  have hKpos : 0 < nativePreGeometryEnvelope κ (source k) (N k) tolerance := by linarith
  have hbudget := native_output_fraction_power_budget q hNk hκ hε.le hKpos.le hKpower hα
  refine ⟨hKlarge, hκK, hKpower,
    native_output_pruning_budget hNpos hκ hKlarge hκK, ?_⟩
  exact native_output_fraction_gp_small hNpos hKpos (by positivity) hbudget

end Submission.Lib.K4NativePreparationNumerics
