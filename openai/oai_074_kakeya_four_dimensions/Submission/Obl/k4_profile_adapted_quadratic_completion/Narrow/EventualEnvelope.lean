import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.CompletionParameters
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.T1Constants
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreclassSafeRadius

/-! A single eventual threshold pays every fixed envelope and clock constant. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
open MeasureTheory Set Filter
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
  (ProblemData preclassSafeRadiusConstant preclassAmplitudeConstant)
noncomputable section
set_option autoImplicit false

def completionEnvelopeConstant (d₁ CT1 : ℝ) (m : ℕ) : ℝ :=
  max 1936 (max preclassSafeRadiusConstant
    (max (64 * (m : ℝ)) (max CT1 (preclassAmplitudeConstant d₁))))

theorem completionEnvelope_bounds {d₁ CT1 H : ℝ} {m : ℕ}
    (hH : completionEnvelopeConstant d₁ CT1 m ≤ H) :
    1936 ≤ H ∧ preclassSafeRadiusConstant ≤ H ∧ 64 * (m : ℝ) ≤ H ∧
      CT1 ≤ H ∧ preclassAmplitudeConstant d₁ ≤ H := by
  unfold completionEnvelopeConstant at hH
  rcases max_le_iff.mp hH with ⟨ha,hb⟩
  rcases max_le_iff.mp hb with ⟨hc,hd⟩
  rcases max_le_iff.mp hd with ⟨he,hf⟩
  rcases max_le_iff.mp hf with ⟨hg,hh⟩
  exact ⟨ha,hc,he,hg,hh⟩

theorem eventual_completion_envelope {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
    {lam εOut ρ Ξ : ℝ} (hlam : 0 < lam) (hε : 0 < εOut) (hρ : 0 < ρ) (hΞ : 0 < Ξ)
    (d₁ CT1 Nout : ℝ) (m : ℕ) :
    ∀ᶠ k in atTop,
      completionEnvelopeConstant d₁ CT1 m ≤ d.N k ^ lam ∧ d.K k ≤ d.N k ^ lam ∧
      128 ≤ d.N k ^ (Ξ * d.L) ∧ 8 ≤ d.N k ^ (d.L / 16) ∧
      4 ≤ d.N k ^ (ρ * Ξ * d.L / 2) ∧ 2 ≤ d.N k ^ (εOut / 8) ∧ Nout ≤ d.N k := by
  have hL : 0 < d.L := hd.2.2.2.1
  have hH := ((tendsto_rpow_atTop hlam).comp hd.2.1).eventually
    (eventually_ge_atTop (completionEnvelopeConstant d₁ CT1 m))
  have hK := hd.2.2.1.2 lam hlam
  have hclock := ((tendsto_rpow_atTop (by positivity : 0 < Ξ * d.L)).comp hd.2.1).eventually
    (eventually_ge_atTop 128)
  have hwidth := ((tendsto_rpow_atTop (by positivity : 0 < d.L / 16)).comp hd.2.1).eventually
    (eventually_ge_atTop 8)
  have hlight := ((tendsto_rpow_atTop (by positivity : 0 < ρ * Ξ * d.L / 2)).comp hd.2.1).eventually
    (eventually_ge_atTop 4)
  have hterminal := ((tendsto_rpow_atTop (by positivity : 0 < εOut / 8)).comp hd.2.1).eventually
    (eventually_ge_atTop 2)
  have hout := hd.2.1.eventually (eventually_ge_atTop Nout)
  filter_upwards [hH,hK,hclock,hwidth,hlight,hterminal,hout] with k h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1,h2,h3,h4,h5,h6,h7⟩

theorem profile_gap_budget {d₁ ρ Ξ L δ₀ : ℝ} (hd₁ : d₁ < 1)
    (hρ : 0 < ρ) (hΞ : 0 < Ξ) (hL : 0 < L)
    (hδ : δ₀ ≤ ((1 - d₁) * ρ / 1000000) * Ξ) :
    0 < (1 - d₁) * (ρ * Ξ * L) ∧ δ₀ * L ≤ (1 - d₁) * (ρ * Ξ * L) / 1000 := by
  have hg : 0 < (1 - d₁) * (ρ * Ξ * L) := by positivity
  have hh := mul_le_mul_of_nonneg_right hδ hL.le
  refine ⟨hg,?_⟩
  nlinarith only [hh,hg]
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
