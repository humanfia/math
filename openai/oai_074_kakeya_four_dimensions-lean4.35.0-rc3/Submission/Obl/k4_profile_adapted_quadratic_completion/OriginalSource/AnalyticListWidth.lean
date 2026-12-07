/- Adapted from this LOT tree, o283, branch x1017, commit 12abe255e34030f9ba73e13c1fc4628338c19074.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/AnalyticListWidth.lean.
   Only this helper is reused (renamed into our namespace); the refuted o283 theorem is not used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Interface
import Submission.Obl.k4_original_observation_atlas_encoding.Assembly

/-!
# The frozen width from measurable observation lists

When the charts of a narrow family are only known to be listed by a MEASURABLE function of the
terminal observation on a substantial part of their incidences (for instance a list predicted by
the observation's state), the accepted encoding o174 (`k4_original_observation_atlas_encoding`)
replaces the incidences by formatted sub-incidences that carry their own lists. With the
determinant window and the disjointness of the assignments, this is the frozen width.
The output format `(M', D')` is fixed before the tolerance `τ`, as the frozen statement requires.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Lib.K4XInterface
open Submission.Obl.k4_original_observation_atlas_encoding (temperedLaw encoding)
open scoped ENNReal

noncomputable section

/-- **Width from measurable lists.** -/
theorem width_of_measurable_lists (L : ℝ) (hL : 0 < L) (Mν Dν M D : ℕ) :
    ∃ M' D' : ℕ, M ≤ M' ∧ D ≤ D' ∧ ∀ τ : ℝ, 0 < τ → ∃ N₀ : ℝ, 2 ≤ N₀ ∧
    ∀ Nk : ℝ, N₀ ≤ Nk → ∀ (W : ℕ) (ω : Fin W → ℝ) (ν : Fin W → Measure Trajectory)
      (B : Fin W → ℝ) (E : Fin W → Set Incidence), temperedLaw Nk Mν Dν W ω ν B →
    ∀ (m : ℕ) (r : ℕ → ℝ) (T : ℕ → ℕ) (nw : ℕ → ℝ) (Ξ : ℝ) (i : ℕ), i < m →
      r i + 2 * Ξ * L ≤ L →
    ∀ (ε : ℝ) (C₂ : ℕ) (γ₂ : Fin C₂ → Fin W) (j₂ : Fin C₂ → Fin (2 ^ T i))
      (c₂ u₂ : Fin C₂ → Plane) (Q₂ : Fin C₂ → Matrix (Fin 2) (Fin 2) ℝ)
      (R₂ : Fin C₂ → Poly) (A₂ : Fin C₂ → Set Trajectory) (F₂ : Fin C₂ → Set Incidence)
      (lst₂ : Fin W → Observation → Finset (Fin C₂)),
    0 < ε → ε ≤ τ / 4 → ε ≤ 1 / 8 → (C₂ : ℝ) ≤ Nk ^ M →
    (∀ b b', b ≠ b' → γ₂ b = γ₂ b' → j₂ b = j₂ b' → Disjoint (A₂ b) (A₂ b')) →
    (∀ w o, ((lst₂ w o).card : ℝ) ≤ Nk ^ ε) → (∀ w b, MeasurableSet {o | b ∈ lst₂ w o}) →
    (∀ b, gchart Nk M D (Nk ^ ε) (T i) ((j₂ b : ℕ) : ℝ) (r i) (B (γ₂ b)) (E (γ₂ b))
      (c₂ b) (u₂ b) (Q₂ b) (R₂ b) (A₂ b) (F₂ b) True) →
    (∀ b, |Matrix.det (Q₂ b)| * (4 : ℝ) ^ T i ≤ Nk ^ (-(nw i + Ξ * L))) →
    ENNReal.ofReal (Nk ^ (-ε)) ≤ ∑ b, ENNReal.ofReal (ω (γ₂ b)) *
      ((ν (γ₂ b)).prod volume)
        {p | p ∈ F₂ b ∧ b ∈ lst₂ (γ₂ b) (gobs (B (γ₂ b)) (gδ Nk L) p)} →
    ∀ Mi Di : ℕ, M' ≤ Mi → D' ≤ Di →
    Width Nk L W ω ν E B m r T nw Ξ Mi Di τ := by
  obtain ⟨M', D', hM, hD, h⟩ := encoding L hL Mν Dν M D
  refine ⟨M', D', hM, hD, fun τ hτ => ?_⟩
  obtain ⟨N₀, hN₀, hN⟩ := h τ hτ
  refine ⟨N₀, hN₀, fun Nk hNk W ω ν B E hlaw m r T nw Ξ i hi hroom ε C₂ γ₂ j₂ c₂ u₂ Q₂ R₂ A₂
    F₂ lst₂ hε hετ hε8 hC hdisj hcard hmeas hchart hdet hmass Mi Di hMi hDi => ?_⟩
  have hN1 : 1 ≤ Nk := by linarith
  obtain ⟨F', lst', -, hlst', hch', hmass'⟩ := hN Nk hNk W ω ν B E hlaw ε (r i) (T i) C₂ γ₂ j₂
    c₂ u₂ Q₂ R₂ A₂ F₂ lst₂ hε hετ hε8 hC hcard hmeas hchart hmass
  have hτpos : 0 < Nk ^ τ := Real.rpow_pos_of_pos (by linarith) τ
  refine ⟨i, hi, hroom, C₂, γ₂, j₂, c₂, u₂, Q₂, R₂, A₂, F', lst', ?_, hdisj, hlst', ?_, hmass'⟩
  · exact hC.trans (pow_le_pow_right₀ hN1 (hM.trans hMi))
  · intro b
    exact ⟨gchart_mono (hch' b) hN1 hMi hDi hτpos le_rfl
      (le_of_lt (hlaw.2.2.2 (γ₂ b)).2.1) (fun hx => hx), hdet b⟩

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
