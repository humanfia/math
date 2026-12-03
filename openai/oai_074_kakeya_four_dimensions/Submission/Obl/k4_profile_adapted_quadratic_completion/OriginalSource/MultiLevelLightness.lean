/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/MultiLevelLightness.lean.
Concrete all-depth lightness follows from the exact direct exit; earlier provenance retained. -/
/- Adapted from this LOT tree, o283, branch x1017, commit 12abe255e34030f9ba73e13c1fc4628338c19074.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/MultiLevelLightness.lean.
   Retains only the concrete heavy-group dichotomy, which does not assume the old tolerance. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.LocalGroupCandidate

/-!
# Lightness at every deep packet and every precision

x1015's `direct_candidate_of_local_heavy_group` turns a heavy intercept group into the frozen
direct candidate at ANY original packet below the atlas level, at ANY precision `ag ≥ Ξ` and
group width whose fit budget closes. So the failure of the direct candidate gives lightness of
every such group simultaneously, not only at the group depth. `multiLevelLight` records this
stronger conclusion without assuming any profile tolerance or geometric filling.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

/-- Every admissible intercept group of every deep original packet is light, at every
precision whose fit budget closes. -/
def AtlasData.multiLevelLight {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (Nk L ρ Ξ d₁ τ α e : ℝ) (ν : Fin W → Measure Trajectory) (H : Fin W → Set Incidence) :
    Prop :=
  ∀ (v : Fin a.n) (b : Fin p.C), p.world (a.original v) = p.world b → a.level ≤ p.lev b →
    ∀ (ag width : ℝ) (g : ℤ), Ξ ≤ ag → ag ≤ 1 / 8 → p.r (p.lev b) + 2 * ag * L ≤ L →
      0 < width → width ≤ 1 → p.r a.level ≤ p.r (p.lev b) + ag * L →
      Nk ^ α * delta Nk (p.r a.level + e *
          (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk)) + width / 2 ≤
        Nk ^ (ρ * Ξ * L + τ) * delta Nk (p.r (p.lev b) + ag * L) →
      ((ν (p.world b)).prod volume) (a.localGroupEvent H v b width g) <
        ENNReal.ofReal (Nk ^ (-((d₁ * ag + ρ * Ξ) * L) - τ) / (2 : ℝ) ^ p.T (p.lev b)) *
          ν (p.world b) (p.assigned b)

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df 2 α e H)

include hp ha in
/-- **Direct candidate or lightness at every depth.** -/
theorem direct_candidate_or_multiLevelLight (hNk : 2 ≤ Nk)
    (hν : ∀ w, IsProbabilityMeasure (ν w)) (hB : ∀ w, 0 < B w)
    {Mc : ℕ} (hMc : 3 * Mf + 9 ≤ Mc) (d₁ ρ τ : ℝ)
    (hpower : Nk ^ α ≤ Nk ^ (ρ * Ξ * L + τ)) :
    DirectCandidate Nk L W ν B Mc d₁ ρ Ξ τ p.r p.T p.C p.lev p.world p.bin p.assigned H ∨
      a.multiLevelLight Nk L ρ Ξ d₁ τ α e ν H := by
  by_cases hlight : a.multiLevelLight Nk L ρ Ξ d₁ τ α e ν H
  · exact Or.inr hlight
  · left
    simp only [AtlasData.multiLevelLight, not_forall, not_lt] at hlight
    obtain ⟨v, b, hw, hlev, ag, width, g, hgain, hag, hroom, hwidth, hwidth1, hdepth, hfit,
      hmass⟩ := hlight
    exact direct_candidate_of_local_heavy_group hp ha hNk hν hB v b hw hlev hMc d₁ ρ τ ag
      width g hgain hag hroom hwidth hwidth1 hpower hdepth hfit hmass

end Actual


end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
