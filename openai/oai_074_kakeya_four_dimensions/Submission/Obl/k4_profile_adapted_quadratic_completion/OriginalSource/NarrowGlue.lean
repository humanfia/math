/- The reduction below follows the shape of this LOT tree's o283 glue
   (branch x1017, commit 12abe255e34030f9ba73e13c1fc4628338c19074,
   Submission/Obl/k4_quadratic_original_reference_completion/MultiLevelLightness.lean,
   `statement283_of_multiLevelLightnessToWidth`), restated for o290's repaired tolerance
   `δ₀ ≤ θ * Ξ` and for the regime `ρ < 1/2` left open by `Reduction.assertion_of_small_rho`. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.MultiLevelLightness
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.DensitySource
import Submission.Obl.k4_profile_adapted_quadratic_completion.Reduction

/-!
# o290 modulo the narrow side

The frozen o290 statement was reduced by `Reduction.assertion_of_small_rho` to the regime
`ρ < 1/2`. Here that regime is reduced further, by the heavy-group direct exit
`direct_candidate_or_multiLevelLight`, to one geometric statement,
`MultiLevelLightnessToWidth`: for the literal problem, path, potential atlas and `H`, lightness
of every admissible intercept group of every deep original packet, at every precision, gives
the frozen width or a frozen candidate.

`MultiLevelLightnessToWidth` keeps every frozen quantifier of o290 in place, including the
repaired profile tolerance: it chooses `e0` and `θ ≤ (1 - d₁) ρ / 1000` after `D`, `J`, the jet
bound and `e`, and it may use `δ₀ ≤ θ Ξ` and `ρ < 1/2`. The glue only intersects thresholds:
`M₀ = max M₀(B) (3 Mf + 9)` for the direct candidate's coefficients, and
`α = min α(B) (ρ Ξ L)` so that the heavy-group exit's power budget closes.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

/-- **The narrow side, as one statement.** Lightness of every intercept group in every deep
original packet, at every precision, forces the frozen width or a frozen candidate. -/
def MultiLevelLightnessToWidth : Prop :=
  MultilinearKakeya → ∀ cc : ℕ, 1 ≤ cc → ∀ d₁ κ₁ S η ρ : ℝ, 0 ≤ d₁ → d₁ < 1 → 0 < κ₁ →
    κ₁ ≤ 1 → 0 < S → 0 < η → 0 < ρ → ρ < 1 / 2 → d₁ + ρ < 1 → ∃ Dc : ℕ, ∀ D : ℕ, Dc ≤ D →
    ∀ J : ℕ, 1 ≤ J → JetBound D J → ∀ e : ℝ, 0 < e → e ≤ 1 / 8 →
    ∃ e0 θ : ℝ, 0 < e0 ∧ 0 < θ ∧ θ ≤ (1 - d₁) * ρ / 1000 ∧
    ∀ (m : ℕ) (s : ℕ → ℝ) (Ξ δ₀ u0 : ℝ), Grid κ₁ ρ m s Ξ δ₀ u0 → δ₀ ≤ θ * Ξ → Ξ ≤ e0 →
      Ξ ≤ e * κ₁ ^ 2 / 64 →
    ∀ d : ProblemData, d.Valid S η →
      (∀ r : ℝ, 0 ≤ r → r ≤ d.L → |d.f r - d.f 0 - d₁ * r| ≤ δ₀ * d.L) →
    ∀ Mp Dp Mf Df : ℕ, ∃ M₀ D₀ : ℕ, ∀ Mi Di : ℕ, M₀ ≤ Mi → D₀ ≤ Di → ∀ τ : ℝ, 0 < τ →
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ k in atTop,
      ∀ α' : ℝ, 0 < α' → α' ≤ α →
      ∀ (p : OriginalPath (d.W k)) (a : AtlasData p) (H : Fin (d.W k) → Set Incidence),
      p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σ →
      (∀ w, MeasurableSet (H w) ∧
        H w ⊆ {q | ∃ b : Fin p.C, p.lev b = m - 1 ∧ p.world b = w ∧ q ∈ p.counted b}) →
      ENNReal.ofReal (p.κ⁻¹ / 2) ≤
        ∑ w, ENNReal.ofReal (d.ω k w) * ((d.ν k w).prod volume) (H w) →
      a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α' e H →
      a.multiLevelLight (d.N k) d.L ρ Ξ d₁ τ α' e (d.ν k) H →
      Width (d.N k) d.L (d.W k) (d.ω k) (d.ν k) (d.E k) (d.B k) m p.r p.T p.nw Ξ Mi Di τ ∨
        Candidate cc J D (d.N k) d.L (d.W k) (d.ν k) (d.B k) Mi d₁ ρ Ξ τ p.r p.T p.C p.lev
          p.world p.bin p.assigned H

/-- **The small-`ρ` regime from the narrow side.** The direct branch is the heavy-group exit
`direct_candidate_or_multiLevelLight`; everything else is the choice of thresholds. -/
theorem smallRho_of_multiLevelLightnessToWidth (hB : MultiLevelLightnessToWidth) :
    SmallRhoAssertion := by
  intro hmk cc hcc d₁ κ₁ S η ρ hd₁ hd₁1 hκ₁ hκ₁1 hS hη hρ hρhalf hsum
  obtain ⟨Dc, hDc⟩ := hB hmk cc hcc d₁ κ₁ S η ρ hd₁ hd₁1 hκ₁ hκ₁1 hS hη hρ hρhalf hsum
  refine ⟨Dc, fun D hD J hJ hjet e he he8 => ?_⟩
  obtain ⟨e0B, θB, he0B, hθB, hθB1, hBe⟩ := hDc D hD J hJ hjet e he he8
  refine ⟨min e0B (1 / 8), θB, lt_min he0B (by norm_num), min_le_right _ _, hθB, hθB1, ?_⟩
  intro m s Ξ δ₀ u0 hgrid hratio hΞe0 hΞe
  intro N K L dd W ω ν E P B f g G hprob hprofile Mp Dp Mf Df
  let pd : ProblemData := ⟨N, K, L, dd, W, ω, ν, E, P, B, f, g, G⟩
  have hpd : pd.Valid S η := hprob
  have hL : 0 < L := hpd.2.2.2.1
  have hΞ : 0 < Ξ := hgrid.2.1
  obtain ⟨Mν, Dν, hdata⟩ := hpd.2.2.2.2.2.2.2.2.1
  obtain ⟨M₀B, D₀B, hBf⟩ := hBe m s Ξ δ₀ u0 hgrid hratio (hΞe0.trans (min_le_left _ _)) hΞe
    pd hpd hprofile Mp Dp Mf Df
  refine ⟨max M₀B (3 * Mf + 9), D₀B, fun Mi Di hMi hDi τ hτ => ?_⟩
  obtain ⟨αB, hαB, hαB1, σB, hσB, hevB⟩ :=
    hBf Mi Di ((le_max_left _ _).trans hMi) hDi τ hτ
  -- the tolerance must also make the power budget of the heavy-group exit close
  have hρΞ : 0 < ρ * Ξ * L := by positivity
  refine ⟨min αB (ρ * Ξ * L), lt_min hαB hρΞ, (min_le_left _ _).trans hαB1, σB, hσB, ?_⟩
  have hNk2 : ∀ k, 2 ≤ N k := hpd.1
  obtain ⟨k₀, hk₀⟩ := hevB.exists_forall_of_atTop
  refine ⟨k₀, fun k hk r T nw κ C lev par γ j c u Q R A F lst hpath H hH hHmass hatlas => ?_⟩
  let p : OriginalPath (W k) := ⟨r, T, nw, κ, C, lev, par, γ, j, c, u, Q, R, A, F, lst⟩
  have hp : p.Valid 0 (N k) L (ω k) (ν k) (E k) (B k) f κ₁ m s δ₀ Mp Dp σB := hpath
  obtain ⟨a, ha⟩ := (potentialAtlas_iff p (N k) L (ω k) (ν k) (E k) (B k) m s Ξ Mf Df 2
    (min αB (ρ * Ξ * L)) e H).mp hatlas
  have hpower : N k ^ (min αB (ρ * Ξ * L)) ≤ N k ^ (ρ * Ξ * L + τ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [hNk2 k])
      ((min_le_right _ _).trans (by linarith))
  rcases direct_candidate_or_multiLevelLight hp ha (hNk2 k)
      (fun w => ((hdata k).2.2.2.1 w).1) (fun w => ((hdata k).2.2.2.1 w).2.1)
      ((le_max_right _ _).trans hMi) d₁ ρ τ hpower with hc | hl
  · exact Or.inr (Or.inl hc)
  · exact hk₀ k hk (min αB (ρ * Ξ * L)) (lt_min hαB hρΞ) (min_le_left _ _) p a H hp hH hHmass
      ha hl

/-- **o290 from the narrow side.** -/
theorem assertion_of_multiLevelLightnessToWidth (hB : MultiLevelLightnessToWidth) :
    Model.Assertion :=
  assertion_of_small_rho (smallRho_of_multiLevelLightnessToWidth hB)

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
