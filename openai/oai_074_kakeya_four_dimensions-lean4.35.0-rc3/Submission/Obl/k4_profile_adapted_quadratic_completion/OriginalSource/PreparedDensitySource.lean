/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/PreparedDensitySource.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/PreparedDensitySource.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.DensitySource

/-! Simultaneous fixed-density goodness and full original references. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

/-- One actual original source, prepared before any intercept selection. -/
structure PreparedDensitySource (d : ProblemData) (k : ℕ)
    (p : OriginalPath (d.W k)) (a : AtlasData p) (H : Fin (d.W k) → Set Incidence)
    (m : ℕ) (α S τ : ℝ) (R U : Finset ℝ) where
  law : Measure (Fin a.n × Incidence)
  dominated : law ≤ a.originalSourceLaw (d.ω k) (d.ν k) H
  mass : ENNReal.ofReal (d.N k ^ (-α) * p.κ⁻¹ / 32) ≤ law univ
  supported : ∀ᵐ z ∂law, z.2 ∈ a.counted z.1 ∩ H (p.world (a.original z.1))
  pure : ∀ᵐ z ∂law, ∀ r ∈ insert d.L R,
    ENNReal.ofReal (d.N k ^ (-d.f r - τ)) ≤
      d.g k (p.world (a.original z.1)) r
        (observation (d.B k (p.world (a.original z.1))) (delta (d.N k) r) z.2) ∧
      d.g k (p.world (a.original z.1)) r
        (observation (d.B k (p.world (a.original z.1))) (delta (d.N k) r) z.2) ≤
      ENNReal.ofReal (d.N k ^ (-d.f r + τ))
  angular : ∀ᵐ z ∂law, ∀ u ∈ U,
    d.G k (p.world (a.original z.1)) u
      (observation (d.B k (p.world (a.original z.1))) (delta (d.N k) d.L) z.2,
        fun j => ⌊planarVelocity z.2.1 j / delta (d.N k) u⌋) ≤
      ENNReal.ofReal (d.N k ^ (-S * u + 2 * τ)) *
        d.g k (p.world (a.original z.1)) d.L
          (observation (d.B k (p.world (a.original z.1))) (delta (d.N k) d.L) z.2)
  floors : ∀ z : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α),
    law (originalPairEvent z) = 0 ∨
      densityFloorCutoff (d.N k) p.κ α m * originalReference p (d.ω k) (d.ν k) z.1 ≤
        law (originalPairEvent z)

/-- The literal problem and atlas supply all preparation inputs. The grid
precedes the exceptional exponent; the same retained measure has density
goodness and simultaneous floors against the FULL original references. -/
theorem eventual_prepared_density_source {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
    (R U : Finset ℝ) (hR : ∀ r ∈ R, 0 ≤ r ∧ r ≤ d.L)
    (hU : ∀ u ∈ U, 0 < u ∧ u ≤ η * d.L) {τ : ℝ} (hτ : 0 < τ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ k in atTop,
      ∀ (m Mp Dp : ℕ) (κ₁ δ₀ : ℝ) (s : ℕ → ℝ)
        (p : OriginalPath (d.W k)) (a : AtlasData p)
        (H : Fin (d.W k) → Set Incidence) (Ξ : ℝ) (Mf Df q : ℕ) (α e : ℝ),
      p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σ →
      a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df q α e H →
      α ≤ a₀ → 0 < m → (∀ w, MeasurableSet (H w)) →
      Nonempty (PreparedDensitySource d k p a H m α S τ R U) := by
  obtain ⟨a₀, ha₀, σ, hσ, hbudget⟩ := eventual_density_mask_budget hd R U hR hU hτ
  obtain ⟨M, D, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  refine ⟨a₀, ha₀, σ, hσ, ?_⟩
  filter_upwards [hbudget] with k hk
  intro m Mp Dp κ₁ δ₀ s p a H Ξ Mf Df q α e hp ha hα hm hH
  let Bad := Submission.Obl.k4_balanced_native_packet_transport.UWE.densityPreparationBad
    d S R U τ k
  have hcost := hk α p.κ hα (zero_lt_one.trans_le hp.one_le_slack) hp.slack_le
  have hBad : ∀ w, MeasurableSet (Bad w) :=
    hd.measurableSet_densityPreparationBad R U hR hU τ k
  obtain ⟨ρ, hρ, hmass, hsupp, hfloor⟩ := exists_prepared_original_source_avoiding hp ha
    (by linarith only [hd.1 k]) hm
    (fun w => ((hdata k).2.2.2.1 w).1) (hdata k).2.1 (hdata k).2.2.1
    hH Bad hBad hcost
  refine ⟨⟨ρ, hρ.trans Measure.restrict_le_self, hmass,
    hsupp.mono (fun _ hz => hz.1), ?_, ?_, hfloor⟩⟩
  · filter_upwards [hsupp] with z hz
    exact fun r hr => d.pure_density_band_of_not_bad S R U τ k _ z.2 hz.2 hr
  · filter_upwards [hsupp] with z hz
    exact fun u hu => d.angular_ratio_of_not_bad S R U τ k _
      (by linarith only [hd.1 k]) z.2 hz.2 hu

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
