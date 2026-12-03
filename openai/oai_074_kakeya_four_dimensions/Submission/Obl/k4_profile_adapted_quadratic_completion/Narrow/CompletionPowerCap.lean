import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.CompletionStageFacts
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PowerShadedCellCap
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.S2ComparisonClock

/-! The actual completion data supplies every premise of the shaded power cap. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
open MeasureTheory Set
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_initial_horizon_bound (actualBaseCell)
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem CompletionSourceData.power_cap {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
    {k m Mp Dp Mf Df Djet J : ℕ} {p : OriginalPath (d.W k)}
    {κ₁ ρ Ξ δ₀ u d₁ σ α e εOut εT1 ζ lam CT1 Nout : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
    (hg : Grid κ₁ ρ m s Ξ δ₀ u)
    (hd₁ : 0 ≤ d₁) (hd₁1 : d₁ < 1) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hprofile : ∀ r, 0 ≤ r → r ≤ d.L → |d.f r-d.f 0-d₁*r| ≤ δ₀*d.L)
    (hDjet : 578 ≤ Djet) (hjet : JetBound Djet J)
    (num : CompletionNumerics hd ρ Ξ δ₀ d₁ Mp Mf Df J εOut εT1 ζ lam)
    (hσ : σ ≤ lam) (hα : 0 < α)
    (hH : ∀ w, MeasurableSet (H w) ∧ H w ⊆ {z | ∃ b : Fin p.C,
      p.lev b = m-1 ∧ p.world b = w ∧ z ∈ p.counted b})
    (hlight : a.multiLevelLight (d.N k) d.L ρ Ξ d₁ lam α e (d.ν k) H)
    (data : CompletionSourceData hp ha S ρ lam d₁ CT1 εOut Nout J) :
    ∀ (flat : ℝ) (E : Set ((Fin a.n × Trajectory) × ℝ)), MeasurableSet E →
      (∀ z ∈ E, z.1.2 ∈ a.assigned z.1.1) →
      ENNReal.ofReal flat • ((a.trajectoryReference (d.ω k) (d.ν k)).prod volume).restrict E ≤
        data.source.final.map a.clockEncoding →
      ∀ v : Fin a.n, 0 < d.ω k (p.world (a.original v)) →
      ∀ (code : ℤ) (Sl : Set Trajectory) (cell : ℕ × (Fin 2 → ℤ)),
      (((ENNReal.ofReal flat • d.ν k (p.world (a.original v))).restrict Sl).prod volume).real
        (shadedClassSection a (narrowClassWidth (d.N k) α data.scales.depth) E (v,code) ∩
          actualBaseCell data.scales.mesh
            (nativePlankStart (originalPlankFrame p (a.original v)))
            (nativePlankSpeed (originalPlankFrame p (a.original v))) ⁻¹' {cell}) ≤
        (originalClockLength p (a.original v))^2 *
          d.N k^(-d.f data.scales.depth-((1-d₁)*(ρ*Ξ*d.L))/4) /
            (data.scales.mesh : ℝ)^3 := by
  have hN1 : 1 ≤ d.N k := (by norm_num : (1 : ℝ) ≤ 2).trans (hd.1 k)
  have hL : 0 < d.L := hd.2.2.2.1
  have hΞ : 0 < Ξ := hg.2.1
  obtain ⟨_,_,h12lam,h7lam,_⟩ := num.geometric_budgets hd₁ hd₁1 hρ hρ1 hΞ hL hσ
  obtain ⟨hH1936,_,_,_,hconstH⟩ := completionEnvelope_bounds data.envelope
  have hκH : p.κ ≤ d.N k^lam := hp.slack_le.trans
    (Real.rpow_le_rpow_of_exponent_le hN1 hσ)
  have hαH : d.N k^α ≤ d.N k^lam :=
    Real.rpow_le_rpow_of_exponent_le hN1 data.alpha_envelope
  have hδL : 0 ≤ δ₀*d.L := mul_nonneg hg.2.2.2.1.le hL.le
  have hGainLe := completion_gain_le_clock_gain hd₁ hρ.le hρ1 hΞ.le hL.le
  have hCmpExp := comparison_exponent_budget (mul_nonneg hΞ.le hL.le)
    hGainLe num.profile_cost num.lam_gain
  have hCmp := data.scales.comparison_clock_from_budget hp ha hN1 hL.le
    data.alpha_envelope (by simpa only [mul_assoc] using hCmpExp)
  exact data.source.power_shaded_class_cell_cap hd hp ha hlight
    hd₁ hd₁1 hρ.le hρ1 hΞ.le hα.le num.lam_pos.le num.lam_pos.le hprofile
    num.lam_pos le_rfl le_rfl data.scales data.q hDjet hjet
    hH1936 hκH data.worldBound hαH hconstH hδL num.profile_cost num.coefficient_cost
    h7lam h12lam data.safe (fun w => (hH w).1) (fun w => (hH w).2) hCmp

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
