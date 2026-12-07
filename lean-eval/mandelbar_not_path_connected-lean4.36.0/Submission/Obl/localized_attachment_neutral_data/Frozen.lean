import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.NeutralData
import Submission.Obl.localized_attachment_neutral_data.AnalyticMarkedBridge

/-! The frozen statement of o109: the relative-boundary neutral landing, the
local odd-five bridge in the marked disk, and the neutral data at the critical
phase. -/

open Set Filter Topology Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.localized_attachment_neutral_data
open Submission.Obl.relative_characteristic_wake

/-- In the marked parameter disk, a relative attachment of the common-landing
locus has neutral exact-five data at the critical phase and a separating point. -/
theorem localized_neutral_data {c : ℂ} (hc : c ∈ Mandelbar)
    (hleft : c ∈ closure {a : ℂ | a ∈ Mandelbar ∧ CharacteristicCommonLanding a})
    (hright : c ∈ closure (Mandelbar \
      closure {a : ℂ | a ∈ Mandelbar ∧ CharacteristicCommonLanding a}))
    (hcB : ‖c - Submission.Seed.Mandelbar.cW‖ ≤ 1 / 100) :
    ∃ z : ℂ, NeutralData c z ∧
      ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M} \ {z}) := by
  obtain ⟨p, hl, hp, hd⟩ := relative_common_landing_parabolic hc hleft hright
  exact neutral_data_of_common_landing hc hl
    (analytic_marked_neutral_landing_fixed_five hc hcB hp hd hl) hd

/-- The exact frozen type of o109. -/
theorem frozen_main : ∀ (L : Set ℂ) (c : ℂ), (fun (F : ℂ → ℕ → ℂ → ℂ) (r : OpenPartialHomeomorph ℂ ℂ → ℤ → ℝ → ℂ) => (fun (D : ℂ → OpenPartialHomeomorph ℂ ℂ → Prop) => L = closure {c : ℂ | c ∈ LeanEval.ComplexAnalysis.Mandelbar ∧ ∃ b : OpenPartialHomeomorph ℂ ℂ, D c b ∧ ∃ p : ℂ, Filter.Tendsto (r b 371) Filter.atBot (nhds p) ∧ Filter.Tendsto (r b 404) Filter.atBot (nhds p)} → c ∈ LeanEval.ComplexAnalysis.Mandelbar → c ∈ L ∩ closure (LeanEval.ComplexAnalysis.Mandelbar \ L) → ‖c - Complex.mk (-5883 / 5000) (447 / 2500)‖ ≤ 1 / 100 → ∃ z : ℂ, (Complex.im (c ^ 3) ≠ 0 ∧ Function.Injective (fun n : ℕ => F c n 0) ∧ F c 5 z = z ∧ (∀ n : ℕ, 0 < n → n < 5 → F c n z ≠ z) ∧ deriv (F c 10) z = 1 ∧ Filter.Tendsto (fun n : ℕ => F c (5 * n) c) Filter.atTop (nhds z)) ∧ ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖F c n w‖ ≤ M} \ {z})) (fun (c : ℂ) (b : OpenPartialHomeomorph ℂ ℂ) => b.source = {w : ℂ | ¬ (∃ M : ℝ, ∀ n : ℕ, ‖F c n w‖ ≤ M)} ∧ b.target = {w : ℂ | 1 < ‖w‖} ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧ (∀ w : ℂ, w ∈ b.source → b (F c 1 w) = (starRingEnd ℂ (b w)) ^ 2) ∧ Filter.Tendsto (fun w : ℂ => b w / w) (Filter.cocompact ℂ) (nhds (1 : ℂ)))) (fun (c : ℂ) (n : ℕ) => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n) (fun (b : OpenPartialHomeomorph ℂ ℂ) (k : ℤ) (s : ℝ) => b.symm (Complex.exp (Complex.ofReal (Real.rpow 1024 s) + Complex.ofReal (2 * Real.pi * (k : ℝ) / 1023) * Complex.I))) := by
  intro L c hL hc hA hcB
  change L = closure {a : ℂ | a ∈ Mandelbar ∧
    ∃ b : OpenPartialHomeomorph ℂ ℂ, Bottcher a b ∧
      ∃ p : ℂ, Tendsto (ray b 371) atBot (𝓝 p) ∧
        Tendsto (ray b 404) atBot (𝓝 p)} at hL
  rw [common_landing_closure_eq] at hL
  subst L
  exact localized_neutral_data hc hA.1 hA.2 hcB

end Submission.Obl.localized_attachment_neutral_data
