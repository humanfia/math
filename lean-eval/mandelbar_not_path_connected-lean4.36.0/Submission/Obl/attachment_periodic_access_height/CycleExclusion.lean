import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.AttachmentNoChar
import Submission.Obl.attachment_periodic_access_height.StripLoop

/-!
# The strip end is off the marked cycle; the reduction to three named inputs

The analytic data of the middle strip (`stripEnd_data`) feed the loop argument
`not_mem_markedCycle_of_strip`, which discharges the input `hcycle` of
`core_of_named_inputs_nochar` (`strip_end_not_mem_markedCycle`). What is left of the core statement
are the odd-five bridge, the simplicity of the parabolic point, and the attachment to `H`
(`core_of_three_inputs`).
-/

open Complex Filter Topology Set Function Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.parabolic_basin_jordan_boundary (markedCycle)

namespace Submission.Obl.attachment_periodic_access_height

/-- The left end of the middle strip of half-height `|t₀|` is not on the marked cycle. -/
theorem strip_end_not_mem_markedCycle : ∀ (c z : ℂ) (Φ : ℂ → ℂ) (U : Set ℂ) (t₀ : ℝ) (P : ℂ),
    c ∈ Mandelbar → Data c z → Att c z Φ U →
    (∀ᶠ n : ℕ in atTop, (Φ ((Tantibar c)^[10 * n] c)).im = t₀) → t₀ ≠ 0 →
    (Tantibar c)^[10] P = P → IsStripEnd c Φ U |t₀| P → P ∉ markedCycle c z := by
  intro c z Φ U t₀ P _ hD hA _ ht0 _ hend
  have hh : 0 < |t₀| := abs_pos.mpr ht0
  obtain ⟨χ, hχd, hχi, hF, hsym, hbasin, hright, hleft⟩ := stripEnd_data hA hh hend
  obtain ⟨-, -, hz5, hper, -⟩ := hD
  exact not_mem_markedCycle_of_strip hh hz5 hper hχd hχi hF hsym hbasin hright hleft

/-- **The core statement from three named inputs**: the odd-five bridge and the simplicity of the
parabolic point at the landing point of the ray `371/1023`, and the attachment to `H`, at the
attachment points of the common-landing locus. -/
theorem core_of_three_inputs
    (hbridge : ∀ c p : ℂ, IsAttachment c → Tendsto (ray (bchart c) 371) atBot (𝓝 p) →
      (Tantibar c)^[10] p = p → deriv ((Tantibar c)^[10]) p = 1 → (Tantibar c)^[5] p = p)
    (hsimple : ∀ c p : ℂ, IsAttachment c → Tendsto (ray (bchart c) 371) atBot (𝓝 p) →
      (Tantibar c)^[5] p = p → deriv ((Tantibar c)^[10]) p = 1 →
      deriv (deriv ((Tantibar c)^[10])) p ≠ 0)
    (hfront : ∀ (H : Set ℂ) (c z : ℂ), H = connectedComponentIn AttractingFive cW →
      IsAttachment c → Data c z → c ∈ frontier H) :
    CoreStatement :=
  core_of_named_inputs_nochar hbridge hsimple hfront strip_end_not_mem_markedCycle

end Submission.Obl.attachment_periodic_access_height
