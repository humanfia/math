import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.wake_marked_germ_geometry.DirectFromRegions
import Submission.Obl.wake_marked_germ_geometry.DirectFromSplit108
import Submission.Obl.characteristic_ray_cover_lower_half
import Submission.Obl.characteristic_ray_cover_second_quadrant
import Submission.Obl.characteristic_ray_cover_first_quadrant_low
import Submission.Obl.characteristic_ray_cover_first_quadrant_high
import Submission.Obl.localized_attachment_neutral_data
import Submission.Obl.localized_attachment_simple_root
import Submission.Obl.attachment_periodic_access_height
set_option linter.unusedVariables false

/-!
# `Submission.wake_marked_germ_geometry`

Direct proof from accepted results: the accepted nodes o109, o110, o111, o115, o116, o117, o118 of the split tree of o064 (localization covers and local attachment data), with the ported split glues; with o104 (relative wake), o089, o066,
o033, o013's children o029-o031, o011, o012, o014 and o065. The reductions are in
`Submission/Obl/wake_marked_germ_geometry/` (DirectFromSplit108, DirectFromRegions, RegionGlue,
RegionGluePending, DirectFromRelative, DirectFrom064, ProtectedExits, ExitTopology, EquatorGerm).
-/

theorem Submission.wake_marked_germ_geometry : ∃ B : Set ℂ, ∃ c z : ℂ, IsOpen B ∧ Complex.mk (-5883 / 5000) (447 / 2500) ∈ B ∧ (0 : ℂ) ∉ closure B ∧ Complex.im (c ^ 3) ≠ 0 ∧ Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) ∧ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z ∧ (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) ∧ deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 ∧ deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 ∧ Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) ∧ (∀ c₀ ∈ frontier B ∩ LeanEval.ComplexAnalysis.Mandelbar, ∀ (γ : C(unitInterval, ℂ)) (t₀ : unitInterval), (∀ t, γ t ∈ LeanEval.ComplexAnalysis.Mandelbar) → γ t₀ = c₀ → t₀ < 1 → (∀ t, t₀ < t → γ t ∉ closure B) → ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ deriv h z ≠ 0 ∧ h z = starRingEnd ℂ z ∧ Filter.Eventually (fun w : ℂ => h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10) (w)) = Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) (10) (h w)) (nhds z) ∧ (∃ N : ℕ, ∀ n : ℕ, N ≤ n → h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) = starRingEnd ℂ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)))) :=
  Submission.Obl.wake_marked_germ_geometry.wake_of_localized_split
    (Submission.Obl.wake_marked_germ_geometry.localization_of_regions
    Submission.characteristic_ray_cover_lower_half
    Submission.characteristic_ray_cover_second_quadrant
    Submission.characteristic_ray_cover_first_quadrant_low
    Submission.characteristic_ray_cover_first_quadrant_high)
    Submission.localized_attachment_neutral_data
    Submission.localized_attachment_simple_root
    Submission.attachment_periodic_access_height
