/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ObservationInformation.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ObservationInformation.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 498fcf6cac4ae18827cb8f6d7c6ad88edd726f24.
Source: Submission/Obl/br3_transport_of_cap_bounds/ObservationInformation.lean.
Relocated into o080; original provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.GridInformation
import Submission.Obl.br3_selected_profile_affine_block_laws.AdmissibleBoxes
import Submission.Obl.br3_selected_profile_affine_block_laws.AnchoredGrid

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open MeasureTheory
open scoped Classical

/-- A grid observation recoded onto its actual finite image. -/
noncomputable def finiteGridTag {Ω : Type*} [Fintype Ω] {d : ℕ}
    (f : Ω → Fin d → ℤ) (ω : Ω) : (Finset.univ.image f) :=
  ⟨f ω, Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, rfl⟩⟩

noncomputable def gridInformation {Ω I J : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace J] {d : ℕ}
    (μ : Measure Ω) (particle : Ω → I) (Z : Ω → J) (f : Ω → Fin d → ℤ) : ℝ :=
  Submission.Lib.BR3PacketFinite.Information.information μ particle (finiteGridTag f) Z

section

variable {Ω I J : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

/-- Actual finite image coding turns coordinatewise grid ambiguity into a
uniform information error without a bound on either observation alphabet. -/
lemma abs_gridInformation_difference_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} (f g : Ω → Fin d → ℤ) (N : ℕ)
    (hclose : ∀ᵐ ω ∂μ, ∀ k, |f ω k - g ω k| ≤ (N : ℤ)) :
    |gridInformation μ particle Z f - gridInformation μ particle Z g| ≤
      Real.log (((2 * N + 1) ^ d : ℕ) : ℝ) := by
  letI : Nonempty (Finset.univ.image f) := ⟨finiteGridTag f (Classical.choice inferInstance)⟩
  letI : Nonempty (Finset.univ.image g) := ⟨finiteGridTag g (Classical.choice inferInstance)⟩
  exact abs_information_difference_le_grid_ambiguity μ particle Z
    (finiteGridTag f) (finiteGridTag g) Subtype.val Subtype.val
    Subtype.val_injective Subtype.val_injective N hclose

/-- The admissible physical/canonical shear comparison in information units,
under any retained probability law and any additional finite conditioning. -/
lemma admissible_shear_grid_information_error (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) (p : Ω → Fin 4 → ℝ)
    (s : Fin 4 → ℝ) (c r : Ω → ℝ) (hs : ∀ k, 0 < s k) {ρ : ℝ} (hρ : 0 < ρ)
    (hbox : ∀ᵐ ω ∂μ, (|c ω| * s 0 ≤ s 1) ∧ (|r ω| * s 0 ≤ s 2) ∧
      (|c ω| * s 2 ≤ s 3) ∧ (|r ω| * s 1 ≤ s 3)) :
    |gridInformation μ particle Z (fun ω =>
        blockGridIndex ρ (normalizedBoxShear s (c ω) (r ω) (p ω))) -
      gridInformation μ particle Z (fun ω =>
        blockGridIndex ρ (normalizedBoxShear s (c ω) (r ω) (blockGridPoint ρ (p ω))))| ≤
      Real.log ((9 ^ 4 : ℕ) : ℝ) := by
  apply abs_gridInformation_difference_le μ particle Z _ _ 4
  filter_upwards [hbox] with ω hω k
  exact normalizedBoxShear_rounding_bins_close hs hρ hω.1 hω.2.1 hω.2.2.1 hω.2.2.2 (p ω) k

end

/-- The ordinary vector representation of a space-time grid label. -/
def spaceTimeGridVector {d : ℕ} (q : ℤ × (Fin d → ℤ)) : Fin (d + 1) → ℤ :=
  Fin.cons q.1 q.2

section

variable {Ω I J : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

/-- Anchoring at the time-cell endpoint costs a fixed information error. -/
lemma physical_anchored_grid_information_error (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ}
    (c : Ω → ℝ) (V A : Ω → Fin d → ℝ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ)
    (hV : ∀ᵐ ω ∂μ, ∀ k, |V ω k| ≤ (N : ℝ)) :
    |gridInformation μ particle Z (fun ω => spaceTimeGridVector
        (physicalPointCell δ (c ω) (fun k => A ω k + c ω * V ω k))) -
      gridInformation μ particle Z (fun ω => spaceTimeGridVector
        (anchoredPointCell δ (c ω) (V ω) (A ω)))| ≤
      Real.log (((2 * N + 1) ^ (d + 1) : ℕ) : ℝ) := by
  apply abs_gridInformation_difference_le μ particle Z _ _ N
  filter_upwards [hV] with ω hω k
  refine Fin.cases ?_ (fun l => ?_) k
  · change |⌊c ω / δ⌋ - ⌊c ω / δ⌋| ≤ (N : ℤ)
    simp
  · exact physical_anchored_position_bins_close hδ (V ω) (A ω) N hω l

end

end Submission.Obl.br3_selected_profile_affine_block_laws
