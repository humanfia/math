/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/GridConditional.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/GridConditional.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 498fcf6cac4ae18827cb8f6d7c6ad88edd726f24.
Source: Submission/Obl/br3_transport_of_cap_bounds/GridConditional.lean.
Relocated into o080; original provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ObservationInformation

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open MeasureTheory
open scoped Classical

noncomputable def gridConditional {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] {d e : ℕ}
    (μ : Measure Ω) (f : Ω → Fin d → ℤ) (g : Ω → Fin e → ℤ) : ℝ :=
  Submission.Lib.BR3PacketFinite.Information.conditional μ (finiteGridTag f) (finiteGridTag g)

section

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

lemma gridConditional_le_log_of_fiber_card (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d e : ℕ} (f : Ω → Fin d → ℤ) (g : Ω → Fin e → ℤ) (N : ℕ)
    (hcard : ∀ b : (Finset.univ.image g),
      ((Finset.univ.filter (fun ω => g ω = b.val)).image f).card ≤ N) :
    gridConditional μ f g ≤ Real.log (N : ℝ) := by
  letI : Nonempty (Finset.univ.image f) := ⟨finiteGridTag f (Classical.choice inferInstance)⟩
  let list (b : (Finset.univ.image g)) : Finset (Finset.univ.image f) :=
    (Finset.univ.filter (fun ω => g ω = b.val)).image (finiteGridTag f)
  apply Submission.Lib.BR3PacketFinite.Information.conditional_le_log_of_lists μ
    (finiteGridTag f) (finiteGridTag g) list
  · intro ω
    exact Finset.mem_image.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · intro b
    have hh := Finset.card_image_of_injective (list b)
      (Subtype.val_injective : Function.Injective (Subtype.val : (Finset.univ.image f) → Fin d → ℤ))
    rw [Finset.image_image] at hh
    change ((Finset.univ.filter (fun ω => g ω = b.val)).image f).card = (list b).card at hh
    rw [← hh]
    exact hcard b

end

end Submission.Obl.br3_selected_profile_affine_block_laws
