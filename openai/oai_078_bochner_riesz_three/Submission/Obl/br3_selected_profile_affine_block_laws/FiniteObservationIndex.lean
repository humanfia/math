/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteObservationIndex.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 3ecb0ffed1b061fd6e804c9d31091d2c7ec1f42f.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/FiniteObservationIndex.lean. All previous attributions retained below.
Relocated to o134 by x0483; simp attributes are confined to files.
-/

import Mathlib.Data.Fintype.EquivFin

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open scoped Classical

variable {Ω A : Type*} [Fintype Ω]

/-- The actual finite image of an observation, with its original values retained. -/
abbrev ObservationImage (f : Ω → A) := ↥(univ.image f)

noncomputable def observationIndex (f : Ω → A) (ω : Ω) :
    Fin (Fintype.card (ObservationImage f)) :=
  Fintype.equivFin (ObservationImage f) ⟨f ω, mem_image_of_mem f (mem_univ ω)⟩

noncomputable def observationDecode (f : Ω → A)
    (j : Fin (Fintype.card (ObservationImage f))) : A :=
  ((Fintype.equivFin (ObservationImage f)).symm j).val

theorem observationDecode_index (f : Ω → A) (ω : Ω) :
    observationDecode f (observationIndex f ω) = f ω := by
  unfold observationDecode observationIndex
  rw [Equiv.symm_apply_apply]

theorem observationDecode_injective (f : Ω → A) :
    Function.Injective (observationDecode f) := by
  intro j k h
  apply (Fintype.equivFin (ObservationImage f)).symm.injective
  exact Subtype.ext h

theorem observationIndex_eq_iff (f : Ω → A) (ω ω' : Ω) :
    observationIndex f ω = observationIndex f ω' ↔ f ω = f ω' := by
  rw [← (observationDecode_injective f).eq_iff, observationDecode_index, observationDecode_index]

theorem observationDecode_mem (f : Ω → A) (j : Fin (Fintype.card (ObservationImage f))) :
    ∃ ω, f ω = observationDecode f j := by
  obtain ⟨ω, _, hω⟩ := mem_image.mp ((Fintype.equivFin (ObservationImage f)).symm j).property
  exact ⟨ω, hω⟩

end Submission.Obl.br3_selected_profile_affine_block_laws
