/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/SelectedMixedMeshProfile.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Interface adapted from this LOT tree, obligation o080, branch x0559,
commit 4f318fa8, SelectedMixedMeshProfile.lean. The actual selected
object is x0483's existing MixedSelectedMeshProfile, so every probe and
physical profile below uses the same initial selection and mesh laws.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MixedSelectedMeshProfile

namespace Submission.Obl.br3_selected_profile_affine_block_laws

namespace PhysicalProfile

abbrev MixedHomogeneousSelection {γ β m : ℝ} (F : CriticalInput γ β m)
    (D : ℕ → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}) (E : ℕ → ℝ) :=
  HomogeneousCriticalSelection F.seq (mixedTestCapacity D E)
    (mixedParentObservation F.seq (criticalNormal F) D)
    (mixedChildObservation F.seq (criticalNormal F) D E)

end PhysicalProfile

abbrev SelectedMixedMeshProfile := MixedSelectedMeshProfile

namespace SelectedMixedMeshProfile

variable {γ β m : ℝ} (A : SelectedMixedMeshProfile γ β m)

theorem scalar_zero : A.scalarDepths 0 = 0 := A.scalarDepths_zero

theorem scalar_dense : DenseRange A.scalarDepths := A.scalarDepths_dense

noncomputable abbrev input := MixedSelectedMeshProfile.input A

theorem chart : ∀ n i j, 0 < (A.input.seq.data n).p i j →
    |((A.input.seq.data n).r j).im| ≤ |((A.input.seq.data n).r j).re| :=
  MixedSelectedMeshProfile.chart A

end SelectedMixedMeshProfile

end Submission.Obl.br3_selected_profile_affine_block_laws
