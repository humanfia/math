/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/NestedPointRestrictions.lean,
branch x0145, written after eba1ea21. Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.NormalizedGroupedSliceCaps

namespace Submission.Lib.BR3OriginalMiddle

open Finset Submission.Lib.BR3FiniteCore
open scoped Classical

/-- Consecutive point restrictions equal one restriction to their
intersection. Their actual normalizations cancel exactly. -/
theorem finiteCoreNormalizedLaw_twice {P : Type*} [Fintype P]
    (p : P → ℝ) (E F : Finset P) (hE : 0 < setMass p E)
    (hEF : 0 < setMass p (E ∩ F)) :
    finiteCoreNormalizedLaw (finiteCoreNormalizedLaw p E) F = finiteCoreNormalizedLaw p (E ∩ F) := by
  have hmass := finiteCoreNormalizedLaw_window_mass p E F
  change setMass (fun x => (if x ∈ E then p x else 0) / setMass p E) F =
    setMass p (E ∩ F) / setMass p E at hmass
  funext x
  unfold finiteCoreNormalizedLaw
  rw [hmass]
  by_cases hxE : x ∈ E <;> by_cases hxF : x ∈ F
  · simp only [hxE, hxF, mem_inter, and_self, ite_true]
    field_simp [hE.ne', hEF.ne']
  · simp only [hxE, hxF, mem_inter, true_and, ite_true, ite_false, zero_div]
  · simp only [hxE, hxF, mem_inter, false_and, ite_true, ite_false, zero_div]
  · simp only [hxE, hxF, mem_inter, false_and, ite_false, zero_div]

end Submission.Lib.BR3OriginalMiddle
