import Mathlib

/-!
# Shared definitions for `br3_regular_time_mesh_transfer`

The event restriction interface agreed between the sessions on o070
(x0264's proposal): an event `E` on pairs, its mass, and the normalized
restriction of a table to it.
-/

open scoped Classical

namespace Submission.Obl.br3_regular_time_mesh_transfer

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The `p`-mass of an event on pairs. -/
noncomputable def eventMass (p : I → J → ℝ) (E : I → J → Prop) : ℝ :=
  ∑ i, ∑ j, if E i j then p i j else 0

/-- The normalized restriction of `p` to the event `E`. -/
noncomputable def eventRestr (p : I → J → ℝ) (E : I → J → Prop)
    (i : I) (j : J) : ℝ :=
  (if E i j then p i j else 0) / eventMass p E

end Submission.Obl.br3_regular_time_mesh_transfer
