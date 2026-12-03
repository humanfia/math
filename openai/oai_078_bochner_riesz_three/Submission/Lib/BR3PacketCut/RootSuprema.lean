/-
Adapted from: here:o044

Finite packet-cut helpers developed by x0156 and x0225.
Source: Submission/Obl/br3_endpoint_packet_moment_of_positive_transport/RootSuprema.lean,
o044 branch x0225 at 46e5a24 (with the inherited x0156 helpers).
-/

import Mathlib

/-!
The root certificate bounds arbitrary finite simultaneous choices of windows.
This finite order argument passes that bound to their canonical supremum
masses directly, without adding a Gram-matrix assumption.
-/

namespace Submission.Lib.BR3PacketCut

open scoped BigOperators ENNReal

/-- A bound uniform over simultaneous independent choices also bounds the
sum of the sitewise suprema. Both infinite values and empty site sets are
covered by the ENNReal formulation. -/
theorem independent_window_sup_bound
    {I : Type*} (sites : Finset I) (Choice : I → Type*)
    [∀ i, Nonempty (Choice i)] (mass : ∀ i, Choice i → ℝ≥0∞) {B : ℝ≥0∞}
    (hbound : ∀ choice : ∀ i, Choice i, (∑ i ∈ sites, mass i (choice i)) ≤ B) :
    (∑ i ∈ sites, ⨆ c : Choice i, mass i c) ≤ B := by
  classical
  have haux : ∀ s : Finset I, ∀ C : ℝ≥0∞,
      (∀ choice : ∀ i, Choice i, C + ∑ i ∈ s, mass i (choice i) ≤ B) →
      C + (∑ i ∈ s, ⨆ c : Choice i, mass i c) ≤ B := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro C hh
      simpa using hh (fun i => Classical.arbitrary (Choice i))
    | @insert i s his ih =>
      intro C hh
      rw [Finset.sum_insert his, ← add_assoc, ENNReal.add_iSup, ENNReal.iSup_add]
      apply iSup_le
      intro ci
      apply ih (C + mass i ci)
      intro choice
      have ht := hh (Function.update choice i ci)
      rw [Finset.sum_insert his, Function.update_self] at ht
      have hrest : (∑ j ∈ s, mass j (Function.update choice i ci j)) =
          ∑ j ∈ s, mass j (choice j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hji : j ≠ i := by
          intro h
          subst j
          exact his hj
        rw [Function.update_of_ne hji]
      rw [hrest] at ht
      simpa only [add_assoc] using ht
  simpa using haux sites 0 (fun choice => by simpa using hbound choice)

end Submission.Lib.BR3PacketCut
