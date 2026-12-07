import Mathlib

set_option autoImplicit false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology

open CategoryTheory CategoryTheory.Limits

noncomputable section

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- The positive sphere recurrence propagates a single top coefficient line
from the one-sphere to every positive-dimensional sphere. -/
def sphereTopIsoOfRecurrence (H : ℕ → ℤ → C) (K : C)
    (hstep : ∀ (n : ℕ) (r : ℤ), 0 < r → (H n r ≅ H (n + 1) (r + 1)))
    (hbase : H 1 1 ≅ K) : ∀ n : ℕ, H (n + 1) (n + 1 : ℕ) ≅ K
  | 0 => hbase
  | n + 1 =>
      (eqToIso (by simp only [Nat.cast_add, Nat.cast_one]) ≪≫
        (hstep (n + 1) (n + 1 : ℕ) (by omega)).symm) ≪≫
      sphereTopIsoOfRecurrence H K hstep hbase n

/-- Positive vanishing on the zero-sphere and degree-one vanishing above
the circle propagate to every off-top positive degree by the same recurrence. -/
theorem sphereVanishingOfRecurrence (H : ℕ → ℤ → C)
    (hstep : ∀ (n : ℕ) (r : ℤ), 0 < r → (H n r ≅ H (n + 1) (r + 1)))
    (hzero : ∀ r : ℤ, 0 < r → IsZero (H 0 r))
    (hone : ∀ n : ℕ, IsZero (H (n + 2) 1)) :
    ∀ (n : ℕ) (r : ℤ), 0 < r → r ≠ (n : ℤ) → IsZero (H n r) := by
  intro n
  induction n with
  | zero => intro r hr hnr; exact hzero r hr
  | succ n ih =>
    intro r hr hnr
    by_cases hr1 : r = 1
    · subst r
      cases n with
      | zero => exact False.elim (hnr (by norm_num))
      | succ n => exact hone n
    · have hprev := ih (r - 1) (by omega) (by omega)
      exact hprev.of_iso
        (eqToIso (by rw [sub_add_cancel]) ≪≫ (hstep n (r - 1) (by omega)).symm)

end
end Submission.Obl.hs304_ball_basis_compact_cohomology
