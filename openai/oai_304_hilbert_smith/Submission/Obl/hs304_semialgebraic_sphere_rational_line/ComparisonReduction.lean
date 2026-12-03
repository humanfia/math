import Submission.Lib.HS304SphereWittInputs
import Submission.Lib.HS304FiniteAlgebra

set_option autoImplicit false

/-!
# The source line from a bounded comparison kernel

`SemialgebraicRationalLine T h` follows from two inputs, and needs no rank
computation in the semialgebraic presentation.

* A finite bound on the kernel of the actual comparison
  `semialgebraicComparison T` into `sphereGroup T`, as in the frozen conclusion
  of the sibling `hs304_semialgebraic_sphere_comparison` (o173).
* An integral coefficient for the image of every semialgebraic form class:
  `semialgebraicComparison T (semialgebraicClass T A) = s • sphereUnit T`.
  This is a statement about the full test category only.

The comparison sends the semialgebraic unit to `sphereUnit T` by its
definition, so `x - s • semialgebraicUnit T h` lies in the kernel and is
killed by the bound.
-/

namespace Submission.Obl.hs304_semialgebraic_sphere_rational_line

open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304FiniteAlgebra

noncomputable section

-- The same local instances as in `Submission.Lib.HS304SphereWittInputs`.
local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

/-- The comparison of a form class is the actual ambient class of the form. -/
theorem semialgebraicComparison_class {j : ℕ} (T : Geometry j) (A : SemialgebraicForm T) :
    semialgebraicComparison T (semialgebraicClass T A) =
      wittClass (T.duality (TestSpace.sphere (2 * j + 3))) A.val := by
  exact FreeAbelianGroup.lift_apply_of _ _

/-- The comparison sends the semialgebraic unit to the sphere unit. -/
theorem semialgebraicComparison_unit {j : ℕ} (T : Geometry j) (h : SemialgebraicDuality T) :
    semialgebraicComparison T (semialgebraicUnit T h) = sphereUnit T :=
  semialgebraicComparison_class T (semialgebraicUnitForm T h)

/-- An integral coefficient on every form class extends to every class. -/
theorem exists_coefficient_of_forms {j : ℕ} (T : Geometry j)
    (hcoef : ∀ A : SemialgebraicForm T, ∃ s : ℤ,
      semialgebraicComparison T (semialgebraicClass T A) = s • sphereUnit T)
    (x : SemialgebraicWittGroup T) :
    ∃ s : ℤ, semialgebraicComparison T x = s • sphereUnit T := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    induction y using FreeAbelianGroup.induction_on with
    | zero => exact ⟨0, by simp⟩
    | of A =>
      obtain ⟨s, hs⟩ := hcoef A
      exact ⟨s, hs⟩
    | neg A ih =>
      obtain ⟨s, hs⟩ := ih
      refine ⟨-s, ?_⟩
      rw [QuotientAddGroup.mk_neg, map_neg, hs, neg_zsmul]
    | add y z hy hz =>
      obtain ⟨s, hs⟩ := hy
      obtain ⟨t, ht⟩ := hz
      refine ⟨s + t, ?_⟩
      rw [QuotientAddGroup.mk_add, map_add, hs, ht, add_zsmul]

/-- A positive bound on the comparison kernel and integral coefficients give
the frozen source-line conclusion. -/
theorem semialgebraicRationalLine_of_kernel_bound {j : ℕ} (T : Geometry j)
    (h : SemialgebraicDuality T) (q : ℕ) (hq : 0 < q)
    (hker : ∀ x, semialgebraicComparison T x = 0 → q • x = 0)
    (hcoef : ∀ A : SemialgebraicForm T, ∃ s : ℤ,
      semialgebraicComparison T (semialgebraicClass T A) = s • sphereUnit T) :
    SemialgebraicRationalLine T h := by
  intro x
  obtain ⟨s, hs⟩ := exists_coefficient_of_forms T hcoef x
  have hzero : semialgebraicComparison T (x - s • semialgebraicUnit T h) = 0 := by
    rw [map_sub, map_zsmul, semialgebraicComparison_unit, hs, sub_self]
  have hkill := hker _ hzero
  refine ⟨q, (q : ℤ) * s, hq, ?_⟩
  rw [nsmul_sub, sub_eq_zero] at hkill
  rw [hkill, mul_zsmul, natCast_zsmul]

/-- The same, with the bound in the form of the frozen conclusion of the
sibling `hs304_semialgebraic_sphere_comparison`. -/
theorem semialgebraicRationalLine_of_comparison_bound {j : ℕ} (T : Geometry j)
    (h : SemialgebraicDuality T)
    (hbound : ∃ e : ℕ, HasExponentBound (semialgebraicComparison T) (2 ^ e))
    (hcoef : ∀ A : SemialgebraicForm T, ∃ s : ℤ,
      semialgebraicComparison T (semialgebraicClass T A) = s • sphereUnit T) :
    SemialgebraicRationalLine T h := by
  obtain ⟨e, he⟩ := hbound
  exact semialgebraicRationalLine_of_kernel_bound T h (2 ^ e) (pow_pos (by norm_num) e)
    he.1 hcoef

end

end Submission.Obl.hs304_semialgebraic_sphere_rational_line
