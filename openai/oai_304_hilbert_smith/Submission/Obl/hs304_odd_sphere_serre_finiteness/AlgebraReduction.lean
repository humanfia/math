import Mathlib
import Submission.Lib.HS304LocalInterfaces

/-!
# The algebraic end of Serre finiteness

This module identifies the two topological inputs still needed for the odd
sphere theorem: finite generation and vanishing after tensoring with `ℚ`.
The passage from these inputs to finiteness uses Mathlib's finite abelian
group theorem. None of the results here asserts either topological input.
-/

namespace Submission.Obl.hs304_odd_sphere_serre_finiteness

open scoped TensorProduct
open Submission.Lib.HS304LocalInterfaces

/-- Rationalization of an abelian group vanishes precisely when it is torsion. -/
theorem rationalization_subsingleton_iff_torsion (G : Type*) [CommGroup G] :
    Subsingleton (ℚ ⊗[ℤ] Additive G) ↔ IsMulTorsion G := by
  change Subsingleton (ℚ ⊗[ℤ] Additive G) ↔ IsAddTorsion (Additive G)
  rw [isAddTorsion_iff_isTorsion_int]
  rw [IsLocalizedModule.subsingleton_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ (Additive G) 1)]
  simp only [Module.IsTorsion, Subtype.exists, Submonoid.smul_def, exists_prop]

/-- A finitely generated abelian group with vanishing rationalization is finite. -/
theorem finite_of_fg_rationalization_subsingleton (G : Type*) [CommGroup G]
    [Group.FG G] (h : Subsingleton (ℚ ⊗[ℤ] Additive G)) : Finite G :=
  CommGroup.finite_of_fg_isMulTorsion G
    ((rationalization_subsingleton_iff_torsion G).mp h)

/-- The finite-generation and rational-homotopy inputs give the exact frozen
Serre statement. The shifted index keeps the existing commutative group
structure on homotopy groups visible to typeclass inference. -/
theorem serre_of_fg_and_rationalization_subsingleton
    (hfg : ∀ (j k : ℕ) (x : Sphere (2 * j + 3)),
      Group.FG (HomotopyGroup.Pi (2 * j + k + 4) (Sphere (2 * j + 3)) x))
    (hq : ∀ (j k : ℕ) (x : Sphere (2 * j + 3)),
      Subsingleton (ℚ ⊗[ℤ]
        Additive (HomotopyGroup.Pi (2 * j + k + 4) (Sphere (2 * j + 3)) x))) :
    ∀ (j m : ℕ), 2 * j + 3 < m → ∀ x : Sphere (2 * j + 3),
      Finite (HomotopyGroup.Pi m (Sphere (2 * j + 3)) x) := by
  intro j m hm x
  obtain ⟨k, hk⟩ : ∃ k, m = 2 * j + k + 4 := by
    exact ⟨m - (2 * j + 4), by omega⟩
  subst m
  let := hfg j k x
  exact finite_of_fg_rationalization_subsingleton _ (hq j k x)

/-- The torsion formulation is an equivalent pair of topological inputs. -/
theorem serre_of_fg_and_torsion
    (hfg : ∀ (j k : ℕ) (x : Sphere (2 * j + 3)),
      Group.FG (HomotopyGroup.Pi (2 * j + k + 4) (Sphere (2 * j + 3)) x))
    (ht : ∀ (j k : ℕ) (x : Sphere (2 * j + 3)),
      IsMulTorsion (HomotopyGroup.Pi (2 * j + k + 4) (Sphere (2 * j + 3)) x)) :
    ∀ (j m : ℕ), 2 * j + 3 < m → ∀ x : Sphere (2 * j + 3),
      Finite (HomotopyGroup.Pi m (Sphere (2 * j + 3)) x) := by
  apply serre_of_fg_and_rationalization_subsingleton hfg
  intro j k x
  exact (rationalization_subsingleton_iff_torsion _).mpr (ht j k x)

end Submission.Obl.hs304_odd_sphere_serre_finiteness
