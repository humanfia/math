import Mathlib

/-!
# Rational cohomology in degrees two and three for finite groups

For a finite group acting trivially on `ℚ`, averaging over the first
coordinate contracts the inhomogeneous cochain complex.  This file records
the two low-degree formulas needed for the integral-coefficient comparison in
the unramified-tower argument.

The statements are deliberately algebraic: continuity is handled separately
when a continuous cochain on a profinite group is descended to a finite
quotient.  The signs agree with the inhomogeneous differential used in
`IntegralCoefficientSequence`.
-/

open scoped BigOperators

namespace Submission.Tower.FiniteRationalAveraging

variable (G : Type*) [Group G] [Fintype G]

/-- The degree-two cocycle equation for a trivial action on `ℚ`. -/
def IsCocycle2 (c : G × G → ℚ) : Prop :=
  ∀ g h k : G,
    c (h, k) - c (g * h, k) + c (g, h * k) - c (g, h) = 0

/-- The first-coordinate average of a rational two-cochain. -/
noncomputable def primitive1 (c : G × G → ℚ) (g : G) : ℚ :=
  (Fintype.card G : ℚ)⁻¹ * ∑ x : G, c (x, g)

/-- Every rational two-cocycle on a finite group is the coboundary of its
first-coordinate average. -/
theorem primitive1_spec (c : G × G → ℚ) (hc : IsCocycle2 G c)
    (g h : G) :
    c (g, h) = primitive1 G c h - primitive1 G c (g * h) + primitive1 G c g := by
  have hcard : (Fintype.card G : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hreindex : (∑ x : G, c (x * g, h)) = ∑ x : G, c (x, h) := by
    simpa using
      (Equiv.sum_comp (Equiv.mulRight g) (fun x : G ↦ c (x, h)))
  have hpoint (x : G) :
      c (x * g, h) - c (x, g * h) + c (x, g) = c (g, h) := by
    linarith [hc x g h]
  have hsum := Fintype.sum_congr _ _ hpoint
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  rw [hreindex, Finset.sum_const, Finset.card_univ] at hsum
  simp only [nsmul_eq_mul] at hsum
  dsimp [primitive1]
  rw [← mul_sub, ← mul_add, hsum]
  field_simp

/-- The degree-three cocycle equation for a trivial action on `ℚ`. -/
def IsCocycle3 (c : G × G × G → ℚ) : Prop :=
  ∀ g h k l : G,
    c (h, k, l) - c (g * h, k, l) + c (g, h * k, l) -
      c (g, h, k * l) + c (g, h, k) = 0

/-- The first-coordinate average of a rational three-cochain. -/
noncomputable def primitive2 (c : G × G × G → ℚ)
    (g h : G) : ℚ :=
  (Fintype.card G : ℚ)⁻¹ * ∑ x : G, c (x, g, h)

/-- Every rational three-cocycle on a finite group is the coboundary of its
first-coordinate average. -/
theorem primitive2_spec (c : G × G × G → ℚ) (hc : IsCocycle3 G c)
    (g h k : G) :
    c (g, h, k) = primitive2 G c h k - primitive2 G c (g * h) k +
      primitive2 G c g (h * k) - primitive2 G c g h := by
  have hcard : (Fintype.card G : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hreindex : (∑ x : G, c (x * g, h, k)) = ∑ x : G, c (x, h, k) := by
    simpa using
      (Equiv.sum_comp (Equiv.mulRight g) (fun x : G ↦ c (x, h, k)))
  have hpoint (x : G) :
      c (x * g, h, k) - c (x, g * h, k) + c (x, g, h * k) - c (x, g, h) =
        c (g, h, k) := by
    linarith [hc x g h k]
  have hsum := Fintype.sum_congr _ _ hpoint
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  rw [hreindex, Finset.sum_const, Finset.card_univ] at hsum
  simp only [nsmul_eq_mul] at hsum
  dsimp [primitive2]
  rw [← mul_sub, ← mul_add, ← mul_sub, hsum]
  field_simp

end Submission.Tower.FiniteRationalAveraging
