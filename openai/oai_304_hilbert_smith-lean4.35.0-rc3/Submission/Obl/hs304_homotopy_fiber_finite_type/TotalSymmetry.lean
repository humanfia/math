import Mathlib

namespace Submission.Obl.hs304_homotopy_fiber_finite_type

/-- The usual Koszul sign gives symmetry of the natural-number total shape. -/
scoped instance natDownTotalSymmetry : TotalComplexShapeSymmetry
    (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) where
  symm p q := Nat.add_comm q p
  σ p q := (-1 : ℤˣ) ^ (p * q)
  σ_ε₁ := by
    intro p p' hp q
    change p' + 1 = p at hp
    subst p
    change (-1 : ℤˣ) ^ ((p' + 1) * q) * 1 =
      (-1 : ℤˣ) ^ q * (-1 : ℤˣ) ^ (p' * q)
    rw [mul_one, Nat.add_mul, one_mul, pow_add, mul_comm]
  σ_ε₂ := by
    intro p q q' hq
    change q' + 1 = q at hq
    subst q
    change (-1 : ℤˣ) ^ (p * (q' + 1)) * (-1 : ℤˣ) ^ p =
      1 * (-1 : ℤˣ) ^ (p * q')
    rw [one_mul, Nat.mul_add, Nat.mul_one, pow_add, mul_assoc,
      Int.units_mul_self, mul_one]

end Submission.Obl.hs304_homotopy_fiber_finite_type
