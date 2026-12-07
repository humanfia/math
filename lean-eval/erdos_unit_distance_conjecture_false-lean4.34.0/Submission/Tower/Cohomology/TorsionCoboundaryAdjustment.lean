import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Adjusting a multiplicative coboundary to torsion values

These elementary cochain lemmas implement the finite Kummer step in the
degree-two zero-inflation argument.  If a torsion-valued two-cocycle is a
coboundary in a larger multiplicative group, the power of its primitive is a
one-cocycle.  Once that one-cocycle is a coboundary and its generator has the
required root, dividing by the root coboundary gives a torsion-valued
primitive for the original two-cocycle.
-/

namespace Submission.Tower.Cohomology

variable {G M : Type*} [Group G] [CommGroup M] [MulDistribMulAction G M]

/-- The `n`th power of a primitive for an `n`-torsion two-cocycle is a
multiplicative one-cocycle. -/
theorem pow_primitive_isMulCocycle₁
    (n : ℕ) {c : G × G → M} {b : G → M}
    (hb : ∀ g h, g • b h / b (g * h) * b g = c (g, h))
    (hc : ∀ g h, c (g, h) ^ n = 1) :
    groupCohomology.IsMulCocycle₁ (fun g => b g ^ n) := by
  intro g h
  have hpow := congrArg (fun x : M => x ^ n) (hb g h)
  rw [hc g h] at hpow
  rw [mul_pow, div_pow, div_mul_eq_mul_div, div_eq_one] at hpow
  simpa only [smul_pow'] using hpow.symm

/-- Suppose `b` is a multiplicative primitive for `c`, the `n`th power of
`b` is the coboundary of `a`, and `rⁿ=a`.  Dividing `b` by the coboundary
of `r` produces an `n`-torsion-valued primitive for the same `c`. -/
theorem torsion_primitive_of_power_coboundary
    (n : ℕ) {c : G × G → M} {b : G → M}
    (hb : ∀ g h, g • b h / b (g * h) * b g = c (g, h))
    (a r : M) (hr : r ^ n = a)
    (ha : ∀ g, g • a / a = b g ^ n) :
    ∃ d : G → M,
      (∀ g, d g ^ n = 1) ∧
      ∀ g h, g • d h / d (g * h) * d g = c (g, h) := by
  let t : G → M := fun g => g • r / r
  let d : G → M := fun g => b g / t g
  have ht_pow (g : G) : t g ^ n = b g ^ n := by
    dsimp [t]
    rw [div_pow, ← smul_pow', hr, ha g]
  have ht_coboundary (g h : G) :
      g • t h / t (g * h) * t g = 1 := by
    dsimp [t]
    rw [smul_div', smul_smul]
    simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  refine ⟨d, ?_, ?_⟩
  · intro g
    dsimp [d]
    rw [div_pow, ht_pow g]
    simp
  · intro g h
    dsimp [d]
    rw [smul_div']
    calc
      (g • b h / g • t h) / (b (g * h) / t (g * h)) *
          (b g / t g) =
          (g • b h / b (g * h) * b g) /
            (g • t h / t (g * h) * t g) := by
              simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
              simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = c (g, h) / 1 := by rw [hb g h, ht_coboundary g h]
      _ = c (g, h) := div_one _

end Submission.Tower.Cohomology
