import Submission.Tower.Cohomology.TorsionCoboundaryAdjustment

/-!
# Equivariant pullback of multiplicative cochains

This file packages the finite-overfield step in the Kummer argument.  A
multiplicative primitive and its power-coboundary identity pull back along an
acting-group homomorphism and an equivariant coefficient homomorphism.  If
finite Hilbert 90 supplies the power coboundary and the larger coefficient
group contains a root of its generator, the pulled-back two-cocycle has a
torsion-valued primitive.
-/

namespace Submission.Tower.Cohomology

variable {G H M N : Type*}
  [Group G] [Group H] [CommGroup M] [CommGroup N]
  [MulDistribMulAction G M] [MulDistribMulAction H N]

/-- Pull back a multiplicative one-cochain through the acting-group map and
then map its coefficient. -/
def pullbackMulOne (q : H →* G) (f : M →* N) (b : G → M) : H → N :=
  fun h => f (b (q h))

/-- Pull back a multiplicative two-cochain through the acting-group map and
then map its coefficient. -/
def pullbackMulTwo (q : H →* G) (f : M →* N)
    (c : G × G → M) : H × H → N :=
  fun hk => f (c (q hk.1, q hk.2))

/-- A multiplicative two-coboundary identity is preserved by equivariant
pullback. -/
theorem pullbackMul_primitive
    (q : H →* G) (f : M →* N)
    (hequiv : ∀ h x, f (q h • x) = h • f x)
    {c : G × G → M} {b : G → M}
    (hb : ∀ g k, g • b k / b (g * k) * b g = c (g, k)) :
    ∀ h k,
      h • pullbackMulOne q f b k / pullbackMulOne q f b (h * k) *
          pullbackMulOne q f b h = pullbackMulTwo q f c (h, k) := by
  intro h k
  dsimp [pullbackMulOne, pullbackMulTwo]
  calc
    h • f (b (q k)) / f (b (q (h * k))) * f (b (q h)) =
        f (q h • b (q k)) / f (b (q (h * k))) * f (b (q h)) := by
          rw [hequiv h (b (q k))]
    _ = f (q h • b (q k) / b (q (h * k)) * b (q h)) := by
      rw [f.map_mul, f.map_div]
    _ = f (q h • b (q k) / b (q h * q k) * b (q h)) := by
      rw [q.map_mul]
    _ = f (c (q h, q k)) := congrArg f (hb (q h) (q k))

/-- The power-coboundary identity for a one-cochain is preserved by
equivariant pullback. -/
theorem pullbackMul_power_coboundary
    (q : H →* G) (f : M →* N)
    (hequiv : ∀ h x, f (q h • x) = h • f x)
    (n : ℕ) {b : G → M} (a : M)
    (ha : ∀ g, g • a / a = b g ^ n) :
    ∀ h,
      h • f a / f a = pullbackMulOne q f b h ^ n := by
  intro h
  dsimp [pullbackMulOne]
  rw [← hequiv h a, ← f.map_div, ha (q h), f.map_pow]

/-- Pulling a primitive and power-coboundary identity to a coefficient group
containing the needed root produces a torsion-valued primitive. -/
theorem exists_torsion_primitive_after_pullback
    (q : H →* G) (f : M →* N)
    (hequiv : ∀ h x, f (q h • x) = h • f x)
    (n : ℕ) {c : G × G → M} {b : G → M}
    (hb : ∀ g k, g • b k / b (g * k) * b g = c (g, k))
    (a : M) (ha : ∀ g, g • a / a = b g ^ n)
    (r : N) (hr : r ^ n = f a) :
    ∃ d : H → N,
      (∀ h, d h ^ n = 1) ∧
      ∀ h k,
        h • d k / d (h * k) * d h = pullbackMulTwo q f c (h, k) := by
  apply torsion_primitive_of_power_coboundary
    n (pullbackMul_primitive q f hequiv hb) (f a) r hr
  exact pullbackMul_power_coboundary q f hequiv n a ha

/-- Complete abstract finite-Kummer adjustment: Hilbert-90 vanishing for the
power one-cocycle and existence of its root after coefficient pullback give a
torsion-valued primitive for the pulled-back two-cocycle. -/
theorem exists_torsion_primitive_after_pullback_of_hilbert90
    (q : H →* G) (f : M →* N)
    (hequiv : ∀ h x, f (q h • x) = h • f x)
    (n : ℕ) {c : G × G → M} {b : G → M}
    (hb : ∀ g k, g • b k / b (g * k) * b g = c (g, k))
    (hc : ∀ g k, c (g, k) ^ n = 1)
    (hH90 : ∀ z : G → M,
      groupCohomology.IsMulCocycle₁ z →
        groupCohomology.IsMulCoboundary₁ z)
    (hroot : ∀ a : M, ∃ r : N, r ^ n = f a) :
    ∃ d : H → N,
      (∀ h, d h ^ n = 1) ∧
      ∀ h k,
        h • d k / d (h * k) * d h = pullbackMulTwo q f c (h, k) := by
  have hpow := pow_primitive_isMulCocycle₁ n hb hc
  obtain ⟨a, ha⟩ := hH90 (fun g => b g ^ n) hpow
  obtain ⟨r, hr⟩ := hroot a
  exact exists_torsion_primitive_after_pullback
    q f hequiv n hb a ha r hr

end Submission.Tower.Cohomology
