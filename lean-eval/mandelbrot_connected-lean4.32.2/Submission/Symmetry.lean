import Submission.Transversality

namespace Submission.Symmetry

open Helpers Transversality
open scoped ComplexConjugate

@[simp]
theorem orbit_conj (c : ℂ) :
    ∀ n : ℕ, orbit (conj c) n = conj (orbit c n)
  | 0 => by simp
  | n + 1 => by
      rw [orbit_succ, orbit_succ, orbit_conj c n]
      simp

@[simp]
theorem orbitDerivative_conj (c : ℂ) :
    ∀ n : ℕ,
      orbitDerivative (conj c) n = conj (orbitDerivative c n)
  | 0 => by simp
  | n + 1 => by
      rw [orbitDerivative_succ, orbitDerivative_succ,
        orbit_conj c n, orbitDerivative_conj c n]
      rw [map_add, map_mul, map_mul, map_one]
      have htwo : conj (2 : ℂ) = 2 := Complex.conj_natCast 2
      rw [htwo]

end Submission.Symmetry
