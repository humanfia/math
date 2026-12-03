import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_concrete_sphere_lattice.Algebra

set_option autoImplicit false

namespace Submission.Obl.hs304_concrete_sphere_lattice

open Submission.Lib.HS304SheafWitt Submission.Lib.HS304FiniteAlgebra

/-- A concrete comparison into the fixed sphere carrier suffices. The source
must have an integral normalized signature and rational rank one; the degree
identity on the constant sphere class is allowed to hold modulo torsion. -/
theorem fixed_lattice_of_comparison {j : ℕ} (T : Geometry j)
    {A : Type*} [AddCommGroup A] (f : A →+ sphereGroup T) (v : A)
    (s : A →+ ℤ) (hs : s v = 1) (hv : f v = sphereUnit T)
    (hline : ∀ a : A, ∃ (m : ℕ) (z : ℤ), 0 < m ∧ m • a = z • v)
    (q : ℕ) (hq : 0 < q) (hcomp : HasExponentBound f q)
    (hdegree : ∀ g : C(Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3),
        Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)),
      ∃ n : ℕ, 0 < n ∧
        n • spherePush T g (sphereUnit T) =
          n • (Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2) g •
            sphereUnit T)) :
    FixedSphereLattice T := by
  obtain ⟨ρ, hρ, hlattice⟩ := coefficient_of_bounded_comparison f s q hq hcomp
  have hunit : ρ (sphereUnit T) = 1 := by simpa only [hv, hs, Int.cast_one] using hρ v
  have hrank : IsRationalSphereLine T := by
    simpa only [IsRationalSphereLine, hv] using
      rational_line_of_bounded_cokernel f v q hq hcomp.2 hline
  refine ⟨q, ρ, hq, ⟨hunit, hrank, ?_⟩, hlattice⟩
  intro g
  apply coefficient_action_of_value_on_generator (sphereUnit T) hrank ρ hunit
  obtain ⟨n, hn, hg⟩ := hdegree g
  have heq := congrArg ρ hg
  simp only [map_nsmul, map_zsmul, hunit, nsmul_eq_mul, zsmul_eq_mul, mul_one] at heq
  exact mul_left_cancel₀ (by exact_mod_cast hn.ne' : (n : ℚ) ≠ 0) heq

end Submission.Obl.hs304_concrete_sphere_lattice
