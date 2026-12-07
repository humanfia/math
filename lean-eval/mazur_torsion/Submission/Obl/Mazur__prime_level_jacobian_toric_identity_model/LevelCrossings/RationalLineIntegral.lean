-- From o098/x0227 at 2d2e165.
-- Adapted from o035/x0177, RationalLineIntegral.lean at 1ce2afd.
import Mathlib
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open Polynomial
open scoped Polynomial nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
/-- An integral function on the rational finite line has an integer multiple
integral over the integral polynomial line. -/
theorem integral_multiple_on_integer_line (j x : K) (hx : IsIntegral (Algebra.adjoin ℚ {j}) x) :
    ∃ n : ℤ, n ≠ 0 ∧ (eval₂RingHom (Int.castRingHom K) j).IsIntegralElem ((n:K)*x) := by
  let A := Algebra.adjoin ℚ ({j} : Set K)
  let ev := aeval (R := ℚ) j
  have hr : ev.range = A := (Algebra.adjoin_singleton_eq_range_aeval ℚ j).symm
  let f := ev.codRestrict A fun y => hr ▸ AlgHom.mem_range_self ev y
  let := f.toRingHom.toAlgebra
  let := ev.toRingHom.toAlgebra
  have : IsScalarTower ℚ[X] A K := IsScalarTower.of_algebraMap_eq' rfl
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨s,h⟩ := (show a.val ∈ ev.range from hr.symm ▸ a.property)
    exact ⟨s,Subtype.ext h⟩
  have : Algebra.IsIntegral ℚ[X] A := ⟨(RingHom.isIntegral_of_surjective f.toRingHom hf)⟩
  have hx' : IsIntegral ℚ[X] x := isIntegral_trans (A := A) x hx
  let : Algebra ℤ[X] ℚ[X] := Polynomial.algebra ℤ ℚ
  let g := eval₂RingHom (Int.castRingHom K) j
  let := g.toAlgebra
  have : IsScalarTower ℤ[X] ℚ[X] K := IsScalarTower.of_algebraMap_eq' (by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    change g X = ev (X.map (algebraMap ℤ ℚ))
    rw [map_X,aeval_X]; exact eval₂_X ..)
  let M := (nonZeroDivisors ℤ).map (C : ℤ →+* ℤ[X])
  have : IsLocalization M ℚ[X] := Polynomial.isLocalization (nonZeroDivisors ℤ) ℚ
  obtain ⟨⟨m,hm⟩,h⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M x hx'
  obtain ⟨n,hn,rfl⟩ := hm
  refine ⟨n,mem_nonZeroDivisors_iff_ne_zero.mp hn,?_⟩
  change IsIntegral ℤ[X] ((n:K)*x)
  simpa only [Submonoid.smul_def, Algebra.smul_def, Subtype.coe_mk,
    show algebraMap ℤ[X] K (C n) = (n:K) from eval₂_C ..] using h
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
