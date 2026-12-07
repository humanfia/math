-- Adapted from: here:root
import Submission.Lib.PrimeLevelModularUnit.ModularPolynomialQuotient
import Submission.Lib.PrimeLevelModularUnit.CuspidalInvolution
namespace Submission.Lib.PrimeLevelModularUnit
open UpperHalfPlane Polynomial
open Lib.PrimeModularPolynomial Lib.ModularPolynomialChart Lib.ModularCuspChart
open scoped Manifold
noncomputable section
/-- The ring of globally holomorphic functions on the upper half plane. -/
def holomorphicRing : Subring (ℍ → ℂ) where
  carrier := {h | MDiff h}
  zero_mem' := mdifferentiable_const
  one_mem' := mdifferentiable_const
  add_mem' := MDifferentiable.add
  mul_mem' := MDifferentiable.mul
  neg_mem' := MDifferentiable.neg
def evalHol (τ : ℍ) : holomorphicRing →+* ℂ :=
  (Pi.evalRingHom (fun _ : ℍ => ℂ) τ).comp holomorphicRing.subtype
scoped instance : NoZeroDivisors holomorphicRing where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro a b h
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    have hex : ∃ τ, a.val τ ≠ 0 := by
      by_contra! hn
      exact ha (Subtype.ext (funext hn))
    apply Subtype.ext
    apply holomorphic_cancel (show MDiff a.val from a.property).continuous hex b.property mdifferentiable_const
    intro τ
    change evalHol τ a * evalHol τ b = evalHol τ a * 0
    simpa only [map_mul,map_zero,mul_zero] using congrArg (evalHol τ) h
scoped instance : IsDomain holomorphicRing := NoZeroDivisors.to_isDomain _
abbrev analyticField := FractionRing holomorphicRing
abbrev holInclusion := algebraMap holomorphicRing analyticField
def analyticJ : holomorphicRing := ⟨j,mdifferentiable_j⟩
def analyticTarget (p : ℕ) [NeZero p] : holomorphicRing := ⟨f p none,mdifferentiable_f none⟩
def analyticUnit (p : ℕ) [NeZero p] : holomorphicRing := ⟨unitValue p,unitValue_holomorphic p⟩
def constantHol : ℂ →+* holomorphicRing := (Pi.constRingHom ℍ ℂ).codRestrict holomorphicRing
  (fun _ => mdifferentiable_const)
/-- The exact chart function field embeds into quotients of holomorphic functions,
sending both j coordinates and the discriminant ratio to their analytic values. -/
theorem exists_analytic_embedding (p : ℕ) [Fact p.Prime] :
    ∃ e : functionField p →+* analyticField, e (jBase p) = holInclusion analyticJ ∧
      e (jTarget p) = holInclusion (analyticTarget p) ∧ e (fieldUnit p) = holInclusion (analyticUnit p) := by
  have hs (P : ℤ[X][X]) : bivarEval P (jBase p) (jTarget p) = 0 ↔
      bivarEval P (holInclusion analyticJ) (holInclusion (analyticTarget p)) = 0 := by
    rw [functionField_vanishing,← map_bivarEval,(map_eq_zero_iff _ (IsFractionRing.injective _ _))]
    constructor
    · intro h
      apply Subtype.ext
      funext τ
      exact (map_bivarEval (evalHol τ) _ _ _).trans (h τ)
    · intro h τ
      have he := congrArg (evalHol τ) h
      rwa [map_bivarEval,map_zero] at he
  obtain ⟨e,h₀,h₁⟩ := lift_two_generators _ _ _ _ (coordinates_generate p) hs
  refine ⟨e,h₀,h₁,?_⟩
  have hD : bivarEval (denomPoly p) (jBase p) (jTarget p) ≠ 0 := by
    intro h
    obtain ⟨τ,hτ⟩ := good_denom p
    exact hτ ((functionField_vanishing p _).mp h τ)
  have hU : fieldUnit p * bivarEval (denomPoly p) (jBase p) (jTarget p) =
      bivarEval (numer p) (jBase p) (jTarget p) := by
    have hf : fieldUnit p = bivarEval (numer p) (jBase p) (jTarget p) /
        bivarEval (denomPoly p) (jBase p) (jTarget p) := by
      apply Subtype.ext
      change (fieldUnit p).val = (functionField p).subtype (_ / _)
      rw [map_div₀,map_bivarEval,map_bivarEval]
      exact fieldUnit_formula p
    exact (eq_div_iff hD).mp hf
  have hA : analyticUnit p * bivarEval (denomPoly p) analyticJ (analyticTarget p) =
      bivarEval (numer p) analyticJ (analyticTarget p) := by
    apply Subtype.ext
    funext τ
    exact calc
      evalHol τ (_ * _) = _ := map_mul _ _ _
      _ = _ := by rw [map_bivarEval,mul_comm]; exact analytic_unit_equation p τ
      _ = _ := (map_bivarEval (evalHol τ) _ _ _).symm
  apply mul_right_cancel₀ ((map_ne_zero_iff _ e.injective).mpr hD)
  rw [← map_mul,hU,map_bivarEval,map_bivarEval,h₀,h₁,← map_bivarEval,← map_bivarEval,← map_mul,hA]
end
end Submission.Lib.PrimeLevelModularUnit
