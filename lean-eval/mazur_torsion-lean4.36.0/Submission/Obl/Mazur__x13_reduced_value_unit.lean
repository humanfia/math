import Mathlib
import ChallengeDeps
import Submission.Lib.LevelThirteenDescent
import Submission.Obl.Mazur__x13_reduced_value_unit.Norm
import Submission.Obl.Mazur__x13_reduced_value_unit.SquareValue
open Polynomial Submission.Lib.LevelThirteenDescent Submission.Obl.Mazur__x13_reduced_value_unit
open scoped NumberField
theorem Submission.Mazur.x13_reduced_value_unit : Irreducible Submission.Lib.LevelThirteenDescent.fieldPolynomial → (∃ B : PowerBasis ℤ Submission.Lib.LevelThirteenDescent.Integers, (B.gen : Submission.Lib.LevelThirteenDescent.RootField) = AdjoinRoot.root Submission.Lib.LevelThirteenDescent.fieldPolynomial ∧ B.dim = 6) → IsPrincipalIdealRing Submission.Lib.LevelThirteenDescent.Integers → ∀ u v : Polynomial ℚ, u.Monic → u.natDegree ≤ 2 → u ∣ Submission.Lib.LevelThirteenDescent.curvePolynomial - v ^ 2 → ∃ (c : ℚ) (e : Submission.Lib.LevelThirteenDescent.Integersˣ) (w : Submission.Lib.LevelThirteenDescent.RootField), c ≠ 0 ∧ (∃ z : Submission.Lib.LevelThirteenDescent.Integers, (2 : Submission.Lib.LevelThirteenDescent.Integers) ∣ (e : Submission.Lib.LevelThirteenDescent.Integers) - z ^ 2) ∧ Polynomial.aeval Submission.Lib.LevelThirteenDescent.theta u = algebraMap ℚ Submission.Lib.LevelThirteenDescent.RootField c * ((e : Submission.Lib.LevelThirteenDescent.Integers) : Submission.Lib.LevelThirteenDescent.RootField) * w ^ 2 := by
  intro hirr ⟨B, hgen, _⟩ hpid u v hu hdeg hd
  let : Fact (Irreducible fieldPolynomial) := ⟨hirr⟩
  let B' : PowerBasis ℤ (𝓞 RootField) := B
  let : IsPrincipalIdealRing (𝓞 RootField) := hpid
  by_cases h1 : u = 1
  · exact ⟨1, 1, 1, one_ne_zero, ⟨1, by simp⟩, by simp [h1]⟩
  obtain ⟨U, s, hs, hU, hUd, hmap, D, V, W, hVd, hV, he⟩ :=
    integral_equation u v hu h1 hdeg hd
  have hf : aeval (B'.gen^2) curveZ = 0 := curveZ_at_gen B.gen hgen
  have ht : 2*B'.gen = aeval (B'.gen^2) twiceRoot := twice_root_at_gen B.gen hgen
  have hN := norm_integral_value u v hu hd U s hmap B'.gen hgen
  obtain ⟨w, e, hew⟩ := square_value B' hf ht hU hUd hVd hV he hN
  obtain ⟨z, hz⟩ := unit_mod_two B'.gen w e U (eval_coprime_two B'.gen hf U hU hUd) hew
  refine ⟨s⁻¹, e, (w : RootField), inv_ne_zero hs, ⟨z, hz⟩, ?_⟩
  have h := congrArg (algebraMap (𝓞 RootField) RootField) hew
  change algebraMap (𝓞 RootField) RootField (w^2 * (e : 𝓞 RootField)) =
    ((aeval (B'.gen^2) U : 𝓞 RootField) : RootField) at h
  rw [map_mul, map_pow, coe_eval_int B'.gen hgen, hmap, map_mul, aeval_C] at h
  change aeval theta u = algebraMap ℚ RootField s⁻¹ * ((e : 𝓞 RootField) : RootField) * (w : RootField)^2
  rw [map_inv₀, mul_assoc, mul_comm ((e : 𝓞 RootField) : RootField), h, inv_mul_cancel_left₀]
  simpa only [map_zero] using (algebraMap ℚ RootField).injective.ne hs
