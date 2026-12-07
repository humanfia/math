import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.dagger_trig`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.dagger_trig`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/dagger_trig/`
belong to this obligation.
-/

namespace Submission.Obl.dagger_trig

/-- Express the sine of a difference through cotangents:
`sin (A - B) = sin A * sin B * (cot B - cot A)` whenever the two sines are non-zero. -/
lemma sin_sub_eq_sin_mul_sin_mul_cot_sub {A B : ℝ} (hA : Real.sin A ≠ 0)
    (hB : Real.sin B ≠ 0) :
    Real.sin (A - B) = Real.sin A * Real.sin B * (Real.cot B - Real.cot A) := by
  rw [Real.sin_sub, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  field_simp [hA, hB]

end Submission.Obl.dagger_trig

theorem Submission.dagger_trig : ∀ (x a1 a2 lam chi u z be ga : ℝ), Real.sin lam * Real.sin be * Real.sin (x + a1) = Real.sin chi * Real.sin ga * Real.sin (x + a2) → Real.sin ga ^ 2 * Real.sin a1 * Real.sin (x + a2) * (Real.cot u - Real.cot lam) = Real.sin be ^ 2 * Real.sin a2 * Real.sin (x + a1) * (Real.cot z - Real.cot chi) → Real.sin ga ≠ 0 → Real.sin (x + a2) ≠ 0 → Real.sin lam ≠ 0 → Real.sin u ≠ 0 → Real.sin chi ≠ 0 → Real.sin z ≠ 0 → Real.sin ga * Real.sin a1 * Real.sin (lam - u) * Real.sin z = Real.sin be * Real.sin a2 * Real.sin (chi - z) * Real.sin u := by
  intro x a1 a2 lam chi u z be ga hR hE hga hxa2 hlam hu hchi hz
  -- Replace both sine-of-difference factors by their cotangent form.
  rw [Submission.Obl.dagger_trig.sin_sub_eq_sin_mul_sin_mul_cot_sub (A := lam) (B := u) hlam hu,
    Submission.Obl.dagger_trig.sin_sub_eq_sin_mul_sin_mul_cot_sub (A := chi) (B := z) hchi hz]
  -- `R` rearranged with the factors `sin be * sin (x + a1) * sin lam` on the left.
  have hR' : Real.sin be * Real.sin (x + a1) * Real.sin lam
      = Real.sin chi * Real.sin ga * Real.sin (x + a2) := by
    linear_combination hR
  -- Multiply `E5` by `sin lam` and use `R` to collapse the right-hand side.
  have hprod :
      (Real.sin ga * Real.sin (x + a2)) *
          (Real.sin ga * Real.sin a1 * Real.sin lam * (Real.cot u - Real.cot lam))
        = (Real.sin ga * Real.sin (x + a2)) *
          (Real.sin be * Real.sin a2 * Real.sin chi * (Real.cot z - Real.cot chi)) := by
    calc (Real.sin ga * Real.sin (x + a2)) *
          (Real.sin ga * Real.sin a1 * Real.sin lam * (Real.cot u - Real.cot lam))
        = Real.sin ga ^ 2 * Real.sin a1 * Real.sin (x + a2) *
            (Real.cot u - Real.cot lam) * Real.sin lam := by ring
      _ = Real.sin be ^ 2 * Real.sin a2 * Real.sin (x + a1) *
            (Real.cot z - Real.cot chi) * Real.sin lam := by rw [hE]
      _ = (Real.sin be * Real.sin a2 * (Real.cot z - Real.cot chi)) *
            (Real.sin be * Real.sin (x + a1) * Real.sin lam) := by ring
      _ = (Real.sin be * Real.sin a2 * (Real.cot z - Real.cot chi)) *
            (Real.sin chi * Real.sin ga * Real.sin (x + a2)) := by rw [hR']
      _ = (Real.sin ga * Real.sin (x + a2)) *
            (Real.sin be * Real.sin a2 * Real.sin chi * (Real.cot z - Real.cot chi)) := by ring
  have hkey := mul_left_cancel₀ (mul_ne_zero hga hxa2) hprod
  -- Multiply the reduced identity by `sin u * sin z`.
  calc Real.sin ga * Real.sin a1 *
        (Real.sin lam * Real.sin u * (Real.cot u - Real.cot lam)) * Real.sin z
      = (Real.sin u * Real.sin z) *
          (Real.sin ga * Real.sin a1 * Real.sin lam * (Real.cot u - Real.cot lam)) := by ring
    _ = (Real.sin u * Real.sin z) *
          (Real.sin be * Real.sin a2 * Real.sin chi * (Real.cot z - Real.cot chi)) := by rw [hkey]
    _ = Real.sin be * Real.sin a2 *
          (Real.sin chi * Real.sin z * (Real.cot z - Real.cot chi)) * Real.sin u := by ring
