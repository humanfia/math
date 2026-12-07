import Mathlib
import ChallengeDeps

/-! Scalar identities used in the normalised complex proof of IMO 2026 P2. -/

namespace Submission.Obl.Root

open Complex
open scoped ComplexConjugate

lemma im_two_mul (z : ℂ) : ((2 : ℂ) * z).im = 2 * z.im := by
  rw [Complex.mul_im]
  norm_num

lemma im_four_mul (z : ℂ) : ((4 : ℂ) * z).im = 4 * z.im := by
  rw [Complex.mul_im]
  norm_num

/-- The first scalar identity: the imaginary part of `(K-1)(2L-τ)conj((L-1)τ)` for
`K = 1 - r z̄`, `L = τ(1-ρz)` is `r|τ|² · Q₂`. -/
lemma key_one (τ z : ℂ) (r ρ : ℝ) (hz : z.re ^ 2 + z.im ^ 2 = 1) :
    (((1 - (r : ℂ) * conj z) - 1) * (2 * (τ * (1 - (ρ : ℂ) * z)) - τ)
        * conj ((τ * (1 - (ρ : ℂ) * z) - 1) * τ)).im
      = r * (τ.re ^ 2 + τ.im ^ 2) *
          (2 * (τ.re * z.im + τ.im * z.re) * ρ ^ 2
            - (2 * τ.re * z.re * z.im + τ.im * (z.re ^ 2 - z.im ^ 2) + 2 * τ.im) * ρ
            + ((τ.re * z.im + τ.im * z.re) - z.im)) := by
  simp [Complex.mul_re, Complex.mul_im]
  linear_combination
    (2 * τ.re * τ.im ^ 2 * z.im * r * ρ ^ 2 + 2 * τ.re ^ 3 * z.im * r * ρ ^ 2
      - 2 * τ.re ^ 2 * τ.im * r * ρ + 2 * τ.re ^ 2 * τ.im * z.re * r * ρ ^ 2
      - 2 * τ.im ^ 3 * r * ρ + 2 * τ.im ^ 3 * z.re * r * ρ ^ 2) * hz

/-- The second scalar identity: the imaginary part of `(K-τ)conj((L-τ)(2K-1))` for
`K = 1 - r z̄`, `L = τ(1-ρz)` is `-ρ · Q₃`. -/
lemma key_two (τ z : ℂ) (r ρ : ℝ) (hz : z.re ^ 2 + z.im ^ 2 = 1) :
    (((1 - (r : ℂ) * conj z) - τ)
        * conj (((τ * (1 - (ρ : ℂ) * z)) - τ) * (2 * (1 - (r : ℂ) * conj z) - 1))).im
      = -ρ * (-2 * (τ.re * z.im + τ.im * z.re) * r ^ 2
          + (2 * τ.re * z.re * z.im + τ.im * (z.re ^ 2 - z.im ^ 2) + 2 * τ.im) * r
          + ((τ.re ^ 2 + τ.im ^ 2) * z.im - (τ.re * z.im + τ.im * z.re))) := by
  simp [Complex.mul_re, Complex.mul_im]
  linear_combination
    (2 * τ.re * z.im * r ^ 2 * ρ + 2 * τ.im * z.re * r ^ 2 * ρ - 2 * τ.im * r * ρ) * hz

end Submission.Obl.Root
