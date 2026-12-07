import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.chi_bridge`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.chi_bridge`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/chi_bridge/`
belong to this obligation.
-/

namespace Submission.Obl.chi_bridge

/-- Clearing the sine-rule denominators: with
`E' = (k - l cos mu) sin x sin(be - x - a2) - l sin mu sin a2 cos be` and
`P = sin(x+a1) sin(x+a2) sin be`, the sine rules give `E' * P = b sin x * F`. -/
lemma prod_ident (k l b c x a1 a2 al be ga mu : ℝ)
    (hmu : mu + a1 + a2 = al)
    (hk : k * Real.sin (x + a1) = c * Real.sin x)
    (hl : l * Real.sin (x + a2) = b * Real.sin x)
    (hbc : b * Real.sin ga = c * Real.sin be) :
    ((k - l * Real.cos mu) * Real.sin x * Real.sin (be - x - a2)
        - l * Real.sin mu * Real.sin a2 * Real.cos be)
      * (Real.sin (x + a1) * Real.sin (x + a2) * Real.sin be)
    = b * Real.sin x *
      (Real.sin x * Real.sin (be - x - a2)
          * (Real.sin ga * Real.sin (x + a2)
              - Real.sin be * Real.cos (al - a1 - a2) * Real.sin (x + a1))
        - Real.sin be * Real.sin (al - a1 - a2) * Real.sin (x + a1) * Real.sin a2
            * Real.cos be) := by
  have hmu' : mu = al - a1 - a2 := by linarith
  rw [hmu']
  linear_combination
    (Real.sin x * Real.sin (be - x - a2) * Real.sin (x + a2) * Real.sin be) * hk
    - (Real.cos (al - a1 - a2) * (Real.sin x * Real.sin (be - x - a2))
          * Real.sin (x + a1) * Real.sin be
        + Real.sin (al - a1 - a2) * Real.sin a2 * Real.cos be
            * Real.sin (x + a1) * Real.sin be) * hl
    - (Real.sin x * (Real.sin x * Real.sin (be - x - a2)) * Real.sin (x + a2)) * hbc

/-- Two homogeneous linear relations in `(cos chi, sin chi)`: from
`A cos chi + B sin chi = 0` and `A D - B C = 0`, with `A^2 + B^2 ≠ 0`,
deduce `C cos chi + D sin chi = 0`. -/
lemma lin_system (A B C D chi : ℝ)
    (hAB : A ^ 2 + B ^ 2 ≠ 0)
    (h1 : A * Real.cos chi + B * Real.sin chi = 0)
    (h2 : A * D - B * C = 0) :
    C * Real.cos chi + D * Real.sin chi = 0 := by
  have hAX : A * (C * Real.cos chi + D * Real.sin chi) = 0 := by
    linear_combination C * h1 + Real.sin chi * h2
  have hBX : B * (C * Real.cos chi + D * Real.sin chi) = 0 := by
    linear_combination D * h1 - Real.cos chi * h2
  have hsum : (A ^ 2 + B ^ 2) * (C * Real.cos chi + D * Real.sin chi) = 0 := by
    linear_combination A * hAX + B * hBX
  exact (mul_eq_zero.mp hsum).resolve_left hAB

end Submission.Obl.chi_bridge

theorem Submission.chi_bridge : ∀ (k l b c x a1 a2 al be ga mu chi : ℝ), al + be + ga = Real.pi → mu + a1 + a2 = al → k * Real.sin (x + a1) = c * Real.sin x → l * Real.sin (x + a2) = b * Real.sin x → b * Real.sin ga = c * Real.sin be → l * Real.sin mu * Real.cos chi = (k - l * Real.cos mu) * Real.sin chi → b ≠ 0 → c ≠ 0 → Real.sin x ≠ 0 → Real.sin be ≠ 0 → ((l * Real.sin mu) ^ 2 + (k - l * Real.cos mu) ^ 2 ≠ 0) → (Real.sin x * Real.sin (be - x - a2) * (Real.sin ga * Real.sin (x + a2) - Real.sin be * Real.cos (al - a1 - a2) * Real.sin (x + a1)) - Real.sin be * Real.sin (al - a1 - a2) * Real.sin (x + a1) * Real.sin a2 * Real.cos be) = 0 → Real.cos chi * Real.sin x * Real.sin (be - x - a2) = Real.sin chi * Real.sin a2 * Real.cos be := by
  intro k l b c x a1 a2 al be ga mu chi hsum hmu hk hl hbc hcot hb hc hsx hsbe hnv hF
  -- the non-vanishing of `P = sin(x+a1) sin(x+a2) sin be`
  have hA1 : Real.sin (x + a1) ≠ 0 := by
    intro h
    have h2 : c * Real.sin x = 0 := by rw [← hk, h, mul_zero]
    exact hc ((mul_eq_zero.mp h2).resolve_right hsx)
  have hA2 : Real.sin (x + a2) ≠ 0 := by
    intro h
    have h2 : b * Real.sin x = 0 := by rw [← hl, h, mul_zero]
    exact hb ((mul_eq_zero.mp h2).resolve_right hsx)
  have hP : Real.sin (x + a1) * Real.sin (x + a2) * Real.sin be ≠ 0 :=
    mul_ne_zero (mul_ne_zero hA1 hA2) hsbe
  -- the product identity E' * P = b sin x * F, and F = 0
  have hkey := Submission.Obl.chi_bridge.prod_ident k l b c x a1 a2 al be ga mu hmu hk hl hbc
  have hEP :
      ((k - l * Real.cos mu) * Real.sin x * Real.sin (be - x - a2)
        - l * Real.sin mu * Real.sin a2 * Real.cos be)
        * (Real.sin (x + a1) * Real.sin (x + a2) * Real.sin be) = 0 := by
    rw [hkey, hF, mul_zero]
  have hE0 :
      (k - l * Real.cos mu) * Real.sin x * Real.sin (be - x - a2)
        - l * Real.sin mu * Real.sin a2 * Real.cos be = 0 :=
    (mul_eq_zero.mp hEP).resolve_right hP
  -- the linear-algebra step with A = l sin mu, B = -(k - l cos mu),
  -- C = sin x * sin(be - x - a2), D = -(sin a2 * cos be)
  have hAB : (l * Real.sin mu) ^ 2 + (-(k - l * Real.cos mu)) ^ 2 ≠ 0 := by
    have hsq : (-(k - l * Real.cos mu)) ^ 2 = (k - l * Real.cos mu) ^ 2 := by ring
    rw [hsq]
    exact hnv
  have h1 :
      (l * Real.sin mu) * Real.cos chi + (-(k - l * Real.cos mu)) * Real.sin chi = 0 := by
    linear_combination hcot
  have h2 :
      (l * Real.sin mu) * (-(Real.sin a2 * Real.cos be))
        - (-(k - l * Real.cos mu)) * (Real.sin x * Real.sin (be - x - a2)) = 0 := by
    linear_combination hE0
  have hlin :=
    Submission.Obl.chi_bridge.lin_system (l * Real.sin mu) (-(k - l * Real.cos mu))
      (Real.sin x * Real.sin (be - x - a2)) (-(Real.sin a2 * Real.cos be)) chi hAB h1 h2
  linear_combination hlin
