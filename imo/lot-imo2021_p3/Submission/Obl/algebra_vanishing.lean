import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-!
# `Submission.algebra_vanishing`

The arithmetic core of the parent proof: if `h ≠ 0`, `BD² ≠ CD²` and the three relations
`H1`, `H2`, `H4` hold, then `Gp(b,k,d,h,e,x) = 0`.

The proof is the certificate (ii) of the parent proof: multiplying `Gp` by the degenerate
factor `2(b-1)·De` makes it a polynomial combination of `H1`, `H2`, `H4` (checked by `ring`),
and the degenerate factor cannot vanish when `h ≠ 0` and `BD² - CD² ≠ 0`.
-/

namespace Submission.Obl.algebra_vanishing

/-- Certificate (ii) of the parent proof: `(2b-2)·De·Gp` is a polynomial combination of
the three relations `H1`, `H2`, `H4`. -/
lemma gp_certificate (bb kk dd hh ee xx : ℝ) :
    (2 * bb - 2) * (hh - 2 * dd * hh + kk * dd - bb * hh + kk * hh ^ 2 - kk * dd ^ 2 + 2 * bb * dd * hh) *
      (-hh^2*kk^2*xx - ee*hh^2*kk^2 - dd^2*kk^2*xx - dd^2*ee*kk^2 + 2*bb*ee*hh^2*xx + 2*bb*dd^2*ee*xx - bb^2*hh^2*xx - bb^2*ee*hh^2 - bb^2*dd^2*xx - bb^2*dd^2*ee - 2*ee*hh^2*xx - 2*dd^2*ee*xx + 2*ee*hh*kk*xx - ee*kk^2*xx + hh^2*kk^2 + 2*dd*kk^2*xx + 2*dd*ee*kk^2 + dd^2*kk^2 - 2*bb*dd*ee*xx - bb^2*ee*xx + bb^2*hh^2 + 2*bb^2*dd*xx + 2*bb^2*dd*ee + bb^2*dd^2 + hh^2*xx + ee*hh^2 + 2*dd*ee*xx + dd^2*xx + dd^2*ee - 2*hh*kk*xx - 2*ee*hh*kk - 2*dd*kk^2 + 2*bb*ee*xx - 2*bb*dd*xx - 2*bb*dd*ee - 2*bb^2*dd - ee*xx - hh^2 - dd^2 + 2*hh*kk + 2*bb*dd) =
      (1 - 2 * dd - 4 * bb + hh ^ 2 + dd ^ 2 + 2 * kk ^ 2 + 8 * bb * dd + 6 * bb ^ 2 - 4 * kk ^ 2 * dd - 4 * bb * hh ^ 2 - 4 * bb * dd ^ 2 - 4 * bb * kk ^ 2 - 12 * bb ^ 2 * dd - 4 * bb ^ 3 + 2 * kk ^ 2 * hh ^ 2 + 2 * kk ^ 2 * dd ^ 2 + kk ^ 4 + 8 * bb * kk ^ 2 * dd + 6 * bb ^ 2 * hh ^ 2 + 6 * bb ^ 2 * dd ^ 2 + 2 * bb ^ 2 * kk ^ 2 + 8 * bb ^ 3 * dd + bb ^ 4 - 2 * kk ^ 4 * dd - 4 * bb * kk ^ 2 * hh ^ 2 - 4 * bb * kk ^ 2 * dd ^ 2 - 4 * bb ^ 2 * kk ^ 2 * dd - 4 * bb ^ 3 * hh ^ 2 - 4 * bb ^ 3 * dd ^ 2 - 2 * bb ^ 4 * dd + kk ^ 4 * hh ^ 2 + kk ^ 4 * dd ^ 2 + 2 * bb ^ 2 * kk ^ 2 * hh ^ 2 + 2 * bb ^ 2 * kk ^ 2 * dd ^ 2 + bb ^ 4 * hh ^ 2 + bb ^ 4 * dd ^ 2) * (kk * (dd ^ 2 - hh ^ 2) - 2 * bb * dd * hh) + (1 - 2 * dd - 2 * bb + 2 * kk * hh + 6 * bb * dd - 2 * kk ^ 2 * dd - 4 * bb * kk * hh + 2 * bb * kk ^ 2 - 6 * bb ^ 2 * dd + 2 * bb ^ 3 + 2 * kk ^ 3 * hh - kk ^ 4 + 2 * bb * kk ^ 2 * dd + 2 * bb ^ 2 * kk * hh - 2 * bb ^ 2 * kk ^ 2 + 2 * bb ^ 3 * dd - bb ^ 4) * (hh * ee * ((bb - 1) * (dd - 1) + kk * hh) - ((bb - 1) * hh - kk * (dd - 1)) * (dd ^ 2 + hh ^ 2 - dd * ee)) + (- hh * ee + hh ^ 3 + 4 * dd * hh * ee + dd ^ 2 * hh - 2 * kk * hh ^ 2 - kk * dd * ee + 3 * bb * hh * ee - 2 * bb * dd * hh - 2 * hh ^ 3 * ee - 2 * dd * hh ^ 3 - 6 * dd ^ 2 * hh * ee - 2 * dd ^ 3 * hh + kk * hh ^ 2 * ee + 5 * kk * dd * hh ^ 2 + 3 * kk * dd ^ 2 * ee + kk * dd ^ 3 - kk ^ 2 * hh * ee - bb * hh ^ 3 - 10 * bb * dd * hh * ee + 3 * bb * dd ^ 2 * hh + 2 * bb * kk * hh ^ 2 + 2 * bb * kk * dd * ee - 2 * bb * kk * dd ^ 2 - 3 * bb ^ 2 * hh * ee + 4 * bb ^ 2 * dd * hh + 4 * dd * hh ^ 3 * ee + 4 * dd ^ 3 * hh * ee + kk * hh ^ 4 - 4 * kk * dd * hh ^ 2 * ee - 4 * kk * dd ^ 3 * ee - kk * dd ^ 4 - 3 * kk ^ 2 * hh ^ 3 + 4 * kk ^ 2 * dd * hh * ee - 3 * kk ^ 2 * dd ^ 2 * hh - kk ^ 3 * dd * ee + 2 * kk ^ 3 * dd ^ 2 + 4 * bb * hh ^ 3 * ee + 2 * bb * dd * hh ^ 3 + 12 * bb * dd ^ 2 * hh * ee + 2 * bb * dd ^ 3 * hh - 6 * bb * kk * dd * hh ^ 2 - 4 * bb * kk * dd ^ 2 * ee + 2 * bb * kk * dd ^ 3 + bb * kk ^ 2 * hh * ee - 2 * bb * kk ^ 2 * dd * hh - bb ^ 2 * hh ^ 3 + 8 * bb ^ 2 * dd * hh * ee - 9 * bb ^ 2 * dd ^ 2 * hh - bb ^ 2 * kk * dd * ee + 2 * bb ^ 2 * kk * dd ^ 2 + bb ^ 3 * hh * ee - 2 * bb ^ 3 * dd * hh - 2 * kk * hh ^ 4 * ee + 2 * kk * dd ^ 4 * ee + 2 * kk ^ 2 * hh ^ 3 * ee + 2 * kk ^ 2 * dd * hh ^ 3 - 2 * kk ^ 2 * dd ^ 2 * hh * ee + 2 * kk ^ 2 * dd ^ 3 * hh - kk ^ 3 * hh ^ 2 * ee + kk ^ 3 * dd * hh ^ 2 + kk ^ 3 * dd ^ 2 * ee - 3 * kk ^ 3 * dd ^ 3 - 8 * bb * dd * hh ^ 3 * ee - 8 * bb * dd ^ 3 * hh * ee + 4 * bb * kk * dd * hh ^ 2 * ee + 4 * bb * kk * dd ^ 3 * ee + bb * kk ^ 2 * hh ^ 3 - 2 * bb * kk ^ 2 * dd * hh * ee + 5 * bb * kk ^ 2 * dd ^ 2 * hh - 2 * bb ^ 2 * hh ^ 3 * ee + 2 * bb ^ 2 * dd * hh ^ 3 - 6 * bb ^ 2 * dd ^ 2 * hh * ee + 2 * bb ^ 2 * dd ^ 3 * hh - bb ^ 2 * kk * hh ^ 2 * ee + bb ^ 2 * kk * dd * hh ^ 2 + bb ^ 2 * kk * dd ^ 2 * ee - 3 * bb ^ 2 * kk * dd ^ 3 + bb ^ 3 * hh ^ 3 - 2 * bb ^ 3 * dd * hh * ee + 5 * bb ^ 3 * dd ^ 2 * hh - kk ^ 3 * hh ^ 4 + kk ^ 3 * dd ^ 4 + 2 * bb * kk * hh ^ 4 * ee - 2 * bb * kk * dd ^ 4 * ee - 2 * bb * kk ^ 2 * dd * hh ^ 3 - 2 * bb * kk ^ 2 * dd ^ 3 * hh + 4 * bb ^ 2 * dd * hh ^ 3 * ee + 4 * bb ^ 2 * dd ^ 3 * hh * ee - bb ^ 2 * kk * hh ^ 4 + bb ^ 2 * kk * dd ^ 4 - 2 * bb ^ 3 * dd * hh ^ 3 - 2 * bb ^ 3 * dd ^ 3 * hh) * (2 * xx * (bb - 1) - (bb ^ 2 + kk ^ 2 - 1)) := by
  ring

end Submission.Obl.algebra_vanishing

theorem Submission.algebra_vanishing : ∀ bb kk dd hh ee xx : ℝ, hh ≠ 0 → (((bb - dd) ^ 2 + (kk - hh) ^ 2) - ((dd - 1) ^ 2 + hh ^ 2)) ≠ 0 → kk * (dd ^ 2 - hh ^ 2) - 2 * bb * dd * hh = 0 → hh * ee * ((bb - 1) * (dd - 1) + kk * hh) - ((bb - 1) * hh - kk * (dd - 1)) * (dd ^ 2 + hh ^ 2 - dd * ee) = 0 → 2 * xx * (bb - 1) - (bb ^ 2 + kk ^ 2 - 1) = 0 → -hh^2*kk^2*xx - ee*hh^2*kk^2 - dd^2*kk^2*xx - dd^2*ee*kk^2 + 2*bb*ee*hh^2*xx + 2*bb*dd^2*ee*xx - bb^2*hh^2*xx - bb^2*ee*hh^2 - bb^2*dd^2*xx - bb^2*dd^2*ee - 2*ee*hh^2*xx - 2*dd^2*ee*xx + 2*ee*hh*kk*xx - ee*kk^2*xx + hh^2*kk^2 + 2*dd*kk^2*xx + 2*dd*ee*kk^2 + dd^2*kk^2 - 2*bb*dd*ee*xx - bb^2*ee*xx + bb^2*hh^2 + 2*bb^2*dd*xx + 2*bb^2*dd*ee + bb^2*dd^2 + hh^2*xx + ee*hh^2 + 2*dd*ee*xx + dd^2*xx + dd^2*ee - 2*hh*kk*xx - 2*ee*hh*kk - 2*dd*kk^2 + 2*bb*ee*xx - 2*bb*dd*xx - 2*bb*dd*ee - 2*bb^2*dd - ee*xx - hh^2 - dd^2 + 2*hh*kk + 2*bb*dd = 0 := by
  intro bb kk dd hh ee xx hh0 hTd hH1 hH2 hH4
  set De : ℝ := (hh - 2 * dd * hh + kk * dd - bb * hh + kk * hh ^ 2 - kk * dd ^ 2 + 2 * bb * dd * hh) with hDe_def
  -- The degenerate factor `2*(b-1)*De` is non-zero.
  have hfac : (2 * bb - 2) * De ≠ 0 := by
    have hb1 : bb ≠ 1 := by
      intro hb
      subst hb
      have hk2 : kk ^ 2 = 0 := by linear_combination (-1 : ℝ) * hH4
      have hk : kk = 0 := sq_eq_zero_iff.mp hk2
      subst hk
      have hdh : dd * hh = 0 := by linear_combination (-1 / 2 : ℝ) * hH1
      have hd : dd = 0 := by
        rcases mul_eq_zero.mp hdh with h | h
        · exact h
        · exact absurd h hh0
      subst hd
      exact hTd (by ring)
    have hDe0 : De ≠ 0 := by
      intro hDe
      rw [hDe_def] at hDe
      -- `H2` rewritten in terms of `De`
      have hrel : ee * (kk * hh ^ 2 - kk * dd ^ 2 + 2 * bb * dd * hh - 2 * dd * hh + kk * dd - bb * hh + hh)
          - ((bb - 1) * hh - kk * (dd - 1)) * (dd ^ 2 + hh ^ 2) = 0 := by
        linear_combination hH2
      have hB2 : ((bb - 1) * hh - kk * (dd - 1)) * (dd ^ 2 + hh ^ 2) = 0 := by
        linear_combination (-1 : ℝ) * hrel + ee * hDe
      have hB : (bb - 1) * hh - kk * (dd - 1) = 0 := by
        rcases mul_eq_zero.mp hB2 with h | h
        · exact h
        · have hpos : 0 < dd ^ 2 + hh ^ 2 := by
            nlinarith [sq_nonneg dd, sq_pos_of_ne_zero hh0]
          exact absurd h (ne_of_gt hpos)
      -- `De = h·A + d·B` with `A = (b-1)(d-1) + k h`
      have hDeA : hh * ((bb - 1) * (dd - 1) + kk * hh)
          + dd * ((bb - 1) * hh - kk * (dd - 1)) = 0 := by
        linear_combination hDe
      have hA2 : hh * ((bb - 1) * (dd - 1) + kk * hh) = 0 := by
        linear_combination hDeA - dd * hB
      have hA : (bb - 1) * (dd - 1) + kk * hh = 0 := by
        rcases mul_eq_zero.mp hA2 with h | h
        · exact absurd h hh0
        · exact h
      -- from `A = B = 0` we get `b = 1`
      have hb11 : bb = 1 := by
        have hident : (bb - 1) * ((dd - 1) ^ 2 + hh ^ 2) = 0 := by
          linear_combination (dd - 1) * hA + hh * hB
        rcases mul_eq_zero.mp hident with h | h
        · linarith
        · have hpos : 0 < (dd - 1) ^ 2 + hh ^ 2 := by
            nlinarith [sq_nonneg (dd - 1), sq_pos_of_ne_zero hh0]
          exact absurd h (ne_of_gt hpos)
      exact hb1 hb11
    exact mul_ne_zero (by intro h; exact hb1 (by linarith)) hDe0
  -- The certificate and the vanishing relations give `Gp = 0`.
  have hkey := Submission.Obl.algebra_vanishing.gp_certificate bb kk dd hh ee xx
  rw [← hDe_def] at hkey
  rw [hH1, hH2, hH4] at hkey
  simp only [mul_zero, add_zero] at hkey
  exact (mul_eq_zero.mp hkey).resolve_left hfac
