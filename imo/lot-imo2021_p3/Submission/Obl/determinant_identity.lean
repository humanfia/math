import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.determinant_identity`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.determinant_identity`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/determinant_identity/`
belong to this obligation.
-/

theorem Submission.determinant_identity : ∀ bb kk dd hh ee xx : ℝ, hh ≠ 0 → (((bb - dd) ^ 2 + (kk - hh) ^ 2) - ((dd - 1) ^ 2 + hh ^ 2)) ≠ 0 → 4 * hh * (((bb - dd) ^ 2 + (kk - hh) ^ 2) - ((dd - 1) ^ 2 + hh ^ 2)) * ((((ee + xx) / 2) - (1 / 2)) * ((kk + (((bb - dd) ^ 2 + (kk - hh) ^ 2) / (((bb - dd) ^ 2 + (kk - hh) ^ 2) - ((dd - 1) ^ 2 + hh ^ 2))) * (0 - kk)) - ((dd ^ 2 + hh ^ 2 - dd) / (2 * hh))) - (((((ee + xx) / 2 - dd) ^ 2 + hh ^ 2 - ((xx - ee) / 2) ^ 2) / (2 * hh)) - ((dd ^ 2 + hh ^ 2 - dd) / (2 * hh))) * ((bb + (((bb - dd) ^ 2 + (kk - hh) ^ 2) / (((bb - dd) ^ 2 + (kk - hh) ^ 2) - ((dd - 1) ^ 2 + hh ^ 2))) * (1 - bb)) - (1 / 2))) = -hh^2*kk^2*xx - ee*hh^2*kk^2 - dd^2*kk^2*xx - dd^2*ee*kk^2 + 2*bb*ee*hh^2*xx + 2*bb*dd^2*ee*xx - bb^2*hh^2*xx - bb^2*ee*hh^2 - bb^2*dd^2*xx - bb^2*dd^2*ee - 2*ee*hh^2*xx - 2*dd^2*ee*xx + 2*ee*hh*kk*xx - ee*kk^2*xx + hh^2*kk^2 + 2*dd*kk^2*xx + 2*dd*ee*kk^2 + dd^2*kk^2 - 2*bb*dd*ee*xx - bb^2*ee*xx + bb^2*hh^2 + 2*bb^2*dd*xx + 2*bb^2*dd*ee + bb^2*dd^2 + hh^2*xx + ee*hh^2 + 2*dd*ee*xx + dd^2*xx + dd^2*ee - 2*hh*kk*xx - 2*ee*hh*kk - 2*dd*kk^2 + 2*bb*ee*xx - 2*bb*dd*xx - 2*bb*dd*ee - 2*bb^2*dd - ee*xx - hh^2 - dd^2 + 2*hh*kk + 2*bb*dd := by
  intro bb kk dd hh ee xx hh0 hTd
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have h2h : (2 : ℝ) * hh ≠ 0 := mul_ne_zero h2 hh0
  field_simp [hh0, hTd, h2h]
  ring
