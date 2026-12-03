/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/Stability.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.Model

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

open Submission.Lib.BR3Incidence (Plane)

/-- At sufficiently small separation, every grid dilation is at most rho^-2.
Only this smallness threshold depends on the block size. -/
theorem grid_base_le_inv_sq {ρ : ℝ} {N n k : ℕ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hfine : 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4)
    (hprev : ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)))
    (hsmall : ρ < 1 / (4 * (2 : ℝ) ^ N)) (hk : k ≤ n) :
    (2 : ℝ) ^ (N * k) ≤ ρ ^ (-2 : ℝ) := by
  have hn : 0 < n := by
    by_contra hn
    have : n = 0 := by omega
    subst n
    norm_num at hfine
    linarith
  have hpow : (2 : ℝ) ^ (N * n) =
      (2 : ℝ) ^ (N * (n - 1)) * (2 : ℝ) ^ N := by
    rw [← pow_add]
    congr 1
    calc
      N * n = N * ((n - 1) + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      _ = N * (n - 1) + N := by ring
  have hprev' : ρ * (2 : ℝ) ^ (N * (n - 1)) < 4 := by
    have hh := (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (N * (n - 1)))).mp hprev
    linarith
  have hsmall' : ρ * (4 * (2 : ℝ) ^ N) ≤ 1 :=
    ((lt_div_iff₀ (by positivity)).mp hsmall).le
  have hterminal : ρ ^ 2 * (2 : ℝ) ^ (N * n) ≤ 1 := by
    rw [hpow]
    have hh := mul_le_mul_of_nonneg_right hprev'.le
      (by positivity : 0 ≤ ρ * (2 : ℝ) ^ N)
    nlinarith
  have hinv : (2 : ℝ) ^ (N * n) ≤ 1 / ρ ^ 2 :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith [hterminal])
  calc
    (2 : ℝ) ^ (N * k) ≤ (2 : ℝ) ^ (N * n) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left N hk)
    _ ≤ 1 / ρ ^ 2 := hinv
    _ = ρ ^ (-2 : ℝ) := by rw [Real.rpow_neg hρ.le]; norm_num

/-- A small dimension perturbation of an upper prefix bound is paid by twice
that perturbation in the prefix allowance. -/
theorem prefix_factor_shift {ρ L ψ ψ' d d' ν : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hL : 1 ≤ L)
    (hLρ : L ≤ ρ ^ (-2 : ℝ)) (hν : 0 ≤ ν)
    (hd : d' ≤ d + ν) (hψ : ψ' + 2 * ν ≤ ψ) :
    ρ ^ (-ψ') * L ^ d' ≤ ρ ^ (-ψ) * L ^ d := by
  have hLpos : 0 < L := by linarith
  have hp : L ^ ν ≤ ρ ^ (-(2 * ν)) := by
    calc
      L ^ ν ≤ (ρ ^ (-2 : ℝ)) ^ ν := Real.rpow_le_rpow hLpos.le hLρ hν
      _ = ρ ^ (-(2 * ν)) := by rw [← Real.rpow_mul hρ.le]; congr 1; ring
  calc
    ρ ^ (-ψ') * L ^ d' ≤ ρ ^ (-ψ') * L ^ (d + ν) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL hd) (by positivity)
    _ = (ρ ^ (-ψ') * L ^ ν) * L ^ d := by rw [Real.rpow_add hLpos]; ring
    _ ≤ (ρ ^ (-ψ') * ρ ^ (-(2 * ν))) * L ^ d := by gcongr
    _ = ρ ^ (-ψ' - 2 * ν) * L ^ d := by rw [← Real.rpow_add hρ]; congr 2
    _ ≤ ρ ^ (-ψ) * L ^ d := by
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)) (by positivity)

/-- All sparse and regular input conditions persist near the original dimensions.
The regularity equalities themselves need no loss. -/
theorem ProfileInput.shift_dimensions {ρ ψ ψ' η η' s d s' d' ν : ℝ}
    {N n : ℕ} {q : ℕ → Plane → Fin 2 → ℤ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (h : ProfileInput ρ ψ' η' s' d' N n q P m T)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hfine : 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4)
    (hprev : ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)))
    (hsmall : ρ < 1 / (4 * (2 : ℝ) ^ N))
    (hη : η' ≤ η) (hslo : s ≤ s' + (η - η'))
    (hdlo : d ≤ d' + (η - η'))
    (hshi : s' + η' ≤ s + η) (hdhi : d' + η' ≤ d + η)
    (hν : 0 ≤ ν) (hdν : d' ≤ d + ν) (hψ : ψ' + 2 * ν ≤ ψ) :
    ProfileInput ρ ψ η s d N n q P m T := by
  refine ⟨h.1.shift_dimensions hρ hη hslo hdlo, ?_, ?_,
    h.2.2.2.1, h.2.2.2.2.1, ?_⟩
  · exact h.2.1.trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith))
  · exact h.2.2.1.trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith))
  · intro k hk
    exact (h.2.2.2.2.2 k hk).trans (prefix_factor_shift hρ hρ1.le
      (one_le_pow₀ (by norm_num))
      (grid_base_le_inv_sq hρ hρ1 hfine hprev hsmall hk) hν hdν hψ)

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
