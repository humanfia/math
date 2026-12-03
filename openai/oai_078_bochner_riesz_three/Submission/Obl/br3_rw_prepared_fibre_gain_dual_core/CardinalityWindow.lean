/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/CardinalityWindow.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
-- Reused from this obligation o005, peer x0093, audited commit298af90d.
-- Existing source attributions are retained below.
import Submission.Obl.br3_rw_multiscale_of_expansion.ProfileWindows

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.CardinalityWindow

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (Nonconcentrated)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion

/-- A large actual population supplies a superlinear suffix at a prescribed
smaller exponent. No Frostman input at that exponent is assumed. The final
inequality retains the cardinality surplus needed to bound the suffix length. -/
theorem exists_cardinality_window {N n : ℕ} {ρ u β : ℝ} {P : Finset Plane}
    (h : ExactProfile n (2 ^ (2 * N)) 9 P (blockGrid N))
    (hP : P.Nonempty) (hρ : 0 < ρ) (hscale : mesh N n ≤ ρ) (hβ : 0 ≤ β)
    (hcard : ρ ^ (-u) ≤ (P.card : ℝ)) :
    ∃ a : ℕ, a ≤ n ∧
      (∀ j, a ≤ j → j ≤ n →
        (h.population j : ℝ) ≤ (mesh N j / mesh N a) ^ β * h.population a) ∧
      (∀ x ∈ P, Nonconcentrated ρ β
        ((9 * ((2 : ℝ) ^ N) ^ β) * (mesh N a) ^ (-β))
        (cell P (blockGrid N a) x)) ∧
      (∀ x ∈ P, Nonconcentrated (mesh N (n - a)) β
        (9 * (4 * (2 : ℝ) ^ N) ^ β) (windowPoints N a n P x)) ∧
      u * Real.log (1 / ρ) - Real.log 9 - (β * N * Real.log 2) * n ≤
        ((2 - β) * N * Real.log 2) * (n - a : ℕ) := by
  obtain ⟨a, han, hpop, hlength⟩ := h.exists_superlinear_window β
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hρ (-u)) hcard
  rw [Real.log_rpow hρ, h.log_total hP] at hlog
  have hroot : Real.log (h.roots : ℝ) ≤ Real.log 9 :=
    Real.log_le_log (Nat.cast_pos.mpr h.roots_pos) (Nat.cast_le.mpr h.roots_le)
  have hlower : u * Real.log (1 / ρ) - Real.log 9 ≤
      ∑ j ∈ range n, Real.log (h.branching j : ℝ) := by
    rw [one_div, Real.log_inv]
    nlinarith
  refine ⟨a, han, hpop, ?_, ?_, by linarith⟩
  · intro x hx z r hρr _
    have hh := window_ball_card_le_all N a n han P h.population h.cell_card hβ
      (le_refl 1) (by simpa only [one_mul] using hpop) hx z (hscale.trans hρr)
    calc
      _ ≤ (9 * 1 * ((2 : ℝ) ^ N) ^ β) * (r / mesh N a) ^ β *
          (cell P (blockGrid N a) x).card := hh
      _ = _ := by
        rw [Real.div_rpow (hρ.trans_le hρr).le (mesh_pos N a).le,
          Real.rpow_neg (mesh_pos N a).le]
        ring
  · intro x hx
    simpa only [mul_one] using
      windowPoints_nonconcentrated N a n han P h.population h.cell_card hβ (le_refl 1)
        (by simpa only [one_mul] using hpop) hx

/-- A fixed cardinality surplus yields a positive fraction of scales.
Both the fraction and the terminal-depth threshold are chosen before `N`. -/
theorem exists_long_cardinality_window (u β : ℝ)
    (hβ : 0 ≤ β) (hβu : β < u) (hu2 : u ≤ 2) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ n₀ : ℕ,
      ∀ N n : ℕ, 0 < N → n₀ ≤ n → ∀ ρ : ℝ, 0 < ρ →
      mesh N n ≤ ρ → ρ / 4 < mesh N (n - 1) →
      ∀ P : Finset Plane,
      ∀ h : ExactProfile n (2 ^ (2 * N)) 9 P (blockGrid N),
      P.Nonempty → ρ ^ (-u) ≤ (P.card : ℝ) →
      ∃ a : ℕ, a ≤ n ∧ θ * n ≤ (n - a : ℕ) ∧
        (∀ j, a ≤ j → j ≤ n →
          (h.population j : ℝ) ≤ (mesh N j / mesh N a) ^ β * h.population a) ∧
        (∀ x ∈ P, Nonconcentrated ρ β
          ((9 * ((2 : ℝ) ^ N) ^ β) * (mesh N a) ^ (-β))
          (cell P (blockGrid N a) x)) ∧
        (∀ x ∈ P, Nonconcentrated (mesh N (n - a)) β
          (9 * (4 * (2 : ℝ) ^ N) ^ β) (windowPoints N a n P x)) := by
  have hu : 0 ≤ u := hβ.trans hβu.le
  have hgap : 0 < u - β := sub_pos.mpr hβu
  have hβ2 : 0 < 2 - β := sub_pos.mpr (hβu.trans_le hu2)
  let θ := (u - β) / (2 * (2 - β))
  have hθ : 0 < θ := div_pos hgap (by positivity)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max (1 : ℝ) (2 * (3 * u + 4) / (u - β)))
  refine ⟨θ, hθ, n₀, ?_⟩
  intro N n hN hn₀n ρ hρ hscale hprev P h hP hcard
  have hnreal : (1 : ℝ) < n :=
    ((le_max_left _ _).trans_lt hn₀).trans_le (Nat.cast_le.mpr hn₀n)
  have hn : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2N : Real.log 2 ≤ (N : ℝ) * Real.log 2 :=
    le_mul_of_one_le_left hlog2.le hN1
  have hA : 0 < (N : ℝ) * Real.log 2 := by positivity
  have hC : 3 * u + 4 ≤ ((u - β) / 2) * n := by
    have hh : 2 * (3 * u + 4) / (u - β) ≤ (n : ℝ) :=
      ((le_max_right _ _).trans hn₀.le).trans (Nat.cast_le.mpr hn₀n)
    have hh' := (div_le_iff₀ hgap).mp hh
    nlinarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog9 : Real.log 9 ≤ 4 * Real.log 2 := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 9)
      (by norm_num : (9 : ℝ) ≤ 2 ^ (4 : ℕ))
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have hlog9N : Real.log 9 ≤ 4 * ((N : ℝ) * Real.log 2) :=
    hlog9.trans (mul_le_mul_of_nonneg_left hlog2N (by norm_num))
  have hNu := mul_le_mul_of_nonneg_left hlog2N hu
  have herror : u * ((N : ℝ) * Real.log 2 + Real.log 4) + Real.log 9 ≤
      (3 * u + 4) * ((N : ℝ) * Real.log 2) := by
    rw [hlog4]
    nlinarith only [hNu, hlog9N]
  have hlogscale := log_separation_lower N n hn hρ hprev
  have hlogu := mul_le_mul_of_nonneg_left hlogscale hu
  have hCscaled := mul_le_mul_of_nonneg_right hC hA.le
  obtain ⟨a, han, hpop, hcell, hwindow, hlength⟩ :=
    exists_cardinality_window h hP hρ hscale hβ hcard
  have hlen : ((u - β) / 2) * ((N : ℝ) * Real.log 2) * n ≤
      (2 - β) * ((N : ℝ) * Real.log 2) * (n - a : ℕ) := by
    nlinarith only [hlength, hlogu, herror, hCscaled]
  refine ⟨a, han, ?_, hpop, hcell, hwindow⟩
  apply (mul_le_mul_iff_of_pos_right (mul_pos hβ2 hA)).mp
  calc
    (θ * n) * ((2 - β) * ((N : ℝ) * Real.log 2)) =
        ((u - β) / 2) * ((N : ℝ) * Real.log 2) * n := by
      dsimp [θ]
      field_simp [hβ2.ne']
    _ ≤ (2 - β) * ((N : ℝ) * Real.log 2) * (n - a : ℕ) := hlen
    _ = (n - a : ℕ) * ((2 - β) * ((N : ℝ) * Real.log 2)) := by ring

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.CardinalityWindow
