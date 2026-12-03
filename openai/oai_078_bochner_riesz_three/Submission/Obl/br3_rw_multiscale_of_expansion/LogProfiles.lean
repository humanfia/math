import Submission.Obl.br3_rw_multiscale_of_expansion.Profiles

namespace Submission.Obl.br3_rw_multiscale_of_expansion

open Finset
open Submission.Obl.br3_rw_regularize (blockGrid)
open scoped BigOperators

section Partitions

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

theorem ExactProfile.log_branching_nonneg {n B R : ℕ} {P : Finset X}
    {q : ℕ → X → Y} (h : ExactProfile n B R P q) {k : ℕ} (hk : k < n) :
    0 ≤ Real.log (h.branching k : ℝ) :=
  Real.log_nonneg (Nat.one_le_cast.mpr (h.branching_pos k hk))

theorem ExactProfile.log_branching_le {n B R : ℕ} {P : Finset X}
    {q : ℕ → X → Y} (h : ExactProfile n B R P q) {k : ℕ} (hk : k < n) :
    Real.log (h.branching k : ℝ) ≤ Real.log (B : ℝ) :=
  Real.log_le_log (Nat.cast_pos.mpr (h.branching_pos k hk))
    (Nat.cast_le.mpr (h.branching_le k hk))

/-- The logarithm of the occupied-cell count is the cumulative branching sum. -/
theorem ExactProfile.log_cells {n B R : ℕ} {P : Finset X}
    {q : ℕ → X → Y} (h : ExactProfile n B R P q) (hne : P.Nonempty)
    {k : ℕ} (hk : k ≤ n) :
    Real.log ((cells P (q k)).card : ℝ) =
      Real.log (h.roots : ℝ) + ∑ j ∈ range k, Real.log (h.branching j : ℝ) := by
  have hb j (hj : j ∈ range k) : (h.branching j : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (h.branching_pos j ((mem_range.mp hj).trans_le hk)))
  rw [h.cells_card hne hk, Nat.cast_mul, Nat.cast_prod,
    Real.log_mul (ne_of_gt (Nat.cast_pos.mpr h.roots_pos)) (prod_ne_zero_iff.mpr hb),
    Real.log_prod hb]

end Partitions

/-- Each block contributes between zero and its ambient planar dimension. -/
theorem ExactProfile.grid_log_branching_le {N n R : ℕ} {P : Finset Plane}
    (h : ExactProfile n (2 ^ (2 * N)) R P (blockGrid N)) {k : ℕ} (hk : k < n) :
    Real.log (h.branching k : ℝ) ≤ 2 * N * Real.log 2 := by
  convert h.log_branching_le hk using 1
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  ring

/-- The original Frostman bound imposes the required cumulative lower bound on
the exact branching profile, with one fixed root and mesh constant. -/
theorem ExactProfile.grid_log_prefix_lower {N n : ℕ} {ρ d η : ℝ} {P : Finset Plane}
    (h : ExactProfile n (2 ^ (2 * N)) 9 P (blockGrid N))
    (hne : P.Nonempty) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hd : 0 ≤ d)
    (hnc : Submission.Lib.BR3Incidence.Nonconcentrated ρ d (ρ ^ (-η)) P)
    {k : ℕ} (hk : k ≤ n) (hcoarse : ρ ≤ 2 * (1 / (2 : ℝ) ^ (N * k))) :
    d * (N * k) * Real.log 2 - η * Real.log (1 / ρ) -
      (d * Real.log 2 + Real.log 9) ≤
        ∑ j ∈ range k, Real.log (h.branching j : ℝ) := by
  have hC : 1 ≤ ρ ^ (-η) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (neg_nonpos.mpr hη)
  obtain ⟨x, hx⟩ := hne
  have hnon : P.Nonempty := ⟨x, hx⟩
  have hh := grid_one_le_cells N k P hnc hC hd hx (by
    intro y hy
    rw [h.cell_card k hk y hy, h.cell_card k hk x hx])
  rw [max_eq_right hcoarse] at hh
  have hr : 0 < 2 * (1 / (2 : ℝ) ^ (N * k)) := by positivity
  have hK : (0 : ℝ) < (cells P (blockGrid N k)).card :=
    Nat.cast_pos.mpr ((hnon.image (blockGrid N k)).card_pos)
  have hlog := Real.log_le_log zero_lt_one hh
  rw [Real.log_one,
    Real.log_mul (mul_ne_zero (ne_of_gt (Real.rpow_pos_of_pos hρ _))
      (ne_of_gt (Real.rpow_pos_of_pos hr _))) hK.ne',
    Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hρ _))
      (ne_of_gt (Real.rpow_pos_of_pos hr _)),
    Real.log_rpow hρ, Real.log_rpow hr, h.log_cells hnon hk] at hlog
  have hroot : Real.log (h.roots : ℝ) ≤ Real.log 9 :=
    Real.log_le_log (Nat.cast_pos.mpr h.roots_pos) (by exact_mod_cast h.roots_le)
  have hmesh : Real.log (2 * (1 / (2 : ℝ) ^ (N * k))) =
      Real.log 2 - (N * k : ℝ) * Real.log 2 := by
    rw [Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv,
      Real.log_pow]
    push_cast
    ring
  rw [hmesh] at hlog
  rw [one_div, Real.log_inv]
  nlinarith

end Submission.Obl.br3_rw_multiscale_of_expansion
