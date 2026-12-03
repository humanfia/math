import Mathlib
import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsEntropy
import Submission.Lib.BR3RetainedEntropy

-- Adapted from the same LOT tree: obligation o185 (`br3_regular_small_sum_tree_inverse`),
-- session x0675, branch x0675, commit 6dbba09, file `Submission/Obl/br3_regular_small_sum_tree_inverse/MomentEntropy.lean`
-- (that session's own original code). Only the namespace and imports were renamed.

namespace Submission.Obl.br3_regular_iterated_sumset_saturation

open Finset
open Submission.Lib.BR3Transport
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- Each distance from an integer has at most two realizations. -/
theorem natAbs_fiber_card_le_two (F : Finset ℤ) (c : ℤ) (n : ℕ) :
    (F.filter (fun z => (z - c).natAbs = n)).card ≤ 2 := by
  classical
  have hsub : F.filter (fun z => (z - c).natAbs = n) ⊆ {c + n, c - n} := by
    intro z hz
    rcases Int.natAbs_eq_iff.mp (mem_filter.mp hz).2 with h | h
    · simp only [mem_insert, mem_singleton]
      left
      omega
    · simp only [mem_insert, mem_singleton]
      right
      omega
  exact (card_le_card hsub).trans (card_insert_le _ _ |>.trans (by simp))

/-- The normalizing constant of a discrete Laplace weight is uniformly bounded. -/
theorem sum_geometric_natAbs_le (F : Finset ℤ) (c : ℤ) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) :
    ∑ z ∈ F, r ^ (z - c).natAbs ≤ 2 / (1 - r) := by
  classical
  let N := F.image (fun z => (z - c).natAbs)
  have hgeom := summable_geometric_of_abs_lt_one (show |r| < 1 by rwa [abs_of_nonneg hr])
  calc
    ∑ z ∈ F, r ^ (z - c).natAbs =
        ∑ n ∈ N, ∑ z ∈ F.filter (fun z => (z - c).natAbs = n), r ^ (z - c).natAbs :=
      (sum_fiberwise_of_maps_to (fun z hz => mem_image_of_mem _ hz) _).symm
    _ = ∑ n ∈ N, ((F.filter (fun z => (z - c).natAbs = n)).card : ℝ) * r ^ n := by
      apply sum_congr rfl
      intro n hn
      calc
        _ = ∑ _z ∈ F.filter (fun z => (z - c).natAbs = n), r ^ n := by
          apply sum_congr rfl
          intro z hz
          rw [(mem_filter.mp hz).2]
        _ = _ := by simp
    _ ≤ ∑ n ∈ N, 2 * r ^ n := by
      apply sum_le_sum
      intro n hn
      gcongr
      exact_mod_cast natAbs_fiber_card_le_two F c n
    _ = 2 * ∑ n ∈ N, r ^ n := (mul_sum ..).symm
    _ ≤ 2 * ∑' n : ℕ, r ^ n := by
      gcongr
      exact hgeom.sum_le_tsum N (fun n _ => pow_nonneg hr n)
    _ = 2 / (1 - r) := by
      rw [tsum_geometric_of_abs_lt_one (show |r| < 1 by rwa [abs_of_nonneg hr])]
      rfl

/-- The entropy of an integer variable is controlled by its first absolute moment. -/
theorem entropy_le_log_moment {Ω : Type*} [Fintype Ω]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (Z : Ω → ℤ) (c : ℤ) {M : ℝ} (hM : 0 < M) :
    Obs.ent P Z ≤ Real.log (2 * (M + 1)) +
      (∑ ω, P ω * |((Z ω - c : ℤ) : ℝ)|) / M := by
  classical
  let r := M / (M + 1)
  have hMp : 0 < M + 1 := by linarith
  have hr : 0 < r := div_pos hM hMp
  have hr1 : r < 1 := (div_lt_one hMp).mpr (by linarith)
  let g : ℤ → ℝ := fun z => r ^ (z - c).natAbs
  have hg : ∀ z, 0 ≤ g z := fun z => pow_nonneg hr.le _
  have hgpos : ∀ ω, 0 < P ω → 0 < g (Z ω) := fun ω _ => pow_pos hr _
  have hsum : ∑ z ∈ univ.image Z, (if fiberMass P Z z = 0 then 0 else g z) ≤
      2 * (M + 1) := by
    calc
      _ ≤ ∑ z ∈ univ.image Z, g z := by
        apply sum_le_sum
        intro z hz
        split_ifs <;> simp only [le_refl, hg]
      _ ≤ 2 / (1 - r) := sum_geometric_natAbs_le _ c hr.le hr1
      _ = 2 * (M + 1) := by dsimp [r]; field_simp; ring
  have hG := Obs.gibbs_fiber hP hP1 Z g hg hgpos hsum
  have hnat (z : ℤ) : ((z - c).natAbs : ℝ) = |((z - c : ℤ) : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    rfl
  have hexpand : ∑ ω, P ω * (Real.log (g (Z ω)) - Real.log (fiberMass P Z (Z ω))) =
      Obs.ent P Z + (∑ ω, P ω * |((Z ω - c : ℤ) : ℝ)|) * Real.log r := by
    simp only [g, Real.log_pow, hnat, Obs.ent, mul_sub, mul_neg,
      ← mul_assoc, ← sum_mul, sum_sub_distrib, sum_neg_distrib]
    ring
  have hlog : -Real.log r ≤ 1 / M := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
    rw [Real.log_inv] at h
    calc
      -Real.log r ≤ r⁻¹ - 1 := h
      _ = 1 / M := by dsimp [r]; field_simp; ring
  have hmoment : 0 ≤ ∑ ω, P ω * |((Z ω - c : ℤ) : ℝ)| :=
    sum_nonneg (fun ω _ => mul_nonneg (hP ω) (abs_nonneg _))
  rw [hexpand] at hG
  have hm := mul_le_mul_of_nonneg_left hlog hmoment
  simp only [mul_one_div] at hm
  nlinarith

/-- Weighted Cauchy--Schwarz bounds the absolute moment by the quadratic moment. -/
theorem abs_moment_le_sqrt {Ω : Type*} [Fintype Ω]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (X : Ω → ℝ) (c : ℝ) :
    ∑ ω, P ω * |X ω - c| ≤ Real.sqrt (∑ ω, P ω * (X ω - c) ^ 2) := by
  have hsq := sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) univ
    (r := fun ω => P ω * |X ω - c|) (f := P)
    (g := fun ω => P ω * (X ω - c) ^ 2)
    (fun ω _ => hP ω) (fun ω _ => mul_nonneg (hP ω) (sq_nonneg _))
    (fun ω _ => by rw [mul_pow, sq_abs]; ring_nf; exact le_rfl)
  rw [hP1, one_mul] at hsq
  have hvar : 0 ≤ ∑ ω, P ω * (X ω - c) ^ 2 :=
    sum_nonneg (fun ω _ => mul_nonneg (hP ω) (sq_nonneg _))
  have hsqrt := Real.sq_sqrt hvar
  have hsqrt0 := Real.sqrt_nonneg (∑ ω, P ω * (X ω - c) ^ 2)
  nlinarith

/-- Rounding down changes a distance by at most one unit. -/
theorem floor_distance_le (x y : ℝ) :
    |((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ)| ≤ |x - y| + 1 := by
  rw [Int.cast_sub]
  apply abs_le.mpr
  have hx := Int.floor_le x
  have hx' := Int.lt_floor_add_one x
  have hy := Int.floor_le y
  have hy' := Int.lt_floor_add_one y
  have hab := abs_le.mp (le_refl |x-y|)
  constructor <;> linarith

/-- A coarse integer observation has entropy bounded by its quadratic spread. -/
theorem entropy_floor_le_log_spread {Ω : Type*} [Fintype Ω]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (X : Ω → ℝ) (c : ℝ) {R : ℝ} (hR : 0 < R) :
    Obs.ent P (fun ω => ⌊X ω / R⌋) ≤
      Real.log (4 * (Real.sqrt (∑ ω, P ω * (X ω - c) ^ 2) / R + 1)) + 1 := by
  let V := ∑ ω, P ω * (X ω - c) ^ 2
  let M := Real.sqrt V / R + 1
  have hM1 : 1 ≤ M := by
    dsimp only [M]
    linarith [div_nonneg (Real.sqrt_nonneg V) hR.le]
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hpoint (ω : Ω) :
      |((⌊X ω / R⌋ - ⌊c / R⌋ : ℤ) : ℝ)| ≤ |X ω - c| / R + 1 := by
    convert floor_distance_le (X ω / R) (c / R) using 1
    rw [← sub_div, abs_div, abs_of_pos hR]
  have hmom : (∑ ω, P ω * |((⌊X ω / R⌋ - ⌊c / R⌋ : ℤ) : ℝ)|) ≤ M := by
    calc
      _ ≤ ∑ ω, P ω * (|X ω - c| / R + 1) := by
        apply sum_le_sum
        intro ω _
        exact mul_le_mul_of_nonneg_left (hpoint ω) (hP ω)
      _ = (∑ ω, P ω * |X ω - c|) / R + 1 := by
        simp only [mul_add, mul_one, mul_div_assoc, sum_add_distrib, sum_div, hP1]
      _ ≤ M := by
        dsimp only [M, V]
        gcongr
        exact abs_moment_le_sqrt P hP hP1 X c
  have hEnt := entropy_le_log_moment P hP hP1 (fun ω => ⌊X ω / R⌋) ⌊c / R⌋ hM
  have hratio : (∑ ω, P ω * |((⌊X ω / R⌋ - ⌊c / R⌋ : ℤ) : ℝ)|) / M ≤ 1 :=
    (div_le_one hM).mpr hmom
  have hlog : Real.log (2 * (M + 1)) ≤ Real.log (4 * M) :=
    Real.log_le_log (by positivity) (by linarith)
  change Obs.ent P (fun ω => ⌊X ω / R⌋) ≤ Real.log (4 * M) + 1
  linarith

/-- A uniform atom bound is the opposite entropy estimate. -/
theorem entropy_ge_neg_log_atom {Ω : Type*} [Fintype Ω]
    {α : Type*} [DecidableEq α] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1) (X : Ω → α)
    {t : ℝ} (ht : 0 < t) (hatom : ∀ ω, fiberMass P X (X ω) ≤ t) :
    -Real.log t ≤ Obs.ent P X := by
  have h := Submission.Lib.BR3RetainedEntropy.neg_log_atom_le_labelEntropy P X hP ht
    (fun ω => by simpa only [hP1, mul_one] using hatom ω)
  simpa only [hP1, one_mul, neg_one_mul, Submission.Lib.BR3RetainedEntropy.labelEntropy,
    Obs.ent, div_one, mul_neg, sum_neg_distrib] using h

/-- Concentration at the fine mesh and variance at the coarse mesh give a nearly
full block of entropy, with an absolute error depending only on the concentration
constant. -/
theorem entropy_increment_of_atom_bound {Ω : Type*} [Fintype Ω]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (X : Ω → ℝ) (c : ℝ) {q R C : ℝ} (hq : 0 < q) (hR : 0 < R) (hC : 0 < C)
    (hspread : q * R ≤ Real.sqrt (∑ ω, P ω * (X ω - c) ^ 2))
    (hatom : ∀ ω, fiberMass P (fun ω => ⌊X ω / R⌋) ⌊X ω / R⌋ ≤
      C * R / Real.sqrt (∑ ω, P ω * (X ω - c) ^ 2)) :
    Real.log q - (Real.log (8 * C) + 1) ≤
      Obs.ent P (fun ω => ⌊X ω / R⌋) - Obs.ent P (fun ω => ⌊X ω / (q * R)⌋) := by
  let s := Real.sqrt (∑ ω, P ω * (X ω - c) ^ 2)
  have hs : 0 < s := lt_of_lt_of_le (mul_pos hq hR) hspread
  have hlower := entropy_ge_neg_log_atom P hP hP1 (fun ω => ⌊X ω / R⌋)
    (div_pos (mul_pos hC hR) hs) hatom
  have hupper := entropy_floor_le_log_spread P hP hP1 X c (mul_pos hq hR)
  have hratio : 1 ≤ s / (q * R) := (one_le_div (mul_pos hq hR)).mpr hspread
  have hlog : Real.log (4 * (s / (q * R) + 1)) ≤ Real.log (8 * s / (q * R)) := by
    apply Real.log_le_log (by positivity)
    calc
      4 * (s / (q * R) + 1) ≤ 8 * (s / (q * R)) := by linarith
      _ = _ := by ring
  have hidentity : Real.log (C * R / s) + Real.log (8 * s / (q * R)) =
      Real.log (8 * C) - Real.log q := by
    rw [Real.log_div (mul_pos hC hR).ne' hs.ne', Real.log_mul hC.ne' hR.ne',
      Real.log_div (mul_pos (by norm_num) hs).ne' (mul_pos hq hR).ne',
      Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) hs.ne', Real.log_mul hq.ne' hR.ne',
      Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) hC.ne']
    ring
  change -Real.log (C * R / s) ≤ _ at hlower
  change _ ≤ Real.log (4 * (s / (q * R) + 1)) + 1 at hupper
  linarith

/-- Every floor cell is contained in an interval of one mesh width around its
left endpoint, so an interval concentration bound controls its atom. -/
theorem floor_atom_le_of_interval_bound {Ω : Type*} [Fintype Ω]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (X : Ω → ℝ) {R u : ℝ} (hR : 0 < R)
    (hbound : ∀ c : ℝ, ∑ ω ∈ univ.filter (fun ω => |X ω - c| ≤ R), P ω ≤ u)
    (z : ℤ) : fiberMass P (fun ω => ⌊X ω / R⌋) z ≤ u := by
  classical
  have hsub : univ.filter (fun ω => ⌊X ω / R⌋ = z) ⊆
      univ.filter (fun ω => |X ω - (z : ℝ) * R| ≤ R) := by
    intro ω hω
    have hz := (mem_filter.mp hω).2
    have hlo := Int.floor_le (X ω / R)
    have hhi := Int.lt_floor_add_one (X ω / R)
    rw [hz] at hlo hhi
    have hlo' : (z : ℝ) * R ≤ X ω := (le_div_iff₀ hR).mp hlo
    have hhi' : X ω < ((z : ℝ) + 1) * R := (div_lt_iff₀ hR).mp hhi
    apply mem_filter.mpr
    refine ⟨mem_univ ω, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hlo')]
    nlinarith
  calc
    fiberMass P (fun ω => ⌊X ω / R⌋) z =
        ∑ ω ∈ univ.filter (fun ω => ⌊X ω / R⌋ = z), P ω := by
      simp only [fiberMass, sum_filter]
    _ ≤ ∑ ω ∈ univ.filter (fun ω => |X ω - (z : ℝ) * R| ≤ R), P ω :=
      sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hP ω)
    _ ≤ u := hbound _

end Submission.Obl.br3_regular_iterated_sumset_saturation
