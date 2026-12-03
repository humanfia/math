import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Degree

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision

open Submission.Lib.BR3TwoSided (Configuration)
open Submission.Lib.BR3AffineGain.SamplingCore (exists_small_power)

theorem exists_half_size (m : ℕ) (hm : 4 ≤ m) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ m / 2 ∧ (m : ℝ) / 4 ≤ n := by
  refine ⟨m / 2, Nat.div_pos (by omega) (by omega), ?_, ?_⟩
  · have hh : ((m / 2 : ℕ) : ℝ) * 2 ≤ m := by exact_mod_cast Nat.div_mul_le_self m 2
    linarith
  · have hh : (m : ℝ) ≤ 2 * (m / 2 : ℕ) + 1 := by
      exact_mod_cast (show m ≤ 2 * (m / 2) + 1 by omega)
    have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
    linarith

/-- The row and cell retention budgets can be fixed before the source data. -/
theorem exists_spread_auxiliary_scales {s ε η r₀ : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hηs : η ≤ s / 4) (hηε : η ≤ ε / 64) (hr₀ : 0 < r₀) :
    ∃ D : ℝ, 0 < D ∧ D ≤ 1 / 2 ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D →
      4 ≤ ρ ^ (η - s) ∧ 4 * (ρ ^ (1 / 2 : ℝ)) ^ ε ≤ 1 ∧
      72 * ρ ^ (ε / 2 - η) ≤ 1 ∧ ρ ^ (1 / 2 : ℝ) < r₀ ∧
      ρ ^ (1 / 2 : ℝ) < 1 / 8 := by
  obtain ⟨Drow, hDrow, hrow⟩ := exists_small_power (t := s - η) (C := 4)
    (by linarith) (by norm_num)
  obtain ⟨Dret, hDret, hret⟩ := exists_small_power (t := ε / 2) (C := 4)
    (by positivity) (by norm_num)
  obtain ⟨Dpop, hDpop, hpop⟩ := exists_small_power (t := ε / 2 - η) (C := 72)
    (by linarith) (by norm_num)
  let rcap := min r₀ (1 / 8)
  have hrcap : 0 < rcap := lt_min hr₀ (by norm_num)
  obtain ⟨Droot, hDroot, hroot⟩ := exists_small_power (t := (1 / 2 : ℝ)) (C := 2 / rcap)
    (by norm_num) (by positivity)
  let D := min (1 / 2) (min Drow (min Dret (min Dpop Droot)))
  refine ⟨D, lt_min (by norm_num) (lt_min hDrow (lt_min hDret (lt_min hDpop hDroot))),
    min_le_left _ _, ?_⟩
  intro ρ hρ hρD
  have hρDrow := hρD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρDret := hρD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρDpop := hρD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hρDroot := hρD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hrow' : 4 ≤ ρ ^ (η - s) := by
    have hh := mul_le_mul_of_nonneg_right (hrow ρ hρ hρDrow)
      (Real.rpow_nonneg hρ.le (η - s))
    rw [mul_assoc, ← Real.rpow_add hρ,
      show (s - η) + (η - s) = (0 : ℝ) by ring,
      Real.rpow_zero, mul_one, one_mul] at hh
    exact hh
  have hret' : 4 * (ρ ^ (1 / 2 : ℝ)) ^ ε ≤ 1 := by
    rw [← Real.rpow_mul hρ.le]
    convert hret ρ hρ hρDret using 2 <;> ring
  have hcap : 2 * ρ ^ (1 / 2 : ℝ) ≤ rcap := by
    have hh := mul_le_mul_of_nonneg_left (hroot ρ hρ hρDroot) hrcap.le
    have heq : rcap * ((2 / rcap) * ρ ^ (1 / 2 : ℝ)) = 2 * ρ ^ (1 / 2 : ℝ) := by
      field_simp
    simpa only [heq, mul_one] using hh
  have hrpos : 0 < ρ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ _
  refine ⟨hrow', hret', hpop ρ hρ hρDpop, ?_, ?_⟩
  · have hh : rcap ≤ r₀ := min_le_left _ _
    linarith
  · have hh : rcap ≤ 1 / 8 := min_le_right _ _
    linarith

/-- Choose one exact positive row size within the retained half of every pencil. -/
theorem Configuration.spread_row_size {ρ η s d ε : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (hC : Configuration ρ η s d P m T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hlarge : 4 ≤ ρ ^ (η - s))
    (hsmall : 4 * (ρ ^ (1 / 2 : ℝ)) ^ ε ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ m / 2 ∧ (ρ ^ (1 / 2 : ℝ)) ^ ε * m ≤ n := by
  obtain ⟨x, hx⟩ := hC.1
  have hrow := hC.2.2.2.2.2 x hx
  have hTne : (T x).Nonempty := Finset.card_pos.mp (by rw [hrow.1]; exact hC.2.2.2.2.1)
  have hlower := Submission.Lib.BR3Incidence.Nonconcentrated.card_lower
    hrow.2.2.2.1 hρ hρ1 hTne
  rw [hrow.1] at hlower
  have hm4 : 4 ≤ m := by exact_mod_cast hlarge.trans hlower
  obtain ⟨n, hn, hnupper, hnlower⟩ := exists_half_size m hm4
  refine ⟨n, hn, hnupper, ?_⟩
  have hh := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α := ℝ) m)
  nlinarith

/-- The actual good-cell population has the lower bound used in SpreadPowers. -/
theorem spread_population_floor {ρ η ε d p : ℝ} (hρ : 0 < ρ) (hp : 0 ≤ p)
    (hsmall : 72 * ρ ^ (ε / 2 - η) ≤ 1) :
    (ρ ^ (1 / 2 : ℝ)) ^ ε * (ρ ^ (1 / 2 : ℝ)) ^ d * p ≤
      ρ ^ η * (ρ ^ (1 / 2 : ℝ)) ^ d * p / 72 := by
  have hcoef : 72 * (ρ ^ (1 / 2 : ℝ)) ^ ε ≤ ρ ^ η := by
    have hh := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hρ.le η)
    rw [mul_assoc, ← Real.rpow_add hρ, sub_add_cancel, one_mul] at hh
    rw [← Real.rpow_mul hρ.le]
    convert hh using 2 <;> ring
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 72)).mpr
  have hh := mul_le_mul_of_nonneg_right hcoef
    (show 0 ≤ (ρ ^ (1 / 2 : ℝ)) ^ d * p by positivity)
  nlinarith

end Submission.Obl.br3_rw_interior_pruned_spatial_collision
