import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.ScaleGrid
import Submission.Lib.BR3AffineGain.SamplingCore.Scales

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision

open scoped BigOperators
open Submission.Lib.BR3AffineGain.SamplingCore (exists_small_power)

/-- The top tested angular mesh lies immediately below the prescribed small power. -/
theorem exists_collision_mesh {ρ β : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hβ : β ≤ 1 / 2) :
    ∃ J : ℕ, (2 : ℝ) ^ J * ρ ^ (1 / 2 : ℝ) ≤ ρ ^ β ∧
      ρ ^ β / 4 ≤ (2 : ℝ) ^ J * ρ ^ (1 / 2 : ℝ) / 2 := by
  have hroot : 0 < ρ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ _
  have hY : 1 ≤ ρ ^ β / ρ ^ (1 / 2 : ℝ) := by
    rw [le_div_iff₀ hroot, one_mul]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hβ
  obtain ⟨J, hlo, hhi⟩ := exists_nat_pow_near hY (by norm_num : (1 : ℝ) < 2)
  have htop := (le_div_iff₀ hroot).mp hlo
  have hnext := (div_lt_iff₀ hroot).mp hhi
  rw [pow_succ] at hnext
  exact ⟨J, htop, by nlinarith⟩

/-- The original collision losses over the complete menu tend to zero geometrically. -/
theorem exists_collision_tail {q β : ℝ} (hq : 0 < q) (hβ : 0 < β) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D →
      ∀ J : ℕ, (2 : ℝ) ^ J * ρ ^ (1 / 2 : ℝ) ≤ ρ ^ β →
        (∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ j * ρ ^ (1 / 2 : ℝ)) ^ q) ≤ 1 / 16 := by
  have htwoPow : (1 : ℝ) < 2 ^ q := Real.one_lt_rpow (by norm_num) hq
  have htwo : 0 < (2 : ℝ) ^ q - 1 := by linarith
  obtain ⟨D, hD, hsmall⟩ := exists_small_power
    (t := β * q) (C := 16 * ((2 : ℝ) ^ q / (2 ^ q - 1))) (mul_pos hβ hq) (by positivity)
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD J htop
  have hroot : 0 < ρ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ _
  have hnext : (2 : ℝ) ^ (J + 1) * ρ ^ (1 / 2 : ℝ) ≤ 2 * ρ ^ β := by
    rw [pow_succ]
    nlinarith
  calc
    _ ≤ (((2 : ℝ) ^ (J + 1) * ρ ^ (1 / 2 : ℝ)) ^ q) / (2 ^ q - 1) :=
      Gain.geom_budget_le hroot hq J
    _ ≤ (2 * ρ ^ β) ^ q / (2 ^ q - 1) :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hnext hq.le) htwo.le
    _ = ((2 : ℝ) ^ q / (2 ^ q - 1)) * ρ ^ (β * q) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hρ.le _), ← Real.rpow_mul hρ.le]
      ring
    _ ≤ 1 / 16 := by
      have hh := hsmall ρ hρ hρD
      linarith

/-- Choose the scale lower bound and source tolerance so that the retained
coarse-cell slope law fits the spread theorem's independently fixed loss. -/
theorem exists_collision_cap_parameters {s s' ε : ℝ}
    (hs : 0 < s) (hss' : s < s') (hε : 0 < ε) :
    ∃ β η D : ℝ, 0 < β ∧ β ≤ 1 / 2 ∧ 0 < η ∧ η ≤ ε / 64 ∧ η ≤ s / 4 ∧
      η ≤ 1 / 4 ∧ 0 < D ∧ D ≤ 1 / 2 ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D →
      ρ ≤ ρ ^ β / 4 ∧ ρ ^ β / 4 ≤ 1 ∧
      4 * max (2 * 4 ^ s') (8 ^ s * ρ ^ (-η) * (ρ ^ β / 4) ^ (s - s')) ≤
        (ρ ^ (1 / 2 : ℝ)) ^ (-ε) := by
  let σ := s' - s
  have hσ : 0 < σ := by dsimp [σ]; linarith
  let β := min (1 / 4) (ε / (64 * σ))
  have hβ : 0 < β := lt_min (by norm_num) (by positivity)
  have hβ4 : β ≤ 1 / 4 := min_le_left _ _
  have hβσ : β * σ ≤ ε / 64 := by
    have hh := (le_div_iff₀ (show 0 < 64 * σ by positivity)).mp
      (min_le_right (1 / 4) (ε / (64 * σ)))
    dsimp [β]
    nlinarith
  let η := min (1 / 4) (min (ε / 64) (s / 4))
  have hη : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hη4 : η ≤ 1 / 4 := min_le_left _ _
  have hηε : η ≤ ε / 64 := (min_le_right _ _).trans (min_le_left _ _)
  have hηs : η ≤ s / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let ℓ := η + β * σ
  have hℓ : 0 ≤ ℓ := by dsimp [ℓ]; positivity
  have hgap : 0 < ε / 2 - ℓ := by dsimp [ℓ]; linarith
  let C : ℝ := 8 * 4 ^ s' + 4 * 8 ^ s * 4 ^ σ
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨Dcap, hDcap, hcap⟩ := exists_small_power (t := ε / 2 - ℓ) (C := C) hgap hC
  obtain ⟨Dsize, hDsize, hsize⟩ := exists_small_power
    (t := 1 - β) (C := 4) (by linarith) (by norm_num)
  refine ⟨β, η, min (1 / 2) (min Dcap Dsize), hβ, by linarith, hη, hηε, hηs, hη4,
    lt_min (by norm_num) (lt_min hDcap hDsize), min_le_left _ _, ?_⟩
  intro ρ hρ hρD
  have hρhalf : ρ < 1 / 2 := hρD.trans_le (min_le_left _ _)
  have hρ1 : ρ ≤ 1 := by linarith
  have hρDcap : ρ < Dcap := hρD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρDsize : ρ < Dsize := hρD.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hpβ : 0 < ρ ^ β := Real.rpow_pos_of_pos hρ _
  have hρR : ρ ≤ ρ ^ β / 4 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    have hh := mul_le_mul_of_nonneg_right (hsize ρ hρ hρDsize) hpβ.le
    rw [mul_assoc, ← Real.rpow_add hρ, sub_add_cancel, Real.rpow_one, one_mul] at hh
    linarith
  have hR1 : ρ ^ β / 4 ≤ 1 := by
    have hh := Real.rpow_le_one hρ.le hρ1 hβ.le
    linarith
  refine ⟨hρR, hR1, ?_⟩
  have hRpow : (ρ ^ β / 4) ^ (s - s') = 4 ^ σ * ρ ^ (-(β * σ)) := by
    rw [show s - s' = -σ by dsimp [σ]; ring,
      Real.div_rpow hpβ.le (by norm_num), ← Real.rpow_mul hρ.le,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
    simp only [div_eq_mul_inv, inv_inv]
    rw [show β * -σ = -(β * σ) by ring]
    ring
  have hsecond : 8 ^ s * ρ ^ (-η) * (ρ ^ β / 4) ^ (s - s') =
      (8 ^ s * 4 ^ σ) * ρ ^ (-ℓ) := by
    rw [hRpow]
    calc
      _ = (8 ^ s * 4 ^ σ) * (ρ ^ (-η) * ρ ^ (-(β * σ))) := by ring
      _ = _ := by rw [← Real.rpow_add hρ]; congr 1; dsimp [ℓ]; ring
  have hone : 1 ≤ ρ ^ (-ℓ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (neg_nonpos.mpr hℓ)
  have hmax : max (2 * 4 ^ s') (8 ^ s * ρ ^ (-η) * (ρ ^ β / 4) ^ (s - s')) ≤
      2 * 4 ^ s' + 8 ^ s * ρ ^ (-η) * (ρ ^ β / 4) ^ (s - s') := by
    exact max_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_left (by positivity))
  calc
    _ ≤ 4 * (2 * 4 ^ s' + 8 ^ s * ρ ^ (-η) * (ρ ^ β / 4) ^ (s - s')) := by linarith
    _ ≤ C * ρ ^ (-ℓ) := by
      rw [hsecond]
      dsimp [C]
      have hh := mul_le_mul_of_nonneg_left hone (show 0 ≤ 8 * 4 ^ s' by positivity)
      nlinarith
    _ = (C * ρ ^ (ε / 2 - ℓ)) * ρ ^ (-(ε / 2)) := by
      rw [mul_assoc, ← Real.rpow_add hρ]
      congr 1
      ring
    _ ≤ ρ ^ (-(ε / 2)) :=
      mul_le_of_le_one_left (Real.rpow_nonneg hρ.le _) (hcap ρ hρ hρDcap)
    _ = (ρ ^ (1 / 2 : ℝ)) ^ (-ε) := by
      rw [← Real.rpow_mul hρ.le]
      congr 1
      ring

end Submission.Obl.br3_rw_interior_pruned_spatial_collision
