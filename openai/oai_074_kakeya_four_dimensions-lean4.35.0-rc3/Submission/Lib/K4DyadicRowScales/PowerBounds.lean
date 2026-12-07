/-
Adapted from: here:o265
Original arithmetic and topology proofs by x1027.
-/
import Submission.Lib.K4DyadicRowScales.Mesoscopic

/-! Uniform row scale selection when bounds and inverse error tolerances are small powers. -/

namespace Submission.Lib.K4DyadicRowScales

open Filter

noncomputable section

/-- A single dyadic pair at a prescribed power depth, with useful unit and coarse bounds. -/
theorem exists_mesh_in_power_range {N χ : ℝ} (hN : 1 ≤ N) (hχ : 0 < χ) :
    ∃ n : ℕ, N ^ (-χ) / 8 ≤ mesh n ∧ mesh n ≤ N ^ (-χ) ∧
      unit n ≤ N ^ (-χ / 3) ∧ coarse n ≤ N ^ (-(2 * χ) / 3) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  obtain ⟨n, hlo, hhi⟩ := exists_unit_between (Real.rpow_pos_of_pos hN0 (-χ / 3))
    (Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith : -χ / 3 ≤ 0))
  have hp3 : (N ^ (-χ / 3)) ^ (3 : ℕ) = N ^ (-χ) := by
    rw [← Real.rpow_mul_natCast hN0.le]
    congr 1
    ring
  have hp2 : (N ^ (-χ / 3)) ^ (2 : ℕ) = N ^ (-(2 * χ) / 3) := by
    rw [← Real.rpow_mul_natCast hN0.le]
    congr 1
    ring
  refine ⟨n, ?_, ?_, hhi, ?_⟩
  · calc N ^ (-χ) / 8 = (N ^ (-χ / 3) / 2) ^ (3 : ℕ) := by rw [div_pow, hp3]; norm_num
         _ ≤ mesh n := pow_le_pow_left₀ (by positivity) hlo _
  · rw [← hp3]
    exact pow_le_pow_left₀ (unit_pos n).le hhi _
  · rw [← hp2]
    exact pow_le_pow_left₀ (unit_pos n).le hhi _

/-- One pair of meshes works simultaneously for every bound and every error target in the
specified power envelope. In particular, errors may depend on the sample index. -/
theorem exists_uniform_power_row_scales {C dimension χ : ℝ}
    (hC : 0 ≤ C) (hdim0 : 0 ≤ dimension) (hdim : dimension < 1) (hχ : 0 < χ) :
    ∃ b : ℝ, 0 < b ∧ ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∃ (ρ : ℝ) (n : ℕ),
        0 < ρ ∧ ρ = N ^ (-(10 * b)) / 36 ∧
        N ^ (-χ) / 8 ≤ mesh n ∧ mesh n ≤ N ^ (-χ) ∧
        0 < mesh n ∧ mesh n ≤ coarse n ∧ coarse n ≤ 1 ∧
        coarse n = mesh n ^ ((2 : ℝ) / 3) ∧ coarse n = mesh n * (2 : ℝ) ^ n ∧
        ∀ B fraction massError target : ℝ,
          1 ≤ B → B ≤ N ^ b → N ^ (-b) ≤ fraction → N ^ (-b) ≤ massError →
          N ^ (-b) ≤ target →
          ρ ≤ target ∧ 36 * B ^ 3 * (B * ρ) ≤ 1 ∧
          8 * B * coarse n ^ 2 < mesh n ∧ 32 * B * coarse n ≤ ρ / 2 ∧
          256 * C ^ 3 * B ^ 9 * mesh n ^ ((1 - dimension) / 3) ≤
            (fraction * ρ / 4) ^ 4 * massError ^ 4 := by
  let b := χ * (1 - dimension) / 1000
  have hb : 0 < b := by dsimp [b]; positivity
  have hbχ : b ≤ χ / 1000 := by dsimp [b]; nlinarith
  have hgap : 0 < (1 - dimension) / 3 := by linarith
  have hquadExp : b - χ / 3 < 0 := by linarith
  have hdirExp : 11 * b - 2 * χ / 3 < 0 := by linarith
  have hbudgetExp : 57 * b - χ * ((1 - dimension) / 3) < 0 := by
    dsimp [b]
    nlinarith [mul_pos hχ (sub_pos.mpr hdim)]
  have hquad := eventually_const_mul_rpow_lt 8 hquadExp zero_lt_one
  have hdir := eventually_const_mul_rpow_lt 32 hdirExp (by norm_num : (0 : ℝ) < 1 / 72)
  have hbudget := eventually_const_mul_rpow_lt (256 * C ^ 3) hbudgetExp
    (by norm_num : (0 : ℝ) < (1 / 144) ^ (4 : ℕ))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (2 : ℝ)).and (hquad.and (hdir.and hbudget)))
  refine ⟨b, hb, max N₀ 2, le_max_right _ _, ?_⟩
  intro N hN
  obtain ⟨hN2, hquad, hdir, hbudget⟩ := hN₀ N ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  obtain ⟨n, hmLo, hmHi, huHi, hcHi⟩ := exists_mesh_in_power_range hN1 hχ
  have hpow (a : ℝ) (k : ℕ) : (N ^ a) ^ k = N ^ (a * k) :=
    (Real.rpow_mul_natCast hN0.le a k).symm
  let ρ := N ^ (-(10 * b)) / 36
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  refine ⟨ρ, n, hρ, rfl, hmLo, hmHi, mesh_pos n, mesh_le_coarse n, coarse_le_one n,
    coarse_eq_mesh_rpow n, coarse_eq_mesh_mul_pow n, ?_⟩
  intro B fraction massError target hB hBN hf he ht
  have hf0 : 0 < fraction := (Real.rpow_pos_of_pos hN0 _).trans_le hf
  have he0 : 0 < massError := (Real.rpow_pos_of_pos hN0 _).trans_le he
  have hmR0 : 0 ≤ mesh n ^ ((1 - dimension) / 3) :=
    (Real.rpow_pos_of_pos (mesh_pos n) _).le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      ρ ≤ N ^ (-(10 * b)) := by dsimp [ρ]; exact div_le_self (by positivity) (by norm_num)
      _ ≤ N ^ (-b) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ ≤ target := ht
  · calc
      36 * B ^ 3 * (B * ρ) = B ^ 4 * N ^ (-(10 * b)) := by dsimp [ρ]; ring
      _ ≤ (N ^ b) ^ 4 * N ^ (-(10 * b)) := by gcongr
      _ = N ^ (-(6 * b)) := by
        rw [hpow, ← Real.rpow_add hN0]
        congr 1
        ring
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  · have hqu : 8 * B * unit n < 1 := by
      calc
        8 * B * unit n ≤ 8 * N ^ b * N ^ (-χ / 3) := by
          gcongr
          exact (unit_pos n).le
        _ = 8 * N ^ (b - χ / 3) := by
          rw [mul_assoc, ← Real.rpow_add hN0]
          congr 1
          ring_nf
        _ < 1 := hquad
    have h := mul_lt_mul_of_pos_right hqu (mesh_pos n)
    change 8 * B * unit n * unit n ^ 3 < 1 * unit n ^ 3 at h
    change 8 * B * (unit n ^ 2) ^ 2 < unit n ^ 3
    nlinarith [h]
  · have hpower : N ^ (11 * b - 2 * χ / 3) * N ^ (-(10 * b)) =
        N ^ b * N ^ (-(2 * χ) / 3) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      ring
    calc
      32 * B * coarse n ≤ 32 * N ^ b * N ^ (-(2 * χ) / 3) := by
        gcongr
        exact (coarse_pos n).le
      _ = (32 * N ^ (11 * b - 2 * χ / 3)) * N ^ (-(10 * b)) := by
        calc
          _ = 32 * (N ^ b * N ^ (-(2 * χ) / 3)) := by ring_nf
          _ = 32 * (N ^ (11 * b - 2 * χ / 3) * N ^ (-(10 * b))) := by rw [hpower]
          _ = _ := by ring_nf
      _ ≤ (1 / 72) * N ^ (-(10 * b)) := by gcongr
      _ = ρ / 2 := by dsimp [ρ]; ring
  · have hdecay : (N ^ (-χ)) ^ ((1 - dimension) / 3) =
        N ^ (-χ * ((1 - dimension) / 3)) := (Real.rpow_mul hN0.le _ _).symm
    have hpower : N ^ (57 * b - χ * ((1 - dimension) / 3)) * N ^ (-(48 * b)) =
        N ^ (b * 9) * N ^ (-χ * ((1 - dimension) / 3)) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      ring
    have hρpower : (N ^ (-b) * ρ / 4) ^ 4 * (N ^ (-b)) ^ 4 =
        (1 / 144) ^ (4 : ℕ) * N ^ (-(48 * b)) := by
      dsimp [ρ]
      simp only [mul_pow, div_pow, hpow]
      calc
        _ = (1 / 144) ^ (4 : ℕ) *
            (N ^ (-b * 4) * N ^ (-(10 * b) * 4) * N ^ (-b * 4)) := by ring_nf
        _ = _ := by
          rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
          congr 2 <;> ring
    calc
      256 * C ^ 3 * B ^ 9 * mesh n ^ ((1 - dimension) / 3) ≤
          256 * C ^ 3 * (N ^ b) ^ 9 * (N ^ (-χ)) ^ ((1 - dimension) / 3) := by
        gcongr
        exact (mesh_pos n).le
      _ = (256 * C ^ 3 * N ^ (57 * b - χ * ((1 - dimension) / 3))) * N ^ (-(48 * b)) := by
        rw [hpow, hdecay]
        calc
          _ = (256 * C ^ 3) * (N ^ (b * 9) * N ^ (-χ * ((1 - dimension) / 3))) := by ring_nf
          _ = (256 * C ^ 3) *
              (N ^ (57 * b - χ * ((1 - dimension) / 3)) * N ^ (-(48 * b))) := by rw [hpower]
          _ = _ := by ring_nf
      _ ≤ (1 / 144) ^ (4 : ℕ) * N ^ (-(48 * b)) := by gcongr
      _ = (N ^ (-b) * ρ / 4) ^ 4 * (N ^ (-b)) ^ 4 := hρpower.symm
      _ ≤ (fraction * ρ / 4) ^ 4 * massError ^ 4 := by gcongr

end

end Submission.Lib.K4DyadicRowScales
