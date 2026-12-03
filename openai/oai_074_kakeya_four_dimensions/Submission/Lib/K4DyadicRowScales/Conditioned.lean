/-
Adapted from: here:o265
Original conditioned-width and row-error budget proofs by x1027.
-/
import Submission.Lib.K4DyadicRowScales.PowerBounds

namespace Submission.Lib.K4DyadicRowScales

open Filter

noncomputable section

/-- The power envelope itself can serve as the row bound. This supplies the conditioned
width, coefficient and final row-error budgets in addition to the MK4 scale conditions. -/
theorem exists_conditioned_power_row_scales {C dimension χ : ℝ}
    (hC : 0 ≤ C) (hdim0 : 0 ≤ dimension) (hdim : dimension < 1) (hχ : 0 < χ) :
    ∃ b : ℝ, 0 < b ∧ ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∃ (ρ : ℝ) (n : ℕ),
        0 < ρ ∧ ρ = N ^ (-(10 * b)) / 36 ∧
        N ^ (-χ) / 8 ≤ mesh n ∧ mesh n ≤ N ^ (-χ) ∧
        0 < mesh n ∧ mesh n ≤ coarse n ∧ coarse n ≤ 1 ∧
        coarse n = mesh n ^ ((2 : ℝ) / 3) ∧ coarse n = mesh n * (2 : ℝ) ^ n ∧
        1 ≤ N ^ b ∧ 28 * (N ^ b) ^ (6 : ℕ) ≤ N ^ (7 * b) ∧
        80 * (N ^ b) ^ (7 : ℕ) * ρ ≤ N ^ (-(2 * b)) ∧
        (∀ width : ℝ, N ^ (-b / 6) ≤ width → 1 ≤ N ^ b * (width / 8) ^ (3 : ℕ)) ∧
        ∀ fraction massError target : ℝ,
          N ^ (-b) ≤ fraction → N ^ (-b) ≤ massError → N ^ (-b) ≤ target →
          ρ ≤ target ∧ 36 * (N ^ b) ^ (3 : ℕ) * (N ^ b * ρ) ≤ 1 ∧
          8 * N ^ b * coarse n ^ 2 < mesh n ∧ 32 * N ^ b * coarse n ≤ ρ / 2 ∧
          256 * C ^ 3 * (N ^ b) ^ (9 : ℕ) * mesh n ^ ((1 - dimension) / 3) ≤
            (fraction * ρ / 4) ^ 4 * massError ^ 4 := by
  obtain ⟨b, hb, N₁, hN₁, hscales⟩ := exists_uniform_power_row_scales hC hdim0 hdim hχ
  have hbig : ∀ᶠ N : ℝ in atTop, 28 ≤ N ^ b :=
    (tendsto_rpow_atTop hb).eventually_ge_atTop 28
  have hhalf : ∀ᶠ N : ℝ in atTop, 512 ≤ N ^ (b / 2) :=
    (tendsto_rpow_atTop (half_pos hb)).eventually_ge_atTop 512
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((eventually_ge_atTop N₁).and (hbig.and hhalf))
  refine ⟨b, hb, max N₂ 2, le_max_right _ _, ?_⟩
  intro N hN
  obtain ⟨hNN₁, hbig, hhalf⟩ := hN₂ N ((le_max_left _ _).trans hN)
  have hN2 : 2 ≤ N := hN₁.trans hNN₁
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hNb0 : 0 < N ^ b := Real.rpow_pos_of_pos hN0 _
  have hNb1 : 1 ≤ N ^ b := by linarith
  have hp (a : ℝ) (k : ℕ) : (N ^ a) ^ k = N ^ (a * k) :=
    (Real.rpow_mul_natCast hN0.le a k).symm
  obtain ⟨ρ, n, hρ, hρeq, hmLo, hmHi, hm0, hmc, hc1, hshape, hdyadic, hbud⟩ := hscales N hNN₁
  refine ⟨ρ, n, hρ, hρeq, hmLo, hmHi, hm0, hmc, hc1, hshape, hdyadic,
    hNb1, ?_, ?_, ?_, ?_⟩
  · calc
      28 * (N ^ b) ^ (6 : ℕ) ≤ N ^ b * (N ^ b) ^ (6 : ℕ) := by gcongr
      _ = N ^ (7 * b) := by
        rw [hp, ← Real.rpow_add hN0]
        congr 1
        ring
  · have hfactor : 80 / (36 : ℝ) ≤ N ^ b := by linarith
    calc
      80 * (N ^ b) ^ (7 : ℕ) * ρ = (80 / 36) * N ^ (-(3 * b)) := by
        rw [hρeq, hp]
        calc
          _ = (80 / 36) * (N ^ (b * 7) * N ^ (-(10 * b))) := by ring_nf
          _ = _ := by rw [← Real.rpow_add hN0]; congr 2 <;> ring
      _ ≤ N ^ b * N ^ (-(3 * b)) := by gcongr
      _ = N ^ (-(2 * b)) := by rw [← Real.rpow_add hN0]; congr 2 <;> ring
  · intro width hw
    have hw0 : 0 < width := (Real.rpow_pos_of_pos hN0 _).trans_le hw
    have hwidthPow : (N ^ (-b / 6)) ^ (3 : ℕ) = N ^ (-b / 2) := by
      rw [hp]
      congr 1
      ring
    have hwidthEq : N ^ b * (N ^ (-b / 6) / 8) ^ (3 : ℕ) = N ^ (b / 2) / 512 := by
      rw [div_pow, hwidthPow]
      calc
        _ = (N ^ b * N ^ (-b / 2)) / 512 := by ring_nf
        _ = _ := by rw [← Real.rpow_add hN0]; congr 2 <;> ring
    calc
      1 ≤ N ^ (b / 2) / 512 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 512)).mpr (by simpa using hhalf)
      _ = N ^ b * (N ^ (-b / 6) / 8) ^ (3 : ℕ) := hwidthEq.symm
      _ ≤ N ^ b * (width / 8) ^ (3 : ℕ) := by gcongr
  · intro fraction massError target hf he ht
    exact hbud (N ^ b) fraction massError target hNb1 le_rfl hf he ht

end

end Submission.Lib.K4DyadicRowScales
