/-
Adapted from: here:o265
Original arithmetic and topology proofs by x1027.
-/
import Submission.Lib.K4DyadicRowScales.Basic

/-!
# Row meshes in a prescribed power range

For every positive mesoscopic exponent, a sufficiently small power envelope for the original
bound allows the exact dyadic row meshes to be selected in that range. The lifting radius is
also an explicit power, rather than an unrestricted choice depending on the mesh cutoff.
-/

namespace Submission.Lib.K4DyadicRowScales

open Filter

noncomputable section

/-- There is a dyadic unit between half a requested small scale and that scale. -/
theorem exists_unit_between {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ n : ℕ, t / 2 ≤ unit n ∧ unit n ≤ t := by
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one ht ht1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hu : unit (n + 1) = (1 / 2 : ℝ) ^ (n + 1) := by
    simp [unit]
  refine ⟨n + 1, ?_, by rw [hu]; exact hlo.le⟩
  rw [hu, pow_succ]
  linarith

/-- A fixed constant is absorbed by any strictly negative real power. -/
lemma eventually_const_mul_rpow_lt (C : ℝ) {a ε : ℝ} (ha : a < 0) (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, C * N ^ a < ε := by
  have h : Tendsto (fun N : ℝ => N ^ a) atTop (nhds 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr ha)
  exact (show Tendsto (fun N => C * N ^ a) atTop (nhds 0) from
    by simpa using h.const_mul C).eventually_lt_const hε

/-- The dyadic MK4 inequalities hold with a prescribed mesoscopic scale and a small-power
bound. The fixed error and lifting targets can be arbitrarily small. -/
theorem exists_mesoscopic_row_scales {C dimension fraction massError target χ : ℝ}
    (hC : 0 ≤ C) (hdim0 : 0 ≤ dimension) (hdim : dimension < 1)
    (hfraction : 0 < fraction) (hmassError : 0 < massError)
    (htarget : 0 < target) (hχ : 0 < χ) :
    ∃ b : ℝ, 0 < b ∧ ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ B : ℝ, 1 ≤ B → B ≤ N ^ b →
        ∃ (ρ : ℝ) (n : ℕ),
          0 < ρ ∧ ρ ≤ target ∧ ρ = target * N ^ (-(10 * b)) ∧
          36 * B ^ 3 * (B * ρ) ≤ 1 ∧
          N ^ (-χ) / 8 ≤ mesh n ∧ mesh n ≤ N ^ (-χ) ∧
          0 < mesh n ∧ mesh n ≤ coarse n ∧ coarse n ≤ 1 ∧
          coarse n = mesh n ^ ((2 : ℝ) / 3) ∧
          coarse n = mesh n * (2 : ℝ) ^ n ∧
          8 * B * coarse n ^ 2 < mesh n ∧
          32 * B * coarse n ≤ ρ / 2 ∧
          256 * C ^ 3 * B ^ 9 * mesh n ^ ((1 - dimension) / 3) ≤
            (fraction * ρ / 4) ^ 4 * massError ^ 4 := by
  let b := χ * (1 - dimension) / 1000
  have hb : 0 < b := by dsimp [b]; positivity
  have hbχ : b ≤ χ / 1000 := by dsimp [b]; nlinarith
  have hgap : 0 < (1 - dimension) / 3 := by linarith
  have hsmallExp : 4 * b - 10 * b < 0 := by linarith
  have hquadExp : b - χ / 3 < 0 := by linarith
  have hdirExp : b - 2 * χ / 3 + 10 * b < 0 := by linarith
  have hbudgetExp : 9 * b - χ * ((1 - dimension) / 3) + 4 * (10 * b) < 0 := by
    dsimp [b]
    nlinarith [mul_pos hχ (sub_pos.mpr hdim)]
  have hsmall := eventually_const_mul_rpow_lt (36 * target) hsmallExp zero_lt_one
  have hquad := eventually_const_mul_rpow_lt 8 hquadExp zero_lt_one
  have hdir := eventually_const_mul_rpow_lt 32 hdirExp (half_pos htarget)
  have hbudget := eventually_const_mul_rpow_lt (256 * C ^ 3) hbudgetExp
    (show 0 < (fraction * target / 4) ^ 4 * massError ^ 4 by positivity)
  refine ⟨b, hb, ?_⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (2 : ℝ)).and (hsmall.and (hquad.and (hdir.and hbudget))))
  refine ⟨max N₀ 2, le_max_right _ _, ?_⟩
  intro N hN B hB hBN
  obtain ⟨hN2, hsmall, hquad, hdir, hbudget⟩ := hN₀ N ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have ht0 : 0 < N ^ (-χ / 3) := Real.rpow_pos_of_pos hN0 _
  have ht1 : N ^ (-χ / 3) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  obtain ⟨n, hunLo, hunHi⟩ := exists_unit_between ht0 ht1
  have hmPow : (N ^ (-χ / 3)) ^ (3 : ℕ) = N ^ (-χ) := by
    rw [← Real.rpow_mul_natCast hN0.le]
    congr 1
    ring
  have hcPow : (N ^ (-χ / 3)) ^ (2 : ℕ) = N ^ (-(2 * χ) / 3) := by
    rw [← Real.rpow_mul_natCast hN0.le]
    congr 1
    ring
  have hmHi : mesh n ≤ N ^ (-χ) := by
    rw [← hmPow]
    exact pow_le_pow_left₀ (unit_pos n).le hunHi _
  have hmLo : N ^ (-χ) / 8 ≤ mesh n := by
    calc N ^ (-χ) / 8 = (N ^ (-χ / 3) / 2) ^ (3 : ℕ) := by rw [div_pow, hmPow]; norm_num
         _ ≤ mesh n := pow_le_pow_left₀ (by positivity) hunLo _
  have hcHi : coarse n ≤ N ^ (-(2 * χ) / 3) := by
    rw [← hcPow]
    exact pow_le_pow_left₀ (unit_pos n).le hunHi _
  have hpow (a : ℝ) (k : ℕ) : (N ^ a) ^ k = N ^ (a * k) :=
    (Real.rpow_mul_natCast hN0.le a k).symm
  let ρ := target * N ^ (-(10 * b))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  refine ⟨ρ, n, hρ, ?_, rfl, ?_, hmLo, hmHi, mesh_pos n, mesh_le_coarse n,
    coarse_le_one n, coarse_eq_mesh_rpow n, coarse_eq_mesh_mul_pow n, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)) htarget.le).trans_eq (mul_one _)
  · calc
      36 * B ^ 3 * (B * ρ) = 36 * B ^ 4 * (target * N ^ (-(10 * b))) := by dsimp [ρ]; ring
      _ ≤ 36 * (N ^ b) ^ 4 * (target * N ^ (-(10 * b))) := by gcongr
      _ = 36 * target * N ^ (4 * b - 10 * b) := by
        rw [hpow, Real.rpow_sub hN0, Real.rpow_neg hN0.le]
        ring_nf
      _ ≤ 1 := hsmall.le
  · have hqu : 8 * B * unit n < 1 := by
      calc
        8 * B * unit n ≤ 8 * N ^ b * N ^ (-χ / 3) := by
          gcongr
          exact (unit_pos n).le
        _ = 8 * N ^ (b - χ / 3) := by rw [mul_assoc, ← Real.rpow_add hN0]; congr 2 <;> ring
        _ < 1 := hquad
    have h := mul_lt_mul_of_pos_right hqu (mesh_pos n)
    change 8 * B * unit n * unit n ^ 3 < 1 * unit n ^ 3 at h
    change 8 * B * (unit n ^ 2) ^ 2 < unit n ^ 3
    nlinarith [h]
  · have hpower : N ^ (b - 2 * χ / 3 + 10 * b) * N ^ (-(10 * b)) =
        N ^ b * N ^ (-(2 * χ) / 3) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      ring
    calc
      32 * B * coarse n ≤ 32 * N ^ b * N ^ (-(2 * χ) / 3) := by
        gcongr
        exact (coarse_pos n).le
      _ = (32 * N ^ (b - 2 * χ / 3 + 10 * b)) * N ^ (-(10 * b)) := by
        calc
          _ = 32 * (N ^ b * N ^ (-(2 * χ) / 3)) := by ring_nf
          _ = 32 * (N ^ (b - 2 * χ / 3 + 10 * b) * N ^ (-(10 * b))) := by rw [hpower]
          _ = _ := by ring_nf
      _ ≤ (target / 2) * N ^ (-(10 * b)) := by gcongr
      _ = ρ / 2 := by dsimp [ρ]; ring
  · have hmeshpow := Real.rpow_le_rpow (mesh_pos n).le hmHi hgap.le
    have hdecay : (N ^ (-χ)) ^ ((1 - dimension) / 3) =
        N ^ (-χ * ((1 - dimension) / 3)) := (Real.rpow_mul hN0.le _ _).symm
    have hpower : N ^ (9 * b - χ * ((1 - dimension) / 3) + 4 * (10 * b)) *
        N ^ (-(4 * (10 * b))) = N ^ (b * 9) * N ^ (-χ * ((1 - dimension) / 3)) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      ring
    have hρpower : (fraction * target / 4) ^ 4 * massError ^ 4 * N ^ (-(4 * (10 * b))) =
        (fraction * ρ / 4) ^ 4 * massError ^ 4 := by
      have hp : (N ^ (-(10 * b))) ^ (4 : ℕ) = N ^ (-(4 * (10 * b))) := by
        rw [hpow]
        congr 1
        ring
      rw [← hp]
      dsimp [ρ]
      ring
    calc
      256 * C ^ 3 * B ^ 9 * mesh n ^ ((1 - dimension) / 3) ≤
          256 * C ^ 3 * (N ^ b) ^ 9 * (N ^ (-χ)) ^ ((1 - dimension) / 3) := by
        gcongr
        exact (Real.rpow_pos_of_pos (mesh_pos n) _).le
      _ = (256 * C ^ 3 * N ^ (9 * b - χ * ((1 - dimension) / 3) + 4 * (10 * b))) *
          N ^ (-(4 * (10 * b))) := by
        rw [hpow, hdecay]
        calc
          _ = (256 * C ^ 3) * (N ^ (b * 9) * N ^ (-χ * ((1 - dimension) / 3))) := by ring_nf
          _ = (256 * C ^ 3) * (N ^ (9 * b - χ * ((1 - dimension) / 3) + 4 * (10 * b)) *
              N ^ (-(4 * (10 * b)))) := by rw [hpower]
          _ = _ := by ring_nf
      _ ≤ (fraction * target / 4) ^ 4 * massError ^ 4 * N ^ (-(4 * (10 * b))) := by
        gcongr
      _ = (fraction * ρ / 4) ^ 4 * massError ^ 4 := hρpower

end

end Submission.Lib.K4DyadicRowScales
