import Submission.Obl.br3_ren_wang.WeightedChart.ClockCutInfimum
import Submission.Obl.br3_ren_wang.BallUnequalPencilCost

namespace Submission.Obl.br3_ren_wang.WeightedChart

open ProfileFunctional
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)

/-- A scalar ball/tube cost with independent ordinary-window branches.
The four coarse cuts are in the original absolute point clock. -/
noncomputable def ballPairCost (h : ℝ → ℝ)
    (WO WC : ℝ → ℝ → ℝ → ℝ → ℝ)
    (κ a c oP oQ u v p q r z : ℝ) : ℝ :=
  WO 0 a oP oQ +
    ((h (a + u) - h a + WC (a + u) (a + u + c) p q) +
      (h (a + v) - h a + WC (a + v) (a + v + c) r z)) / 2 +
    κ * (v - u) + (1 - a - c - v)

/-- The original unequal-pencil scalar cost is exactly this absolute
clock form when both ordinary windows use their central branch. -/
theorem ballPairCost_eq_ballUnequalCost
    (h : ℝ → ℝ) (κO κC κF a c oP oQ u v p q r z : ℝ) :
    ballPairCost h (windowCost h κO) (windowCost h κC) κF
      a c oP oQ u v (a + p) (a + q) (a + r) (a + z) =
        ballUnequalCost h κO κC κF a c oP oQ u v p q r z := by
  unfold ballPairCost ballUnequalCost terminalNestedCost unequalNestedCost windowCost
  ring

/-- A genuine scalar all-cut gain on the normalized original point
profile realizes the actual native finite infimum. The independent head
and coarse branches enter only through their honest cost comparisons. -/
theorem scalar_gain_realizes_clock_infimum
    {N J a k M t : ℕ} (hN : 0 < N) (hM : 0 < M)
    (hfit : a + k ≤ M)
    (hmesh : tubeClockScale N a k M ≤ mesh J t)
    (F : ℕ → ℝ) (h : ℝ → ℝ)
    (CO CC : ℕ → ℕ → ℕ → ℕ → ℝ)
    (WO WC : ℝ → ℝ → ℝ → ℝ → ℝ)
    {E κ G C : ℝ}
    (hend : (N : ℝ) * (M - (a + k) : ℕ) ≤ (J : ℝ) * t + E)
    (hmatch : ∀ j ≤ M,
      ((N : ℝ) * Real.log 2) * M * h ((j : ℝ) / M) = F j - C)
    (hCO : ∀ oP oQ : ℕ, oP ≤ oQ → oQ ≤ a →
      ((N : ℝ) * Real.log 2) * M *
        WO 0 ((a : ℝ) / M) ((oP : ℝ) / M) ((oQ : ℝ) / M) ≤ CO 0 a oP oQ)
    (hCC : ∀ b p q : ℕ, a ≤ b → b + k ≤ M →
      b ≤ p → p ≤ q → q ≤ b + k →
      ((N : ℝ) * Real.log 2) * M *
        WC ((b : ℝ) / M) (((b + k : ℕ) : ℝ) / M)
          ((p : ℝ) / M) ((q : ℝ) / M) ≤ CC b (b + k) p q)
    (hgain : ∀ oP oQ u v p q r z : ℝ,
      0 ≤ oP → oP ≤ oQ → oQ ≤ (a : ℝ) / M →
      0 ≤ u → u ≤ v → v ≤ 1 - (a : ℝ) / M - (k : ℝ) / M →
      (a : ℝ) / M + u ≤ p → p ≤ q → q ≤ (a : ℝ) / M + u + (k : ℝ) / M →
      (a : ℝ) / M + v ≤ r → r ≤ z → z ≤ (a : ℝ) / M + v + (k : ℝ) / M →
      G ≤ ballPairCost h WO WC κ ((a : ℝ) / M) ((k : ℝ) / M)
        oP oQ u v p q r z) :
    ((N : ℝ) * Real.log 2) * M * G - (((|κ| + 1) * N + E) * Real.log 2) ≤
      windowCutInf CO 0 a +
        inheritedWindowProfile J
          (fun j => F (chartParentLevel N a k M J j) - F a +
            windowCutInf CC (chartParentLevel N a k M J j) k) κ 0 t := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hB : 0 < (N : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  apply clocked_cut_infimum_lower hN hfit hmesh F CO CC hend
  intro oP oQ u v p q r z hoPQ hoQa huv hvM hup hpq hq hvr hrz hz
  have huM : a + u + k ≤ M := (Nat.add_le_add_right (Nat.add_le_add_left huv a) k).trans hvM
  have haM : a ≤ M := by omega
  have hauM : a + u ≤ M := by omega
  have havM : a + v ≤ M := by omega
  have hnorm_le {i j : ℕ} (hij : i ≤ j) : (i : ℝ) / M ≤ (j : ℝ) / M :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hMr.le
  have hnorm0 (i : ℕ) : (0 : ℝ) ≤ (i : ℝ) / M := by positivity
  have hvnorm : (v : ℝ) / M ≤ 1 - (a : ℝ) / M - (k : ℝ) / M := by
    apply (le_sub_iff_add_le).mpr
    apply (le_sub_iff_add_le).mpr
    rw [← add_div, ← add_div]
    apply (div_le_one hMr).mpr
    have hh : (a : ℝ) + v + k ≤ M := by exact_mod_cast hvM
    linarith only [hh]
  have hgain' := hgain ((oP : ℝ) / M) ((oQ : ℝ) / M)
    ((u : ℝ) / M) ((v : ℝ) / M) ((p : ℝ) / M) ((q : ℝ) / M)
    ((r : ℝ) / M) ((z : ℝ) / M)
    (hnorm0 _) (hnorm_le hoPQ) (hnorm_le hoQa)
    (hnorm0 _) (hnorm_le huv) hvnorm
    (by simpa only [Nat.cast_add, add_div] using hnorm_le hup)
    (hnorm_le hpq)
    (by simpa only [Nat.cast_add, add_div] using hnorm_le hq)
    (by simpa only [Nat.cast_add, add_div] using hnorm_le hvr)
    (hnorm_le hrz)
    (by simpa only [Nat.cast_add, add_div] using hnorm_le hz)
  have hscaled := mul_le_mul_of_nonneg_left hgain' (mul_pos hB hMr).le
  have hhead := hCO oP oQ hoPQ hoQa
  have hcoarseU := hCC (a + u) p q (Nat.le_add_right _ _) huM hup hpq hq
  have hcoarseV := hCC (a + v) r z (Nat.le_add_right _ _) hvM hvr hrz hz
  have ha := hmatch a haM
  have hu := hmatch (a + u) hauM
  have hv := hmatch (a + v) havM
  let B := (N : ℝ) * Real.log 2
  let L := B * M
  have hfine : L * (κ * ((v : ℝ) / M - (u : ℝ) / M) +
      (1 - (a : ℝ) / M - (k : ℝ) / M - (v : ℝ) / M)) =
      B * (κ * ((v : ℝ) - u) + ((M - (a + k) : ℕ) : ℝ) - v) := by
    dsimp only [L]
    rw [Nat.cast_sub hfit, Nat.cast_add]
    field_simp [hMr.ne']
    <;> ring
  have hargU : (a : ℝ) / M + (u : ℝ) / M = ((a + u : ℕ) : ℝ) / M := by
    simp only [Nat.cast_add, add_div]
  have hargV : (a : ℝ) / M + (v : ℝ) / M = ((a + v : ℕ) : ℝ) / M := by
    simp only [Nat.cast_add, add_div]
  have hendU : (a : ℝ) / M + (u : ℝ) / M + (k : ℝ) / M =
      ((a + u + k : ℕ) : ℝ) / M := by simp only [Nat.cast_add, add_div]
  have hendV : (a : ℝ) / M + (v : ℝ) / M + (k : ℝ) / M =
      ((a + v + k : ℕ) : ℝ) / M := by simp only [Nat.cast_add, add_div]
  dsimp only [ballPairCost] at hscaled
  rw [hendU, hendV, hargU, hargV] at hscaled
  have hexpand : L *
      (WO 0 ((a : ℝ) / M) ((oP : ℝ) / M) ((oQ : ℝ) / M) +
        ((h (((a + u : ℕ) : ℝ) / M) - h ((a : ℝ) / M) +
          WC (((a + u : ℕ) : ℝ) / M) (((a + u + k : ℕ) : ℝ) / M)
            ((p : ℝ) / M) ((q : ℝ) / M)) +
        (h (((a + v : ℕ) : ℝ) / M) - h ((a : ℝ) / M) +
          WC (((a + v : ℕ) : ℝ) / M) (((a + v + k : ℕ) : ℝ) / M)
            ((r : ℝ) / M) ((z : ℝ) / M))) / 2 +
        κ * ((v : ℝ) / M - (u : ℝ) / M) +
          (1 - (a : ℝ) / M - (k : ℝ) / M - (v : ℝ) / M)) =
      L * WO 0 ((a : ℝ) / M) ((oP : ℝ) / M) ((oQ : ℝ) / M) +
        ((L * h (((a + u : ℕ) : ℝ) / M) - L * h ((a : ℝ) / M) +
          L * WC (((a + u : ℕ) : ℝ) / M) (((a + u + k : ℕ) : ℝ) / M)
            ((p : ℝ) / M) ((q : ℝ) / M)) +
        (L * h (((a + v : ℕ) : ℝ) / M) - L * h ((a : ℝ) / M) +
          L * WC (((a + v : ℕ) : ℝ) / M) (((a + v + k : ℕ) : ℝ) / M)
            ((r : ℝ) / M) ((z : ℝ) / M))) / 2 +
        B * (κ * ((v : ℝ) - u) + ((M - (a + k) : ℕ) : ℝ) - v) := by
    rw [← hfine]
    ring
  change L * G ≤ _ at hscaled
  rw [hexpand] at hscaled
  dsimp only [L, B] at hscaled
  nlinarith only [hscaled, hhead, hcoarseU, hcoarseV, ha, hu, hv]

end Submission.Obl.br3_ren_wang.WeightedChart
