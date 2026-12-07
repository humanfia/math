import Submission.Obl.br3_affine_block_law_closure_rules.PowerBounds

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Filter
open scoped Topology

theorem local_count_loss_bound {ρ t η : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ht : 0 ≤ t) :
    20 * (32 / ρ ^ t + 4) * ρ ^ (-2 * η) ≤ 720 * ρ ^ (-(t + 2 * η)) := by
  have hpow : 1 ≤ ρ ^ (-t) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith)
  have he : 32 / ρ ^ t = 32 * ρ ^ (-t) := by rw [Real.rpow_neg hρ.le]; ring
  rw [he]
  calc
    _ ≤ 20 * (36 * ρ ^ (-t)) * ρ ^ (-2 * η) := by gcongr; linarith
    _ = _ := by rw [show -(t + 2 * η) = -t + -2 * η by ring, Real.rpow_add hρ]; ring

/-- Every numerical loss in the reciprocal configuration is absorbed
simultaneously, after the fixed local exponents and finite mesh are chosen. -/
theorem eventually_local_losses {ρ C κ : ℕ → ℝ}
    (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n ≤ 1)
    (hρlim : Tendsto ρ atTop (𝓝 0)) (hC : ∀ n, 0 ≤ C n) (hCP : PowerBound ρ C 0)
    (hκ : Tendsto κ atTop (𝓝 0)) {a t s u η ξ : ℝ} {J : ℕ}
    (ha : 0 < a) (ht : 0 < t) (hs : 0 < s) (hξ : 0 < ξ)
    (hmesh : u / J ≤ ξ) (hslackSlope : η + a * (u / J) < a * ξ)
    (hslackCount : t + 2 * η < a * ξ) :
    ∀ᶠ n in atTop,
      ((C n) * (ρ n) ^ (-κ n)) * ((ρ n) ^ (-κ n) * ((ρ n) ^ t) ^ s) ≤ 1 / 2 ∧
      9 * 2 ^ s * (ρ n) ^ (-κ n) ≤ ((ρ n) ^ a) ^ (-ξ) ∧
      16 * (C n) * (ρ n) ^ (-κ n) ≤ ((ρ n) ^ a) ^ (-ξ) ∧
      ((ρ n) ^ a) ^ (-(u / J)) ≤ ((ρ n) ^ a) ^ (-ξ) ∧
      (160 * (C n) * (ρ n) ^ (-η)) * ((ρ n) ^ a) ^ (-(u / J)) ≤ ((ρ n) ^ a) ^ (-ξ) ∧
      20 * (32 / (ρ n) ^ t + 4) * (ρ n) ^ (-2 * η) ≤ ((ρ n) ^ a) ^ (-ξ) := by
  have hPκ := powerBound_vanishing_loss hρ hρ1 hκ
  have hCPκ : PowerBound ρ (fun n => C n * (ρ n) ^ (-κ n)) 0 := by
    simpa only [zero_add] using hCP.mul hρ hC (fun n => Real.rpow_nonneg (hρ n).le _) hPκ
  have hCPκκ : PowerBound ρ (fun n => (C n * (ρ n) ^ (-κ n)) * (ρ n) ^ (-κ n)) 0 := by
    simpa only [zero_add] using hCPκ.mul hρ
      (fun n => mul_nonneg (hC n) (Real.rpow_nonneg (hρ n).le _))
      (fun n => Real.rpow_nonneg (hρ n).le _) hPκ
  have hdecay := hCPκκ.mul_rpow_tendsto_zero hρ hρlim
    (fun n => mul_nonneg (mul_nonneg (hC n) (Real.rpow_nonneg (hρ n).le _))
      (Real.rpow_nonneg (hρ n).le _)) (mul_pos ht hs)
  have hpoint := (hPκ.const_mul hρ hρlim (fun n => Real.rpow_nonneg (hρ n).le _)
    (by positivity : (0 : ℝ) ≤ 9 * 2 ^ s)).eventually_le hρ hρ1 (mul_pos ha hξ)
  have hpair := (hCPκ.const_mul hρ hρlim
    (fun n => mul_nonneg (hC n) (Real.rpow_nonneg (hρ n).le _))
    (by norm_num : (0 : ℝ) ≤ 16)).eventually_le hρ hρ1 (mul_pos ha hξ)
  have hslopeP := (hCP.const_mul hρ hρlim hC (by norm_num : (0 : ℝ) ≤ 160)).mul_rpow
    hρ hρ1 (fun n => mul_nonneg (by norm_num) (hC n)) (η + a * (u / J))
  simp only [zero_add] at hslopeP
  have hslope := hslopeP.eventually_le hρ hρ1 hslackSlope
  have hcountP := (powerBound_constant hρ hρlim (720 : ℝ)).mul_rpow hρ hρ1
    (fun _ => by norm_num) (t + 2 * η)
  simp only [zero_add] at hcountP
  have hcount := hcountP.eventually_le hρ hρ1 hslackCount
  filter_upwards [hdecay.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hpoint, hpair, hslope, hcount] with n hn₀ hn₁ hn₂ hn₃ hn₄
  have he (v : ℝ) : ((ρ n) ^ a) ^ v = (ρ n) ^ (a * v) := (Real.rpow_mul (hρ n).le _ _).symm
  have hδ1 : (ρ n) ^ a ≤ 1 := Real.rpow_le_one (hρ n).le (hρ1 n) ha.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert hn₀.le using 1 <;> rw [← Real.rpow_mul (hρ n).le] <;> ring
  · simpa only [he, mul_neg] using hn₁
  · simpa only [he, mul_neg, mul_assoc] using hn₂
  · exact Real.rpow_le_rpow_of_exponent_ge (Real.rpow_pos_of_pos (hρ n) _) hδ1 (by linarith)
  · calc
      _ = (160 * C n) * (ρ n) ^ (-(η + a * (u / J))) := by
        rw [he, mul_assoc, ← Real.rpow_add (hρ n)]
        congr 1
        ring
      _ ≤ (ρ n) ^ (-(a * ξ)) := hn₃
      _ = _ := by rw [he]; congr 1; ring
  · exact (local_count_loss_bound (hρ n) (hρ1 n) ht.le).trans
      (by simpa only [he, mul_neg] using hn₄)

end Submission.Obl.br3_affine_block_law_closure_rules
