import Submission.P2M.Context_998c0d054bca4ee0a6dc1a188d0070f2
import Submission.Theorems.Thm_Geometry_Equichordal_exists_unique_integer_rescaling_in_band
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
                                                                                
                                            
                     

open Geometry.Equichordal Topology Filter Set

theorem _root_.P2M_Sol_c473f9f1d59e41b885ad02719dddd73b.solution (μ δ a b : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsep : ∀ n : ℤ, δ ≤ max (μ ^ n * a) (μ ^ (-n) * b)) :
    0 < a ∧ 0 < b ∧ μ * δ ^ 2 ≤ a * b := by
  have hpos (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
      (hs : ∀ n : ℤ, δ ≤ max (μ ^ n * c) (μ ^ (-n) * d)) : 0 < c := by
    by_contra h
    have hc0 : c = 0 := le_antisymm (not_lt.mp h) hc
    have ht : Tendsto (fun n : ℕ => μ ^ n * d) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0.le hμ1).mul_const d
    have hle : δ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall fun n => by
      have hs' := hs (-(n : ℤ))
      simpa only [hc0, mul_zero, neg_neg, zpow_natCast,
        max_eq_right (mul_nonneg (pow_nonneg hμ0.le _) hd)] using hs')
    exact (not_le_of_gt hδ) hle
  have ha' : 0 < a := hpos a b ha hb hsep
  have hb' : 0 < b := hpos b a hb ha (fun n => by simpa [max_comm] using hsep (-n))
  refine ⟨ha', hb', ?_⟩
  obtain ⟨n, hn, _⟩ := exists_unique_integer_rescaling_in_band
    (μ ^ 2) (a / b) μ (sq_pos_of_pos hμ0) (by nlinarith)
    (div_pos ha' hb') hμ0
  have hμne : μ ≠ 0 := ne_of_gt hμ0
  have hp : 0 < μ ^ n := zpow_pos hμ0 n
  have hpne : μ ^ n ≠ 0 := ne_of_gt hp
  have hpow : (μ ^ 2) ^ n = (μ ^ n) ^ 2 := by
    simp only [← zpow_natCast, ← zpow_mul, mul_comm]
  rw [hpow] at hn
  have hlo : μ * b ≤ μ ^ n * (μ ^ n * a) := by
    have h := (le_div_iff₀ hb').mp (show μ ≤ (μ ^ n) ^ 2 * a / b by
      simpa only [mul_div_assoc] using hn.1)
    nlinarith
  have hhi : μ * (μ ^ n * (μ ^ n * a)) ≤ b := by
    have hc : μ / μ ^ 2 = μ⁻¹ := by field_simp
    have h := hn.2
    rw [hc] at h
    have h' := (div_lt_iff₀ hb').mp (show (μ ^ n) ^ 2 * a / b < μ⁻¹ by
      simpa only [mul_div_assoc] using h)
    have h'' := mul_lt_mul_of_pos_left h' hμ0
    have hc' : μ * (μ⁻¹ * b) = b := by rw [← mul_assoc, mul_inv_cancel₀ hμne, one_mul]
    rw [hc'] at h''
    nlinarith
  let A := μ ^ n * a
  let B := μ ^ (-n) * b
  have hA : 0 ≤ A := (mul_pos hp ha').le
  have hB : 0 ≤ B := (mul_pos (zpow_pos hμ0 _) hb').le
  have hpB : μ ^ n * B = b := by
    dsimp [B]
    rw [← mul_assoc, zpow_neg, mul_inv_cancel₀ hpne, one_mul]
  have hbal1 : μ * B ≤ A := by
    apply (mul_le_mul_iff_right₀ hp).mp
    calc
      μ ^ n * (μ * B) = μ * b := by rw [mul_left_comm, hpB]
      _ ≤ μ ^ n * A := hlo
  have hbal2 : μ * A ≤ B := by
    apply (mul_le_mul_iff_right₀ hp).mp
    calc
      μ ^ n * (μ * A) = μ * (μ ^ n * (μ ^ n * a)) := by dsimp [A]; ring
      _ ≤ b := hhi
      _ = μ ^ n * B := hpB.symm
  have hprod : A * B = a * b := by
    calc
      A * B = a * (μ ^ n * B) := by dsimp [A]; ring
      _ = a * b := by rw [hpB]
  rw [← hprod]
  have hsep' : δ ≤ max A B := hsep n
  rcases le_total A B with hAB | hBA
  · have hδB : δ ≤ B := by simpa only [max_eq_right hAB] using hsep'
    have hsq : δ ^ 2 ≤ B ^ 2 := sq_le_sq₀ hδ.le hB |>.mpr hδB
    calc
      μ * δ ^ 2 ≤ μ * B ^ 2 := mul_le_mul_of_nonneg_left hsq hμ0.le
      _ ≤ A * B := by nlinarith [mul_le_mul_of_nonneg_right hbal1 hB]
  · have hδA : δ ≤ A := by simpa only [max_eq_left hBA] using hsep'
    have hsq : δ ^ 2 ≤ A ^ 2 := sq_le_sq₀ hδ.le hA |>.mpr hδA
    calc
      μ * δ ^ 2 ≤ μ * A ^ 2 := mul_le_mul_of_nonneg_left hsq hμ0.le
      _ ≤ A * B := by nlinarith [mul_le_mul_of_nonneg_left hbal2 hA]

