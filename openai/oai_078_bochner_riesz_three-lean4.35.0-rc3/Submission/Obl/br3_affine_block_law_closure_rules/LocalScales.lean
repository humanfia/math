import Submission.Obl.br3_affine_block_law_closure_rules.PowerBounds

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Filter
open scoped Topology

theorem dyadic_child_cutoff {b c : ℕ} (hbc : b ≤ c) {δ : ℝ}
    (hfine : 1 / (2 : ℝ) ^ c ≤ 2 * ((1 / (2 : ℝ) ^ b) * δ)) :
    1 / (2 : ℝ) ^ (c - b + 1) ≤ δ := by
  have hb : (0 : ℝ) < 2 ^ b := by positivity
  have hc : (0 : ℝ) < 2 ^ c := by positivity
  have hpow : (2 : ℝ) ^ c = (2 : ℝ) ^ b * (2 : ℝ) ^ (c - b) := by
    rw [← pow_add, Nat.add_sub_of_le hbc]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ (c - b + 1))).mpr
  have h := (div_le_iff₀ hc).mp hfine
  convert h using 1
  rw [pow_succ, hpow]
  field_simp
  <;> ring

/-- All working depths and geometric separations may be chosen from
fixed powers before selecting a spatial parent or a pin chart. -/
theorem eventually_local_scales {ρ : ℕ → ℝ}
    (hρ : ∀ n, 0 < ρ n) (hρhalf : ∀ n, ρ n ≤ 1 / 2)
    (hρlim : Tendsto ρ atTop (𝓝 0)) {j a t : ℝ}
    (hj : 0 < j) (ha : 0 < a) (hja : j + a < 1)
    (ht : 0 < t) (ht1 : t ≤ 1) (hgap : a + t < j) :
    ∀ᶠ n in atTop,
      let b := directionDepth (directionPrecision (ρ n)) j
      let c := directionDepth (directionPrecision (ρ n)) (j + a)
      let N := c - b + 1
      ρ n ≤ (ρ n) ^ t ∧ b ≤ c ∧
      (ρ n) * 2 ^ (b + N) ≤ 1 ∧ 1 / (2 : ℝ) ^ N ≤ (ρ n) ^ a ∧
      1 / (2 : ℝ) ^ c ≤ 2 * ((1 / (2 : ℝ) ^ b) * (ρ n) ^ a) ∧
      4 * (1 / (2 : ℝ) ^ b) / (ρ n) ^ t ≤ (ρ n) ^ a ∧
      2 * (1 / (2 : ℝ) ^ b) ≤ (ρ n) ^ t ∧ 1 / (2 : ℝ) ^ b ≤ 1 / 2 := by
  have hlim₁ := (hρlim.rpow_const_nhds_zero (show 0 < 1 - (j + a) by linarith)).const_mul 2
  have hlim₂ := (hρlim.rpow_const_nhds_zero (show 0 < j - t - a by linarith)).const_mul 8
  simp only [mul_zero] at hlim₁ hlim₂
  filter_upwards [hlim₁.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hlim₂.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn₁ hn₂
  let b := directionDepth (directionPrecision (ρ n)) j
  let c := directionDepth (directionPrecision (ρ n)) (j + a)
  let N := c - b + 1
  have hρ1 : ρ n < 1 := (hρhalf n).trans_lt (by norm_num)
  have hb := direction_mesh_bounds (hρ n) (hρhalf n) hj.le
  have hc := direction_mesh_bounds (hρ n) (hρhalf n) (by linarith : 0 ≤ j + a)
  change (ρ n) ^ j ≤ 1 / (2 : ℝ) ^ b ∧ 1 / (2 : ℝ) ^ b ≤ 2 * (ρ n) ^ j at hb
  change (ρ n) ^ (j + a) ≤ 1 / (2 : ℝ) ^ c ∧
    1 / (2 : ℝ) ^ c ≤ 2 * (ρ n) ^ (j + a) at hc
  have hbc : b ≤ c := directionDepth_mono
    (by linarith [directionPrecision_ge_one (hρ n) (hρhalf n)]) (by linarith)
  have hδ : 0 < (ρ n) ^ a := Real.rpow_pos_of_pos (hρ n) _
  have hsep : 0 < (ρ n) ^ t := Real.rpow_pos_of_pos (hρ n) _
  have hδ1 : (ρ n) ^ a ≤ 1 := (Real.rpow_lt_one (hρ n).le hρ1 ha).le
  have hsep1 : (ρ n) ^ t ≤ 1 := (Real.rpow_lt_one (hρ n).le hρ1 ht).le
  have hfine : 1 / (2 : ℝ) ^ c ≤ 2 * ((1 / (2 : ℝ) ^ b) * (ρ n) ^ a) := by
    apply hc.2.trans
    rw [Real.rpow_add (hρ n)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb.1 hδ.le) (by norm_num)
  have herror : 4 * (1 / (2 : ℝ) ^ b) / (ρ n) ^ t ≤ (ρ n) ^ a := by
    calc
      _ ≤ 4 * (2 * (ρ n) ^ j) / (ρ n) ^ t := by gcongr; exact hb.2
      _ = (8 * (ρ n) ^ (j - t - a)) * (ρ n) ^ a := by
        rw [mul_assoc, ← Real.rpow_add (hρ n), show j - t - a + a = j - t by ring,
          Real.rpow_sub (hρ n)]
        ring
      _ ≤ 1 * (ρ n) ^ a := mul_le_mul_of_nonneg_right hn₂.le hδ.le
      _ = _ := one_mul _
  have hsmall : 2 * (1 / (2 : ℝ) ^ b) ≤ (ρ n) ^ t := by
    have h := (div_le_iff₀ hsep).mp (herror.trans hδ1)
    have hp : 0 < 1 / (2 : ℝ) ^ b := by positivity
    nlinarith
  have hworking : (ρ n) * 2 ^ (b + N) ≤ 1 := by
    have he : b + N = c + 1 := by dsimp [N]; omega
    rw [he, pow_succ]
    have hc' : (2 : ℝ) ^ c ≤ (ρ n) ^ (-(j + a)) := by
      rw [Real.rpow_neg (hρ n).le]
      apply (le_inv_comm₀ (by positivity) (Real.rpow_pos_of_pos (hρ n) _)).mpr
      simpa only [one_div] using hc.1
    calc
      _ ≤ (ρ n) * ((ρ n) ^ (-(j + a)) * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc' (by norm_num)) (hρ n).le
      _ = 2 * (ρ n) ^ (1 - (j + a)) := by
        rw [sub_eq_add_neg, Real.rpow_add (hρ n), Real.rpow_one]
        ring
      _ ≤ 1 := hn₁.le
  refine ⟨?_, hbc, hworking, dyadic_child_cutoff hbc hfine, hfine, herror, hsmall, ?_⟩
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (hρ n) hρ1.le ht1
  · linarith

end Submission.Obl.br3_affine_block_law_closure_rules
