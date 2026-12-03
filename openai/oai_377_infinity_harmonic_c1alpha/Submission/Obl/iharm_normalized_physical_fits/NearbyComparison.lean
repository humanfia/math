import Submission.Lib.IHarmRescaling
import Submission.Obl.iharm_normalized_physical_fits.Chains
import Submission.Obl.iharm_normalized_physical_fits.Offsets
import Submission.Obl.iharm_normalized_physical_fits.Dyadic

set_option maxHeartbeats 800000

namespace Submission.Obl.iharm_normalized_physical_fits

open Submission.Lib.IHarmRescaling

open Submission.Lib.IHarmRescaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A fit with a slope in the fixed compact interval used in comparisons. -/
def BoundedGood (U : E → ℝ) (z : E) (H η a b : ℝ) : Prop :=
  ∃ (N : E) (c : ℝ), ‖N‖ = 1 ∧ a ≤ c ∧ c ≤ b ∧ CylFit U z H η N c

/-- The comparison chain bounds every nearby fitted axis uniformly in the small parameter. -/
lemma nearby_cylinder_comparison {m : ℕ} {a b C K S : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hS : 0 < S) :
    ∃ M D : ℝ, 2 ≤ M ∧ 0 ≤ D ∧
    ∀ (U : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      (z : EuclideanSpace ℝ (Fin (m + 1))) (O : OrthoFrame m) (c₀ η r μ : ℝ),
      CylComparison (E := EuclideanSpace ℝ (Fin (m + 1))) a b C →
      0 < η → η < 1 → 0 < r → 0 ≤ μ → μ ≤ 1 → μ ≤ Real.sqrt η →
      a ≤ c₀ → c₀ ≤ b → CylFit U z r η (O.map (0, 1)) c₀ →
      (∀ (w : EuclideanSpace ℝ (Fin (m + 1))) (H : ℝ),
        ‖w - z‖ ≤ M * r → 0 < H → H ≤ M * r → BoundedGood U w H η a b) →
      ∀ (x : EuclideanSpace ℝ (Fin m)) (t : ℝ)
        (N : EuclideanSpace ℝ (Fin (m + 1))) (c : ℝ),
        ‖x‖ ≤ K → |t| ≤ K → ‖N‖ = 1 → a ≤ c → c ≤ b →
        CylFit U (z + r • O.map (μ • x, t)) (S * r) η N c →
        ‖O.map (0, 1) - N‖ ≤ D * Real.sqrt η ∧ |c₀ - c| ≤ D * η := by
  obtain ⟨k, hSR, hKa, hKt⟩ := exists_enclosing_dyadic hK hC hS.le
  let R : ℝ := 2 ^ k
  have hR : 0 < R := pow_pos (by norm_num) _
  have hRS : S ≤ R := hSR
  have hratio : 1 ≤ R / S := (le_div_iff₀ hS).2 (by simpa using hRS)
  obtain ⟨j, hjlo, hjhi⟩ := exists_nat_pow_near hratio (by norm_num : (1 : ℝ) < 2)
  have hjlo' : (2 : ℝ) ^ j * S ≤ R := (le_div_iff₀ hS).1 hjlo
  have hjhi' : R ≤ (2 : ℝ) ^ (j + 1) * S :=
    ((div_lt_iff₀ hS).1 hjhi).le
  let M : ℝ := 2 + R + 2 * K
  let D₀ : ℝ := ((k : ℝ) + 2) * C
  let D : ℝ := D₀ + C + ((j : ℝ) + 2) * C
  have hM : 2 ≤ M := by dsimp [M]; linarith
  have hRM : R ≤ M := by dsimp [M]; linarith
  have hKM : 2 * K ≤ M := by dsimp [M]; linarith
  have hD : 0 ≤ D := by dsimp [D, D₀]; positivity
  refine ⟨M, D, hM, hD, ?_⟩
  intro U z O c₀ η r μ hcmp hη hη1 hr hμ hμ1 hμθ hc₀a hc₀b hf₀ hgood
  have hgoodz : ∀ i ≤ k, BoundedGood U z ((2 : ℝ) ^ i * r) η a b := by
    intro i hi
    apply hgood z ((2 : ℝ) ^ i * r)
    · simp only [sub_self, norm_zero]
      exact mul_nonneg (by linarith) hr.le
    · positivity
    · apply mul_le_mul_of_nonneg_right _ hr.le
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi).trans hRM
  obtain ⟨N_R, c_R, hNR, hcRa, hcRb, hfR⟩ := hgoodz k le_rfl
  have hbase := cylComparison_radius_chain hcmp hη hη1 hr k (by rfl)
    (by rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k])
    O.norm_axis hNR ⟨hc₀a, hc₀b⟩ ⟨hcRa, hcRb⟩ hf₀ hfR hgoodz
  have hbaseN : ‖O.map (0, 1) - N_R‖ ≤ D₀ * Real.sqrt η := by
    simpa [D₀, mul_assoc] using hbase.1
  have hbasec : |c₀ - c_R| ≤ D₀ * η := by simpa [D₀, mul_assoc] using hbase.2
  intro x t N c hx ht hN hca hcb hf
  let w := z + r • O.map (μ • x, t)
  have hw : ‖w - z‖ ≤ M * r := by
    have hnorm' := O.norm_le (μ • x, t)
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ] at hnorm'
    have hm : μ * ‖x‖ ≤ K := by nlinarith [norm_nonneg x]
    dsimp [w]
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have hnorm2 : ‖O.map (μ • x, t)‖ ≤ 2 * K := by linarith only [hnorm', hm, ht]
    calc
      r * ‖O.map (μ • x, t)‖ ≤ r * (2 * K) := mul_le_mul_of_nonneg_left hnorm2 hr.le
      _ ≤ M * r := by nlinarith only [mul_le_mul_of_nonneg_right hKM hr.le]
  have hquarter := frame_quarter_offsets O hNR hμ hμ1 hμθ hK hr.le hbaseN
    hKa (by simpa [D₀, R] using hKt) x t hx ht
  obtain ⟨N_w, c_w, hNw, hcwa, hcwb, hfw⟩ := hgood w (R * r) hw
    (mul_pos hR hr) (mul_le_mul_of_nonneg_right hRM hr.le)
  have hdisp := hcmp U z w N_R N_w c_R c_w (R * r) (R * r) η
    hη hη1 (mul_pos hR hr) hNR hNw hcRa hcRb hcwa hcwb hfR hfw
    (Or.inr ⟨rfl, by simpa [w] using hquarter.1, by simpa [w] using hquarter.2⟩)
  have hdispN : ‖N_R - N_w‖ ≤ C * Real.sqrt η :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans hdisp.1
  have hgoodw : ∀ i ≤ j, BoundedGood U w ((2 : ℝ) ^ i * (S * r)) η a b := by
    intro i hi
    apply hgood w _ hw
    · positivity
    · calc
        2 ^ i * (S * r) ≤ 2 ^ j * (S * r) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi) (mul_nonneg hS.le hr.le)
        _ ≤ R * r := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hjlo' hr.le
        _ ≤ M * r := mul_le_mul_of_nonneg_right hRM hr.le
  have htarget := cylComparison_radius_chain hcmp hη hη1 (mul_pos hS hr) j
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hjlo' hr.le)
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hjhi' hr.le) hN hNw ⟨hca, hcb⟩ ⟨hcwa, hcwb⟩ hf hfw hgoodw
  constructor
  · have htarg : ‖N_w - N‖ ≤ ((j : ℝ) + 2) * C * Real.sqrt η := by
      simpa [norm_sub_rev, mul_assoc] using htarget.1
    have htri := dist_triangle (O.map (0, 1)) N_R N_w
    have htri' := dist_triangle (O.map (0, 1)) N_w N
    simp only [dist_eq_norm] at htri htri'
    dsimp [D]
    nlinarith only [htri, htri', hbaseN, hdispN, htarg]
  · have htarg : |c_w - c| ≤ ((j : ℝ) + 2) * C * η := by
      simpa [abs_sub_comm, mul_assoc] using htarget.2
    have htri := abs_sub_le c₀ c_R c_w
    have htri' := abs_sub_le c₀ c_w c
    dsimp [D]
    nlinarith only [htri, htri', hbasec, hdisp.2, htarg]

end Submission.Obl.iharm_normalized_physical_fits
