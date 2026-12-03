import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NarrowClassScales

/-! Actual class width, precision and lightness budgets from the same small envelope. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
set_option autoImplicit false
noncomputable section

theorem NarrowClassScales.S2_class_budgets {W m : ℕ} {p : OriginalPath W} {a : AtlasData p}
    {N L ρ Ξ α e loss κ₁ lam τ : ℝ} {s : ℕ → ℝ}
    (sc : NarrowClassScales p a N L ρ Ξ α e loss κ₁ m s)
    (hN : 2 ≤ N) (hL : 0 < L) (hΞ : 0 ≤ Ξ) (hρ1 : ρ ≤ 1)
    (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hτ : 0 ≤ τ)
    (hH : 1936 ≤ N^lam) (hαH : N^α ≤ N^lam) (hbase : 12*lam ≤ ρ*Ξ*L) :
    0 < narrowClassWidth N α sc.depth ∧ narrowClassWidth N α sc.depth ≤ 1 ∧
    N^α ≤ narrowClassCeiling N α ∧ narrowClassCeiling N α ≤ N^(ρ*Ξ*L+τ) ∧
    p.r a.level ≤ p.r sc.level + sc.gain*L ∧
    0 ≤ p.r sc.level + sc.gain*L ∧ p.r sc.level + sc.gain*L ≤ L ∧
    N^α * delta N (p.r a.level + e *
      (Real.log ((2 : ℝ)^p.T a.level) / Real.log N)) + narrowClassWidth N α sc.depth / 2 ≤
      narrowClassCeiling N α * delta N (p.r sc.level + sc.gain*L) ∧
    N^α * delta N (p.r a.level + e *
      (Real.log ((2 : ℝ)^p.T a.level) / Real.log N)) + N^α * delta N sc.depth ≤
      narrowClassWidth N α sc.depth / 2 := by
  have hN1 : 1 ≤ N := (by norm_num : (1 : ℝ) ≤ 2).trans hN
  have hN0 : 0 < N := zero_lt_one.trans_le hN1
  have hαlam : α ≤ lam := (Real.rpow_le_rpow_left_iff (by linarith only [hN] : 1 < N)).mp hαH
  have hΞ8 : Ξ ≤ 1/8 := sc.gain_lower.trans sc.gain_upper
  have hρΞ : ρ*Ξ ≤ 1/8 := by
    calc _ ≤ 1*Ξ := mul_le_mul_of_nonneg_right hρ1 hΞ
         _ ≤ _ := by simpa only [one_mul] using hΞ8
  have hρΞL : ρ*Ξ*L ≤ L/8 := by
    have hh := mul_le_mul_of_nonneg_right hρΞ hL.le
    linarith only [hh]
  have hlamL : lam ≤ L/32 := by linarith only [hbase,hρΞL,hL]
  have hαL : α ≤ L/32 := hαlam.trans hlamL
  have hlargeWidth : 8 ≤ N^(L/16) := by
    apply (by linarith only [hH] : 8 ≤ N^lam).trans
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hlamL,hL])
  have hαgain : 2*α ≤ (ρ*Ξ*L)/2 := by linarith only [hαlam,hbase,hlam]
  have hlargeGain : 4 ≤ N^((ρ*Ξ*L)/2) := by
    apply (by linarith only [hH] : 4 ≤ N^lam).trans
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hbase,hlam])
  have hULight := narrow_class_light_ceiling hN1 hαgain hτ hlargeGain
  have hhorizon : sc.depth ≤ p.r a.level + e *
      (Real.log ((2 : ℝ)^p.T a.level) / Real.log N) := by
    have hh := sc.own_horizon
    have hx := mul_nonneg hΞ hL.le
    linarith only [hh,hx]
  have hprec := narrow_class_precision hN1 hα hhorizon
  refine ⟨narrow_class_width_pos hN0,
    narrow_class_width_le_one hN1 hαL sc.class_lower hlargeWidth,
    hprec.1,hULight,?_,?_,?_,?_,hprec.2.2.2⟩
  · have hh := sc.original_depth_gap
    have hx := mul_nonneg hΞ hL.le
    have hg := mul_nonneg (hΞ.trans sc.gain_lower) hL.le
    linarith only [hh,hx,hg]
  · rw [sc.class_depth]
    exact (by linarith only [hL] : 0 ≤ L/8).trans sc.class_lower
  · rw [sc.class_depth]
    exact sc.class_upper
  · simpa only [sc.class_depth] using hprec.2.2.1

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
