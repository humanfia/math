import Submission.Obl.k4_profile_adapted_degree_reduction.VelocityPowerBounds

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Filter

noncomputable section

/-- The finite query-depth range makes the engine error smaller than
the actual coarse width. Both the smallness test and the restored loss
are paid at a uniform eventual cutoff. -/
theorem eventually_engine_window_powers (q : ℕ) (hq : 2 ≤ q)
    {H C g t lower upper Krest : ℝ}
    (hH : 0 ≤ H) (hC : 1 ≤ C) (hg : 0 < g) (ht : 0 < t)
    (hlower : 0 < lower) (hstep : H*C*g < lower)
    (hprec : upper < t/(16*(q : ℝ)*C)) (hK : 2 ≤ Krest) :
    ∀ᶠ N : ℝ in atTop, ∀ (old query width : ℝ),
      lower ≤ query-old → query-old ≤ upper →
      δ N query ≤ width → width ≤ 2*δ N query →
      let A := N^(H*g)
      let eta := N^(-t/(16*(q : ℝ)))
      let root := eta^(1/C)
      let ratio := width/δ N old
      let Cr := Krest*C*A^C
      eta ≤ root ∧ root ≤ ratio ∧ ratio ≤ 1 ∧
      C*A^C*(root+9*ratio) ≤ 1 ∧
      0 < Cr ∧ 2*A ≤ Cr ∧ Cr ≤ N^((H*C+1)*g) := by
  have hQ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ0 : (0 : ℝ) < q := by linarith
  have hC0 : 0 < C := by linarith
  have hrootexp : upper-t/(16*(q : ℝ)*C) < 0 := by linarith
  have hsmallexp : H*g*C-lower < 0 := by nlinarith only [hstep]
  have hRoot := Submission.Obl.k4_fixed_budget_quadratic_recovery.eventually_const_mul_rpow_le 2 hrootexp
  have hSmall := Submission.Obl.k4_fixed_budget_quadratic_recovery.eventually_const_mul_rpow_le (40*C) hsmallexp
  have hRatio := Submission.Obl.k4_fixed_budget_quadratic_recovery.eventually_const_mul_rpow_le 4 (neg_lt_zero.mpr hlower)
  have hLoss := (tendsto_rpow_atTop hg).eventually_ge_atTop (Krest*C)
  filter_upwards [eventually_ge_atTop (2 : ℝ),hRoot,hSmall,hRatio,hLoss]
    with N hN2 hRoot hSmall hRatio hLoss
  have hN : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  intro old query width hgap hgapUpper hwlo hwhi
  dsimp only
  let A := N^(H*g)
  let eta := N^(-t/(16*(q : ℝ)))
  let root := eta^(1/C)
  let ratio := width/δ N old
  have hd0 : 0 < δ N old := by dsimp only [δ]; positivity
  have hq0 : 0 < δ N query := by dsimp only [δ]; positivity
  have hw : 0 < width := hq0.trans_le hwlo
  have hA : 1 ≤ A := Real.one_le_rpow hN (mul_nonneg hH hg.le)
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hroot : root = N^(-t/(16*(q : ℝ)*C)) := by
    dsimp only [root,eta]
    rw [← Real.rpow_mul hN0.le]
    congr 1
    field_simp
  have hroot0 : 0 ≤ root := Real.rpow_nonneg (by dsimp only [eta]; positivity) _
  have hetaRoot : eta ≤ root := by
    rw [hroot]
    apply Real.rpow_le_rpow_of_exponent_le hN
    have hdiv : -t/(16*(q : ℝ)) ≤ -t/(16*(q : ℝ)*C) := by
      have hh : t/(16*(q : ℝ)*C) ≤ t/(16*(q : ℝ)) :=
        div_le_div_of_nonneg_left ht.le (by positivity) (by nlinarith only [hC,hQ0])
      simpa only [neg_div] using neg_le_neg hh
    exact hdiv
  have hratio : ratio ≤ 4*N^(-lower) := by
    have hh := Submission.Obl.k4_finite_affine_parent_sources.delta_ratio_le_power
      (a := old) (b := query) (unit := 1) (L := 1) (R := lower) hN (by simpa using hgap)
    simp only [one_mul,Real.rpow_one] at hh
    calc
      _ ≤ (2*δ N query)/δ N old := div_le_div_of_nonneg_right hwhi hd0.le
      _ = 2*(δ N query/δ N old) := by ring
      _ ≤ 2*(2*N^(-lower)) := mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = _ := by ring
  have hReverse : δ N old ≤ (2*N^upper)*width := by
    have hh := Submission.Obl.k4_finite_affine_parent_sources.delta_ratio_le_power
      (a := query) (b := old) (unit := 1) (L := 1) (R := -upper) hN (by linarith only [hgapUpper])
    simp only [one_mul,Real.rpow_one,neg_neg] at hh
    have hh' := (div_le_iff₀ hq0).mp hh
    exact hh'.trans (mul_le_mul_of_nonneg_left hwlo (by positivity))
  have hRootFactor : root*(2*N^upper) ≤ 1 := by
    rw [hroot]
    have he : N^(-t/(16*(q : ℝ)*C))*(2*N^upper) =
        2*N^(upper-t/(16*(q : ℝ)*C)) := by
      rw [show upper-t/(16*(q : ℝ)*C) = upper+(-t/(16*(q : ℝ)*C)) by ring,
        Real.rpow_add hN0]
      ring
    rw [he]
    simpa only [Real.rpow_zero] using hRoot
  have hrootRatio : root ≤ ratio := by
    apply (le_div_iff₀ hd0).mpr
    calc
      _ ≤ root*((2*N^upper)*width) := mul_le_mul_of_nonneg_left hReverse hroot0
      _ = (root*(2*N^upper))*width := by ring
      _ ≤ 1*width := mul_le_mul_of_nonneg_right hRootFactor hw.le
      _ = width := one_mul _
  have hAC : A^C = N^((H*g)*C) := by dsimp only [A]; rw [← Real.rpow_mul hN0.le]
  have hSmall' : C*A^C*(root+9*ratio) ≤ 1 := by
    calc
      _ ≤ C*A^C*(10*ratio) := mul_le_mul_of_nonneg_left (by linarith only [hrootRatio]) (by positivity)
      _ ≤ C*A^C*(10*(4*N^(-lower))) := by gcongr
      _ = (40*C)*N^((H*g)*C-lower) := by
        rw [hAC,Real.rpow_sub hN0,Real.rpow_neg hN0.le]
        ring
      _ ≤ 1 := by simpa only [Real.rpow_zero] using hSmall
  have hACge : A ≤ A^C := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hA hC
  have hCAC : A ≤ C*A^C := hACge.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hA0.le C))
  have hCrA : 2*A ≤ Krest*C*A^C := by
    calc
      _ ≤ Krest*A := mul_le_mul_of_nonneg_right hK hA0.le
      _ ≤ Krest*(C*A^C) := mul_le_mul_of_nonneg_left hCAC (by linarith only [hK])
      _ = _ := by ring
  have hCr : Krest*C*A^C ≤ N^((H*C+1)*g) := by
    calc
      _ ≤ N^g*A^C := mul_le_mul_of_nonneg_right hLoss (by positivity)
      _ = _ := by
        rw [hAC,← Real.rpow_add hN0]
        congr 1
        ring
  exact ⟨hetaRoot,hrootRatio,hratio.trans (by simpa only [Real.rpow_zero] using hRatio),
    hSmall',by positivity,hCrA,hCr⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction
