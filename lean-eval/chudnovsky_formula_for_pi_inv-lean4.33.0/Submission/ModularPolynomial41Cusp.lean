import Submission.ModularPolynomial41Dense
import Mathlib.Analysis.Analytic.Order

namespace Submission.Helpers

open Complex Filter PowerSeries UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm OnePoint Pointwise Real Topology

private lemma iteratedDeriv_cuspFunction_eq_zero_of_qExpansion_coeff_eq_zero
    (f : ModularForm ChudnovskyGamma0_41 1008) (i : ℕ)
    (hi : coeff i (qExpansion 1 f) = 0) :
    iteratedDeriv i (cuspFunction 1 f) 0 = 0 := by
  rw [UpperHalfPlane.qExpansion_coeff] at hi
  exact (mul_eq_zero.mp hi).resolve_left (inv_ne_zero (by
    exact_mod_cast Nat.factorial_ne_zero i))

private lemma iteratedDeriv_cuspFunction_ne_zero_of_qExpansion_coeff_ne_zero
    (f : ModularForm ChudnovskyGamma0_41 1008) (i : ℕ)
    (hi : coeff i (qExpansion 1 f) ≠ 0) :
    iteratedDeriv i (cuspFunction 1 f) 0 ≠ 0 := by
  intro hzero
  apply hi
  rw [UpperHalfPlane.qExpansion_coeff, hzero, mul_zero]

lemma analyticOrderAt_cuspFunction_clearedDense_ge :
    (1765 : ℕ∞) ≤ analyticOrderAt
      (cuspFunction 1 (chudnovskyPhi41ClearedDense : ℍ → ℂ)) 0 := by
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (ModularFormClass.analyticAt_cuspFunction_zero
      chudnovskyPhi41ClearedDense one_pos
        one_mem_strictPeriods_chudnovskyGamma0_41)).2
  intro i hi
  exact iteratedDeriv_cuspFunction_eq_zero_of_qExpansion_coeff_eq_zero
    chudnovskyPhi41ClearedDense i
      (coeff_qExpansion_chudnovskyPhi41ClearedDense_eq_zero i hi)

lemma analyticOrderAt_cuspFunction_denominator :
    analyticOrderAt
      (cuspFunction 1 (chudnovskyPhi41Denominator : ℍ → ℂ)) 0 = 1764 := by
  let f : ℂ → ℂ := cuspFunction 1
    (chudnovskyPhi41Denominator : ℍ → ℂ)
  have hf : AnalyticAt ℂ f 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero
      chudnovskyPhi41Denominator one_pos
        one_mem_strictPeriods_chudnovskyGamma0_41
  have hlower : (1764 : ℕ∞) ≤ analyticOrderAt f 0 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).2
    intro i hi
    exact iteratedDeriv_cuspFunction_eq_zero_of_qExpansion_coeff_eq_zero
      chudnovskyPhi41Denominator i
        (coeff_qExpansion_chudnovskyPhi41Denominator_eq_zero i hi)
  have hderiv : iteratedDeriv 1764 f 0 ≠ 0 :=
    iteratedDeriv_cuspFunction_ne_zero_of_qExpansion_coeff_ne_zero
      chudnovskyPhi41Denominator 1764 (by
        rw [coeff_qExpansion_chudnovskyPhi41Denominator_1764]
        exact one_ne_zero)
  cases horder : analyticOrderAt f 0 with
  | top =>
      have hzero := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).1
        (show (1765 : ℕ∞) ≤ analyticOrderAt f 0 by simp [horder]) 1764 (by norm_num)
      exact (hderiv hzero).elim
  | coe n =>
      have hnLower : 1764 ≤ n := by simpa [horder] using hlower
      have hnUpper : n < 1765 := by
        by_contra hn
        have hzero := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).1
          (show (1765 : ℕ∞) ≤ analyticOrderAt f 0 by
            simpa [horder] using (show 1765 ≤ n by omega)) 1764 (by norm_num)
        exact hderiv hzero
      have hn : n = 1764 := by omega
      simp [hn]

lemma tendsto_cuspFunction_clearedDense_div_denominator :
    Tendsto
      (fun q : ℂ ↦
        cuspFunction 1 (chudnovskyPhi41ClearedDense : ℍ → ℂ) q /
          cuspFunction 1 (chudnovskyPhi41Denominator : ℍ → ℂ) q)
      (𝓝[≠] 0) (𝓝 0) := by
  let n : ℂ → ℂ := cuspFunction 1
    (chudnovskyPhi41ClearedDense : ℍ → ℂ)
  let d : ℂ → ℂ := cuspFunction 1
    (chudnovskyPhi41Denominator : ℍ → ℂ)
  have hn : AnalyticAt ℂ n 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero
      chudnovskyPhi41ClearedDense one_pos
        one_mem_strictPeriods_chudnovskyGamma0_41
  have hd : AnalyticAt ℂ d 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero
      chudnovskyPhi41Denominator one_pos
        one_mem_strictPeriods_chudnovskyGamma0_41
  obtain ⟨N, hNa, hN⟩ :=
    (natCast_le_analyticOrderAt hn).1
      analyticOrderAt_cuspFunction_clearedDense_ge
  obtain ⟨D, hDa, hD0, hD⟩ :=
    hd.analyticOrderAt_eq_natCast.mp
      analyticOrderAt_cuspFunction_denominator
  have hDne : ∀ᶠ q in 𝓝 0, D q ≠ 0 :=
    (hDa.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hD0
  have hfactor :
      (fun q ↦ n q / d q) =ᶠ[𝓝[≠] 0] fun q ↦ q * (N q / D q) := by
    filter_upwards [hN.filter_mono nhdsWithin_le_nhds,
      hD.filter_mono nhdsWithin_le_nhds,
      hDne.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with q hNq hDq hDq0 hq0
    simp only [sub_zero, smul_eq_mul] at hNq hDq
    rw [hNq, hDq]
    field_simp [hq0, hDq0]
  apply Tendsto.congr' hfactor.symm
  have hquot : Tendsto (fun q ↦ N q / D q) (𝓝[≠] 0) (𝓝 (N 0 / D 0)) :=
    (hNa.continuousAt.div hDa.continuousAt hD0).continuousWithinAt
  simpa only [id_eq, zero_mul] using
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul hquot

lemma chudnovskyPhi41Dense_eq_cleared_div_denominator (z : ℍ) :
    chudnovskyPhi41Dense z =
      chudnovskyPhi41ClearedDense z / chudnovskyPhi41Denominator z := by
  rw [chudnovskyPhi41ClearedDense_apply,
    chudnovskyPhi41Denominator_apply]
  have h1 : chudnovskyDeltaAt1 z ≠ 0 := by
    rw [chudnovskyDeltaAt1_apply]
    exact ModularForm.discriminant_ne_zero z
  have h41 : chudnovskyDeltaAt41 z ≠ 0 := by
    rw [chudnovskyDeltaAt41_apply]
    exact ModularForm.discriminant_ne_zero _
  change phi41EvalDense (chudnovskyJ1 z) (chudnovskyJ41 z) = _
  field_simp [h1, h41]

lemma isZeroAtImInfty_chudnovskyPhi41Dense :
    IsZeroAtImInfty chudnovskyPhi41Dense := by
  rw [IsZeroAtImInfty, ZeroAtFilter]
  have hq : Tendsto (fun z : ℍ ↦ Function.Periodic.qParam 1 (z : ℂ))
      atImInfty (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨qParam_tendsto_atImInfty one_pos, ?_⟩
    filter_upwards with z
    simp [Function.Periodic.qParam]
  apply (tendsto_cuspFunction_clearedDense_div_denominator.comp hq).congr'
  filter_upwards with z
  change cuspFunction 1 (chudnovskyPhi41ClearedDense : ℍ → ℂ)
      (Function.Periodic.qParam 1 (z : ℂ)) /
        cuspFunction 1 (chudnovskyPhi41Denominator : ℍ → ℂ)
          (Function.Periodic.qParam 1 (z : ℂ)) = chudnovskyPhi41Dense z
  rw [SlashInvariantFormClass.eq_cuspFunction
      chudnovskyPhi41ClearedDense z
      one_mem_strictPeriods_chudnovskyGamma0_41 one_ne_zero,
    SlashInvariantFormClass.eq_cuspFunction
      chudnovskyPhi41Denominator z
      one_mem_strictPeriods_chudnovskyGamma0_41 one_ne_zero]
  exact (chudnovskyPhi41Dense_eq_cleared_div_denominator z).symm

lemma chudnovskyScale41_smul_scale41Inv (z : ℍ) :
    chudnovskyScale41 • (chudnovskyScale41Inv • z) = z := by
  rw [UpperHalfPlane.ext_iff, chudnovskyScale41_smul,
    chudnovskyScale41Inv_smul]
  norm_num
  ring

lemma chudnovskyScale41_smul_S (z : ℍ) :
    chudnovskyScale41 • (ModularGroup.S • z) =
      ModularGroup.S • (chudnovskyScale41Inv • z) := by
  rw [UpperHalfPlane.ext_iff, chudnovskyScale41_smul,
    UpperHalfPlane.modular_S_smul]
  simp only [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk,
    inv_neg]
  rw [chudnovskyScale41Inv_smul]
  field_simp [UpperHalfPlane.ne_zero z]
  norm_num

set_option maxRecDepth 100000 in
lemma chudnovskyPhi41Dense_slash_S_apply (z : ℍ) :
    (((chudnovskyPhi41Dense : ℍ → ℂ) ∣[(0 : ℤ)] ModularGroup.S) z) =
      chudnovskyPhi41Dense (chudnovskyScale41Inv • z) := by
  rw [ModularForm.SL_slash_apply]
  simp only [neg_zero, zpow_zero, mul_one]
  change phi41EvalDense
      (chudnovskyJ1 (ModularGroup.S • z))
      (chudnovskyJ41 (ModularGroup.S • z)) =
    phi41EvalDense
      (chudnovskyJ1 (chudnovskyScale41Inv • z))
      (chudnovskyJ41 (chudnovskyScale41Inv • z))
  rw [chudnovskyJ1_eq_levelOne, chudnovskyJ41_eq_levelOne,
    chudnovskyJ1_eq_levelOne, chudnovskyJ41_eq_levelOne]
  rw [chudnovskyJLevelOne_smul, chudnovskyScale41_smul_S,
    chudnovskyJLevelOne_smul, chudnovskyScale41_smul_scale41Inv]
  exact phi41EvalDense_comm _ _

lemma isZeroAtImInfty_chudnovskyPhi41Dense_scale41Inv :
    IsZeroAtImInfty
      (fun z ↦ chudnovskyPhi41Dense (chudnovskyScale41Inv • z)) := by
  have hzero := isZeroAtImInfty_chudnovskyPhi41Dense
  rw [IsZeroAtImInfty, ZeroAtFilter] at hzero ⊢
  exact hzero.comp
    (tendsto_smul_atImInfty (by simp [chudnovskyScale41Inv]))

lemma isZeroAtImInfty_chudnovskyPhi41Dense_slash_S :
    IsZeroAtImInfty
      ((chudnovskyPhi41Dense : ℍ → ℂ) ∣[(0 : ℤ)] ModularGroup.S) := by
  have heq :
      ((chudnovskyPhi41Dense : ℍ → ℂ) ∣[(0 : ℤ)] ModularGroup.S) =
        fun z ↦ chudnovskyPhi41Dense (chudnovskyScale41Inv • z) := by
    funext z
    exact chudnovskyPhi41Dense_slash_S_apply z
  rw [heq]
  exact isZeroAtImInfty_chudnovskyPhi41Dense_scale41Inv

noncomputable abbrev chudnovskySGL : GL (Fin 2) ℝ :=
  Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S

lemma chudnovskySGL_smul_infty :
    chudnovskySGL • (∞ : OnePoint ℝ) = (↑(0 : ℝ) : OnePoint ℝ) := by
  have h10 : chudnovskySGL 1 0 = (1 : ℝ) := by
    change (Int.castRingHom ℝ) (ModularGroup.S 1 0) = 1
    norm_num [ModularGroup.S]
  have h00 : chudnovskySGL 0 0 = (0 : ℝ) := by
    change (Int.castRingHom ℝ) (ModularGroup.S 0 0) = 0
    norm_num [ModularGroup.S]
  rw [OnePoint.smul_infty_eq_ite]
  rw [h10, h00]
  norm_num

lemma isZeroAt_zero_chudnovskyPhi41Dense :
    OnePoint.IsZeroAt (↑(0 : ℝ) : OnePoint ℝ) chudnovskyPhi41Dense 0 := by
  rw [OnePoint.isZeroAt_iff chudnovskySGL_smul_infty]
  change IsZeroAtImInfty
    ((chudnovskyPhi41Dense : ℍ → ℂ) ∣[(0 : ℤ)] ModularGroup.S)
  exact isZeroAtImInfty_chudnovskyPhi41Dense_slash_S

lemma isZeroAt_infty_chudnovskyPhi41Dense :
    OnePoint.IsZeroAt (∞ : OnePoint ℝ) chudnovskyPhi41Dense 0 :=
  OnePoint.isZeroAt_infty_iff.mpr isZeroAtImInfty_chudnovskyPhi41Dense

lemma isZeroAt_cusps_chudnovskyPhi41Dense {c : OnePoint ℝ}
    (hc : IsCusp c ChudnovskyGamma0_41) :
    c.IsZeroAt chudnovskyPhi41Dense 0 := by
  obtain ⟨g, hg, hcg⟩ := gamma0_41_cusp_representatives hc
  rcases hcg with hcg | hcg
  · rw [hcg, OnePoint.IsZeroAt.smul_iff]
    simpa [SlashInvariantForm.slash_action_eqn chudnovskyPhi41Dense g hg] using
      isZeroAt_infty_chudnovskyPhi41Dense
  · rw [hcg, OnePoint.IsZeroAt.smul_iff]
    simpa [SlashInvariantForm.slash_action_eqn chudnovskyPhi41Dense g hg] using
      isZeroAt_zero_chudnovskyPhi41Dense

set_option maxRecDepth 100000 in
lemma mdifferentiable_chudnovskyPhi41Dense : MDiff chudnovskyPhi41Dense := by
  change MDiff (∑ i ∈ Finset.range 43, ∑ j ∈ Finset.range 43,
    fun z ↦ (phi41Coeff i j : ℂ) *
      chudnovskyJ1 z ^ i * chudnovskyJ41 z ^ j)
  apply MDifferentiable.sum
  intro i hi
  apply MDifferentiable.sum
  intro j hj
  change MDiff (((fun _ : ℍ ↦ (phi41Coeff i j : ℂ)) *
    (chudnovskyJ1 : ℍ → ℂ) ^ i) * (chudnovskyJ41 : ℍ → ℂ) ^ j)
  exact (mdifferentiable_const.mul (mdifferentiable_chudnovskyJ1.pow i)).mul
    (mdifferentiable_chudnovskyJ41.pow j)

noncomputable def chudnovskyPhi41DenseModular :
    ModularForm ChudnovskyGamma0_41 0 where
  toSlashInvariantForm := chudnovskyPhi41Dense
  holo' := mdifferentiable_chudnovskyPhi41Dense
  bdd_at_cusps' hc g hg :=
    (isZeroAt_cusps_chudnovskyPhi41Dense hc g hg).isBoundedAtImInfty

lemma chudnovskyPhi41Dense_eq_zero :
    (chudnovskyPhi41Dense : ℍ → ℂ) = 0 := by
  obtain ⟨c, hc⟩ :=
    ModularForm.eq_const_of_weight_zero chudnovskyPhi41DenseModular
  have hc' : (chudnovskyPhi41Dense : ℍ → ℂ) = Function.const ℍ c := hc
  have hzero : IsZeroAtImInfty (Function.const ℍ c) := by
    rw [← hc']
    exact isZeroAtImInfty_chudnovskyPhi41Dense
  rw [IsZeroAtImInfty, ZeroAtFilter] at hzero
  have hc0 : c = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hzero
  rw [hc0] at hc'
  simpa using hc'

lemma phi41EvalDense_chudnovskyJ_eq_zero (z : ℍ) :
    phi41EvalDense (chudnovskyJ1 z) (chudnovskyJ41 z) = 0 := by
  exact congrFun chudnovskyPhi41Dense_eq_zero z

end Submission.Helpers
