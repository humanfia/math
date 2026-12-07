import Submission.Obl.k4_scalar_noisy_block_packets.DirectAngular

namespace Submission.Obl.k4_scalar_noisy_block_packets

open MeasureTheory Set Filter
open scoped ENNReal

/-- The noise is exactly normalized uniform volume on its five-coordinate box. -/
theorem Noise_eq_volume {σ : ℝ} (hσ : 0 < σ) :
    Noise σ = ENNReal.ofReal (σ⁻¹ ^ 5) •
      volume.restrict (Icc (0 : Fin 5 → ℝ) (fun _ => σ)) := by
  let μ : Measure ℝ := ENNReal.ofReal (σ⁻¹) • volume.restrict (Icc (0 : ℝ) σ)
  let : IsFiniteMeasure μ := ⟨by
    simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Icc, sub_zero]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  have hpi : Measure.pi (fun _ : Fin 5 => μ) =
      ENNReal.ofReal (σ⁻¹ ^ 5) • Measure.pi (fun _ : Fin 5 => volume.restrict (Icc (0 : ℝ) σ)) := by
    apply Measure.pi_eq
    intro S hS
    rw [Measure.smul_apply, Measure.pi_pi]
    simp only [μ, Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by positivity)]
  change Measure.pi (fun _ : Fin 5 => μ) = _
  rw [hpi, ← Measure.restrict_pi_pi]
  congr 2
  ext u
  constructor
  · intro hu
    exact ⟨fun i => (hu i (mem_univ _)).1, fun i => (hu i (mem_univ _)).2⟩
  · intro hu i _
    exact ⟨hu.1 i, hu.2 i⟩

theorem Noise_probability {σ : ℝ} (hσ : 0 < σ) : IsProbabilityMeasure (Noise σ) := by
  constructor
  rw [Noise_eq_volume hσ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    Real.volume_Icc_pi]
  simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← ENNReal.ofReal_pow hσ.le, ← ENNReal.ofReal_mul (by positivity)]
  rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 5 hσ.ne')]
  exact ENNReal.ofReal_one

theorem Noise_ae_mem {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ u ∂Noise σ, ∀ e, 0 ≤ u e ∧ u e ≤ σ := by
  rw [Noise_eq_volume hσ]
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  exact fun e => ⟨hu.1 e, hu.2 e⟩

theorem MarkedPrior_probability {σ : ℝ} (hσ : 0 < σ) (H : ℕ)
    (b₀ : Fin H → Fin 5 → ℝ) (w : Fin H → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) :
    IsProbabilityMeasure (MarkedPrior σ H b₀ w) := by
  let : IsProbabilityMeasure (Noise σ) := Noise_probability hσ
  constructor
  have hm (j : Fin H) : Measure.map (fun u : Fin 5 → ℝ => ((j : ℕ), b₀ j + u))
      (Noise σ) univ = 1 := by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp
  simp only [MarkedPrior, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    hm, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hw j), hw1, ENNReal.ofReal_one]

theorem measurableSet_MarkedEvent (H J : ℕ) (mark : Fin H → Fin J → Bool) :
    MeasurableSet (MarkedEvent H J mark) := by
  simp only [MarkedEvent, ofPred_exists, ofPred_and]
  apply MeasurableSet.iUnion
  intro j
  apply MeasurableSet.inter
  · exact measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const
  · apply MeasurableSet.iUnion
    intro z
    exact (MeasurableSet.const _).inter (measurable_snd measurableSet_Ico)

theorem MarkedEvent_subset (H J : ℕ) (hJ : 1 ≤ J)
    (mark : Fin H → Fin J → Bool) :
    MarkedEvent H J mark ⊆ univ ×ˢ Icc (0 : ℝ) 1 := by
  rintro p ⟨j, hj, z, hz, ht⟩
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  refine ⟨mem_univ _, (div_nonneg (by positivity) hJpos.le).trans ht.1,
    ht.2.le.trans ?_⟩
  rw [div_le_one hJpos]
  exact_mod_cast z.isLt

theorem MarkedPrior_ae_bound {σ K : ℝ} (hσ : 0 < σ) (H : ℕ)
    (b₀ : Fin H → Fin 5 → ℝ) (w : Fin H → ℝ)
    (hb : ∀ j e, |b₀ j e| ≤ K) :
    ∀ᵐ l ∂MarkedPrior σ H b₀ w, ∀ e, |l.2 e| ≤ K + σ := by
  rw [MarkedPrior]
  apply ae_finsetSum_measure_iff.2
  intro j _
  apply Measure.ae_smul_measure
  apply (ae_map_iff (by fun_prop) (by
    simp_rw [ofPred_forall]
    exact MeasurableSet.iInter fun e => measurableSet_le
      ((measurable_pi_apply e).comp measurable_snd).abs measurable_const)).2
  filter_upwards [Noise_ae_mem hσ] with u hu e
  calc
    |(b₀ j + u) e| = |b₀ j e + u e| := rfl
    _ ≤ |b₀ j e| + |u e| := abs_add_le _ _
    _ ≤ K + σ := add_le_add (hb j e) (by simpa [abs_of_nonneg (hu e).1] using (hu e).2)

/-- Translation of the coefficient noise preserves its constant box density. -/
theorem map_Noise_eq {σ : ℝ} (hσ : 0 < σ) (b : Fin 5 → ℝ) :
    Measure.map (fun u => b + u) (Noise σ) = ENNReal.ofReal (σ⁻¹ ^ 5) •
      volume.restrict (Icc b (b + fun _ => σ)) := by
  have hpre : (fun u : Fin 5 → ℝ => b + u) ⁻¹' Icc b (b + fun _ => σ) =
      Icc (0 : Fin 5 → ℝ) (fun _ => σ) := by
    ext u
    simp only [mem_preimage, mem_Icc, Pi.le_def, Pi.zero_apply,
      le_add_iff_nonneg_right, add_le_add_iff_left]
  rw [Noise_eq_volume hσ, Measure.map_smul _ (by fun_prop)]
  congr 1
  rw [← hpre, ← Measure.restrict_map (by fun_prop) measurableSet_Icc,
    map_add_left_eq_self]

/-- The rounded tagged prior is a finite sum of constant densities on translated boxes. -/
theorem MarkedPrior_eq_boxes {σ : ℝ} (hσ : 0 < σ) (H : ℕ)
    (b₀ : Fin H → Fin 5 → ℝ) (w : Fin H → ℝ) (hw : ∀ j, 0 ≤ w j) :
    MarkedPrior σ H b₀ w = ∑ j, ENNReal.ofReal (w j * σ⁻¹ ^ 5) •
      Measure.map (fun b : Fin 5 → ℝ => ((j : ℕ), b))
        (volume.restrict (Icc (b₀ j) (b₀ j + fun _ => σ))) := by
  unfold MarkedPrior
  apply Finset.sum_congr rfl
  intro j _
  rw [ENNReal.ofReal_mul (hw j), mul_smul]
  congr 1
  rw [← Measure.map_smul _ (by fun_prop : Measurable
      (fun b : Fin 5 → ℝ => ((j : ℕ), b))).aemeasurable,
    ← map_Noise_eq hσ, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

end Submission.Obl.k4_scalar_noisy_block_packets
