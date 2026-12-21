/-
Adapted from: here:root
Original proofs by session x0001.
-/
import Mathlib

open Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace Submission.Lib.K4PolynomialNorming

private theorem measurable_inverse_kernel_total {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (κ : Kernel X Y) [IsFiniteKernel κ] :
    Measurable (fun x => ENNReal.ofReal (((κ x) univ).toReal)⁻¹) := by
  have hm := κ.measurable_coe MeasurableSet.univ
  fun_prop

/-- Normalize each nonzero row of a finite kernel, leaving zero rows zero. -/
noncomputable def normalizedFiniteKernel {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (κ : Kernel X Y) [IsFiniteKernel κ] : Kernel X Y :=
  κ.withDensity (fun x _ => ENNReal.ofReal (((κ x) univ).toReal)⁻¹)

private theorem inverse_kernel_total_eq {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (κ : Kernel X Y) [IsFiniteKernel κ]
    (x : X) (hx : κ x univ ≠ 0) :
    ENNReal.ofReal (((κ x) univ).toReal)⁻¹ = (κ x univ)⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hx (measure_ne_top _ _)),
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem normalizedFiniteKernel_apply_of_nonzero {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (κ : Kernel X Y) [IsFiniteKernel κ]
    (x : X) (hx : κ x univ ≠ 0) :
    normalizedFiniteKernel κ x = (κ x univ)⁻¹ • κ x := by
  have hf : Measurable (Function.uncurry
      (fun x (_ : Y) => ENNReal.ofReal (((κ x) univ).toReal)⁻¹)) :=
    (measurable_inverse_kernel_total κ).comp measurable_fst
  rw [normalizedFiniteKernel, Kernel.withDensity_apply _ hf,
    withDensity_const, inverse_kernel_total_eq κ x hx]

theorem normalizedFiniteKernel_apply_zero {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (κ : Kernel X Y) [IsFiniteKernel κ]
    (x : X) (hx : κ x univ = 0) : normalizedFiniteKernel κ x = 0 := by
  have hf : Measurable (Function.uncurry
      (fun x (_ : Y) => ENNReal.ofReal (((κ x) univ).toReal)⁻¹)) :=
    (measurable_inverse_kernel_total κ).comp measurable_fst
  rw [normalizedFiniteKernel, Kernel.withDensity_apply _ hf,
    withDensity_const, hx]
  simp

theorem normalizedFiniteKernel_isFinite {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (κ : Kernel X Y) [IsFiniteKernel κ] :
    IsFiniteKernel (normalizedFiniteKernel κ) := by
  refine ⟨⟨1, by simp, fun x => ?_⟩⟩
  by_cases hx : κ x univ = 0
  · simp [normalizedFiniteKernel_apply_zero κ x hx]
  · rw [normalizedFiniteKernel_apply_of_nonzero κ x hx, Measure.smul_apply,
      smul_eq_mul, ENNReal.inv_mul_cancel hx (measure_ne_top _ _)]

theorem normalizedFiniteKernel_apply {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (κ : Kernel X Y) [IsFiniteKernel κ]
    (hpos : ∀ x, κ x univ ≠ 0) (x : X) :
    normalizedFiniteKernel κ x = (κ x univ)⁻¹ • κ x :=
  normalizedFiniteKernel_apply_of_nonzero κ x (hpos x)

theorem normalizedFiniteKernel_isMarkov {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (κ : Kernel X Y) [IsFiniteKernel κ]
    (hpos : ∀ x, κ x univ ≠ 0) : IsMarkovKernel (normalizedFiniteKernel κ) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [normalizedFiniteKernel_apply κ hpos x, Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel (hpos x) (measure_ne_top _ _)]

theorem normalizedFiniteKernel_le {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (κ : Kernel X Y) [IsFiniteKernel κ]
    (hpos : ∀ x, κ x univ ≠ 0) (ν : Measure Y) (c B : ENNReal)
    (hfloor : ∀ x, c ≤ κ x univ) (hcap : ∀ x, κ x ≤ B • ν) :
    ∀ x, normalizedFiniteKernel κ x ≤ (c⁻¹ * B) • ν := by
  intro x
  apply Measure.le_iff.mpr
  intro E _
  rw [normalizedFiniteKernel_apply κ hpos x, Measure.smul_apply,
    Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  have hi : (κ x univ)⁻¹ ≤ c⁻¹ := ENNReal.inv_le_inv.mpr (hfloor x)
  have hc : κ x E ≤ B * ν E := hcap x E
  calc
    _ ≤ c⁻¹ * (B * ν E) := mul_le_mul hi hc bot_le bot_le
    _ = _ := (mul_assoc _ _ _).symm

/-- Moving total kernel mass to the label prior recovers exactly the
same original joint law. -/
theorem normalizedFiniteKernel_reweight {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) [SFinite μ]
    (κ : Kernel X Y) [IsFiniteKernel κ] (hpos : ∀ x, κ x univ ≠ 0) :
    (μ.withDensity (fun x => κ x univ)) ⊗ₘ normalizedFiniteKernel κ = μ ⊗ₘ κ := by
  let f : X → Y → ENNReal := fun x _ => ENNReal.ofReal (((κ x) univ).toReal)⁻¹
  have hf : Measurable (Function.uncurry f) :=
    (measurable_inverse_kernel_total κ).comp measurable_fst
  letI : IsSFiniteKernel (κ.withDensity f) :=
    Kernel.IsSFiniteKernel.withDensity κ (fun _ _ => ENNReal.ofReal_ne_top)
  change (μ.withDensity (fun x => κ x univ)) ⊗ₘ κ.withDensity f = _
  rw [Measure.withDensity_compProd_withDensity (κ.measurable_coe MeasurableSet.univ) hf]
  have heq : (fun z : X × Y => κ z.1 univ * f z.1 z.2) = fun _ => 1 := by
    funext z
    dsimp [f]
    rw [inverse_kernel_total_eq κ z.1 (hpos z.1),
      ENNReal.mul_inv_cancel (hpos z.1) (measure_ne_top _ _)]
  rw [heq]
  simp

/-- The first marginal weights each label by its total retained duration,
including labels with zero duration. -/
theorem compProd_fst_eq_withDensity_total {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) [SFinite μ]
    (κ : Kernel X Y) [IsSFiniteKernel κ] :
    (μ ⊗ₘ κ).fst = μ.withDensity (fun x => κ x univ) := by
  ext E hE
  rw [Measure.fst_apply hE, withDensity_apply _ hE]
  rw [← Set.prod_univ]
  exact Measure.compProd_apply_prod hE MeasurableSet.univ

/-- Reweighting recovers the original joint law even when some labels
have zero retained duration. -/
theorem normalizedFiniteKernel_reweight_all {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) [SFinite μ]
    (κ : Kernel X Y) [IsFiniteKernel κ] :
    (μ.withDensity (fun x => κ x univ)) ⊗ₘ normalizedFiniteKernel κ = μ ⊗ₘ κ := by
  letI := normalizedFiniteKernel_isFinite κ
  ext E hE
  rw [Measure.compProd_apply hE, Measure.compProd_apply hE,
    lintegral_withDensity_eq_lintegral_mul μ (κ.measurable_coe MeasurableSet.univ)
      (Kernel.measurable_kernel_prodMk_left hE)]
  apply lintegral_congr
  intro x
  change κ x univ * normalizedFiniteKernel κ x (Prod.mk x ⁻¹' E) = _
  by_cases hx : κ x univ = 0
  · have hk : κ x = 0 := Measure.measure_univ_eq_zero.mp hx
    simp [hx, hk]
  · rw [normalizedFiniteKernel_apply_of_nonzero κ x hx, Measure.smul_apply,
      smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hx (measure_ne_top _ _), one_mul]

/-- Refresh the time or mark while retaining the label. The underlying
joint prior is `μ ⊗ κ`, not the unweighted product of its marginals. -/
noncomputable def labelRefreshKernel {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (κ : Kernel X Y) [IsFiniteKernel κ] :
    Kernel (X × Y) (X × Y) :=
  (Kernel.id ×ₖ normalizedFiniteKernel κ).comap Prod.fst measurable_fst

theorem labelRefreshKernel_isMarkov {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (κ : Kernel X Y) [IsFiniteKernel κ]
    (hpos : ∀ x, κ x univ ≠ 0) : IsMarkovKernel (labelRefreshKernel κ) := by
  letI := normalizedFiniteKernel_isMarkov κ hpos
  unfold labelRefreshKernel
  infer_instance

theorem labelRefreshKernel_stationary {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) [SFinite μ]
    (κ : Kernel X Y) [IsFiniteKernel κ] (hpos : ∀ x, κ x univ ≠ 0) :
    labelRefreshKernel κ ∘ₘ (μ ⊗ₘ κ) = μ ⊗ₘ κ := by
  letI := normalizedFiniteKernel_isMarkov κ hpos
  have hweight := normalizedFiniteKernel_reweight μ κ hpos
  have hfst : (μ ⊗ₘ κ).fst = μ.withDensity (fun x => κ x univ) := by
    rw [← hweight, Measure.fst_compProd]
  unfold labelRefreshKernel
  rw [← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map]
  change (Kernel.id ×ₖ normalizedFiniteKernel κ) ∘ₘ (μ ⊗ₘ κ).fst = _
  rw [hfst, ← Measure.compProd_eq_comp_prod]
  exact hweight

theorem labelRefreshKernel_map_snd {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (κ : Kernel X Y) [IsFiniteKernel κ]
    (hpos : ∀ x, κ x univ ≠ 0) (z : X × Y) :
    (labelRefreshKernel κ z).map Prod.snd = normalizedFiniteKernel κ z.1 := by
  letI := normalizedFiniteKernel_isMarkov κ hpos
  rw [labelRefreshKernel, Kernel.comap_apply, Kernel.prod_apply, Kernel.id_apply,
    Measure.map_snd_prod]
  simp

/-- A retained-duration floor gives a conditional density bound for signed
time measured from the currently refreshed start time. -/
theorem labelRefreshKernel_relative_time_le {X : Type*} [MeasurableSpace X]
    (κ : Kernel X ℝ) [IsFiniteKernel κ] (hpos : ∀ x, κ x univ ≠ 0)
    (c B : ENNReal) (hfloor : ∀ x, c ≤ κ x univ) (hcap : ∀ x, κ x ≤ B • volume)
    (z : X × ℝ) :
    (labelRefreshKernel κ z).map (fun w => w.2 - z.2) ≤ (c⁻¹ * B) • volume := by
  have heq : (labelRefreshKernel κ z).map (fun w => w.2 - z.2) =
      ((labelRefreshKernel κ z).map Prod.snd).map (fun t => t - z.2) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [heq, labelRefreshKernel_map_snd κ hpos z]
  apply Measure.le_iff.mpr
  intro E hE
  rw [Measure.map_apply (by fun_prop) hE, Measure.smul_apply, smul_eq_mul]
  have hc := normalizedFiniteKernel_le κ hpos volume c B hfloor hcap z.1
    ((fun t => t - z.2) ⁻¹' E)
  rw [Measure.smul_apply, smul_eq_mul] at hc
  have hv : volume ((fun t : ℝ => t - z.2) ⁻¹' E) = volume E := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right volume (-z.2)).measure_preimage hE.nullMeasurableSet
  simpa only [hv] using hc

theorem normalizedFiniteKernel_le_at {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (κ : Kernel X Y) [IsFiniteKernel κ]
    (ν : Measure Y) (c B : ENNReal) (x : X) (hx : κ x univ ≠ 0)
    (hfloor : c ≤ κ x univ) (hcap : κ x ≤ B • ν) :
    normalizedFiniteKernel κ x ≤ (c⁻¹ * B) • ν := by
  apply Measure.le_iff.mpr
  intro E _
  rw [normalizedFiniteKernel_apply_of_nonzero κ x hx, Measure.smul_apply,
    Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  have hi : (κ x univ)⁻¹ ≤ c⁻¹ := ENNReal.inv_le_inv.mpr hfloor
  have hc : κ x E ≤ B * ν E := hcap E
  calc
    _ ≤ c⁻¹ * (B * ν E) := mul_le_mul hi hc bot_le bot_le
    _ = _ := (mul_assoc _ _ _).symm

end Submission.Lib.K4PolynomialNorming

