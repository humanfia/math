module

public import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionCounts
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Fourier/ProgressionCutoffLimits.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open _root_.Filter
open Filter Set
open scoped Topology

namespace Erdos197

@[expose]
noncomputable def realCutoff (cutoff position : ℝ) : ℝ :=
  max 0 (min 1 ((position - cutoff / 2) / (cutoff / 2)))

theorem continuous_realCutoff (cutoff : ℝ) : Continuous (realCutoff cutoff) := by
  unfold realCutoff
  fun_prop

theorem realCutoff_mem_Icc (cutoff position : ℝ) : realCutoff cutoff position ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem realCutoff_eq_zero {cutoff position : ℝ} (hcutoff : 0 < cutoff)
    (hposition : position ≤ cutoff / 2) : realCutoff cutoff position = 0 := by
  exact max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hposition) (by positivity)))

theorem realCutoff_eq_one {cutoff position : ℝ} (hcutoff : 0 < cutoff)
    (hposition : cutoff ≤ position) : realCutoff cutoff position = 1 := by
  have hratio : 1 ≤ (position - cutoff / 2) / (cutoff / 2) :=
    (le_div_iff₀ (by positivity)).2 (by linarith)
  simp [realCutoff, min_eq_left hratio]

theorem progressionCount_sub_mul_realCutoff_mem_Icc {scale upper cutoff : ℝ}
    (hscale : 0 < scale) (hcutoff : 0 < cutoff) (hupper : cutoff < upper)
    (first middle last : ℤ → ℝ)
    (hweight : ∀ weight ∈ ({first, middle, last} : Set (ℤ → ℝ)),
      ∀ entry, weight entry ∈ Icc 0 1)
    (hband : ∀ weight ∈ ({first, middle, last} : Set (ℤ → ℝ)),
      ∀ entry, weight entry ≠ 0 → (entry : ℝ) / scale ∈ Ioc 0 upper) :
    let trim := fun (weight : ℤ → ℝ) (entry : ℤ) ↦
      weight entry * realCutoff cutoff ((entry : ℝ) / scale)
    progressionCount scale first middle last -
      progressionCount scale (trim first) (trim middle) (trim last) ∈
      Icc 0 (3 * (cutoff + scale⁻¹) * (upper + scale⁻¹)) := by
  let trim := fun (weight : ℤ → ℝ) (entry : ℤ) ↦
    weight entry * realCutoff cutoff ((entry : ℝ) / scale)
  let sharp := fun (weight : ℤ → ℝ) (entry : ℤ) ↦
    if cutoff ≤ (entry : ℝ) / scale then weight entry else 0
  have htrimNonneg {weight : ℤ → ℝ} (hw : weight ∈ ({first, middle, last} : Set (ℤ → ℝ))) :
      0 ≤ trim weight := fun entry ↦
    mul_nonneg (hweight weight hw entry).1 (realCutoff_mem_Icc _ _).1
  have htrimLe {weight : ℤ → ℝ} (hw : weight ∈ ({first, middle, last} : Set (ℤ → ℝ))) :
      trim weight ≤ weight := fun entry ↦
    mul_le_of_le_one_right (hweight weight hw entry).1 (realCutoff_mem_Icc _ _).2
  have hsharpLe {weight : ℤ → ℝ} (hw : weight ∈ ({first, middle, last} : Set (ℤ → ℝ))) :
      sharp weight ≤ trim weight := by
    intro entry
    dsimp only [sharp, trim]
    split_ifs with hposition
    · simp [realCutoff_eq_one hcutoff hposition]
    · exact htrimNonneg hw entry
  have htrimBand : ∀ weight ∈ ({trim first, trim middle, trim last} : Set (ℤ → ℝ)),
      ∀ entry, weight entry ≠ 0 → (entry : ℝ) / scale ∈ Ioc 0 upper := by
    intro weight hw entry hne
    have htrimSupport {original : ℤ → ℝ}
        (ho : original ∈ ({first, middle, last} : Set (ℤ → ℝ)))
        (ht : trim original entry ≠ 0) : (entry : ℝ) / scale ∈ Ioc 0 upper :=
      hband original ho entry fun hzero ↦ ht (by simp [trim, hzero])
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    all_goals exact htrimSupport (by simp) hne
  have htrimCount := progressionCount_mono_of_support_div_mem_Ioc hscale
    (first := trim first) (middle := trim middle) (last := trim last)
    (by
      intro weight hw
      simp only [mem_insert_iff, mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      all_goals exact htrimNonneg (by simp))
    (htrimLe (by simp)) (htrimLe (by simp)) (htrimLe (by simp)) hband
  have hsharpCount := progressionCount_mono_of_support_div_mem_Ioc hscale
    (first := sharp first) (middle := sharp middle) (last := sharp last)
    (by
      intro weight hw entry
      simp only [mem_insert_iff, mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      all_goals
        dsimp only [sharp]
        split_ifs
        · exact (hweight _ (by simp) _).1
        · exact le_rfl)
    (hsharpLe (by simp)) (hsharpLe (by simp)) (hsharpLe (by simp)) htrimBand
  exact ⟨sub_nonneg.mpr htrimCount,
    (sub_le_sub_left hsharpCount _).trans
      (progressionCount_sub_truncated_le hscale hcutoff hupper first middle last hweight hband)⟩

theorem tendsto_progressionCount_of_mul_realCutoff {scale : ℕ → ℝ}
    (hscale : ∀ index, 0 < scale index) (hdiverge : Tendsto scale atTop atTop)
    {upper : ℝ} (first middle last : ℕ → ℤ → ℝ)
    (hweight : ∀ index, ∀ weight ∈ ({first index, middle index, last index} : Set (ℤ → ℝ)),
      ∀ entry, weight entry ∈ Icc 0 1)
    (hband : ∀ index, ∀ weight ∈ ({first index, middle index, last index} : Set (ℤ → ℝ)),
      ∀ entry, weight entry ≠ 0 → (entry : ℝ) / scale index ∈ Ioc 0 upper)
    {cutoff : ℕ → ℝ} (hcutoff : ∀ cut, cutoff cut ∈ Ioo 0 upper)
    (hcutoffZero : Tendsto cutoff atTop (𝓝 0)) {limits : ℕ → ℝ} {limit : ℝ}
    (hlimits : Tendsto limits atTop (𝓝 limit))
    (htruncated : ∀ cut,
      let trim := fun (weight : ℕ → ℤ → ℝ) index (entry : ℤ) ↦
        weight index entry * realCutoff (cutoff cut) ((entry : ℝ) / scale index)
      Tendsto (fun index ↦ progressionCount (scale index)
        (trim first index) (trim middle index) (trim last index)) atTop (𝓝 (limits cut))) :
    Tendsto (fun index ↦ progressionCount (scale index) (first index) (middle index) (last index))
      atTop (𝓝 limit) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hbudget : Tendsto (fun cut ↦ 3 * cutoff cut * upper) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hcutoffZero.const_mul 3).mul_const upper
  have hbudgetBound := hbudget.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))
  obtain ⟨cut, hcutBound, hlim⟩ := (hbudgetBound.and
    (Metric.tendsto_nhds.mp hlimits (ε / 3) (by positivity))).exists
  have hinv : Tendsto (fun index ↦ (scale index)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hdiverge
  have herror : Tendsto (fun index ↦ 3 * (cutoff cut + (scale index)⁻¹) *
      (upper + (scale index)⁻¹)) atTop (𝓝 (3 * cutoff cut * upper)) := by
    simpa only [add_zero] using
      ((hinv.const_add (cutoff cut)).const_mul 3).mul (hinv.const_add upper)
  filter_upwards [herror.eventually (gt_mem_nhds hcutBound),
    Metric.tendsto_nhds.mp (htruncated cut) (ε / 3) (by positivity)] with index herr happrox
  let trim := fun (weight : ℤ → ℝ) (entry : ℤ) ↦
    weight entry * realCutoff (cutoff cut) ((entry : ℝ) / scale index)
  let full := progressionCount (scale index) (first index) (middle index) (last index)
  let truncated := progressionCount (scale index) (trim (first index)) (trim (middle index))
    (trim (last index))
  change dist truncated (limits cut) < ε / 3 at happrox
  change dist full limit < ε
  have hdiff : dist full truncated < ε / 3 := by
    have hbound := progressionCount_sub_mul_realCutoff_mem_Icc (hscale index)
      (hcutoff cut).1 (hcutoff cut).2 (first index) (middle index) (last index)
      (hweight index) (hband index)
    change full - truncated ∈ Icc 0 _ at hbound
    rw [Real.dist_eq, abs_of_nonneg hbound.1]
    exact hbound.2.trans_lt herr
  linarith [dist_triangle full truncated limit, dist_triangle truncated (limits cut) limit]

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
