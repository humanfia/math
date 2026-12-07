/-
Copyright (c) 2026 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/
-- Adapted from: lean-pool:SardMoreira.
-- LeanPool.SardMoreira, LeanPool/SardMoreira/MainTheorem.lean.

import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard.ProductMeasure

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard

open scoped unitInterval NNReal Topology ENNReal Pointwise
open _root_.MeasureTheory _root_.MeasureTheory.Measure MeasureTheory.Measure _root_.Metric
open scoped _root_.MeasureTheory
open scoped Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard.WithRPowDist Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard.MeasureTheory.Measure

local notation "dim" => Module.finrank ℝ

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k p : ℕ} {α : I}

namespace Moreira2001

open scoped Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard.Moreira2001.Chart

theorem hausdorffMeasure_image_null_of_isBigO {X : Type*} [MetricSpace X]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace X] [BorelSpace X]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E × F → X} {s : Set (E × F)} {n : ℕ} {cE : NNReal} (hk : k ≠ 0)
    (hn : dim E + dim F ≤ n)
    (hcE : ∀ x ∈ s, ∀ᶠ y in 𝓝 (x, x), y.1.2 = y.2.2 → dist (f y.1) (f y.2) ≤ cE * dist y.1 y.2)
    (h_isBigO : ∀ x ∈ s,
      (fun y ↦ dist (f (x.1, y)) (f x)) =O[𝓝 x.2] (fun y ↦ ‖y - x.2‖ ^ (k + α : ℝ)))
    (hs : μH[dim E].prod μH[dim F] s = 0) :
    μH[sardMoreiraBound n k α (dim E)] (f '' s) = 0 := by
  wlog H : ∃ cF : ℝ≥0, 0 < cF ∧ ∀ x ∈ s, ∀ᶠ y in 𝓝 x.2,
    dist (f (x.1, y)) (f x) ≤ cF * (dist y x.2) ^ (k + α : ℝ) generalizing s
  · set t : ℕ → Set (E × F) := fun N ↦
      {x ∈ s | ∀ᶠ y in 𝓝 x.2, dist (f (x.1, y)) (f x) ≤ (N + 1) * (dist y x.2) ^ (k + α : ℝ)}
    rw [← nonpos_iff_eq_zero]
    calc μH[sardMoreiraBound n k α (dim E)] (f '' s)
      _ ≤ μH[sardMoreiraBound n k α (dim E)] (f '' ⋃ N, t N) := by
        gcongr
        intro x hx
        rcases (h_isBigO x hx).exists_nonneg with ⟨C, hC₀, hC⟩
        rcases exists_nat_gt C with ⟨N, hN⟩
        refine Set.mem_iUnion_of_mem N ?_
        use hx
        rw [Asymptotics.IsBigOWith_def] at hC
        refine hC.mono fun y hy ↦ ?_
        rw [Real.norm_of_nonneg (by positivity)] at hy
        grw [hy, dist_eq_norm_sub, hN, Real.norm_of_nonneg (by positivity)]
        gcongr
        simp
      _ ≤ ∑' N, μH[sardMoreiraBound n k α (dim E)] (f '' t N) := by
        grw [Set.image_iUnion, measure_iUnion_le]
      _ = 0 := by
        rw [ENNReal.tsum_eq_zero]
        intro N
        apply this
        · exact fun x hx ↦ hcE x hx.1
        · exact fun x hx ↦ h_isBigO x hx.1
        · exact measure_mono_null (Set.sep_subset _ _) hs
        · exact ⟨N + 1, by positivity, fun x hx ↦ mod_cast hx.2⟩
  rcases H with ⟨cF, hcF₀, hcF⟩
  wlog hcE₀ : cE ≠ 0 generalizing cE
  · refine @this (cE + 1) (fun x hx ↦ ?_) (by positivity)
    grw [← le_self_add]
    exact hcE x hx
  simpa [hs] using Moreira2001.hausdorffMeasure_image_le_mul hk hn hcE₀ hcF₀.ne' hcE hcF

theorem hausdorffMeasure_image_null_of_isLittleO {X : Type*} [MetricSpace X]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace X] [BorelSpace X]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E × F → X} {s : Set (E × F)} {n : ℕ} {cE : NNReal} (hk : k ≠ 0) (hnp : dim E < n)
    (hn : dim E + dim F ≤ n)
    (hcE : ∀ x ∈ s, ∀ᶠ y in 𝓝 (x, x), y.1.2 = y.2.2 → dist (f y.1) (f y.2) ≤ cE * dist y.1 y.2)
    (h_isLittleO : ∀ x ∈ s, (fun y ↦ dist (f (x.1, y)) (f x)) =o[𝓝 x.2]
      (fun y ↦ ‖y - x.2‖ ^ (k + α : ℝ))) :
    μH[sardMoreiraBound n k α (dim E)] (f '' s) = 0 := by
  wlog H : ∃ N : ℕ, s ⊆ ball 0 N generalizing s
  · rw [← nonpos_iff_eq_zero]
    calc μH[sardMoreiraBound n k α (dim E)] (f '' s)
      _ = μH[sardMoreiraBound n k α (dim E)] (f '' ⋃ N : ℕ, s ∩ ball 0 N) := by
        rw [← Set.inter_iUnion, iUnion_ball_nat, Set.inter_univ]
      _ ≤ ∑' N : ℕ, μH[sardMoreiraBound n k α (dim E)] (f '' (s ∩ ball 0 N)) := by
        rw [Set.image_iUnion]
        apply measure_iUnion_le
      _ = 0 := by
        rw [ENNReal.tsum_eq_zero]
        intro N
        apply this
        · exact fun x hx ↦ hcE x hx.1
        · exact fun x hx ↦ h_isLittleO x hx.1
        · exact ⟨N, Set.inter_subset_right⟩
  rcases H with ⟨N, hN⟩
  wlog hcE₀ : cE ≠ 0 generalizing cE
  · refine @this (cE + 1) (fun x hx ↦ ?_) (by positivity)
    grw [← le_self_add]
    exact hcE x hx
  have Hbound : ∀ cF : ℝ≥0, cF ≠ 0 →
      μH[sardMoreiraBound n k α (dim E)] (f '' s) ≤
        boundCoeff E F n k α * cE ^ dim E * cF ^ ((n - dim E) / (k + α) : ℝ) *
          (μH[dim E].prod μH[dim F] s) := by
    intro cF hcF₀
    apply Moreira2001.hausdorffMeasure_image_le_mul hk hn hcE₀ hcF₀ hcE
    intro x hx
    simp (disch := positivity) only [Asymptotics.isLittleO_iff, ← dist_eq_norm_sub,
      Real.norm_of_nonneg] at h_isLittleO
    exact h_isLittleO x hx (by positivity)
  suffices
      Filter.Tendsto
        (fun cF : ℝ≥0 ↦ boundCoeff E F n k α * cE ^ dim E * cF ^ ((n - dim E) / (k + α) : ℝ) *
          (μH[dim E].prod μH[dim F] s))
        (𝓝[≠] 0) (𝓝 0) by
    rw [← nonpos_iff_eq_zero]
    exact ge_of_tendsto this <| eventually_mem_nhdsWithin.mono Hbound
  refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
  apply Continuous.tendsto'
  · have : (μH[dim E].prod μH[dim F]) s ≠ ⊤ := by
      grw [← lt_top_iff_ne_top, hN]
      exact measure_ball_lt_top
    have : boundCoeff E F n k α * cE ^ dim E ≠ ⊤ := by
      rw [boundCoeff]
      apply_rules [ENNReal.mul_ne_top, ENNReal.div_ne_top, ENNReal.inv_ne_top.mpr,
        ENNReal.rpow_ne_top_of_nonneg, mul_ne_zero, IsOpen.measure_ne_zero, isOpen_ball,
        ENNReal.pow_ne_top]
      · positivity
      · simp
      · simp
      · simp
      · simp
    fun_prop (disch := assumption)
  · suffices (0 : ℝ) < (n - dim E) / (k + α) by simp [this]
    refine div_pos (sub_pos_of_lt <| mod_cast hnp) ?_
    have := α.2.1; positivity

end Moreira2001

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard

end
