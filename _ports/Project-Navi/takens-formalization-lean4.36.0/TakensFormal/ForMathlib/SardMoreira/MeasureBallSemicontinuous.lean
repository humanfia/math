/-
Copyright (c) 2025 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.LowerUpperTopology

/-!
# Semicontinuity of the measure of balls

The measure of `ball x r` is lower semicontinuous in `(x, r)`; consequences on compact sets.

## Provenance

Ported from SardMoreira (https://github.com/urkud/SardMoreira), commit
`14bc8a1eeaedb14f9ae95e125c95a5eb4f47f8c5`, file `SardMoreira/MeasureBallSemicontinuous.lean`.
Released under the Apache License 2.0; see the upstream history for all contributors.
Changed in 2026 for this project: adapted to Lean and Mathlib v4.34.1; a deprecated import is
replaced; `IsCompact.exists_isMinOn_measure_ball`, `IsCompact.exists_pos_forall_lt_measure_ball`
and `exists_pos_forall_lt_measure_ball` drop an unused `OpensMeasurableSpace` argument.
-/

-- The proofs follow the upstream source; Mathlib's proof-style linters are not applied to them.
set_option linter.style.setOption false
set_option linter.style.openClassical false
set_option linter.style.missingEnd false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.flexible false
set_option linter.style.multiGoal false
set_option linter.style.whitespace false
set_option linter.style.emptyLine false
set_option linter.style.show false
set_option linter.style.docString false

open MeasureTheory Topology Filter Set Metric
open scoped NNReal

theorem MeasureTheory.tendsto_measure_biUnion_lt {α : Type*} {m : MeasurableSpace α}
    {μ : Measure α} {ι : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [DenselyOrdered ι] [FirstCountableTopology ι] {s : ι → Set α} {a : ι}
    (hm : ∀ i j, i ≤ j → j < a → s i ⊆ s j) :
    Tendsto (μ ∘ s) (𝓝[<] a) (𝓝 (μ (⋃ i < a, s i))) := by
  have : (atTop : Filter (Iio a)).IsCountablyGenerated := by
    rw [← comap_coe_Iio_nhdsLT]
    infer_instance
  rw [← map_coe_Iio_atTop, tendsto_map'_iff]
  have hU : (⋃ i < a, s i) = ⋃ i : Iio a, s i := by
    ext x
    simp
  rw [hU]
  exact tendsto_measure_iUnion_atTop fun i j hle ↦ hm i j hle j.2

theorem continuousWithinAt_Iio_measure_ball {X : Type*} [PseudoMetricSpace X]
    {_ : MeasurableSpace X} {μ : Measure X} {x : X} {r : ℝ} :
    ContinuousWithinAt (μ <| ball x ·) (Iio r) r := by
  rw [ContinuousWithinAt, ← biUnion_lt_ball]
  exact tendsto_measure_biUnion_lt fun i j hle _ ↦ by gcongr

theorem continuousWithinAt_Iic_measure_ball {X : Type*} [PseudoMetricSpace X]
    {_ : MeasurableSpace X} {μ : Measure X} {x : X} {r : ℝ} :
    ContinuousWithinAt (μ <| ball x ·) (Iic r) r :=
  continuousWithinAt_Iio_iff_Iic.mp continuousWithinAt_Iio_measure_ball

theorem lowerSemicontinuous_measure_ball_toUpper_symm {X : Type*} [PseudoMetricSpace X]
    {_ : MeasurableSpace X} {μ : Measure X} :
    LowerSemicontinuous fun xr : X × WithUpper ℝ ↦ μ (ball xr.1 (WithUpper.toUpper.symm xr.2)) := (by
  rintro ⟨x, u⟩ m hm
  let r : ℝ := WithUpper.toUpper.symm u
  change m < μ (ball x r) at hm
  obtain ⟨r₁, hr₁, hmr₁⟩ : ∃ r₁ < r, m < μ (ball x r₁) :=
    (eventually_mem_nhdsWithin.and
      ((continuousWithinAt_Iio_measure_ball (μ := μ) (x := x) (r := r)).eventually_const_lt hm)).exists
  obtain ⟨r₂, h₁₂, h₂⟩ := exists_between hr₁
  have hu : WithUpper.toUpper r₂ < u := h₂
  have H : ∀ᶠ p : X × WithUpper ℝ in 𝓝 (x, u),
      p.1 ∈ ball x (r₂ - r₁) ∧ WithUpper.toUpper r₂ < p.2 :=
    prod_mem_nhds (ball_mem_nhds x (sub_pos.mpr h₁₂)) (eventually_gt_nhds hu)
  refine H.mono ?_
  rintro ⟨y, v⟩ ⟨hy, hv⟩
  change dist y x < r₂ - r₁ at hy
  change r₂ < WithUpper.toUpper.symm v at hv
  refine hmr₁.trans_le (measure_mono ?_)
  intro z hz
  change dist z x < r₁ at hz
  change dist z y < WithUpper.toUpper.symm v
  calc
    dist z y ≤ dist z x + dist x y := dist_triangle z x y
    _ < r₁ + (r₂ - r₁) := add_lt_add hz (by rw [dist_comm]; exact hy)
    _ = r₂ := add_sub_cancel _ _
    _ < WithUpper.toUpper.symm v := hv
  )

theorem lowerSemicontinuous_measure_ball {X : Type*} [PseudoMetricSpace X]
    {_ : MeasurableSpace X} {μ : Measure X} :
    LowerSemicontinuous fun xr : X × ℝ ↦ μ (ball xr.1 xr.2) :=
  lowerSemicontinuous_measure_ball_toUpper_symm.comp <|
    continuous_id.prodMap WithUpper.continuous_toUpper

@[fun_prop]
theorem Measurable.measure_ball {α X : Type*} {_ : MeasurableSpace α}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    {f : α → X} {g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ μ (ball (f a) (g a))) :=
  lowerSemicontinuous_measure_ball.measurable.comp (hf.prodMk hg)

theorem IsCompact.exists_isMinOn_measure_ball {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) {s : Set X}
    (hs : IsCompact s) (hne : s.Nonempty) (r : ℝ) : ∃ x ∈ s, IsMinOn (μ <| ball · r) s x :=
  ((lowerSemicontinuous_measure_ball.comp
    (continuous_id.prodMk continuous_const)).lowerSemicontinuousOn _).exists_isMinOn hne hs

theorem IsCompact.exists_pos_forall_lt_measure_ball {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure] {s : Set X}
    (hs : IsCompact s) {r : ℝ} (hr : 0 < r) : ∃ m > (0 : ℝ≥0), ∀ x ∈ s, m < μ (ball x r) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · use 1
    simp
  · rcases hs.exists_isMinOn_measure_ball μ hne r with ⟨x, hxs, hx⟩
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp (Metric.measure_ball_pos μ x hr) with ⟨m, hm₀, hmx⟩
    exact ⟨m, mod_cast hm₀, fun y hy ↦ hmx.trans_le <| hx hy⟩

theorem exists_pos_forall_lt_measure_ball {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure]
    {r : ℝ} (hr : 0 < r) : ∃ m > (0 : ℝ≥0), ∀ x, m < μ (ball x r) := by
  simpa using isCompact_univ.exists_pos_forall_lt_measure_ball μ hr
