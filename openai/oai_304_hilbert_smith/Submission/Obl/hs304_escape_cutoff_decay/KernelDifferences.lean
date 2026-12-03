import Mathlib

/-!
# Differences of multiplicative convolution

The identities here separate qualitative uniform continuity of a convolution
kernel from the substantive no-loss estimate in Gleason regularization.
-/

namespace Submission.Obl.hs304_escape_cutoff_decay

open MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Multiplicative convolution of two real kernels against a left Haar measure. -/
noncomputable def kernelConvolution (μ : Measure G) (u v : G → ℝ) (y : G) : ℝ :=
  ∫ t, u t * v (t⁻¹ * y) ∂μ

/-- The `L¹` size of a left translate difference. -/
noncomputable def translateL1 (μ : Measure G) (u : G → ℝ) (g : G) : ℝ :=
  ∫ t, |u (g * t) - u t| ∂μ

lemma translated_kernel_integrable (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    {u v : G → ℝ} (hu : Continuous u) (hcu : HasCompactSupport u)
    (hv : Continuous v) (g y : G) :
    Integrable (fun t => u (g * t) * v (t⁻¹ * y)) μ := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (hu.comp (continuous_const_mul g)).mul
      (hv.comp (continuous_inv.mul_const y))
  · exact (hcu.comp_homeomorph (Homeomorph.mulLeft g)).mul_right

lemma translate_difference_integrable (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    {u : G → ℝ} (hu : Continuous u) (hcu : HasCompactSupport u) (g : G) :
    Integrable (fun t => u (g * t) - u t) μ := by
  exact ((hu.comp (continuous_const_mul g)).sub hu).integrable_of_hasCompactSupport
    ((hcu.comp_homeomorph (Homeomorph.mulLeft g)).sub hcu)

lemma difference_kernel_integrable (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    {u v : G → ℝ} (hu : Continuous u) (hcu : HasCompactSupport u)
    (hv : Continuous v) (g y : G) :
    Integrable (fun t => (u (g * t) - u t) * v (t⁻¹ * y)) μ := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact ((hu.comp (continuous_const_mul g)).sub hu).mul
      (hv.comp (continuous_inv.mul_const y))
  · exact ((hcu.comp_homeomorph (Homeomorph.mulLeft g)).sub hcu).mul_right

/-- Moving a translate from the output to the first kernel uses left Haar invariance. -/
lemma kernelConvolution_difference (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [IsMulLeftInvariant μ] {u v : G → ℝ}
    (hu : Continuous u) (hcu : HasCompactSupport u) (hv : Continuous v) (g y : G) :
    kernelConvolution μ u v (g * y) - kernelConvolution μ u v y =
      ∫ t, (u (g * t) - u t) * v (t⁻¹ * y) ∂μ := by
  have hshift : kernelConvolution μ u v (g * y) =
      ∫ t, u (g * t) * v (t⁻¹ * y) ∂μ := by
    symm
    simpa [kernelConvolution, mul_assoc] using
      integral_mul_left_eq_self (μ := μ)
        (fun t => u t * v (t⁻¹ * (g * y))) g
  rw [hshift, kernelConvolution,
    ← integral_sub (translated_kernel_integrable μ hu hcu hv g y)
      (by simpa using translated_kernel_integrable μ hu hcu hv 1 y)]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  ring

lemma translate_difference_support {u : G → ℝ} {A : Set G} {g : G} (hg : g ∈ A) :
    Function.support (fun t => u (g * t) - u t) ⊆
      (A⁻¹ * tsupport u) ∪ tsupport u := by
  intro t ht
  by_cases hut : u t = 0
  · apply Or.inl
    have hgt : u (g * t) ≠ 0 := by simpa [hut] using ht
    exact ⟨g⁻¹, Set.inv_mem_inv.mpr hg, g * t, subset_tsupport u hgt, by simp⟩
  · exact Or.inr (subset_tsupport u hut)

/-- An integral against a bounded multiplier is controlled by the `L¹` size of
its first factor. This form also allows a local bound on the factor's support. -/
lemma integral_mul_bound (μ : Measure G) {a b : G → ℝ} {C : ℝ}
    (ha : Integrable a μ) (hab : Integrable (fun t => a t * b t) μ)
    (hbound : ∀ t : G, a t ≠ 0 → |b t| ≤ C) :
    |∫ t, a t * b t ∂μ| ≤ C * ∫ t, |a t| ∂μ := by
  calc
    _ ≤ ∫ t, |a t * b t| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ t, C * |a t| ∂μ := by
      apply integral_mono hab.abs (ha.abs.const_mul C)
      intro t
      change |a t * b t| ≤ C * |a t|
      by_cases ht : a t = 0
      · simp [ht]
      · rw [abs_mul, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hbound t ht) (abs_nonneg _)
    _ = C * ∫ t, |a t| ∂μ := integral_const_mul _ _

lemma kernelConvolution_difference_bound (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [IsMulLeftInvariant μ] {u v : G → ℝ}
    (hu : Continuous u) (hcu : HasCompactSupport u) (hv : Continuous v)
    (hvbound : ∀ t : G, |v t| ≤ 1) (g y : G) :
    |kernelConvolution μ u v (g * y) - kernelConvolution μ u v y| ≤ translateL1 μ u g := by
  rw [kernelConvolution_difference μ hu hcu hv g y]
  simpa [translateL1] using integral_mul_bound μ
    (translate_difference_integrable μ hu hcu g)
    (difference_kernel_integrable μ hu hcu hv g y) (fun t _ => hvbound _)

/-- Integrating a uniform modulus on the support of the translated first kernel
preserves the `L¹` size of that difference. The modulus contains no escape-time
rate and the conclusion is valid independently of NSS. -/
lemma kernelConvolution_relative_difference (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [IsMulLeftInvariant μ] {u v : G → ℝ}
    (hu : Continuous u) (hcu : HasCompactSupport u) (hv : Continuous v)
    {S : Set G} {g h : G} {ε : ℝ}
    (hs : Function.support (fun t => u (g * t) - u t) ⊆ S)
    (hmod : ∀ t ∈ S, ∀ y : G, |v (t⁻¹ * (h * y)) - v (t⁻¹ * y)| ≤ ε)
    (y : G) :
    |(kernelConvolution μ u v (g * (h * y)) - kernelConvolution μ u v (h * y)) -
      (kernelConvolution μ u v (g * y) - kernelConvolution μ u v y)| ≤
      ε * translateL1 μ u g := by
  rw [kernelConvolution_difference μ hu hcu hv g (h * y),
    kernelConvolution_difference μ hu hcu hv g y,
    ← integral_sub (difference_kernel_integrable μ hu hcu hv g (h * y))
      (difference_kernel_integrable μ hu hcu hv g y)]
  have heq : (fun t => (u (g * t) - u t) * v (t⁻¹ * (h * y)) -
      (u (g * t) - u t) * v (t⁻¹ * y)) =
      (fun t => (u (g * t) - u t) * (v (t⁻¹ * (h * y)) - v (t⁻¹ * y))) := by
    funext t
    ring
  rw [heq]
  apply integral_mul_bound μ (translate_difference_integrable μ hu hcu g)
  · rw [← heq]
    exact (difference_kernel_integrable μ hu hcu hv g (h * y)).sub
      (difference_kernel_integrable μ hu hcu hv g y)
  · intro t ht
    exact hmod t (hs ht) y

lemma kernelConvolution_continuous [FirstCountableTopology G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {u v : G → ℝ}
    (hu : Continuous u) (hcu : HasCompactSupport u)
    (hv : Continuous v) (hcv : HasCompactSupport v) :
    Continuous (kernelConvolution μ u v) := by
  obtain ⟨B, hB⟩ := hv.norm.bddAbove_range_of_hasCompactSupport hcv.norm
  apply continuous_of_dominated (bound := fun t => B * ‖u t‖)
  · intro y
    have hi : Integrable (fun t => u t * v (t⁻¹ * y)) μ := by
      simpa using translated_kernel_integrable μ hu hcu hv 1 y
    exact hi.aestronglyMeasurable
  · intro y
    apply ae_of_all
    intro t
    calc
      ‖u t * v (t⁻¹ * y)‖ = ‖u t‖ * ‖v (t⁻¹ * y)‖ := norm_mul _ _
      _ ≤ ‖u t‖ * B := mul_le_mul_of_nonneg_left
        (hB (Set.mem_range_self _)) (norm_nonneg _)
      _ = B * ‖u t‖ := mul_comm _ _
  · exact (hu.integrable_of_hasCompactSupport (μ := μ) hcu).norm.const_mul B
  · apply ae_of_all
    intro t
    exact continuous_const.mul (hv.comp (continuous_const_mul t⁻¹))

lemma kernelConvolution_eq_zero_of_support_mul (μ : Measure G) {u v : G → ℝ}
    {L : Set G} (hL : ∀ a b : G, u a ≠ 0 → v b ≠ 0 → a * b ∈ L)
    {y : G} (hy : y ∉ L) : kernelConvolution μ u v y = 0 := by
  apply integral_eq_zero_of_ae
  apply ae_of_all
  intro t
  by_cases ht : u t = 0
  · simp [ht]
  have hv : v (t⁻¹ * y) = 0 := by
    by_contra h
    apply hy
    simpa using hL t (t⁻¹ * y) ht h
  simp [hv]

lemma kernelConvolution_hasCompactSupport (μ : Measure G) {u v : G → ℝ}
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v) :
    HasCompactSupport (kernelConvolution μ u v) := by
  apply HasCompactSupport.of_support_subset_isCompact (IsCompact.mul hcu hcv)
  intro y hy
  by_contra h
  apply hy
  apply kernelConvolution_eq_zero_of_support_mul μ (L := tsupport u * tsupport v)
    (fun a b ha hb => ⟨a, subset_tsupport u ha, b, subset_tsupport v hb, rfl⟩) h

end Submission.Obl.hs304_escape_cutoff_decay
