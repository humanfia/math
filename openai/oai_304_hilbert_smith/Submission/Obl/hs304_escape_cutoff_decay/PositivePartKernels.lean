import Submission.Obl.hs304_escape_cutoff_decay.KernelDifferences

/-!
# No-loss comparison from a positive-part convolution equation

The variational construction aims to give `u = (F-c)_+ / η`, with `F = u*v`.
This file proves the resulting reverse comparison of translation moduli. The
variational existence and Euler equation are separate mathematical inputs.
-/

namespace Submission.Obl.hs304_escape_cutoff_decay

open MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Pointwise

lemma positive_part_difference_le {a b c η : ℝ} (hη : 0 < η) :
    |max 0 (a - c) / η - max 0 (b - c) / η| ≤ |a - b| / η := by
  rw [← sub_div, abs_div, abs_of_pos hη]
  apply div_le_div_of_nonneg_right _ hη.le
  calc
    |max 0 (a - c) - max 0 (b - c)| = |max (a - c) 0 - max (b - c) 0| := by
      rw [max_comm 0 (a - c), max_comm 0 (b - c)]
    _ ≤ |(a - c) - (b - c)| := abs_max_sub_max_le_abs _ _ _
    _ = |a - b| := by congr 1; ring

/-- A global positive-part equation gives the exact reverse modulus comparison
needed by kernel selection. No NSS or escape-rate input enters this implication. -/
theorem no_loss_of_positive_part_equation
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {u F : G → ℝ}
    (hu : HasCompactSupport u) (hF : Continuous F) (hcF : HasCompactSupport F)
    {η c : ℝ} (hη : 0 < η)
    (heq : ∀ t : G, u t = max 0 (F t - c) / η)
    (A : Set G) (hA : IsCompact A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g ∈ A, ∃ y : G,
      translateL1 μ u g ≤ C * |F (g * y) - F y| := by
  let T : Set G := (A⁻¹ * tsupport u) ∪ tsupport u
  have hT : IsCompact T := (hA.inv.mul hu).union hu
  refine ⟨max 1 (μ.real T / η), le_max_left _ _, ?_⟩
  intro g hg
  have hd : Continuous (fun y : G => |F (g * y) - F y|) :=
    ((hF.comp (continuous_const_mul g)).sub hF).abs
  have hcd : HasCompactSupport (fun y : G => |F (g * y) - F y|) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply, Function.comp_apply, Homeomorph.coe_mulLeft] using
      ((hcF.comp_homeomorph (Homeomorph.mulLeft g)).sub hcF).norm
  obtain ⟨y, hy⟩ := hd.exists_forall_ge_of_hasCompactSupport hcd
  refine ⟨y, ?_⟩
  have hzero : ∀ t : G, t ∉ T → |u (g * t) - u t| = 0 := by
    intro t ht
    have hz : u (g * t) - u t = 0 := by
      by_contra h
      exact ht (translate_difference_support hg h)
    simp [hz]
  have hb : ∀ t ∈ T, ‖|u (g * t) - u t|‖ ≤ |F (g * y) - F y| / η := by
    intro t ht
    rw [Real.norm_eq_abs, abs_abs, heq (g * t), heq t]
    exact (positive_part_difference_le hη).trans
      (div_le_div_of_nonneg_right (hy t) hη.le)
  calc
    translateL1 μ u g = ∫ t in T, |u (g * t) - u t| ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ ≤ ‖∫ t in T, |u (g * t) - u t| ∂μ‖ := by
      simpa only [Real.norm_eq_abs] using le_abs_self (∫ t in T, |u (g * t) - u t| ∂μ)
    _ ≤ (|F (g * y) - F y| / η) * μ.real T :=
      norm_setIntegral_le_of_norm_le_const hT.measure_lt_top hb
    _ = (μ.real T / η) * |F (g * y) - F y| := by ring
    _ ≤ max 1 (μ.real T / η) * |F (g * y) - F y| :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

/-- A positive, compactly supported solution of the nonlinear convolution
equation supplies the full kernel-selection data. -/
theorem kernel_data_of_positive_part_equation
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] (K : Set G) (u v : G → ℝ)
    (hu : Continuous u) (hcu : HasCompactSupport u)
    (hv : Continuous v) (hcv : HasCompactSupport v)
    (hvbound : ∀ z : G, |v z| ≤ 1)
    (hprod : ∀ a b : G, u a ≠ 0 → v b ≠ 0 → a * b ∈ K)
    {η c : ℝ} (hη : 0 < η) (hc : 0 < c)
    (heq : ∀ t : G, u t = max 0 (kernelConvolution μ u v t - c) / η)
    (hu1 : 0 < u 1) :
    ∃ (u v F I : G → ℝ) (A : Set G) (C : ℝ),
      (∀ z : G, F z = ∫ t, u t * v (t⁻¹ * z) ∂μ) ∧
      (∀ g : G, I g = ∫ t, |u (g * t) - u t| ∂μ) ∧
      Continuous u ∧ HasCompactSupport u ∧ Continuous v ∧ HasCompactSupport v ∧
      (∀ z : G, |v z| ≤ 1) ∧
      (∀ a b : G, u a ≠ 0 → v b ≠ 0 → a * b ∈ K) ∧
      IsCompact A ∧ A ∈ nhds (1 : G) ∧ 1 ≤ C ∧ 0 < F 1 ∧
      (∀ g : G, g ∈ A → ∃ y : G, I g ≤ C * |F (g * y) - F y|) := by
  obtain ⟨A, hAc, hAn⟩ := exists_compact_mem_nhds (1 : G)
  have hFc := kernelConvolution_continuous μ hu hcu hv hcv
  have hFcomp := kernelConvolution_hasCompactSupport μ hcu hcv
  obtain ⟨C, hC, hno⟩ :=
    no_loss_of_positive_part_equation μ hcu hFc hFcomp hη heq A hAc
  have hF1 : 0 < kernelConvolution μ u v 1 := by
    have hh : c < kernelConvolution μ u v 1 := by
      by_contra hn
      have hz : max 0 (kernelConvolution μ u v 1 - c) = 0 :=
        max_eq_left (sub_nonpos.mpr (le_of_not_gt hn))
      have hu0 : u 1 = 0 := by rw [heq 1, hz, zero_div]
      linarith
    exact hc.trans hh
  exact ⟨u, v, kernelConvolution μ u v, translateL1 μ u, A, C,
    fun _ => rfl, fun _ => rfl, hu, hcu, hv, hcv, hvbound, hprod,
    hAc, hAn, hC, hF1, hno⟩

end Submission.Obl.hs304_escape_cutoff_decay
