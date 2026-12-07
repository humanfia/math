import Mathlib

open Set Function Filter MeasureTheory MeasureTheory.Measure Topology
open scoped Pointwise

namespace Submission.Obl.hs304_groupnorm_mixed_cutoff

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- The multiplicative self-convolution, with respect to a left Haar measure. -/
noncomputable def selfConv (μ : Measure G) (h : G → ℝ) (z : G) : ℝ :=
  ∫ u, h u * h (u⁻¹ * z) ∂μ

lemma integrable_conv_kernel {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    {h : G → ℝ} (hh : Continuous h) (hs : HasCompactSupport h) (a z : G) :
    Integrable (fun u => h (a * u) * h (u⁻¹ * z)) μ := by
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  exact (hs.comp_homeomorph (Homeomorph.mulLeft a)).mul_right

lemma selfConv_mul_left {μ : Measure G} [IsMulLeftInvariant μ]
    (h : G → ℝ) (a z : G) :
    selfConv μ h (a * z) = ∫ u, h (a * u) * h (u⁻¹ * z) ∂μ := by
  unfold selfConv
  rw [← integral_mul_left_eq_self (fun u => h u * h (u⁻¹ * (a * z))) a]
  apply integral_congr_ae
  filter_upwards with u
  congr 2
  group

lemma continuous_selfConv {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    {h : G → ℝ} (hh : Continuous h) (hs : HasCompactSupport h) :
    Continuous (selfConv μ h) := by
  rw [← continuousOn_univ]
  apply continuousOn_integral_of_compact_support hs.isCompact
  · exact (show Continuous (fun p : G × G => h p.2 * h (p.2⁻¹ * p.1)) by
      fun_prop).continuousOn
  · intro p x hp hx
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

lemma support_selfConv_subset {μ : Measure G} {h : G → ℝ} {S : Set G}
    (hs : support h ⊆ S) : support (selfConv μ h) ⊆ S * S := by
  intro z hz
  by_contra hn
  apply hz
  apply integral_eq_zero_of_ae
  filter_upwards with u
  by_cases hu : h u = 0
  · simp [hu]
  · have hv : h (u⁻¹ * z) = 0 := by
      by_contra hv
      apply hn
      exact ⟨u, hs hu, u⁻¹ * z, hs hv, by group⟩
    simp [hv]

lemma hasCompactSupport_selfConv [T2Space G] {μ : Measure G} {h : G → ℝ}
    (hs : HasCompactSupport h) : HasCompactSupport (selfConv μ h) := by
  apply HasCompactSupport.of_support_subset_isCompact (hs.isCompact.mul hs.isCompact)
  exact support_selfConv_subset subset_closure

lemma selfConv_one_pos {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    [IsOpenPosMeasure μ] {h : G → ℝ} (hh : Continuous h) (hs : HasCompactSupport h)
    (hi : ∀ u, h u⁻¹ = h u) (h1 : h 1 ≠ 0) : 0 < selfConv μ h 1 := by
  have heq : selfConv μ h 1 = ∫ u, h u * h u ∂μ := by
    simp [selfConv, hi]
  rw [heq]
  exact (hh.mul hh).integral_pos_of_hasCompactSupport_nonneg_nonzero hs.mul_right
    (fun u => mul_self_nonneg _) (mul_ne_zero h1 h1)

/-- Left invariance puts the two differences on separate factors. -/
lemma selfConv_mixed_eq {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    [IsMulLeftInvariant μ] {h : G → ℝ} (hh : Continuous h) (hs : HasCompactSupport h)
    (a b z : G) :
    selfConv μ h (a * z * b) - selfConv μ h (a * z) - selfConv μ h (z * b) +
        selfConv μ h z =
      ∫ u, (h (a * u) - h u) * (h (u⁻¹ * z * b) - h (u⁻¹ * z)) ∂μ := by
  have I (c w : G) := integrable_conv_kernel (μ := μ) hh hs c w
  have I1 (w : G) : Integrable (fun u => h u * h (u⁻¹ * w)) μ := by
    simpa using I 1 w
  rw [mul_assoc a z b, selfConv_mul_left h a (z * b), selfConv_mul_left h a z]
  unfold selfConv
  symm
  calc
    _ = ∫ u, h (a * u) * h (u⁻¹ * (z * b)) - h (a * u) * h (u⁻¹ * z) -
        h u * h (u⁻¹ * (z * b)) + h u * h (u⁻¹ * z) ∂μ := by
      apply integral_congr_ae
      filter_upwards with u
      simp only [mul_assoc]
      ring
    _ = _ := by
      rw [integral_add, integral_sub, integral_sub]
      · exact I a (z * b)
      · exact I a z
      · exact (I a (z * b)).sub (I a z)
      · exact I1 (z * b)
      · exact ((I a (z * b)).sub (I a z)).sub (I1 (z * b))
      · exact I1 z

/-- A compactly supported function with left and right Lipschitz bounds has a
self-convolution with a bilinear mixed-difference bound. -/
lemma selfConv_mixed_le {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    [IsMulLeftInvariant μ] {h : G → ℝ} {S : Set G} (hh : Continuous h)
    (hs : HasCompactSupport h) (hS : IsCompact S) (hsub : support h ⊆ S)
    (l : GroupNorm G) {L : ℝ} (hL : 0 ≤ L)
    (hleft : ∀ a u, |h (a * u) - h u| ≤ L * l a)
    (hright : ∀ u b, |h (u * b) - h u| ≤ L * l b) (a b z : G) :
    |selfConv μ h (a * z * b) - selfConv μ h (a * z) - selfConv μ h (z * b) +
      selfConv μ h z| ≤ (2 * μ.real S * L ^ 2) * l a * l b := by
  rw [selfConv_mixed_eq hh hs]
  let T : Set G := S ∪ (fun u => a * u) ⁻¹' S
  have hT : μ T < ⊤ := by
    apply lt_of_le_of_lt (measure_union_le _ _)
    rw [measure_preimage_mul]
    exact ENNReal.add_lt_top.mpr ⟨hS.measure_lt_top, hS.measure_lt_top⟩
  have hTreal : μ.real T ≤ 2 * μ.real S := by
    calc
      μ.real T ≤ μ.real S + μ.real ((fun u => a * u) ⁻¹' S) := measureReal_union_le _ _
      _ = 2 * μ.real S := by simp only [Measure.real, measure_preimage_mul]; ring
  have hoff (u : G) (hu : u ∉ T) :
      (h (a * u) - h u) * (h (u⁻¹ * z * b) - h (u⁻¹ * z)) = 0 := by
    have hu0 : h u = 0 := by
      by_contra hn
      exact hu (Or.inl (hsub hn))
    have hau0 : h (a * u) = 0 := by
      by_contra hn
      exact hu (Or.inr (hsub hn))
    simp [hu0, hau0]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff, ← Real.norm_eq_abs]
  calc
    ‖∫ u in T, (h (a * u) - h u) * (h (u⁻¹ * z * b) - h (u⁻¹ * z)) ∂μ‖
      ≤ (L * l a * (L * l b)) * μ.real T := by
        apply norm_setIntegral_le_of_norm_le_const hT
        intro u hu
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul (hleft a u) (hright (u⁻¹ * z) b) (abs_nonneg _)
          (mul_nonneg hL (apply_nonneg l a))
    _ ≤ (L * l a * (L * l b)) * (2 * μ.real S) := by
      exact mul_le_mul_of_nonneg_left hTreal (by positivity)
    _ = (2 * μ.real S * L ^ 2) * l a * l b := by ring

/-- Normalize a self-convolution to obtain the required cutoff. -/
lemma cutoff_of_bump [T2Space G] {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    [IsMulLeftInvariant μ] [IsOpenPosMeasure μ] {h : G → ℝ} {S K : Set G}
    (hh : Continuous h) (hs : HasCompactSupport h) (hS : IsCompact S)
    (hsub : support h ⊆ S) (hSS : S * S ⊆ K) (hi : ∀ u, h u⁻¹ = h u)
    (h1 : h 1 = 1) (l : GroupNorm G) {L : ℝ} (hL : 0 ≤ L)
    (hleft : ∀ a u, |h (a * u) - h u| ≤ L * l a)
    (hright : ∀ u b, |h (u * b) - h u| ≤ L * l b) :
    ∃ (f : G → ℝ) (C : ℝ), 0 ≤ C ∧ Continuous f ∧ HasCompactSupport f ∧
      f 1 = 1 ∧ (∀ x, x ∉ K → f x = 0) ∧ ∀ a b z,
      |f (a * z * b) - f (a * z) - f (z * b) + f z| ≤ C * l a * l b := by
  let t := selfConv μ h 1
  have ht : 0 < t := selfConv_one_pos hh hs hi (by simp [h1])
  let D := 2 * μ.real S * L ^ 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨(fun z => selfConv μ h z / t), D / t, div_nonneg hD ht.le,
    (continuous_selfConv hh hs).div_const t, ?_, div_self ht.ne', ?_, ?_⟩
  · exact (hasCompactSupport_selfConv (μ := μ) hs).comp_left
      (g := fun x : ℝ => x / t) (by simp)
  · intro x hx
    have hzero : selfConv μ h x = 0 := by
      by_contra hn
      exact hx (hSS (support_selfConv_subset hsub hn))
    simp [hzero]
  · intro a b z
    have hbound := selfConv_mixed_le (μ := μ) hh hs hS hsub l hL hleft hright a b z
    calc
      |selfConv μ h (a * z * b) / t - selfConv μ h (a * z) / t -
          selfConv μ h (z * b) / t + selfConv μ h z / t|
        = |selfConv μ h (a * z * b) - selfConv μ h (a * z) - selfConv μ h (z * b) +
          selfConv μ h z| / t := by
            rw [← sub_div, ← sub_div, ← add_div, abs_div, abs_of_pos ht]
      _ ≤ (D * l a * l b) / t := (div_le_div_iff_of_pos_right ht).2 hbound
      _ = D / t * l a * l b := by ring

end Submission.Obl.hs304_groupnorm_mixed_cutoff
