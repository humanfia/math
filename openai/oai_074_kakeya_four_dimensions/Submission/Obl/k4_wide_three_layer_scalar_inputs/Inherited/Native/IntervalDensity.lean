/- Inlined from LOT tree g-oai-074, obligation o250, session x0879,
commit cc531a6d5d2ca6353cb4bccf36dd4456c84a3879, file Submission/Obl/k4_horizontal_wide_interval_return/Native/IntervalDensity.lean.
Namespace and imports renamed for o274; earlier provenance retained below. -/
import Mathlib

set_option autoImplicit false

namespace Submission.Obl.k4_wide_three_layer_scalar_inputs.Inherited.Native

open MeasureTheory Set

/-- A finite measure on the line with interval ceilings `μ [a, b] ≤ W (b - a)` is dominated by
`W` times Lebesgue measure on every set. -/
theorem measure_le_of_interval_bound {μ : Measure ℝ} [IsFiniteMeasure μ] {W : ℝ} (hW : 0 ≤ W)
    (h : ∀ a b : ℝ, a ≤ b → μ (Icc a b) ≤ ENNReal.ofReal (W * (b - a))) :
    ∀ E : Set ℝ, μ E ≤ ENNReal.ofReal W * volume E := by
  -- Proof: `F x = W * x - μ (-∞, x]` is a Stieltjes function (monotone by the interval bound,
  -- right-continuous since `μ` is finite), and `μ + F.measure` agrees with `W • volume` on every
  -- interval `(a, b]`, hence everywhere. So `μ ≤ μ + F.measure = W • volume`.
  -- real-valued bound on half-open intervals
  have hIocR : ∀ a b : ℝ, a ≤ b → μ.real (Ioc a b) ≤ W * (b - a) := by
    intro a b hab
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hW (sub_nonneg.2 hab))
      ((measure_mono Ioc_subset_Icc_self).trans (h a b hab))
  have hdiff : ∀ a b : ℝ, a ≤ b → μ.real (Ioc a b) = μ.real (Iic b) - μ.real (Iic a) := by
    intro a b hab
    rw [← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.2 hab) measurableSet_Iic]
  -- right continuity of the distribution function `x ↦ μ (-∞, x]`
  have hrc : ∀ x : ℝ, ContinuousWithinAt (fun y : ℝ => μ.real (Iic y)) (Ici x) x := by
    intro x
    rw [← continuousWithinAt_Ioi_iff_Ici]
    have h1 : Filter.Tendsto (μ ∘ fun y : ℝ => Iic y) (nhdsWithin x (Ioi x))
        (nhds (μ (⋂ r > x, Iic r))) :=
      tendsto_measure_biInter_gt (fun r _ => measurableSet_Iic.nullMeasurableSet)
        (fun i j _ hij => Iic_subset_Iic.2 hij) ⟨x + 1, by linarith, measure_ne_top _ _⟩
    have h2 : (⋂ r > x, Iic r) = Iic x := by
      ext y
      simp only [mem_iInter, mem_Iic]
      constructor
      · intro hy
        exact le_of_forall_gt_imp_ge_of_dense hy
      · intro hy r hr
        exact hy.trans hr.le
    rw [h2] at h1
    exact (ENNReal.tendsto_toReal (measure_ne_top μ (Iic x))).comp h1
  -- the complementary Stieltjes function
  obtain ⟨F, hFdef⟩ : ∃ F : StieltjesFunction ℝ, ∀ x, F x = W * x - μ.real (Iic x) :=
    ⟨{ toFun := fun x => W * x - μ.real (Iic x)
       mono' := by
         intro a b hab
         have h1 := hIocR a b hab
         rw [hdiff a b hab] at h1
         show W * a - μ.real (Iic a) ≤ W * b - μ.real (Iic b)
         nlinarith
       right_continuous' := by
         intro x
         exact ((continuous_const.mul continuous_id).continuousWithinAt).sub (hrc x) },
      fun x => rfl⟩
  have hF : ∀ a b : ℝ, a ≤ b → F b - F a = W * (b - a) - μ.real (Ioc a b) := by
    intro a b hab
    rw [hdiff a b hab, hFdef, hFdef]
    ring
  have key : μ + F.measure = ENNReal.ofReal W • volume := by
    refine Measure.ext_of_Ioc' _ _ ?_ ?_
    · intro a b _
      rw [Measure.add_apply, F.measure_Ioc]
      exact ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩
    · intro a b hab
      rw [Measure.add_apply, F.measure_Ioc, Measure.smul_apply, Real.volume_Ioc, smul_eq_mul,
        ← ENNReal.ofReal_mul hW, hF a b hab.le, ← ofReal_measureReal (measure_ne_top μ (Ioc a b)),
        ← ENNReal.ofReal_add measureReal_nonneg (sub_nonneg.2 (hIocR a b hab.le))]
      congr 1
      ring
  intro E
  calc μ E ≤ (μ + F.measure) E := by rw [Measure.add_apply]; exact le_self_add
    _ = ENNReal.ofReal W * volume E := by rw [key, Measure.smul_apply, smul_eq_mul]

end Submission.Obl.k4_wide_three_layer_scalar_inputs.Inherited.Native
