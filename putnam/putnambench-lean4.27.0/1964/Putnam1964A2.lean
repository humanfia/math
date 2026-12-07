import Mathlib

open Set

-- Note: uses (ℝ → ℝ) instead of (Icc 0 1 → ℝ)
abbrev putnam_1964_a2_solution : ℝ → Set (ℝ → ℝ) := fun _ => ∅
/--
Let $\alpha$ be a real number. Find all continuous real-valued functions $f : [0, 1] \to (0, \infty)$ such that
\begin{align*}
\int_0^1 f(x) dx &= 1, \\
\int_0^1 x f(x) dx &= \alpha, \\
\int_0^1 x^2 f(x) dx &= \alpha^2. \\
\end{align*}
-/
theorem putnam_1964_a2
(α : ℝ)
: (putnam_1964_a2_solution α = {f : ℝ → ℝ | (∀ x ∈ Icc 0 1, f x > 0) ∧ ContinuousOn f (Icc 0 1) ∧ ∫ x in (0)..1, f x = 1 ∧ ∫ x in (0)..1, x * f x = α ∧ ∫ x in (0)..1, x^2 * f x = α^2}) :=
by
  ext f
  simp only [putnam_1964_a2_solution, mem_empty_iff_false, false_iff]
  rintro ⟨hfpos, hfcont, hf0, hf1, hf2⟩
  let g : ℝ → ℝ := fun x => (x - α)^2 * f x
  have h0int : IntervalIntegrable f MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one hfcont
  have h1int : IntervalIntegrable (fun x : ℝ => x * f x) MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one (continuousOn_id.mul hfcont)
  have h2int : IntervalIntegrable (fun x : ℝ => x^2 * f x) MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one ((continuousOn_id.pow 2).mul hfcont)
  have hgint : IntervalIntegrable g MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (((continuousOn_id.sub continuousOn_const).pow 2).mul hfcont)
  have hgnonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.uIoc 0 1)] g := by
    rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with x hx
    show (0 : ℝ) ≤ g x
    have hxIoc : x ∈ Ioc (0 : ℝ) 1 := by
      simpa [uIoc_of_le zero_le_one] using hx
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hxIoc.1, hxIoc.2⟩
    dsimp [g]
    exact mul_nonneg (sq_nonneg (x - α)) (le_of_lt (hfpos x hxIcc))
  have hsupp_measure : 0 < MeasureTheory.volume (Function.support g ∩ Ioc (0 : ℝ) 1) := by
    have hsupport_mem {x : ℝ} (hxIoc : x ∈ Ioc (0 : ℝ) 1) (hxne : x ≠ α) :
        x ∈ Function.support g ∩ Ioc (0 : ℝ) 1 := by
      have hxIcc : x ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hxIoc.1, hxIoc.2⟩
      have hgx : 0 < g x := by
        dsimp [g]
        exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hxne)) (hfpos x hxIcc)
      exact ⟨Function.mem_support.mpr hgx.ne', hxIoc⟩
    by_cases hα : α ≤ (1 / 2 : ℝ)
    · have hsubset : Ioo (3 / 4 : ℝ) 1 ⊆ Function.support g ∩ Ioc (0 : ℝ) 1 := by
        intro x hx
        apply hsupport_mem
        · exact ⟨by linarith [hx.1], le_of_lt hx.2⟩
        · intro hxa
          linarith [hx.1, hα, hxa]
      exact ((MeasureTheory.Measure.measure_Ioo_pos MeasureTheory.volume).mpr
        (by norm_num : (3 / 4 : ℝ) < 1)).trans_le (MeasureTheory.measure_mono hsubset)
    · have hαgt : (1 / 2 : ℝ) < α := lt_of_not_ge hα
      have hsubset : Ioo (0 : ℝ) (1 / 4) ⊆ Function.support g ∩ Ioc (0 : ℝ) 1 := by
        intro x hx
        apply hsupport_mem
        · exact ⟨hx.1, by linarith [hx.2]⟩
        · intro hxa
          linarith [hx.2, hαgt, hxa]
      exact ((MeasureTheory.Measure.measure_Ioo_pos MeasureTheory.volume).mpr
        (by norm_num : (0 : ℝ) < 1 / 4)).trans_le (MeasureTheory.measure_mono hsubset)
  have hgpos : 0 < ∫ x in (0)..1, g x := by
    exact (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hgnonneg hgint).2
      ⟨zero_lt_one, hsupp_measure⟩
  have hlin :
      ∫ x in (0)..1, g x =
        ∫ x in (0)..1, (x^2 * f x - (2 * α) * (x * f x) + α^2 * f x) := by
    apply intervalIntegral.integral_congr
    intro x _hx
    dsimp [g]
    ring
  have hvar : ∫ x in (0)..1, g x = 0 := by
    have h1cint : IntervalIntegrable (fun x : ℝ => (2 * α) * (x * f x))
        MeasureTheory.volume 0 1 := h1int.const_mul (2 * α)
    have h0cint : IntervalIntegrable (fun x : ℝ => α^2 * f x)
        MeasureTheory.volume 0 1 := h0int.const_mul (α^2)
    have hsubint : IntervalIntegrable (fun x : ℝ => x^2 * f x - (2 * α) * (x * f x))
        MeasureTheory.volume 0 1 := h2int.sub h1cint
    rw [hlin]
    rw [intervalIntegral.integral_add hsubint h0cint]
    rw [intervalIntegral.integral_sub h2int h1cint]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hf2, hf1, hf0]
    ring
  linarith
