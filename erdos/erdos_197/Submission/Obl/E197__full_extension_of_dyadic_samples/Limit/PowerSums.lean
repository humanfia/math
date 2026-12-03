module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/MeasureTheory/Integral/IntervalIntegral/PowerSums.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open _root_.Filter _root_.MeasureTheory
open Filter MeasureTheory
open scoped Topology

namespace intervalIntegral

open _root_.intervalIntegral

@[expose]
noncomputable def scaledPowerSum (scale bound : ℝ) (degree : ℕ) : ℝ :=
  (∑ entry ∈ Finset.range ⌊bound * scale⌋₊, (((entry + 1 : ℕ) : ℝ) / scale) ^ degree) / scale

theorem sum_range_pow_div_bounds {scale : ℝ} (hscale : 0 < scale)
    (count degree : ℕ) :
    let endpoint := (count : ℝ) / scale
    let sample := (∑ entry ∈ Finset.range count, (((entry + 1 : ℕ) : ℝ) / scale) ^ degree) / scale
    let area := ∫ real in (0 : ℝ)..endpoint, real ^ degree
    area ≤ sample ∧ sample ≤ area + endpoint ^ degree / scale := by
  let mesh := fun entry : ℕ ↦ (entry : ℝ) / scale
  let weight := fun entry : ℕ ↦ mesh entry ^ degree
  have hmesh : Monotone mesh := fun _ _ hle ↦ div_le_div_of_nonneg_right (by exact_mod_cast hle)
    hscale.le
  have hnonneg (entry : ℕ) : 0 ≤ mesh entry := by dsimp [mesh]; positivity
  have hint (entry : ℕ) : IntervalIntegrable (fun real : ℝ ↦ real ^ degree) volume
      (mesh entry) (mesh (entry + 1)) := (continuous_id.pow _).intervalIntegrable _ _
  have hstep (entry : ℕ) : mesh (entry + 1) - mesh entry = 1 / scale := by
    simp only [mesh, Nat.cast_add, Nat.cast_one]
    ring
  have hupper (entry : ℕ) : (∫ real in mesh entry..mesh (entry + 1), real ^ degree) ≤
      weight (entry + 1) / scale := by
    calc
      _ ≤ ∫ _real in mesh entry..mesh (entry + 1), weight (entry + 1) :=
        intervalIntegral.integral_mono_on (hmesh (Nat.le_succ _)) (hint _)
          (intervalIntegrable_const) (fun _ hreal ↦
            pow_le_pow_left₀ ((hnonneg entry).trans hreal.1) hreal.2 _)
      _ = _ := by
        rw [intervalIntegral.integral_const, hstep, smul_eq_mul, one_div, mul_comm, div_eq_mul_inv]
  have hlower (entry : ℕ) : weight entry / scale ≤
      ∫ real in mesh entry..mesh (entry + 1), real ^ degree := by
    calc
      _ = ∫ _real in mesh entry..mesh (entry + 1), weight entry := by
        rw [intervalIntegral.integral_const, hstep, smul_eq_mul, one_div, mul_comm, div_eq_mul_inv]
      _ ≤ _ := intervalIntegral.integral_mono_on (hmesh (Nat.le_succ _)) intervalIntegrable_const
        (hint _) (fun _ hreal ↦ pow_le_pow_left₀ (hnonneg entry) hreal.1 _)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := count)
    (fun entry _ ↦ hint entry)
  have hstart : mesh 0 = 0 := by simp [mesh]
  rw [hstart] at hsum
  have htel : (∑ entry ∈ Finset.range count, weight (entry + 1)) =
      (∑ entry ∈ Finset.range count, weight entry) + weight count - weight 0 := by
    have hshifted := Finset.sum_range_succ' weight count
    rw [Finset.sum_range_succ] at hshifted
    linarith
  have hl := Finset.sum_le_sum (s := Finset.range count) (fun entry _ ↦ hlower entry)
  have hu := Finset.sum_le_sum (s := Finset.range count) (fun entry _ ↦ hupper entry)
  rw [hsum, ← Finset.sum_div] at hl
  rw [hsum, ← Finset.sum_div] at hu
  change _ ≤ (∑ entry ∈ Finset.range count, weight (entry + 1)) / scale ∧ _ ≤ _
  refine ⟨hu, ?_⟩
  rw [htel, sub_div, add_div]
  exact (sub_le_self _ (div_nonneg (pow_nonneg (hnonneg 0) _) hscale.le)).trans
    (add_le_add_left hl _)

theorem tendsto_scaledPowerSum {scale : ℕ → ℝ} (hscale : ∀ index, 0 < scale index)
    (hdiverge : Tendsto scale atTop atTop) {bound : ℝ} (hbound : 0 ≤ bound) (degree : ℕ) :
    Tendsto (fun index ↦ scaledPowerSum (scale index) bound degree) atTop
      (𝓝 (∫ real in (0 : ℝ)..bound, real ^ degree)) := by
  let endpoint := fun index ↦ (⌊bound * scale index⌋₊ : ℝ) / scale index
  have hend : Tendsto endpoint atTop (𝓝 bound) :=
    (tendsto_nat_floor_mul_div_atTop hbound).comp hdiverge
  have harea : Tendsto (fun index ↦ ∫ real in (0 : ℝ)..endpoint index, real ^ degree) atTop
      (𝓝 (∫ real in (0 : ℝ)..bound, real ^ degree)) := by
    simp only [integral_pow]
    exact ((hend.pow _).sub tendsto_const_nhds).div_const _
  have herr : Tendsto (fun index ↦ endpoint index ^ degree / scale index) atTop (𝓝 0) :=
    (hend.pow _).div_atTop hdiverge
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le harea
    (by simpa only [add_zero] using harea.add herr)
    (fun index ↦ (sum_range_pow_div_bounds (hscale index) _ degree).1)
    (fun index ↦ (sum_range_pow_div_bounds (hscale index) _ degree).2)
end intervalIntegral

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
