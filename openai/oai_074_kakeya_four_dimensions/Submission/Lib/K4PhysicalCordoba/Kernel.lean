/- Adapted from: here:o290
   Original proofs by session x1054, commit 756dc013,
   Submission/Obl/k4_profile_adapted_quadratic_completion/PhysicalCordoba/Kernel.lean.
   Physical strip geometry and weighted second moments; no outside formal code. -/
import Mathlib

namespace Submission.Lib.K4PhysicalCordoba

open MeasureTheory Set
open scoped ENNReal

/-- A symmetric nonnegative kernel with a bounded row sum controls every
weighted quadratic energy. Extended weights are allowed. -/
theorem kernel_energy_le {ι : Type*} [Fintype ι] (K : ι → ι → ENNReal)
    (hsym : ∀ i j, K i j = K j i) (A : ENNReal)
    (hrow : ∀ i, ∑ j, K i j ≤ A) (w : ι → ENNReal) :
    (∑ i, ∑ j, w i * w j * K i j) ≤ 2 * A * ∑ i, (w i) ^ 2 := by
  have hp (i j : ι) : w i * w j ≤ (w i) ^ 2 + (w j) ^ 2 := by
    rcases le_total (w i) (w j) with h | h
    · calc
        _ ≤ w j * w j := mul_le_mul' h le_rfl
        _ ≤ _ := by simp only [pow_two]; exact le_add_left le_rfl
    · calc
        _ ≤ w i * w i := mul_le_mul' le_rfl h
        _ ≤ _ := by simp only [pow_two]; exact le_add_right le_rfl
  have hcol (j : ι) : ∑ i, K i j ≤ A := by
    simpa only [hsym] using hrow j
  calc
    _ ≤ ∑ i, ∑ j, ((w i) ^ 2 + (w j) ^ 2) * K i j := by
      gcongr with i _ j _
      exact hp i j
    _ = (∑ i, (w i) ^ 2 * ∑ j, K i j) +
        (∑ j, (w j) ^ 2 * ∑ i, K i j) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · simp_rw [Finset.mul_sum]
      · rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ (∑ i, (w i) ^ 2 * A) + (∑ j, (w j) ^ 2 * A) := by
      apply add_le_add
      · exact Finset.sum_le_sum fun i _ => mul_le_mul' le_rfl (hrow i)
      · exact Finset.sum_le_sum fun j _ => mul_le_mul' le_rfl (hcol j)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- The physical second moment of weighted measurable shadings is their
actual intersection energy, for any underlying measure. -/
theorem lintegral_weighted_multiplicity_sq {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (E : ι → Set X) (hE : ∀ i, MeasurableSet (E i)) (w : ι → ENNReal) :
    (∫⁻ x, (∑ i, (E i).indicator (fun _ => w i) x) ^ 2 ∂μ) =
      ∑ i, ∑ j, w i * w j * μ (E i ∩ E j) := by
  classical
  let f : ι → X → ENNReal := fun i => (E i).indicator (fun _ => w i)
  have hf (i : ι) : Measurable (f i) := measurable_const.indicator (hE i)
  have hprod (i j : ι) : (fun x => f i x * f j x) =
      (E i ∩ E j).indicator (fun _ => w i * w j) := by
    funext x
    by_cases hi : x ∈ E i <;> by_cases hj : x ∈ E j <;> simp [f, hi, hj]
  change (∫⁻ x, (∑ i, f i x) ^ 2 ∂μ) = _
  calc
    _ = ∫⁻ x, ∑ i, ∑ j, f i x * f j x ∂μ := by
      congr 1
      funext x
      rw [pow_two, Finset.sum_mul_sum]
    _ = ∑ i, ∑ j, ∫⁻ x, f i x * f j x ∂μ := by
      rw [lintegral_finsetSum (f := fun i x => ∑ j, f i x * f j x) Finset.univ (fun i _ =>
        Finset.measurable_sum Finset.univ (fun j _ => (hf i).mul (hf j)))]
      apply Finset.sum_congr rfl
      intro i _
      rw [lintegral_finsetSum (f := fun j x => f i x * f j x) Finset.univ (fun j _ => (hf i).mul (hf j))]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hprod, lintegral_indicator_const ((hE i).inter (hE j))]

/-- A row bound for the actual physical intersections gives a weighted
L2 estimate for all original shadings at once. -/
theorem lintegral_weighted_multiplicity_sq_le {X ι : Type*}
    [MeasurableSpace X] [Fintype ι] (μ : Measure X)
    (E : ι → Set X) (hE : ∀ i, MeasurableSet (E i)) (A : ENNReal)
    (hrow : ∀ i, ∑ j, μ (E i ∩ E j) ≤ A) (w : ι → ENNReal) :
    (∫⁻ x, (∑ i, (E i).indicator (fun _ => w i) x) ^ 2 ∂μ) ≤
      2 * A * ∑ i, (w i) ^ 2 := by
  rw [lintegral_weighted_multiplicity_sq μ E hE w]
  exact kernel_energy_le (fun i j => μ (E i ∩ E j)) (fun i j => by rw [inter_comm]) A hrow w

/-- High-overlap pruning is charged to the same weighted original
shadings. The exact numerator is the lost weighted incidence mass. -/
theorem weighted_overlap_tail_le_second_moment {X ι : Type*}
    [MeasurableSpace X] [Fintype ι] (μ : Measure X) (E : ι → Set X)
    (hE : ∀ i, MeasurableSet (E i)) (w : ι → ENNReal) (M : ENNReal) :
    M * (∑ i, w i * μ (E i ∩ {x | M ≤ ∑ j, (E j).indicator (fun _ => w j) x})) ≤
      ∫⁻ x, (∑ i, (E i).indicator (fun _ => w i) x) ^ 2 ∂μ := by
  classical
  let m : X → ENNReal := fun x => ∑ i, (E i).indicator (fun _ => w i) x
  have hm : Measurable m := Finset.measurable_sum Finset.univ
    (fun i _ => measurable_const.indicator (hE i))
  let bad : Set X := {x | M ≤ m x}
  have hbad : MeasurableSet bad := measurableSet_Ici.preimage hm
  let f : X → ENNReal := fun x => ∑ i, (E i ∩ bad).indicator (fun _ => w i) x
  have hf : Measurable f := Finset.measurable_sum Finset.univ
    (fun i _ => measurable_const.indicator ((hE i).inter hbad))
  have hfirst : (∫⁻ x, f x ∂μ) = ∑ i, w i * μ (E i ∩ bad) := by
    rw [show f = fun x => ∑ i, (E i ∩ bad).indicator (fun _ => w i) x from rfl,
      lintegral_finsetSum Finset.univ (fun i _ => measurable_const.indicator ((hE i).inter hbad))]
    apply Finset.sum_congr rfl
    intro i _
    rw [lintegral_indicator_const ((hE i).inter hbad)]
  change M * (∑ i, w i * μ (E i ∩ bad)) ≤ ∫⁻ x, (m x) ^ 2 ∂μ
  rw [← hfirst, ← lintegral_const_mul M hf]
  apply lintegral_mono
  intro x
  change M * f x ≤ (m x) ^ 2
  by_cases hx : x ∈ bad
  · have he : f x = m x := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : x ∈ E i <;> simp [hi, hx]
    rw [he, pow_two]
    exact mul_le_mul' hx le_rfl
  · have he : f x = 0 := by simp [f, hx]
    rw [he, mul_zero]
    exact bot_le

end Submission.Lib.K4PhysicalCordoba
