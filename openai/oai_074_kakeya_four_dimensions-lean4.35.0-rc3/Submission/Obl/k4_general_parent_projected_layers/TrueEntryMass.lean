import Submission.Obl.k4_horizontal_supercritical_three_projections.Parent.Mass

namespace Submission.Obl.k4_general_parent_projected_layers

open MeasureTheory Set
open scoped ENNReal
open Submission.Obl.k4_horizontal_supercritical_three_projections.Parent

private theorem ofReal_dyadic_inv (T : ℕ) :
    ENNReal.ofReal (((2 : ℝ) ^ T)⁻¹) = ((2 : ℝ≥0∞) ^ T)⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow] <;> norm_num

/-- Sum of original true-entry masses. The reference budget handles all time
blocks, so overlaps at closed time endpoints cause no extra loss. -/
theorem true_entry_mass_sum {α I : Type*} [MeasurableSpace α] [Fintype I]
    (ν : Measure α) [IsProbabilityMeasure ν] (μ : Measure (α × ℝ)) {K : ℝ}
    (T : ℕ) (j : I → Fin (2 ^ T)) (A B : I → Set α) (J : I → Set ℝ)
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : ∀ i i', i ≠ i' → j i = j i' → Disjoint (A i) (A i'))
    (hB : ∀ i, B i ⊆ A i)
    (hJ : ∀ i, volume (J i) ≤ ENNReal.ofReal (((2 : ℝ) ^ T)⁻¹))
    (hdom : μ ≤ ENNReal.ofReal K • (ν.prod volume)) :
    ∑ i, μ (B i ×ˢ J i) ≤ ENNReal.ofReal K := by
  have hbudget := sum_full_label_weights_le_one ν T j A hA hdisj
  have hi (i : I) : μ (B i ×ˢ J i) ≤
      ENNReal.ofReal K * (((2 : ℝ≥0∞) ^ T)⁻¹ * ν (A i)) := by
    calc
      _ ≤ (ENNReal.ofReal K • (ν.prod volume)) (B i ×ˢ J i) := hdom _
      _ = ENNReal.ofReal K * (ν (B i) * volume (J i)) := by
        rw [Measure.smul_apply, smul_eq_mul, Measure.prod_prod]
      _ ≤ ENNReal.ofReal K * (ν (A i) * ENNReal.ofReal (((2 : ℝ) ^ T)⁻¹)) := by
        exact mul_le_mul' le_rfl (mul_le_mul' (measure_mono (hB i)) (hJ i))
      _ = _ := by rw [ofReal_dyadic_inv]; ac_rfl
  calc
    _ ≤ ∑ i, ENNReal.ofReal K * (((2 : ℝ≥0∞) ^ T)⁻¹ * ν (A i)) := Finset.sum_le_sum fun i _ => hi i
    _ = ENNReal.ofReal K * ∑ i, ((2 : ℝ≥0∞) ^ T)⁻¹ * ν (A i) := (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal K * 1 := mul_le_mul' le_rfl hbudget
    _ = _ := mul_one _

/-- The native witness has the original scale floor a^d q^3 g / K^2. -/
theorem true_entry_mass_floor {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (μ : Measure (α × ℝ)) (A B : Set α) (J : Set ℝ)
    {K a q g d : ℝ} (hK : 0 < K) (ha : 0 < a) (hq : 0 < q) (hg : 0 < g)
    (hprior : ENNReal.ofReal (a ^ d * q ^ 2 * g / K) ≤ ν A)
    (hmass : ENNReal.ofReal (q / K) * ν A ≤ μ (B ×ˢ J)) :
    ENNReal.ofReal (a ^ d * q ^ 3 * g / K ^ 2) ≤ μ (B ×ˢ J) := by
  calc
    _ = ENNReal.ofReal (q / K) * ENNReal.ofReal (a ^ d * q ^ 2 * g / K) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ q / K)]
      congr 1
      field_simp <;> ring
    _ ≤ ENNReal.ofReal (q / K) * ν A := mul_le_mul' le_rfl hprior
    _ ≤ _ := hmass

/-- The number of true labels is charged to their full original trajectory
floors, rather than their current surviving success probabilities. -/
theorem true_label_volume_budget {α I : Type*} [MeasurableSpace α] [Fintype I]
    (ν : Measure α) [IsProbabilityMeasure ν] (T : ℕ) (j : I → Fin (2 ^ T)) (A : I → Set α)
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : ∀ i i', i ≠ i' → j i = j i' → Disjoint (A i) (A i'))
    {K a g d : ℝ} (hK : 0 < K) (ha : 0 < a) (hg : 0 < g)
    (hfloor : ∀ i, ENNReal.ofReal (a ^ d * (((2 : ℝ) ^ T)⁻¹) ^ 2 * g / K) ≤ ν (A i)) :
    (Fintype.card I : ℝ) * ((((2 : ℝ) ^ T)⁻¹) ^ 3 * g) ≤ K / a ^ d := by
  let q := ((2 : ℝ) ^ T)⁻¹
  have hq : 0 < q := by dsimp [q]; positivity
  let w := a ^ d * q ^ 2 * g / K
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hbudget := sum_full_label_weights_le_one ν T j A hA hdisj
  have hsum : ENNReal.ofReal ((Fintype.card I : ℝ) * (q * w)) ≤ 1 := by
    calc
      _ = ∑ _i : I, ENNReal.ofReal q * ENNReal.ofReal w := by
        rw [← ENNReal.ofReal_mul hq.le]
        simp
      _ ≤ ∑ i : I, ENNReal.ofReal q * ν (A i) := Finset.sum_le_sum fun i _ =>
        mul_le_mul' le_rfl (hfloor i)
      _ ≤ 1 := by simpa only [q, ofReal_dyadic_inv] using hbudget
  have hreal : (Fintype.card I : ℝ) * (q * w) ≤ 1 := by
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mp (by simpa using hsum)
  apply (le_div_iff₀ (Real.rpow_pos_of_pos ha d)).mpr
  calc
    _ = K * ((Fintype.card I : ℝ) * (q * w)) := by dsimp [w, q]; field_simp <;> ring
    _ ≤ K * 1 := mul_le_mul_of_nonneg_left hreal hK.le
    _ = K := mul_one _

end Submission.Obl.k4_general_parent_projected_layers
