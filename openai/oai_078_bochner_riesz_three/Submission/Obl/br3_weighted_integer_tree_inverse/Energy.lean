import Mathlib
import Submission.Lib.BR3IntegerEnergy.Energy

namespace Submission.Obl.br3_weighted_integer_tree_inverse

open Finset

section Labels

variable {α β ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι]

/-- The squared collision mass of a weighted finite family of labels. -/
def labelEnergy (P : Finset α) (q : α → β) (w : α → ℝ) : ℝ :=
  ∑ a ∈ P, ∑ b ∈ P, if q a = q b then w a * w b else 0

/-- Total weight over one label. -/
def labelMass (P : Finset α) (q : α → β) (w : α → ℝ) (t : β) : ℝ :=
  ∑ a ∈ P with q a = t, w a

omit [DecidableEq α] in
theorem labelEnergy_eq_sum_sq (P : Finset α) (D : Finset β)
    (q : α → β) (w : α → ℝ) (hq : ∀ a ∈ P, q a ∈ D) :
    labelEnergy P q w = ∑ t ∈ D, labelMass P q w t ^ 2 := by
  have hfirst : labelEnergy P q w = ∑ a ∈ P, w a * labelMass P q w (q a) := by
    unfold labelEnergy labelMass
    apply sum_congr rfl
    intro a ha
    rw [sum_filter, mul_sum]
    apply sum_congr rfl
    intro b hb
    by_cases h : q a = q b <;> simp [h, eq_comm]
  rw [hfirst, ← sum_fiberwise_of_maps_to hq (fun a => w a * labelMass P q w (q a))]
  apply sum_congr rfl
  intro t ht
  calc
    _ = ∑ a ∈ P with q a = t, w a * labelMass P q w t := by
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2]
    _ = _ := by rw [← sum_mul, pow_two]; rfl

omit [DecidableEq α] in
theorem labelMass_partition (P : Finset α) (I : Finset ι)
    (q : α → β) (tag : α → ι) (w : α → ℝ)
    (htag : ∀ a ∈ P, tag a ∈ I) (t : β) :
    labelMass P q w t = ∑ i ∈ I, labelMass (P.filter (fun a => tag a = i)) q w t := by
  have hmap : ∀ a ∈ P.filter (fun a => q a = t), tag a ∈ I :=
    fun a ha => htag a (mem_filter.mp ha).1
  rw [labelMass, ← sum_fiberwise_of_maps_to hmap w]
  apply sum_congr rfl
  intro i hi
  congr 1
  ext a
  simp only [mem_filter, and_left_comm, and_comm]

/-- Splitting weights into `I.card` pieces loses at most that factor in energy. -/
theorem labelEnergy_partition_le (P : Finset α) (I : Finset ι)
    (q : α → β) (tag : α → ι) (w : α → ℝ)
    (htag : ∀ a ∈ P, tag a ∈ I) :
    labelEnergy P q w ≤ (I.card : ℝ) *
      ∑ i ∈ I, labelEnergy (P.filter (fun a => tag a = i)) q w := by
  let D := P.image q
  have hq : ∀ a ∈ P, q a ∈ D := fun a ha => mem_image_of_mem q ha
  rw [labelEnergy_eq_sum_sq P D q w hq]
  calc
    _ ≤ ∑ t ∈ D, (I.card : ℝ) *
        ∑ i ∈ I, labelMass (P.filter (fun a => tag a = i)) q w t ^ 2 := by
      apply sum_le_sum
      intro t ht
      rw [labelMass_partition P I q tag w htag t]
      exact sq_sum_le_card_mul_sum_sq
    _ = (I.card : ℝ) * ∑ i ∈ I,
        ∑ t ∈ D, labelMass (P.filter (fun a => tag a = i)) q w t ^ 2 := by
      rw [← mul_sum, sum_comm]
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro i hi
      exact (labelEnergy_eq_sum_sq _ D q w
        (fun a ha => hq a (mem_filter.mp ha).1)).symm

theorem labelEnergy_nonneg (P : Finset α) (q : α → β) (w : α → ℝ) :
    0 ≤ labelEnergy P q w := by
  rw [labelEnergy_eq_sum_sq P (P.image q) q w (fun a ha => mem_image_of_mem q ha)]
  exact sum_nonneg (fun _ _ => sq_nonneg _)

end Labels

/-- The integer convolution energy appearing in the frozen theorem. -/
def weightedEnergy (X S : Finset ℤ) (ν : ℤ → ℝ) : ℝ :=
  ∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ S, ∑ w ∈ S,
    if x + z = y + w then ν z * ν w else 0

theorem weightedEnergy_eq_labelEnergy (X S : Finset ℤ) (ν : ℤ → ℝ) :
    weightedEnergy X S ν =
      labelEnergy (X.product S) (fun p => p.1 + p.2) (fun p => ν p.2) := by
  unfold weightedEnergy labelEnergy
  simp only [product_eq_sprod, sum_product]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm]

theorem weightedEnergy_nonneg (X S : Finset ℤ) (ν : ℤ → ℝ) :
    0 ≤ weightedEnergy X S ν := by
  rw [weightedEnergy_eq_labelEnergy]
  exact labelEnergy_nonneg _ _ _

/-- Energy of a mixture is bounded by its number of pieces times their energies. -/
theorem weightedEnergy_partition_le {ι : Type*} [DecidableEq ι]
    (X S : Finset ℤ) (I : Finset ι) (tag : ℤ → ι) (ν : ℤ → ℝ)
    (htag : ∀ z ∈ S, tag z ∈ I) :
    weightedEnergy X S ν ≤ (I.card : ℝ) *
      ∑ i ∈ I, weightedEnergy X (S.filter (fun z => tag z = i)) ν := by
  simp_rw [weightedEnergy_eq_labelEnergy]
  have hprod (i : ι) :
      (X.product S).filter (fun p => tag p.2 = i) =
        X.product (S.filter (fun z => tag z = i)) := by
    ext p
    simp only [product_eq_sprod, mem_filter, mem_product, and_assoc]
  simpa only [hprod] using labelEnergy_partition_le (X.product S) I
    (fun p => p.1 + p.2) (fun p => tag p.2) (fun p => ν p.2)
    (fun p hp => htag p.2 (mem_product.mp hp).2)

/-- Young's inequality in the mass normalization used here. -/
theorem weightedEnergy_le_card_mul_mass_sq (X S : Finset ℤ) (ν : ℤ → ℝ)
    (hν : ∀ z ∈ S, 0 ≤ ν z) :
    weightedEnergy X S ν ≤ (X.card : ℝ) * (∑ z ∈ S, ν z) ^ 2 := by
  have hpair (z w : ℤ) (hz : z ∈ S) (hw : w ∈ S) :
      (∑ x ∈ X, ∑ y ∈ X, if x + z = y + w then ν z * ν w else 0) ≤
        (X.card : ℝ) * (ν z * ν w) := by
    calc
      _ ≤ ∑ x ∈ X, ν z * ν w := by
        apply sum_le_sum
        intro x hx
        have heq (y : ℤ) : x + z = y + w ↔ x + z - w = y := by omega
        simp_rw [heq]
        rw [sum_ite_eq]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (hν z hz) (hν w hw)
      _ = _ := by simp
  unfold weightedEnergy
  simp_rw [sum_comm (s := X) (t := S)]
  calc
    _ ≤ ∑ z ∈ S, ∑ w ∈ S, (X.card : ℝ) * (ν z * ν w) :=
      sum_le_sum (fun z hz => sum_le_sum (fun w hw => hpair z w hz hw))
    _ = _ := by simp_rw [← mul_sum, ← sum_mul]; ring

/-- A bound on every atom bounds the convolution energy. -/
theorem weightedEnergy_le_max_atom (X S : Finset ℤ) (ν : ℤ → ℝ)
    (hν : ∀ z ∈ S, 0 ≤ ν z) (M : ℝ) (hM : 0 ≤ M)
    (hmax : ∀ z ∈ S, ν z ≤ M) :
    weightedEnergy X S ν ≤ (X.card : ℝ) ^ 2 * M * (∑ z ∈ S, ν z) := by
  have hterm (x y z : ℤ) (hz : z ∈ S) :
      (∑ w ∈ S, if x + z = y + w then ν z * ν w else 0) ≤ ν z * M := by
    have heq (w : ℤ) : x + z = y + w ↔ x + z - y = w := by omega
    simp_rw [heq]
    rw [sum_ite_eq]
    split_ifs with hw
    · exact mul_le_mul_of_nonneg_left (hmax _ hw) (hν z hz)
    · exact mul_nonneg (hν z hz) hM
  calc
    _ ≤ ∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ S, ν z * M :=
      sum_le_sum (fun x hx => sum_le_sum (fun y hy =>
        sum_le_sum (fun z hz => hterm x y z hz)))
    _ = _ := by simp only [← sum_mul, sum_const, nsmul_eq_mul]; ring

theorem weightedEnergy_one_eq_addEnergy (X S : Finset ℤ) :
    weightedEnergy X S (fun _ => 1) = (X.addEnergy S : ℝ) := by
  unfold weightedEnergy Finset.addEnergy
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    sum_product, one_mul]

theorem weightedEnergy_le_flat (X S : Finset ℤ) (ν : ℤ → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (hν : ∀ z ∈ S, 0 ≤ ν z ∧ ν z ≤ a) :
    weightedEnergy X S ν ≤ a ^ 2 * (X.addEnergy S : ℝ) := by
  rw [← weightedEnergy_one_eq_addEnergy]
  unfold weightedEnergy
  simp only [mul_sum]
  apply sum_le_sum
  intro x hx
  apply sum_le_sum
  intro y hy
  apply sum_le_sum
  intro z hz
  apply sum_le_sum
  intro w hw
  split_ifs
  · simpa only [one_mul, mul_one, pow_two] using
      mul_le_mul (hν z hz).2 (hν w hw).2 (hν w hw).1 ha
  · simp

end Submission.Obl.br3_weighted_integer_tree_inverse
