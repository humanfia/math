import Submission.Obl.br3_rw_multiscale_of_expansion.ABCFailure.Frostman

namespace Submission.Obl.br3_rw_multiscale_of_expansion.ABCFailure

open Finset

def aLabels (M : ℕ) : Finset ℕ :=
  ((range (M ^ 2)).product (range M)).image (fun p => p.1 * M ^ 2 + p.2)

noncomputable def A (M : ℕ) : Finset ℝ := by
  classical
  exact (aLabels M).image (fun i : ℕ => (i : ℝ) * delta M)

noncomputable def B (M : ℕ) : Finset ℝ := blockSet M (M ^ 3) (delta M)

theorem nat_le_square {M : ℕ} (hM : 0 < M) : M ≤ M ^ 2 := by
  calc
    M = M * 1 := by simp
    _ ≤ M * M := Nat.mul_le_mul_left M hM
    _ = M ^ 2 := by ring

theorem aLabels_card {M : ℕ} (hM : 0 < M) : (aLabels M).card = M ^ 3 := by
  rw [aLabels, card_image_of_injOn]
  · simp only [Finset.product_eq_sprod, Finset.card_product, Finset.card_range]
    ring
  · intro p hp q hq h
    apply radix_injOn (by positivity : 0 < M ^ 2) _ _ h
    · exact (mem_range.mp (mem_product.mp hp).2).trans_le (nat_le_square hM)
    · exact (mem_range.mp (mem_product.mp hq).2).trans_le (nat_le_square hM)

theorem A_card {M : ℕ} (hM : 0 < M) : (A M).card = M ^ 3 := by
  classical
  rw [A, card_image_of_injective]
  · exact aLabels_card hM
  · intro i j h
    exact Nat.cast_inj.mp (mul_right_cancel₀ (delta_pos hM).ne' h)

theorem B_card {M : ℕ} (hM : 0 < M) : (B M).card = M ^ 2 :=
  blockSet_card hM (nat_le_cube hM) (delta_pos hM)

theorem A_nonempty {M : ℕ} (hM : 0 < M) : (A M).Nonempty := by
  apply card_pos.mp
  rw [A_card hM]
  positivity

theorem B_nonempty {M : ℕ} (hM : 0 < M) : (B M).Nonempty := by
  apply card_pos.mp
  rw [B_card hM]
  positivity

theorem mem_A {M : ℕ} {x : ℝ} : x ∈ A M ↔
    ∃ i < M ^ 2, ∃ j < M, x = ((i : ℝ) * (M : ℝ) ^ 2 + j) * delta M := by
  classical
  simp only [A, aLabels, mem_image]
  constructor
  · rintro ⟨k, ⟨⟨i, j⟩, hp, rfl⟩, rfl⟩
    obtain ⟨hi, hj⟩ := mem_product.mp hp
    exact ⟨i, mem_range.mp hi, j, mem_range.mp hj, by push_cast; rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    refine ⟨i * M ^ 2 + j, ⟨(i, j), mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr hj⟩, rfl⟩, ?_⟩
    push_cast
    rfl

theorem mem_B {M : ℕ} {x : ℝ} : x ∈ B M ↔
    ∃ i < M, ∃ j < M, x = ((i : ℝ) * (M : ℝ) ^ 3 + j) * delta M := by
  classical
  simp only [B, blockSet, blockLabels, mem_image]
  constructor
  · rintro ⟨k, ⟨⟨i, j⟩, hp, rfl⟩, rfl⟩
    obtain ⟨hi, hj⟩ := mem_product.mp hp
    exact ⟨i, mem_range.mp hi, j, mem_range.mp hj, by push_cast; rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    refine ⟨i * M ^ 3 + j, ⟨(i, j), mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr hj⟩, rfl⟩, ?_⟩
    push_cast
    rfl

theorem radix_lt {i j U L : ℕ} (hi : i < U) (hj : j < L) : i * L + j < U * L := by
  have hh := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hi)
  nlinarith

theorem grid_mem_unit {M i : ℕ} (hM : 0 < M) (hi : i < M ^ 4) :
    (i : ℝ) * delta M ∈ Set.Icc (0 : ℝ) 1 := by
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hic : (i : ℝ) < (M : ℝ) ^ 4 := by exact_mod_cast hi
  refine ⟨by unfold delta; positivity, ?_⟩
  change (i : ℝ) * (1 / (M : ℝ) ^ 4) ≤ 1
  rw [mul_one_div]
  exact ((div_lt_one (pow_pos hm 4)).mpr hic).le

theorem A_unit {M : ℕ} (hM : 0 < M) {x : ℝ} (hx : x ∈ A M) :
    x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_A.mp hx
  have hbound := radix_lt hi (hj.trans_le (nat_le_square hM))
  have hpow : M ^ 2 * M ^ 2 = M ^ 4 := by ring
  rw [hpow] at hbound
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using grid_mem_unit hM hbound

theorem B_unit {M : ℕ} (hM : 0 < M) {x : ℝ} (hx : x ∈ B M) :
    x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_B.mp hx
  have hbound := radix_lt hi (hj.trans_le (nat_le_cube hM))
  have hpow : M * M ^ 3 = M ^ 4 := by ring
  rw [hpow] at hbound
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using grid_mem_unit hM hbound

theorem grid_separated {i j : ℕ} {δ : ℝ} (hδ : 0 < δ) (hne : i ≠ j) :
    δ ≤ |(i : ℝ) * δ - (j : ℝ) * δ| := by
  have hunit : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hh : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
      rw [abs_of_nonpos (by linarith : (i : ℝ) - j ≤ 0)]
      linarith
    · have hh : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hji
      rw [abs_of_nonneg (by linarith : 0 ≤ (i : ℝ) - j)]
      linarith
  rw [← sub_mul, abs_mul, abs_of_pos hδ]
  exact le_mul_of_one_le_left hδ.le hunit

theorem grid_image_separated (I : Finset ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ x ∈ I.image (fun i : ℕ => (i : ℝ) * δ),
    ∀ y ∈ I.image (fun i : ℕ => (i : ℝ) * δ), x ≠ y → δ ≤ |x - y| := by
  classical
  intro x hx y hy hne
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  exact grid_separated hδ (by intro h; subst j; exact hne rfl)

theorem A_separated {M : ℕ} (hM : 0 < M) :
    ∀ x ∈ A M, ∀ y ∈ A M, x ≠ y → delta M ≤ |x - y| :=
  grid_image_separated (aLabels M) (delta_pos hM)

theorem B_separated {M : ℕ} (hM : 0 < M) :
    ∀ x ∈ B M, ∀ y ∈ B M, x ≠ y → delta M ≤ |x - y| :=
  grid_image_separated (blockLabels M (M ^ 3)) (delta_pos hM)

end Submission.Obl.br3_rw_multiscale_of_expansion.ABCFailure
