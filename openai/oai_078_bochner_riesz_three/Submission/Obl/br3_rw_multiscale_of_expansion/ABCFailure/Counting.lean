import Mathlib

namespace Submission.Obl.br3_rw_multiscale_of_expansion.ABCFailure

open Finset
open scoped BigOperators

/-- A finite arithmetic progression has the usual interval counting bound. -/
theorem arithmetic_interval_count (I : Finset ℕ) {a b x r : ℝ}
    (ha : 0 < a) (hr : 0 ≤ r) :
    ((I.filter (fun i : ℕ => |a * (i : ℝ) + b - x| ≤ r)).card : ℝ) ≤ 2 * r / a + 1 := by
  classical
  let S := I.filter (fun i : ℕ => |a * (i : ℝ) + b - x| ≤ r)
  by_cases hS : S.Nonempty
  · let lo := S.min' hS
    let hi := S.max' hS
    have hlo : lo ∈ S := min'_mem S hS
    have hhi : hi ∈ S := max'_mem S hS
    have hsub : S ⊆ Icc lo hi := by
      intro i hiS
      exact mem_Icc.mpr ⟨min'_le S i hiS, le_max' S i hiS⟩
    have hlohi : lo ≤ hi := min'_le S hi hhi
    have hcount : (S.card : ℝ) ≤ (hi : ℝ) + 1 - lo := by
      have hc := card_le_card hsub
      rw [Nat.card_Icc] at hc
      have hcR : (S.card : ℝ) ≤ ((hi + 1 - lo : ℕ) : ℝ) := Nat.cast_le.mpr hc
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hcR
      exact hcR
    have hvalLo := (mem_filter.mp hlo).2
    have hvalHi := (mem_filter.mp hhi).2
    have hspan : a * ((hi : ℝ) - lo) ≤ 2 * r := by
      linarith [(abs_le.mp hvalLo).1, (abs_le.mp hvalHi).2]
    have hspan' : (hi : ℝ) - lo ≤ 2 * r / a :=
      (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using hspan)
    change (S.card : ℝ) ≤ _
    linarith
  · change (S.card : ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hS, card_empty, Nat.cast_zero]
    positivity

/-- Integer labels for a union of equally spaced blocks. -/
def blockLabels (M L : ℕ) : Finset ℕ :=
  ((range M).product (range M)).image (fun p => p.1 * L + p.2)

theorem radix_injOn {L : ℕ} (hL : 0 < L) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 * L + p.2) {p | p.2 < L} := by
  intro p hp q hq h
  change p.1 * L + p.2 = q.1 * L + q.2 at h
  have hquot (v : ℕ × ℕ) (hv : v.2 < L) : (v.1 * L + v.2) / L = v.1 := by
    rw [mul_comm v.1 L, Nat.mul_add_div hL, Nat.div_eq_of_lt hv, add_zero]
  have hfirst : p.1 = q.1 := by
    rw [← hquot p hp, ← hquot q hq, h]
  exact Prod.ext hfirst (by simpa only [hfirst, Nat.add_left_cancel_iff] using h)

theorem blockLabels_card {M L : ℕ} (hM : 0 < M) (hML : M ≤ L) :
    (blockLabels M L).card = M ^ 2 := by
  have hL : 0 < L := hM.trans_le hML
  rw [blockLabels, card_image_of_injOn]
  · simp [sq]
  · intro p hp q hq h
    apply radix_injOn hL _ _ h
    · exact (mem_range.mp (mem_product.mp hp).2).trans_le hML
    · exact (mem_range.mp (mem_product.mp hq).2).trans_le hML

/-- The corresponding real set at grid scale `δ`. -/
noncomputable def blockSet (M L : ℕ) (δ : ℝ) : Finset ℝ := by
  classical
  exact (blockLabels M L).image (fun i : ℕ => (i : ℝ) * δ)

theorem blockSet_card {M L : ℕ} {δ : ℝ} (hM : 0 < M) (hML : M ≤ L) (hδ : 0 < δ) :
    (blockSet M L δ).card = M ^ 2 := by
  classical
  rw [blockSet, card_image_of_injective]
  · exact blockLabels_card hM hML
  · intro i j h
    exact Nat.cast_inj.mp (mul_right_cancel₀ hδ.ne' h)

theorem blockSet_fine_count (M L : ℕ) {δ x r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) :
    (((blockSet M L δ).filter (fun y => |y - x| ≤ r)).card : ℝ) ≤ 2 * r / δ + 1 := by
  classical
  rw [blockSet, filter_image]
  refine (Nat.cast_le.mpr (card_image_le)).trans ?_
  simpa only [add_zero, mul_comm] using
    arithmetic_interval_count (blockLabels M L) (a := δ) (b := 0) (x := x) (r := r) hδ hr

theorem blockSet_as_union (M L : ℕ) (δ : ℝ) :
    blockSet M L δ = (range M).biUnion
      (fun j : ℕ => (range M).image (fun i : ℕ => ((i * L + j : ℕ) : ℝ) * δ)) := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨k, hk, hky⟩ := mem_image.mp hy
    obtain ⟨⟨i, j⟩, hp, hpk⟩ := mem_image.mp hk
    obtain ⟨hi, hj⟩ := mem_product.mp hp
    apply mem_biUnion.mpr
    refine ⟨j, hj, mem_image.mpr ⟨i, hi, ?_⟩⟩
    simpa only [← hpk] using hky
  · intro hy
    obtain ⟨j, hj, hy⟩ := mem_biUnion.mp hy
    obtain ⟨i, hi, hiy⟩ := mem_image.mp hy
    apply mem_image.mpr
    exact ⟨i * L + j, mem_image.mpr ⟨(i, j), mem_product.mpr ⟨hi, hj⟩, rfl⟩, hiy⟩

theorem blockSet_coarse_count (M L : ℕ) {δ x r : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hr : 0 ≤ r) :
    (((blockSet M L δ).filter (fun y => |y - x| ≤ r)).card : ℝ) ≤
      M * (2 * r / ((L : ℝ) * δ) + 1) := by
  classical
  rw [blockSet_as_union, filter_biUnion]
  refine (Nat.cast_le.mpr (card_biUnion_le)).trans ?_
  push_cast
  calc
    _ ≤ ∑ _j ∈ range M, (2 * r / ((L : ℝ) * δ) + 1) := by
      apply sum_le_sum
      intro j hj
      rw [filter_image]
      refine (Nat.cast_le.mpr (card_image_le)).trans ?_
      simpa only [Nat.cast_add, Nat.cast_mul, mul_add, mul_comm, mul_left_comm, mul_assoc] using
        arithmetic_interval_count (range M)
          (a := (L : ℝ) * δ) (b := (j : ℝ) * δ) (x := x) (r := r)
          (mul_pos (Nat.cast_pos.mpr hL) hδ) hr
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]

end Submission.Obl.br3_rw_multiscale_of_expansion.ABCFailure
