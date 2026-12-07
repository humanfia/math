import Mathlib
import Submission.Lib.BR3ABCEnergy

set_option linter.unusedVariables false

namespace Submission.Obl.br3_regular_rounded_affine_bit_capture

open scoped BigOperators

/-- Heavy bits contained in complete source blocks are paid for by the increase
of the source profile across those blocks. -/
theorem heavy_bits_in_blocks (f : ℕ → ℝ) (hf : Monotone f)
    {β : ℝ} (hβ : 0 ≤ β) {r a b : ℕ} (hr : 0 < r) (hab : a ≤ b)
    (W : Finset ℕ)
    (hW : ∀ k ∈ W, a ≤ k / r ∧ k / r < b)
    (hheavy : ∀ k ∈ W, β * r ≤ f (k / r + 1) - f (k / r)) :
    β * (W.card : ℝ) ≤ f b - f a := by
  classical
  let Q := W.image (fun k => k / r)
  have hsub : W ⊆ Submission.Lib.BR3ABCEnergy.blockBits r Q := by
    intro k hk
    refine Finset.mem_biUnion.mpr ⟨k / r, Finset.mem_image.mpr ⟨k, hk, rfl⟩, ?_⟩
    exact Finset.mem_Ico.mpr ⟨Nat.mul_div_le k r, Nat.lt_mul_div_succ k hr⟩
  have hcard : W.card ≤ r * Q.card := by
    simpa only [Submission.Lib.BR3ABCEnergy.blockBits_card] using Finset.card_le_card hsub
  have hQI : Q ⊆ Finset.Ico a b := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_Ico.mpr (hW k hk)
  calc
    β * (W.card : ℝ) ≤ β * ((r : ℝ) * Q.card) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hβ
    _ = ∑ q ∈ Q, β * r := by simp; ring
    _ ≤ ∑ q ∈ Q, (f (q + 1) - f q) := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
      exact hheavy k hk
    _ ≤ ∑ q ∈ Finset.Ico a b, (f (q + 1) - f q) :=
      Finset.sum_le_sum_of_subset_of_nonneg hQI (by
        intro q hq hqQ
        exact sub_nonneg.mpr (hf (Nat.le_succ q)))
    _ = f b - f a := Finset.sum_Ico_sub f hab

/-- In one shifted target window, at most one incomplete source block is
discarded at its right endpoint. -/
theorem heavy_bits_in_window (f : ℕ → ℝ) (hf : Monotone f)
    {β : ℝ} (hβ : 0 ≤ β) {r a b p : ℕ} (hr : 0 < r) (hab : a ≤ b)
    (W : Finset ℕ)
    (hW : ∀ k ∈ W, a ≤ k + p ∧ k + p < b)
    (hheavy : ∀ k ∈ W, β * r ≤ f (k / r + 1) - f (k / r)) :
    β * (W.card : ℝ) ≤ f ((b - p) / r) - f ((a - p) / r) + β * r := by
  classical
  let U := W.filter (fun k => k < r * ((b - p) / r))
  let V := W \ U
  have hUW : U ⊆ W := Finset.filter_subset _ _
  have hUV : U.card + V.card = W.card := by
    simpa only [V, Nat.add_comm] using Finset.card_sdiff_add_card_eq_card hUW
  have hU : β * (U.card : ℝ) ≤ f ((b - p) / r) - f ((a - p) / r) := by
    apply heavy_bits_in_blocks f hf hβ hr
      (Nat.div_le_div_right (Nat.sub_le_sub_right hab p)) U
    · intro k hk
      have hkW := hW k (Finset.mem_filter.mp hk).1
      constructor
      · exact Nat.div_le_div_right (by omega)
      · apply (Nat.div_lt_iff_lt_mul hr).mpr
        simpa only [Nat.mul_comm] using (Finset.mem_filter.mp hk).2
    · intro k hk
      exact hheavy k (hUW hk)
  have hVI : V ⊆ Finset.Ico (r * ((b - p) / r)) (r * ((b - p) / r) + r) := by
    intro k hk
    obtain ⟨hkW, hkU⟩ := Finset.mem_sdiff.mp hk
    have hkWin := hW k hkW
    have hkge : r * ((b - p) / r) ≤ k := by
      by_contra h
      exact hkU (Finset.mem_filter.mpr ⟨hkW, by omega⟩)
    have hb := Nat.lt_mul_div_succ (b - p) hr
    rw [Nat.mul_add, Nat.mul_one] at hb
    have hkb : k < b - p := by omega
    exact Finset.mem_Ico.mpr ⟨hkge, by omega⟩
  have hVcard : V.card ≤ r := by
    simpa only [Nat.card_Ico, Nat.add_sub_cancel_left] using Finset.card_le_card hVI
  have hV : β * (V.card : ℝ) ≤ β * r :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hVcard) hβ
  have hUVR : (U.card : ℝ) + V.card = W.card := by exact_mod_cast hUV
  nlinarith

/-- Accounting of all shifted heavy bits outside the designated target levels.
The only combinatorial loss is at most `r` bits per target level. -/
theorem missing_heavy_bits_le (f : ℕ → ℝ) (hf : Monotone f)
    {β : ℝ} (hβ : 0 ≤ β) {r m l p : ℕ} (hr : 0 < r) (hm : 0 < m)
    (W J : Finset ℕ)
    (hheavy : ∀ k ∈ W, β * r ≤ f (k / r + 1) - f (k / r)) :
    β * (((((W.image (fun k => k + p)) ∩ Finset.range (m * l)) \
      (J.biUnion (fun j => Finset.Ico (m * j) (m * (j + 1))))).card : ℝ)) ≤
      (∑ j ∈ Finset.range l \ J,
        (f ((m * (j + 1) - p) / r) - f ((m * j - p) / r))) + β * r * l := by
  classical
  let A := Finset.range l \ J
  let U := fun j => W.filter (fun k => m * j ≤ k + p ∧ k + p < m * (j + 1))
  let S := (((W.image (fun k => k + p)) ∩ Finset.range (m * l)) \
    (J.biUnion (fun j => Finset.Ico (m * j) (m * (j + 1)))))
  have hsub : S ⊆ A.biUnion (fun j => (U j).image (fun k => k + p)) := by
    intro q hq
    obtain ⟨hq, hqJ⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hqW, hqn⟩ := Finset.mem_inter.mp hq
    have hql := (Nat.div_lt_iff_lt_mul hm).mpr (by
      simpa only [Nat.mul_comm] using Finset.mem_range.mp hqn)
    have hqlo := Nat.mul_div_le q m
    have hqhi := Nat.lt_mul_div_succ q hm
    have hqnotJ : q / m ∉ J := by
      intro hqmem
      exact hqJ (Finset.mem_biUnion.mpr
        ⟨q / m, hqmem, Finset.mem_Ico.mpr ⟨hqlo, hqhi⟩⟩)
    refine Finset.mem_biUnion.mpr
      ⟨q / m, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hql, hqnotJ⟩, ?_⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hqW
    exact Finset.mem_image.mpr
      ⟨k, Finset.mem_filter.mpr ⟨hk, hqlo, hqhi⟩, rfl⟩
  have hcard : S.card ≤ ∑ j ∈ A, (U j).card := by
    calc
      _ ≤ (A.biUnion (fun j => (U j).image (fun k => k + p))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ j ∈ A, ((U j).image (fun k => k + p)).card := Finset.card_biUnion_le
      _ ≤ ∑ j ∈ A, (U j).card := Finset.sum_le_sum (by
        intro j hj
        exact Finset.card_image_le)
  have hAl : A.card ≤ l := by
    exact (Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_range l)
  calc
    β * (S.card : ℝ) ≤ β * ∑ j ∈ A, ((U j).card : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hβ
    _ = ∑ j ∈ A, β * ((U j).card : ℝ) := Finset.mul_sum ..
    _ ≤ ∑ j ∈ A,
        (f ((m * (j + 1) - p) / r) - f ((m * j - p) / r) + β * r) := by
      apply Finset.sum_le_sum
      intro j hj
      apply heavy_bits_in_window f hf hβ hr
        (Nat.mul_le_mul_left m (Nat.le_succ j)) (U j)
      · intro k hk
        exact (Finset.mem_filter.mp hk).2
      · intro k hk
        exact hheavy k (Finset.mem_filter.mp hk).1
    _ = (∑ j ∈ A,
        (f ((m * (j + 1) - p) / r) - f ((m * j - p) / r))) +
        β * r * A.card := by rw [Finset.sum_add_distrib]; simp; ring
    _ ≤ _ := by
      gcongr

end Submission.Obl.br3_regular_rounded_affine_bit_capture
