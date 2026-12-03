import Submission.Obl.br3_rw_multiscale_of_expansion.ABCFailure.Sets

namespace Submission.Obl.br3_rw_multiscale_of_expansion.ABCFailure

open Finset

noncomputable def remainder (M i j i' j' j₁ : ℕ) : ℝ :=
  j₁ + ((i : ℝ) * j' + (j : ℝ) * i') / M + (j : ℝ) * j' / (M : ℝ) ^ 4

theorem remainder_bounds {M i j i' j' j₁ : ℕ} (hM : 0 < M)
    (hi : i < M) (hj : j < M) (hi' : i' < M) (hj' : j' < M) (hj₁ : j₁ < M) :
    0 ≤ remainder M i j i' j' j₁ ∧ remainder M i j i' j' j₁ < 3 * M := by
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hm1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from hM)
  have hiR : (i : ℝ) ≤ M := by exact_mod_cast hi.le
  have hi'R : (i' : ℝ) ≤ M := by exact_mod_cast hi'.le
  have hjR : (j : ℝ) + 1 ≤ M := by exact_mod_cast Nat.succ_le_of_lt hj
  have hj'R : (j' : ℝ) + 1 ≤ M := by exact_mod_cast Nat.succ_le_of_lt hj'
  have hj₁R : (j₁ : ℝ) + 1 ≤ M := by exact_mod_cast Nat.succ_le_of_lt hj₁
  have hterm1 : (i : ℝ) * j' / M ≤ j' := by
    apply (div_le_iff₀ hm).mpr
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hiR (Nat.cast_nonneg (α := ℝ) j')
  have hterm2 : (j : ℝ) * i' / M ≤ j := by
    apply (div_le_iff₀ hm).mpr
    exact mul_le_mul_of_nonneg_left hi'R (Nat.cast_nonneg (α := ℝ) j)
  have hprod : (j : ℝ) * j' ≤ (M : ℝ) ^ 2 := by
    have hh := mul_le_mul (show (j : ℝ) ≤ M by linarith)
      (show (j' : ℝ) ≤ M by linarith) (Nat.cast_nonneg (α := ℝ) j') hm.le
    nlinarith
  have hlast : (j : ℝ) * j' / (M : ℝ) ^ 4 ≤ 1 := by
    apply (div_le_one (pow_pos hm 4)).mpr
    exact hprod.trans (pow_le_pow_right₀ hm1 (by decide : 2 ≤ 4))
  constructor
  · unfold remainder
    positivity
  · unfold remainder
    rw [add_div]
    linarith

theorem projection_formula {M : ℕ} (hM : 0 < M) (i j i' j' i₁ j₁ : ℕ) :
    ((((i₁ : ℝ) * (M : ℝ) ^ 2 + j₁) * delta M +
      (((i : ℝ) * (M : ℝ) ^ 3 + j) * delta M) *
        (((i' : ℝ) * (M : ℝ) ^ 3 + j') * delta M)) / delta M) =
      ((i₁ + i * i' : ℕ) : ℝ) * (M : ℝ) ^ 2 + remainder M i j i' j' j₁ := by
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  unfold remainder delta
  push_cast
  field_simp [hm]
  ring

noncomputable def binCover (M : ℕ) : Finset ℤ :=
  ((range (2 * M ^ 2)).product (Ico (0 : ℤ) (3 * M))).image
    (fun p : ℕ × ℤ => (p.1 : ℤ) * (M : ℤ) ^ 2 + p.2)

theorem binCover_card (M : ℕ) : (binCover M).card ≤ 6 * M ^ 3 := by
  have htoNat : ((3 : ℤ) * M).toNat = 3 * M := by
    exact_mod_cast Int.toNat_natCast (3 * M)
  calc
    _ ≤ ((range (2 * M ^ 2)).product (Ico (0 : ℤ) (3 * M))).card := card_image_le
    _ = _ := by
      simp only [product_eq_sprod, card_product, card_range, Int.card_Ico,
        sub_zero, htoNat]
      ring

theorem projection_mem_binCover {M : ℕ} (hM : 0 < M) {c x y : ℝ}
    (hc : c ∈ B M) (hx : x ∈ A M) (hy : y ∈ B M) :
    ⌊(x + c * y) / delta M⌋ ∈ binCover M := by
  classical
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_B.mp hc
  obtain ⟨i₁, hi₁, j₁, hj₁, rfl⟩ := mem_A.mp hx
  obtain ⟨i', hi', j', hj', rfl⟩ := mem_B.mp hy
  have hprod : i * i' < M ^ 2 := by
    calc
      i * i' ≤ i * M := Nat.mul_le_mul_left i hi'.le
      _ < M * M := Nat.mul_lt_mul_of_pos_right hi hM
      _ = _ := by ring
  have hu : i₁ + i * i' < 2 * M ^ 2 := by omega
  have hb := remainder_bounds hM hi hj hi' hj' hj₁
  have hv : ⌊remainder M i j i' j' j₁⌋ ∈ Ico (0 : ℤ) (3 * M) := by
    apply mem_Ico.mpr
    constructor
    · exact Int.floor_nonneg.mpr hb.1
    · exact Int.floor_lt.mpr (by exact_mod_cast hb.2)
  apply mem_image.mpr
  refine ⟨(i₁ + i * i', ⌊remainder M i j i' j' j₁⌋),
    mem_product.mpr ⟨mem_range.mpr hu, hv⟩, ?_⟩
  rw [projection_formula hM]
  have hcast : ((i₁ + i * i' : ℕ) : ℝ) * (M : ℝ) ^ 2 =
      (((i₁ + i * i' : ℕ) : ℤ) * (M : ℤ) ^ 2 : ℤ) := by push_cast; rfl
  rw [hcast, Int.floor_intCast_add]

theorem projection_card_le {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : c ∈ B M) :
    (((A M).product (B M)).image (fun p => ⌊(p.1 + c * p.2) / delta M⌋)).card ≤ 6 * M ^ 3 := by
  classical
  apply (card_le_card ?_).trans (binCover_card M)
  intro z hz
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
  exact projection_mem_binCover hM hc (mem_product.mp hp).1 (mem_product.mp hp).2

end Submission.Obl.br3_rw_multiscale_of_expansion.ABCFailure
