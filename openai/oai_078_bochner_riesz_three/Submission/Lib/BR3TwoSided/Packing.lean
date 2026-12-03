/- Adapted from: here:o161

Promoted from accepted o034, `Submission/Obl/br3_discrete_high_low/Packing.lean`;
used for the separation-scale cardinal cap and elementary floor counts.
-/

import Submission.Lib.BR3Incidence

namespace Submission.Lib.BR3TwoSided.Packing

open scoped BigOperators

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A square grid at one quarter of the separation scale. -/
noncomputable def packingCell (ρ : ℝ) (x : Plane) : ℤ × ℤ :=
  (⌊4 * x 0 / ρ⌋, ⌊4 * x 1 / ρ⌋)

theorem packingCell_injective {ρ : ℝ} (hρ : 0 < ρ) (S : Finset Plane)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y) :
    Set.InjOn (packingCell ρ) (S : Set Plane) := by
  intro x hx y hy hc
  by_contra hne
  have h₀ := Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.fst hc)
  have h₁ := Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.snd hc)
  have hclose (i : Fin 2)
      (h : |4 * x i / ρ - 4 * y i / ρ| < 1) : |x i - y i| < ρ / 4 := by
    have heq : 4 * x i / ρ - 4 * y i / ρ = (4 / ρ) * (x i - y i) := by ring
    rw [heq, abs_mul, abs_of_pos (div_pos (by norm_num) hρ)] at h
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    have hh := (mul_lt_mul_iff_right₀ hρ).mpr h
    field_simp at hh
    nlinarith
  have h0 := hclose 0 h₀
  have h1 := hclose 1 h₁
  have hd := Submission.Lib.BR3Incidence.plane_dist_le x y
  have hs := hsep x hx y hy hne
  linarith

theorem cast_card_Icc_floor_le {a b : ℝ} (hab : a ≤ b) :
    ((Finset.Icc ⌊a⌋ ⌊b⌋).card : ℝ) ≤ b - a + 2 := by
  have hf : ⌊a⌋ ≤ ⌊b⌋ := Int.floor_mono hab
  have hz : 0 ≤ ⌊b⌋ + 1 - ⌊a⌋ := by omega
  have hcast : ((⌊b⌋ + 1 - ⌊a⌋).toNat : ℝ) = ((⌊b⌋ + 1 - ⌊a⌋ : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hz
  rw [Int.card_Icc, hcast]
  push_cast
  have hlow := Int.lt_floor_add_one a
  have hhigh := Int.floor_le b
  linarith

theorem separated_rectangle_card {ρ a b c d : ℝ} (hρ : 0 < ρ)
    (hab : a ≤ b) (hcd : c ≤ d) (S : Finset Plane)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y)
    (hbox : ∀ x ∈ S, a ≤ x 0 ∧ x 0 ≤ b ∧ c ≤ x 1 ∧ x 1 ≤ d) :
    (S.card : ℝ) ≤ (4 * (b - a) / ρ + 2) * (4 * (d - c) / ρ + 2) := by
  classical
  let A : Finset ℤ := Finset.Icc ⌊4 * a / ρ⌋ ⌊4 * b / ρ⌋
  let B : Finset ℤ := Finset.Icc ⌊4 * c / ρ⌋ ⌊4 * d / ρ⌋
  have hsub : S.image (packingCell ρ) ⊆ A ×ˢ B := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨ha, hb, hc, hd⟩ := hbox x hx
    apply Finset.mem_product.mpr
    constructor
    · exact Finset.mem_Icc.mpr ⟨Int.floor_mono (by gcongr), Int.floor_mono (by gcongr)⟩
    · exact Finset.mem_Icc.mpr ⟨Int.floor_mono (by gcongr), Int.floor_mono (by gcongr)⟩
  have hcard : (S.card : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by
    have hh := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (packingCell_injective hρ S hsep),
      Finset.card_product] at hh
    exact_mod_cast hh
  have hA : (A.card : ℝ) ≤ 4 * (b - a) / ρ + 2 := by
    have hh := cast_card_Icc_floor_le (a := 4 * a / ρ) (b := 4 * b / ρ) (by gcongr)
    convert hh using 1 <;> ring
  have hB : (B.card : ℝ) ≤ 4 * (d - c) / ρ + 2 := by
    have hh := cast_card_Icc_floor_le (a := 4 * c / ρ) (b := 4 * d / ρ) (by gcongr)
    convert hh using 1 <;> ring
  exact hcard.trans (mul_le_mul hA hB (Nat.cast_nonneg _) (by positivity))

theorem coordinate_dist_le (x z : Plane) (i : Fin 2) : |x i - z i| ≤ dist x z := by
  have hh := Submission.Lib.BR3Incidence.plane_dist_sq x z
  have h0 := sq_nonneg (x 0 - z 0)
  have h1 := sq_nonneg (x 1 - z 1)
  have hn := dist_nonneg (x := x) (y := z)
  fin_cases i
  · change |x 0 - z 0| ≤ dist x z
    nlinarith [sq_abs (x 0 - z 0), abs_nonneg (x 0 - z 0)]
  · change |x 1 - z 1| ≤ dist x z
    nlinarith [sq_abs (x 1 - z 1), abs_nonneg (x 1 - z 1)]

/-- Planar packing with an explicit constant, valid above the separation scale. -/
theorem separated_ball_card {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (S : Finset Plane) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y)
    (z : Plane) :
    ((S.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ 100 * (r / ρ) ^ 2 := by
  classical
  have hr : 0 < r := hρ.trans_le hρr
  have hsub : ∀ x ∈ S.filter (fun x => dist x z ≤ r),
      z 0 - r ≤ x 0 ∧ x 0 ≤ z 0 + r ∧ z 1 - r ≤ x 1 ∧ x 1 ≤ z 1 + r := by
    intro x hx
    have hd := (Finset.mem_filter.mp hx).2
    have h0 := abs_le.mp ((coordinate_dist_le x z 0).trans hd)
    have h1 := abs_le.mp ((coordinate_dist_le x z 1).trans hd)
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  have hb := separated_rectangle_card hρ (by linarith : z 0 - r ≤ z 0 + r)
    (by linarith : z 1 - r ≤ z 1 + r) (S.filter (fun x => dist x z ≤ r))
    (fun x hx y hy hne => hsep x (Finset.mem_filter.mp hx).1 y
      (Finset.mem_filter.mp hy).1 hne) hsub
  have hratio : 1 ≤ r / ρ := (le_div_iff₀ hρ).mpr (by linarith)
  calc
    _ ≤ (8 * (r / ρ) + 2) ^ 2 := by convert hb using 1 <;> ring
    _ ≤ 100 * (r / ρ) ^ 2 := by nlinarith

end Submission.Lib.BR3TwoSided.Packing
