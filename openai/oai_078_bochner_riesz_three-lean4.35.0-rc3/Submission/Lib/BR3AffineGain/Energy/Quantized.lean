import Submission.Lib.BR3AffineGain.Energy.Finite
import Submission.Lib.BR3ScalarExpansion.Part0

-- Adapted from same-workspace o005, x0114 39f5d59, Submission/Obl/br3_ren_wang/QuantizedEnergy.lean.

/-! Converting real affine projection collisions to unweighted integer energy. -/

namespace Submission.Lib.BR3AffineGain.Energy

open Finset
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP

/-- The two possible carry values when adding rounded real coordinates. -/
theorem grid_sum_mem (δ a b : ℝ) :
    realGridIndex δ a + realGridIndex δ b ∈
      Finset.Icc (realGridIndex δ (a + b) - 1) (realGridIndex δ (a + b)) := by
  unfold realGridIndex
  rw [add_div]
  exact mem_Icc.mpr ⟨Int.le_floor_add_floor _ _, Int.le_floor_add _ _⟩

/-- Rounding the summands separately loses at most two in projection energy,
while retaining the multiplicities of the original points. -/
theorem affine_collisions_le_integer_sum_collisions (A B : Finset ℝ) (δ c : ℝ) :
    collisions (A ×ˢ B) (fun p => realGridIndex δ (p.1 + c * p.2)) ≤
      2 * collisions (A ×ˢ B)
        (fun p => realGridIndex δ p.1 + realGridIndex δ (c * p.2)) := by
  classical
  apply collisions_le_of_fiber_image
  intro z hz
  refine (card_le_card (t := Finset.Icc (z - 1) z) ?_).trans ?_
  · intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
    have h := grid_sum_mem δ p.1 (c * p.2)
    simpa only [(mem_filter.mp hp).2] using h
  · simp [Int.card_Icc]

/-- Bounded multiplicities of the rounded second coordinate suffice for an
ordinary, unweighted integer additive-energy bound. -/
theorem integer_sum_collisions_le_addEnergy {A B : Finset ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hAsep : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → δ ≤ dist a a')
    (c : ℝ) (K : ℕ)
    (hK : ∀ z : ℤ, (B.filter (fun b => realGridIndex δ (c * b) = z)).card ≤ K) :
    collisions (A ×ˢ B)
      (fun p => realGridIndex δ p.1 + realGridIndex δ (c * p.2)) ≤
      K ^ 2 * (A.image (realGridIndex δ)).addEnergy
        (B.image (fun b => realGridIndex δ (c * b))) := by
  classical
  let F : ℝ × ℝ → ℤ × ℤ := fun p =>
    (realGridIndex δ p.1, realGridIndex δ (c * p.2))
  let add : ℤ × ℤ → ℤ := fun p => p.1 + p.2
  have hfirst (z : ℤ) : (A.filter (fun a => realGridIndex δ a = z)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha a' ha'
    exact realGridIndex_injective hδ hAsep (mem_filter.mp ha).1 (mem_filter.mp ha').1
      ((mem_filter.mp ha).2.trans (mem_filter.mp ha').2.symm)
  have hF (z : ℤ × ℤ) : ((A ×ˢ B).filter (fun p => F p = z)).card ≤ K := by
    have heq : (A ×ˢ B).filter (fun p => F p = z) =
        (A.filter (fun a => realGridIndex δ a = z.1)) ×ˢ
          (B.filter (fun b => realGridIndex δ (c * b) = z.2)) := by
      ext p
      simp only [mem_filter, mem_product, F, Prod.ext_iff]
      tauto
    rw [heq, card_product]
    simpa only [one_mul] using Nat.mul_le_mul (hfirst z.1) (hK z.2)
  have himage : (A ×ˢ B).image F = (A.image (realGridIndex δ)) ×ˢ
      (B.image (fun b => realGridIndex δ (c * b))) := by
    exact prodMap_image_product (realGridIndex δ)
      (fun b => realGridIndex δ (c * b)) A B
  have hcomp := collisions_comp_le (A ×ˢ B) F add K (fun z _ => hF z)
  have henergy : collisions ((A ×ˢ B).image F) add =
      (A.image (realGridIndex δ)).addEnergy
        (B.image (fun b => realGridIndex δ (c * b))) := by
    rw [himage]
    exact (addEnergy_eq_card_filter _ _).symm
  simpa only [henergy, F, add, Function.comp_def] using hcomp

theorem affine_collisions_le_addEnergy {A B : Finset ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hAsep : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → δ ≤ dist a a')
    (c : ℝ) (K : ℕ)
    (hK : ∀ z : ℤ, (B.filter (fun b => realGridIndex δ (c * b) = z)).card ≤ K) :
    collisions (A ×ˢ B) (fun p => realGridIndex δ (p.1 + c * p.2)) ≤
      2 * K ^ 2 * (A.image (realGridIndex δ)).addEnergy
        (B.image (fun b => realGridIndex δ (c * b))) := by
  have hcomp := integer_sum_collisions_le_addEnergy hδ hAsep c K hK
  exact (affine_collisions_le_integer_sum_collisions A B δ c).trans
    (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hcomp)

/-- A contracted separated set has at most `4 / c` original points in each
rounded cell. -/
theorem scaled_rounding_fiber_bound {B : Finset ℝ} {δ c : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hBsep : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → δ ≤ dist b b') (z : ℤ) :
    ((B.filter (fun b => realGridIndex δ (c * b) = z)).card : ℝ) * c ≤ 4 := by
  classical
  let S := B.filter (fun b => realGridIndex δ (c * b) = z)
  by_cases hS : S.Nonempty
  · obtain ⟨b₀, hb₀⟩ := hS
    have hball (b : ℝ) (hb : b ∈ S) : dist b b₀ ≤ δ / c := by
      have he := realGridIndex_error hδ (c * b)
      have he₀ := realGridIndex_error hδ (c * b₀)
      rw [(mem_filter.mp hb).2] at he
      rw [(mem_filter.mp hb₀).2] at he₀
      have hab : |c * b - c * b₀| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [← mul_sub, abs_mul, abs_of_pos hc] at hab
      rw [Real.dist_eq]
      exact (le_div_iff₀ hc).mpr (by nlinarith)
    have hpack := real_separated_ball_card hδ (div_nonneg hδ.le hc.le) S
      (fun b hb b' hb' hne => hBsep b (mem_filter.mp hb).1
        b' (mem_filter.mp hb').1 hne) hball
    have hmul := mul_le_mul_of_nonneg_right hpack hc.le
    have heq : (2 * (δ / c) + 2 * δ) * c = 2 * δ + 2 * δ * c := by
      field_simp
    rw [heq] at hmul
    have h : ((S.card : ℝ) * c) * δ ≤ 4 * δ := by nlinarith
    exact (mul_le_mul_iff_left₀ hδ).mp h
  · have hzero : S = ∅ := not_nonempty_iff_eq_empty.mp hS
    change (S.card : ℝ) * c ≤ 4
    simp [hzero]

/-- Removing the multiplicities of contracted coordinates costs at most
`25 / c²` in the integer sum collision count. -/
theorem scaled_integer_sum_collisions_le_addEnergy {A B : Finset ℝ} {δ c : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hAsep : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → δ ≤ dist a a')
    (hBsep : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → δ ≤ dist b b') :
    c ^ 2 * (collisions (A ×ˢ B)
      (fun p => realGridIndex δ p.1 + realGridIndex δ (c * p.2)) : ℝ) ≤
      25 * ((A.image (realGridIndex δ)).addEnergy
        (B.image (fun b => realGridIndex δ (c * b))) : ℝ) := by
  classical
  let K : ℕ := ⌈4 / c⌉₊
  have hceil : 4 ≤ (K : ℝ) * c := (div_le_iff₀ hc).mp (Nat.le_ceil (4 / c))
  have hK (z : ℤ) : (B.filter (fun b => realGridIndex δ (c * b) = z)).card ≤ K := by
    have h := (scaled_rounding_fiber_bound hδ hc hc1 hBsep z).trans hceil
    have h' := (mul_le_mul_iff_left₀ hc).mp h
    exact_mod_cast h'
  have hKc : (K : ℝ) * c ≤ 5 := by
    have h := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (show 0 ≤ 4 / c by positivity)).le hc.le
    rw [add_mul, div_mul_cancel₀ _ hc.ne', one_mul] at h
    exact h.trans (by linarith)
  have henergy : (collisions (A ×ˢ B)
      (fun p => realGridIndex δ p.1 + realGridIndex δ (c * p.2)) : ℝ) ≤
      (K : ℝ) ^ 2 * ((A.image (realGridIndex δ)).addEnergy
        (B.image (fun b => realGridIndex δ (c * b))) : ℝ) := by
    exact_mod_cast integer_sum_collisions_le_addEnergy hδ hAsep c K hK
  have hsq : ((K : ℝ) * c) ^ 2 ≤ 25 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg K) hc.le]
  have h := mul_le_mul_of_nonneg_left henergy (sq_nonneg c)
  nlinarith [mul_le_mul_of_nonneg_right hsq
    (Nat.cast_nonneg ((A.image (realGridIndex δ)).addEnergy
      (B.image (fun b => realGridIndex δ (c * b)))))]

/-- A real affine projection collision bound transfers to ordinary integer
additive energy with the explicit loss `50 / c²`. -/
theorem scaled_affine_collisions_le_addEnergy {A B : Finset ℝ} {δ c : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hAsep : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → δ ≤ dist a a')
    (hBsep : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → δ ≤ dist b b') :
    c ^ 2 * (collisions (A ×ˢ B)
      (fun p => realGridIndex δ (p.1 + c * p.2)) : ℝ) ≤
      50 * ((A.image (realGridIndex δ)).addEnergy
        (B.image (fun b => realGridIndex δ (c * b))) : ℝ) := by
  have hround : (collisions (A ×ˢ B)
      (fun p => realGridIndex δ (p.1 + c * p.2)) : ℝ) ≤
      2 * (collisions (A ×ˢ B)
        (fun p => realGridIndex δ p.1 + realGridIndex δ (c * p.2)) : ℝ) := by
    exact_mod_cast affine_collisions_le_integer_sum_collisions A B δ c
  have henergy := scaled_integer_sum_collisions_le_addEnergy hδ hc hc1 hAsep hBsep
  nlinarith [mul_le_mul_of_nonneg_left hround (sq_nonneg c)]

end Submission.Lib.BR3AffineGain.Energy
