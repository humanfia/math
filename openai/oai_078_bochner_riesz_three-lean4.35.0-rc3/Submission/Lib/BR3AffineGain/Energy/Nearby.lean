import Submission.Lib.BR3AffineGain.Energy.Quantized

-- Adapted from same-workspace o005, x0114 39f5d59, Submission/Obl/br3_ren_wang/NearbyCollisions.lean.

namespace Submission.Lib.BR3AffineGain.Energy

open Finset
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP

/-- A symmetric relation of degree at most `D` costs at most `D` in a
nonnegative weighted collision sum. -/
theorem symmetric_relation_sum_le {Y : Type*} [DecidableEq Y]
    (S : Finset Y) (w : Y → ℕ) (R : Y → Y → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (D : ℕ)
    (hdegree : ∀ x ∈ S, (S.filter (R x)).card ≤ D) :
    (∑ x ∈ S, ∑ y ∈ S, if R x y then w x * w y else 0) ≤
      D * ∑ x ∈ S, w x ^ 2 := by
  have hleft : (∑ x ∈ S, ∑ y ∈ S, if R x y then w x ^ 2 else 0) ≤
      D * ∑ x ∈ S, w x ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    calc
      _ = (S.filter (R x)).card * w x ^ 2 := by simp [← sum_filter]
      _ ≤ _ := Nat.mul_le_mul_right _ (hdegree x hx)
  have hswap : (∑ x ∈ S, ∑ y ∈ S, if R x y then w y ^ 2 else 0) =
      ∑ x ∈ S, ∑ y ∈ S, if R x y then w x ^ 2 else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    simp only [hsymm y x]
  have hsum :
      (∑ x ∈ S, ∑ y ∈ S, 2 * (if R x y then w x * w y else 0)) ≤
      ∑ x ∈ S, ∑ y ∈ S,
        ((if R x y then w x ^ 2 else 0) + (if R x y then w y ^ 2 else 0)) := by
    apply sum_le_sum
    intro x hx
    apply sum_le_sum
    intro y hy
    split_ifs
    · simpa only [mul_assoc] using two_mul_le_add_sq (w x) (w y)
    · simp
  simp only [← mul_sum, sum_add_distrib] at hsum
  rw [hswap] at hsum
  have h := hsum.trans (Nat.add_le_add hleft hleft)
  omega

theorem relation_card_eq_sum {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset X) (f : X → Y) (R : Y → Y → Prop) [DecidableRel R] :
    ((S ×ˢ S).filter (fun p => R (f p.1) (f p.2))).card =
      ∑ y ∈ S.image f, ∑ z ∈ S.image f,
        if R y z then (S.filter (fun x => f x = y)).card *
          (S.filter (fun x => f x = z)).card else 0 := by
  classical
  rw [card_eq_sum_card_fiberwise
    (s := (S ×ˢ S).filter (fun p => R (f p.1) (f p.2)))
    (f := fun p => (f p.1, f p.2)) (t := S.image f ×ˢ S.image f)
    (fun p hp => mem_product.mpr
      ⟨mem_image_of_mem f (mem_product.mp (mem_filter.mp hp).1).1,
       mem_image_of_mem f (mem_product.mp (mem_filter.mp hp).1).2⟩), sum_product]
  apply sum_congr rfl
  intro y hy
  apply sum_congr rfl
  intro z hz
  by_cases hR : R y z
  · have heq : (((S ×ˢ S).filter (fun p => R (f p.1) (f p.2))).filter
        (fun p => (f p.1, f p.2) = (y, z))) =
        (S.filter (fun x => f x = y)) ×ˢ (S.filter (fun x => f x = z)) := by
      ext p
      simp only [mem_filter, mem_product, Prod.mk.injEq]
      aesop
    rw [heq, card_product]
    simp only [hR, ite_true]
  · have heq : (((S ×ˢ S).filter (fun p => R (f p.1) (f p.2))).filter
        (fun p => (f p.1, f p.2) = (y, z))) = ∅ := by
      ext p
      simp only [mem_filter, mem_product, Prod.mk.injEq]
      aesop
    rw [heq]
    simp only [card_empty, hR, ite_false]

/-- A bounded-degree symmetric relation among labels has at most `D` times
the number of exact-label collisions. -/
theorem relation_card_le_collisions {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset X) (f : X → Y) (R : Y → Y → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (D : ℕ)
    (hdegree : ∀ y ∈ S.image f, ((S.image f).filter (R y)).card ≤ D) :
    ((S ×ˢ S).filter (fun p => R (f p.1) (f p.2))).card ≤ D * collisions S f := by
  rw [relation_card_eq_sum, collisions_eq_sum_sq]
  exact symmetric_relation_sum_le (S.image f)
    (fun y => (S.filter (fun x => f x = y)).card) R hsymm D hdegree

theorem integer_near_collisions_le {X : Type*} [DecidableEq X]
    (S : Finset X) (f : X → ℤ) (r : ℕ) :
    ((S ×ˢ S).filter (fun p => |f p.1 - f p.2| ≤ (r : ℤ))).card ≤
      (2 * r + 1) * collisions S f := by
  apply relation_card_le_collisions S f (fun x y => |x - y| ≤ (r : ℤ))
    (fun x y => by rw [abs_sub_comm])
  intro z hz
  refine (card_le_card (t := Finset.Icc (z - r) (z + r)) ?_).trans ?_
  · intro w hw
    have h := abs_le.mp (mem_filter.mp hw).2
    apply mem_Icc.mpr
    omega
  · simp only [Int.card_Icc]
    omega

/-- Near-equal real sums have separately rounded integer sums at distance
at most three. -/
theorem integer_sums_close {δ a b a' b' : ℝ} (hδ : 0 < δ)
    (hnear : |(a + b) - (a' + b')| ≤ δ) :
    |(realGridIndex δ a + realGridIndex δ b) -
      (realGridIndex δ a' + realGridIndex δ b')| ≤ (3 : ℤ) := by
  have ha := realGridIndex_error hδ a
  have hb := realGridIndex_error hδ b
  have ha' := realGridIndex_error hδ a'
  have hb' := realGridIndex_error hδ b'
  obtain ⟨hl, hu⟩ := abs_le.mp hnear
  let z := (realGridIndex δ a + realGridIndex δ b) -
    (realGridIndex δ a' + realGridIndex δ b')
  have hz : (z : ℝ) = ((realGridIndex δ a : ℝ) + (realGridIndex δ b : ℝ)) -
      ((realGridIndex δ a' : ℝ) + (realGridIndex δ b' : ℝ)) := by
    simp only [z, Int.cast_sub, Int.cast_add]
  have hlo : δ * (-3 : ℝ) ≤ δ * (z : ℝ) := by rw [hz]; nlinarith
  have hhi : δ * (z : ℝ) ≤ δ * 3 := by rw [hz]; nlinarith
  have hreal : |(z : ℝ)| ≤ 3 := abs_le.mpr
    ⟨(mul_le_mul_iff_right₀ hδ).mp hlo, (mul_le_mul_iff_right₀ hδ).mp hhi⟩
  exact_mod_cast hreal

/-- Real projection collisions within one mesh transfer to unweighted
integer additive energy, with loss at most `175 / c²`. -/
theorem near_affine_collisions_le_addEnergy {A B : Finset ℝ} {δ c : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hAsep : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → δ ≤ dist a a')
    (hBsep : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → δ ≤ dist b b') :
    c ^ 2 * ((((A ×ˢ B) ×ˢ (A ×ˢ B)).filter
      (fun p => |p.1.1 - p.2.1 + c * (p.1.2 - p.2.2)| ≤ δ)).card : ℝ) ≤
      175 * ((A.image (realGridIndex δ)).addEnergy
        (B.image (fun b => realGridIndex δ (c * b))) : ℝ) := by
  classical
  let S := A ×ˢ B
  let f : ℝ × ℝ → ℤ := fun p => realGridIndex δ p.1 + realGridIndex δ (c * p.2)
  have hsub : ((S ×ˢ S).filter
      (fun p => |p.1.1 - p.2.1 + c * (p.1.2 - p.2.2)| ≤ δ)) ⊆
      (S ×ˢ S).filter (fun p => |f p.1 - f p.2| ≤ (3 : ℤ)) := by
    intro p hp
    refine mem_filter.mpr ⟨(mem_filter.mp hp).1, ?_⟩
    have h := (mem_filter.mp hp).2
    have heq : p.1.1 - p.2.1 + c * (p.1.2 - p.2.2) =
        (p.1.1 + c * p.1.2) - (p.2.1 + c * p.2.2) := by ring
    rw [heq] at h
    exact integer_sums_close hδ h
  have hcard : (((S ×ˢ S).filter
      (fun p => |p.1.1 - p.2.1 + c * (p.1.2 - p.2.2)| ≤ δ)).card : ℝ) ≤
      7 * (collisions S f : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (integer_near_collisions_le S f 3)
  have henergy := scaled_integer_sum_collisions_le_addEnergy hδ hc hc1 hAsep hBsep
  change c ^ 2 * (collisions S f : ℝ) ≤ _ at henergy
  nlinarith [mul_le_mul_of_nonneg_left hcard (sq_nonneg c)]

end Submission.Lib.BR3AffineGain.Energy
