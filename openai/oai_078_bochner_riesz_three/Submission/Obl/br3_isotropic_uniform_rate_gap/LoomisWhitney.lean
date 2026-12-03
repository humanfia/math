import Mathlib

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset

/-- The weighted, three-coordinate Loomis--Whitney inequality. Two applications
of finite Cauchy--Schwarz suffice, and no sign hypothesis on the arrays is needed. -/
theorem weighted_loomis_whitney {X Y Z : Type*}
    (A : Finset X) (B : Finset Y) (C : Finset Z)
    (f : X → Y → ℝ) (g : X → Z → ℝ) (h : Y → Z → ℝ) :
    (∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C, f x y * g x z * h y z) ^ 2 ≤
      (∑ x ∈ A, ∑ y ∈ B, f x y ^ 2) *
        (∑ x ∈ A, ∑ z ∈ C, g x z ^ 2) * (∑ y ∈ B, ∑ z ∈ C, h y z ^ 2) := by
  classical
  have hinner : (∑ xy ∈ A ×ˢ B, (∑ z ∈ C, g xy.1 z * h xy.2 z) ^ 2) ≤
      (∑ x ∈ A, ∑ z ∈ C, g x z ^ 2) * (∑ y ∈ B, ∑ z ∈ C, h y z ^ 2) := by
    calc
      _ ≤ ∑ xy ∈ A ×ˢ B, (∑ z ∈ C, g xy.1 z ^ 2) * ∑ z ∈ C, h xy.2 z ^ 2 := by
        exact sum_le_sum fun xy _ => sum_mul_sq_le_sq_mul_sq C (g xy.1) (h xy.2)
      _ = _ := by
        rw [sum_product]
        simp only [← mul_sum, ← sum_mul]
  have houter := sum_mul_sq_le_sq_mul_sq (A ×ˢ B)
    (fun xy => f xy.1 xy.2) (fun xy => ∑ z ∈ C, g xy.1 z * h xy.2 z)
  have hnonneg : 0 ≤ ∑ xy ∈ A ×ˢ B, f xy.1 xy.2 ^ 2 :=
    sum_nonneg fun xy _ => sq_nonneg _
  calc
    _ = (∑ xy ∈ A ×ˢ B, f xy.1 xy.2 * ∑ z ∈ C, g xy.1 z * h xy.2 z) ^ 2 := by
      congr 1
      rw [sum_product]
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro y hy
      simp only [mul_sum, mul_assoc]
    _ ≤ (∑ xy ∈ A ×ˢ B, f xy.1 xy.2 ^ 2) *
        ∑ xy ∈ A ×ˢ B, (∑ z ∈ C, g xy.1 z * h xy.2 z) ^ 2 := houter
    _ ≤ (∑ xy ∈ A ×ˢ B, f xy.1 xy.2 ^ 2) *
        ((∑ x ∈ A, ∑ z ∈ C, g x z ^ 2) * (∑ y ∈ B, ∑ z ∈ C, h y z ^ 2)) :=
      mul_le_mul_of_nonneg_left hinner hnonneg
    _ = _ := by rw [sum_product]; ring

/-- A finite set in three coordinates is controlled by its three pair projections. -/
theorem finite_loomis_whitney {X Y Z : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (S : Finset (X × Y × Z)) :
    (S.card : ℝ) ^ 2 ≤ ((S.image (fun p => (p.1, p.2.1))).card : ℝ) *
      ((S.image (fun p => (p.1, p.2.2))).card : ℝ) *
      ((S.image (fun p => (p.2.1, p.2.2))).card : ℝ) := by
  classical
  let A := S.image (fun p => p.1)
  let B := S.image (fun p => p.2.1)
  let C := S.image (fun p => p.2.2)
  let F := S.image (fun p => (p.1, p.2.1))
  let G := S.image (fun p => (p.1, p.2.2))
  let H := S.image (fun p => (p.2.1, p.2.2))
  let T := (A ×ˢ (B ×ˢ C)).filter (fun p => (p.1, p.2.1) ∈ F ∧
    (p.1, p.2.2) ∈ G ∧ (p.2.1, p.2.2) ∈ H)
  have hsub : S ⊆ T := by
    intro p hp
    simp only [T, mem_filter, mem_product]
    exact ⟨⟨mem_image.mpr ⟨p, hp, rfl⟩, mem_image.mpr ⟨p, hp, rfl⟩,
      mem_image.mpr ⟨p, hp, rfl⟩⟩, mem_image.mpr ⟨p, hp, rfl⟩,
      mem_image.mpr ⟨p, hp, rfl⟩, mem_image.mpr ⟨p, hp, rfl⟩⟩
  have hsum : (T.card : ℝ) = ∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C,
      (if (x, y) ∈ F then 1 else 0) * (if (x, z) ∈ G then 1 else 0) *
        (if (y, z) ∈ H then 1 else 0) := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    simp only [T, sum_filter, sum_product, Nat.cast_one]
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    apply sum_congr rfl
    intro z hz
    split_ifs <;> simp_all
  have hprojF : (∑ x ∈ A, ∑ y ∈ B, (if (x, y) ∈ F then (1 : ℝ) else 0) ^ 2) = F.card := by
    simp only [ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0)]
    rw [← sum_product A B (fun p : X × Y => if p ∈ F then (1 : ℝ) else 0)]
    have hF : (A ×ˢ B).filter (fun p => p ∈ F) = F := by
      ext p
      simp only [mem_filter, mem_product, and_iff_right_iff_imp]
      intro hp
      obtain ⟨q, hq, hqp⟩ := mem_image.mp hp
      cases hqp
      exact ⟨mem_image.mpr ⟨q, hq, rfl⟩, mem_image.mpr ⟨q, hq, rfl⟩⟩
    simp only [sum_boole, hF]
  have hprojG : (∑ x ∈ A, ∑ z ∈ C, (if (x, z) ∈ G then (1 : ℝ) else 0) ^ 2) = G.card := by
    simp only [ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0)]
    rw [← sum_product A C (fun p : X × Z => if p ∈ G then (1 : ℝ) else 0)]
    have hG : (A ×ˢ C).filter (fun p => p ∈ G) = G := by
      ext p
      simp only [mem_filter, mem_product, and_iff_right_iff_imp]
      intro hp
      obtain ⟨q, hq, hqp⟩ := mem_image.mp hp
      cases hqp
      exact ⟨mem_image.mpr ⟨q, hq, rfl⟩, mem_image.mpr ⟨q, hq, rfl⟩⟩
    simp only [sum_boole, hG]
  have hprojH : (∑ y ∈ B, ∑ z ∈ C, (if (y, z) ∈ H then (1 : ℝ) else 0) ^ 2) = H.card := by
    simp only [ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0)]
    rw [← sum_product B C (fun p : Y × Z => if p ∈ H then (1 : ℝ) else 0)]
    have hH : (B ×ˢ C).filter (fun p => p ∈ H) = H := by
      ext p
      simp only [mem_filter, mem_product, and_iff_right_iff_imp]
      intro hp
      obtain ⟨q, hq, hqp⟩ := mem_image.mp hp
      cases hqp
      exact ⟨mem_image.mpr ⟨q, hq, rfl⟩, mem_image.mpr ⟨q, hq, rfl⟩⟩
    simp only [sum_boole, hH]
  have hw := weighted_loomis_whitney A B C
    (fun x y => if (x, y) ∈ F then 1 else 0)
    (fun x z => if (x, z) ∈ G then 1 else 0)
    (fun y z => if (y, z) ∈ H then 1 else 0)
  rw [← hsum, hprojF, hprojG, hprojH] at hw
  exact ((sq_le_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
    (Nat.cast_le.mpr (card_le_card hsub))).trans hw

end Submission.Obl.br3_isotropic_uniform_rate_gap
