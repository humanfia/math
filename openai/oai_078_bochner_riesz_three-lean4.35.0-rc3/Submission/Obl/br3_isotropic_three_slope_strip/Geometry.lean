import Submission.Obl.br3_isotropic_grid_projections.Geometry

noncomputable section

namespace Submission.Obl.br3_isotropic_three_slope_strip

open Finset
open scoped Classical

/-- Twice the signed area of a triangle of slopes. -/
def triangleDet (a b c : Fin 2 → ℝ) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

theorem triangleDet_eq (a b c : Fin 2 → ℝ) :
    triangleDet a b c = Matrix.det
      (fun i j : Fin 3 => Fin.cases (1 : ℝ) (fun k => (![a, b, c] j) k) i) := by
  rw [← br3_isotropic_grid_projections.directionDet_eq]
  simp [triangleDet, br3_isotropic_grid_projections.directionDet]
  ring

/-- A small determinant lies in a strip perpendicular to the first two slopes. -/
theorem small_triangle_in_strip {δ : ℝ} (hδ : 0 < δ)
    (a b : Fin 2 → ℝ) (hab : δ < |b 0 - a 0|) :
    ∃ (N : Fin 2 → ℝ) (z : ℝ), (∑ k, (N k) ^ 2) = 1 ∧
      ∀ c : Fin 2 → ℝ, |triangleDet a b c| < δ ^ 2 →
        |(∑ k, N k * c k) - z| ≤ δ := by
  let u := b 0 - a 0
  let w := b 1 - a 1
  let L := Real.sqrt (u ^ 2 + w ^ 2)
  have hsq : L ^ 2 = u ^ 2 + w ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hu : δ < |u| := hab
  have hδL : δ ≤ L := by
    have := Real.abs_le_sqrt (show u ^ 2 ≤ u ^ 2 + w ^ 2 by nlinarith [sq_nonneg w])
    exact hu.le.trans this
  have hL : 0 < L := hδ.trans_le hδL
  let N : Fin 2 → ℝ := ![-w / L, u / L]
  refine ⟨N, ∑ k, N k * a k, ?_, ?_⟩
  · rw [Fin.sum_univ_two]
    change (-w / L) ^ 2 + (u / L) ^ 2 = 1
    rw [div_pow, div_pow, ← add_div]
    apply (div_eq_one_iff_eq (pow_ne_zero 2 hL.ne')).2
    nlinarith
  · intro c hc
    have hid : (∑ k, N k * c k) - (∑ k, N k * a k) =
        triangleDet a b c / L := by
      simp only [Fin.sum_univ_two]
      dsimp [N, triangleDet, u, w]
      ring
    rw [hid, abs_div, abs_of_pos hL]
    apply (div_le_iff₀ hL).2
    calc
      |triangleDet a b c| ≤ δ ^ 2 := hc.le
      _ ≤ δ * L := by nlinarith

/-- The first pair is separated, and its triangle with the third slope is transverse. -/
def Transverse (δ : ℝ) (a b c : Fin 2 → ℝ) : Prop :=
  δ < |b 0 - a 0| ∧ δ ^ 2 ≤ |triangleDet a b c|

/-- A law with small strip masses gives small mass to nontransverse independent triples. -/
theorem bad_triple_mass {J : Type*} [Fintype J]
    (v : J → Fin 2 → ℝ) (ν : J → ℝ)
    (hν : ∀ j, 0 ≤ ν j) (hνsum : ∑ j, ν j = 1)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t)
    (hstrip : ∀ (N : Fin 2 → ℝ) (z : ℝ), (∑ k, (N k) ^ 2) = 1 →
      (∑ j ∈ univ.filter (fun j => |(∑ k, N k * v j k) - z| ≤ 8 * δ), ν j) ≤ t) :
    (∑ a, ν a * ∑ b, ν b *
      ∑ c, if Transverse δ (v a) (v b) (v c) then 0 else ν c) ≤ 2 * t := by
  classical
  have hpair (a : J) :
      (∑ b, if δ < |v b 0 - v a 0| then 0 else ν b) ≤ t := by
    have hh := hstrip (![1, 0]) (v a 0) (by simp [Fin.sum_univ_two])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, zero_mul, add_zero, sum_filter] at hh
    refine le_trans (sum_le_sum fun b _ => ?_) hh
    by_cases hb : δ < |v b 0 - v a 0|
    · simp only [hb, ite_true]
      split_ifs
      · exact hν b
      · exact le_rfl
    · have hs : |v b 0 - v a 0| ≤ 8 * δ := by
        have hle : |v b 0 - v a 0| ≤ δ := le_of_not_gt hb
        linarith
      simp only [hb, ite_false, hs, ite_true, le_refl]
  have hthird (a b : J) :
      (∑ c, if Transverse δ (v a) (v b) (v c) then 0 else ν c) ≤
        t + if δ < |v b 0 - v a 0| then 0 else 1 := by
    by_cases hab : δ < |v b 0 - v a 0|
    · obtain ⟨N, z, hN, hNz⟩ := small_triangle_in_strip hδ (v a) (v b) hab
      have hh := hstrip N z hN
      simp only [sum_filter] at hh
      simp only [hab, if_true, add_zero]
      refine le_trans (sum_le_sum fun c _ => ?_) hh
      by_cases hg : Transverse δ (v a) (v b) (v c)
      · simp only [hg, if_true]
        split_ifs
        · exact hν c
        · exact le_rfl
      · have hc : |triangleDet (v a) (v b) (v c)| < δ ^ 2 := by
          exact lt_of_not_ge (fun h => hg ⟨hab, h⟩)
        have hz := hNz (v c) hc
        have hz' : |(∑ k, N k * v c k) - z| ≤ 8 * δ := by linarith
        simp only [hg, if_false, hz', if_true, le_refl]
    · have hg (c : J) : ¬Transverse δ (v a) (v b) (v c) := fun h => hab h.1
      simp only [hg, hab, if_false, hνsum]
      linarith
  calc
    _ ≤ ∑ a, ν a * ∑ b, ν b *
        (t + if δ < |v b 0 - v a 0| then 0 else 1) := by
      apply sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (hν a)
      exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hthird a b) (hν b)
    _ ≤ ∑ a, ν a * (2 * t) := by
      apply sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (hν a)
      calc
        _ = t + ∑ b, if δ < |v b 0 - v a 0| then 0 else ν b := by
          simp only [mul_add, sum_add_distrib, ← sum_mul, hνsum, one_mul]
          congr 1
          apply sum_congr rfl
          intro b _
          split_ifs <;> ring
        _ ≤ 2 * t := by linarith [hpair a]
    _ = 2 * t := by rw [← sum_mul, hνsum, one_mul]

end Submission.Obl.br3_isotropic_three_slope_strip
