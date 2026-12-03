import Mathlib

/-!
Adapted from the unaccepted parent o016 branch x0048, file WeightedDensity.lean.
 Passing from approximately uniform weighted populations to an unweighted
graph with a quantitative edge density. -/

namespace Submission.Obl.br3_weighted_projection_of_ren_wang

open Finset
open scoped BigOperators

/-- If both populations lie in multiplicative weight ranges of ratio `a`,
their weighted edge mass is a lower bound for unweighted density up to `a²`. -/
theorem edge_density_of_weight_ranges {X Y : Type*}
    (S : Finset X) (T : Finset Y) (w : X → ℝ) (u : Y → ℝ) (H : X → Y → ℝ)
    {a m n q : ℝ} (ha : 0 < a) (hm : 0 < m) (hn : 0 < n)
    (hw : ∀ x ∈ S, a * m ≤ w x ∧ w x ≤ m)
    (hu : ∀ y ∈ T, a * n ≤ u y ∧ u y ≤ n)
    (hW : ∑ x ∈ S, w x ≤ 1) (hU : ∑ y ∈ T, u y ≤ 1)
    (hH : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ H x y)
    (hE : q ≤ ∑ x ∈ S, ∑ y ∈ T, w x * u y * H x y) :
    q * a ^ 2 * S.card * T.card ≤ ∑ x ∈ S, ∑ y ∈ T, H x y := by
  have hu0 : ∀ y ∈ T, 0 ≤ u y := fun y hy => (by positivity : 0 ≤ a * n).trans (hu y hy).1
  have hA : a * m * S.card ≤ 1 := by
    calc
      _ = ∑ _x ∈ S, a * m := by simp [mul_comm]
      _ ≤ ∑ x ∈ S, w x := sum_le_sum fun x hx => (hw x hx).1
      _ ≤ 1 := hW
  have hB : a * n * T.card ≤ 1 := by
    calc
      _ = ∑ _y ∈ T, a * n := by simp [mul_comm]
      _ ≤ ∑ y ∈ T, u y := sum_le_sum fun y hy => (hu y hy).1
      _ ≤ 1 := hU
  have hprod : (a * m * S.card) * (a * n * T.card) ≤ 1 := by
    calc
      _ ≤ 1 * (a * n * T.card) := mul_le_mul_of_nonneg_right hA (by positivity)
      _ ≤ 1 := by simpa using hB
  have hupper : q ≤ m * n * ∑ x ∈ S, ∑ y ∈ T, H x y := by
    apply hE.trans
    calc
      _ ≤ ∑ x ∈ S, ∑ y ∈ T, m * n * H x y := by
        apply sum_le_sum
        intro x hx
        apply sum_le_sum
        intro y hy
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hw x hx).2 (hu y hy).2 (hu0 y hy) hm.le) (hH x hx y hy)
      _ = _ := by simp_rw [Finset.mul_sum]
  have hnon : 0 ≤ ∑ x ∈ S, ∑ y ∈ T, H x y :=
    sum_nonneg fun x hx => sum_nonneg fun y hy => hH x hx y hy
  calc
    q * a ^ 2 * S.card * T.card = q * (a ^ 2 * S.card * T.card) := by ring
    _ ≤ (m * n * ∑ x ∈ S, ∑ y ∈ T, H x y) * (a ^ 2 * S.card * T.card) :=
      mul_le_mul_of_nonneg_right hupper (by positivity)
    _ = (∑ x ∈ S, ∑ y ∈ T, H x y) * ((a * m * S.card) * (a * n * T.card)) := by ring
    _ ≤ (∑ x ∈ S, ∑ y ∈ T, H x y) * 1 := mul_le_mul_of_nonneg_left hprod hnon
    _ = _ := mul_one _

/-- A lower bound on retained mass normalizes every weighted counting bound. -/
theorem count_le_of_weight_lower {X : Type*} (P A : Finset X) (w : X → ℝ)
    {w₀ β K : ℝ} (hw₀ : 0 < w₀) (hβ : 0 < β) (hK : 0 ≤ K)
    (hAP : A ⊆ P) (hw : ∀ x ∈ P, w₀ ≤ w x)
    (hmass : β ≤ w₀ * P.card) (hbound : ∑ x ∈ A, w x ≤ K) :
    (A.card : ℝ) ≤ (K / β) * P.card := by
  have hcount : (A.card : ℝ) * w₀ ≤ K := by
    calc
      _ = ∑ _x ∈ A, w₀ := by simp
      _ ≤ ∑ x ∈ A, w x := sum_le_sum fun x hx => hw x (hAP hx)
      _ ≤ K := hbound
  apply (mul_le_mul_iff_right₀ hw₀).mp
  calc
    w₀ * (A.card : ℝ) = (A.card : ℝ) * w₀ := mul_comm _ _
    _ ≤ K := hcount
    _ = (K / β) * β := by field_simp
    _ ≤ (K / β) * (w₀ * P.card) := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = w₀ * ((K / β) * P.card) := by ring

end Submission.Obl.br3_weighted_projection_of_ren_wang
