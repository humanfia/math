import Mathlib

open Topology Filter Nat

private lemma putnam_1984_b2_lower {u v : ℝ} (hu0 : 0 < u) (hu2 : u < √2)
    (hv : 0 < v) :
    8 ≤ (u - v) ^ 2 + (Real.sqrt (2 - u ^ 2) - 9 / v) ^ 2 := by
  let s : ℝ := Real.sqrt (2 - u ^ 2)
  let b : ℝ := 9 / v
  let r2 : ℝ := v ^ 2 + b ^ 2
  let dot : ℝ := u * v + s * b
  have hu_sq_lt_two : u ^ 2 < (2 : ℝ) := (Real.lt_sqrt hu0.le).mp hu2
  have harg_nonneg : 0 ≤ 2 - u ^ 2 := by nlinarith
  have hs_sq : s ^ 2 = 2 - u ^ 2 := by
    dsimp [s]
    exact Real.sq_sqrt harg_nonneg
  have hcircle : u ^ 2 + s ^ 2 = 2 := by
    rw [hs_sq]
    ring
  have hs_nonneg : 0 ≤ s := by
    dsimp [s]
    exact Real.sqrt_nonneg _
  have hb_nonneg : 0 ≤ b := by
    dsimp [b]
    exact div_nonneg (by norm_num) hv.le
  have hdot_nonneg : 0 ≤ dot := by
    dsimp [dot]
    nlinarith [mul_nonneg hu0.le hv.le, mul_nonneg hs_nonneg hb_nonneg]
  have hv_ne : v ≠ 0 := ne_of_gt hv
  have hr2_sub : r2 - 18 = (v - b) ^ 2 := by
    dsimp [r2, b]
    field_simp [hv_ne]
    ring
  have hr2_ge18 : 18 ≤ r2 := by
    have hsq : 0 ≤ (v - b) ^ 2 := sq_nonneg (v - b)
    nlinarith
  have hcauchy_id :
      dot ^ 2 + (u * b - s * v) ^ 2 = (u ^ 2 + s ^ 2) * (v ^ 2 + b ^ 2) := by
    dsimp [dot]
    ring
  have hdot_sq : dot ^ 2 ≤ 2 * r2 := by
    have hsq : 0 ≤ (u * b - s * v) ^ 2 := sq_nonneg (u * b - s * v)
    nlinarith [hcircle, hcauchy_id, hsq]
  have hr2_ge2 : 2 ≤ r2 := by linarith
  have hprod : 0 ≤ (r2 - 18) * (r2 - 2) := by
    exact mul_nonneg (sub_nonneg.mpr hr2_ge18) (sub_nonneg.mpr hr2_ge2)
  have hquad : 8 * r2 ≤ (r2 - 6) ^ 2 := by
    nlinarith [hprod]
  have htwodot_sq : (2 * dot) ^ 2 ≤ (r2 - 6) ^ 2 := by
    nlinarith [hdot_sq, hquad]
  have hleft_nonneg : 0 ≤ r2 - 6 := by linarith
  have hright_nonneg : 0 ≤ 2 * dot := by nlinarith
  have habs : |2 * dot| ≤ |r2 - 6| := (sq_le_sq.mp htwodot_sq)
  have hbound : 2 * dot ≤ r2 - 6 := by
    simpa [abs_of_nonneg hright_nonneg, abs_of_nonneg hleft_nonneg] using habs
  have hdist : (u - v) ^ 2 + (s - b) ^ 2 = 2 + r2 - 2 * dot := by
    dsimp [r2, dot]
    nlinarith [hcircle]
  calc
    8 ≤ 2 + r2 - 2 * dot := by linarith
    _ = (u - v) ^ 2 + (s - b) ^ 2 := hdist.symm
    _ = (u - v) ^ 2 + (Real.sqrt (2 - u ^ 2) - 9 / v) ^ 2 := by rfl

abbrev putnam_1984_b2_solution : ℝ := 8
-- 8
/--
Find the minimum value of $(u-v)^2+(\sqrt{2-u^2}-\frac{9}{v})^2$ for $0< u<\sqrt{2}$ and $v>0$.
-/
theorem putnam_1984_b2
    (f : ℝ → ℝ → ℝ)
    (hf : ∀ u v : ℝ, f u v = (u - v) ^ 2 + (Real.sqrt (2 - u ^ 2) - 9 / v) ^ 2) :
    IsLeast {y | ∃ᵉ (u : Set.Ioo 0 √2) (v > 0), f u v = y} putnam_1984_b2_solution :=
  by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨1, ?_⟩, 3, by norm_num, ?_⟩
    · constructor
      · norm_num
      · exact (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr (by norm_num)
    · rw [hf]
      norm_num [putnam_1984_b2_solution, Real.sqrt_one]
  · intro y hy
    rcases hy with ⟨u, v, hv, hy_eq⟩
    rw [← hy_eq, hf]
    exact putnam_1984_b2_lower u.2.1 u.2.2 hv
