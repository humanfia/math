module

public import Poincare.Geometrization.Chapter04.PairedCorrection

@[expose] public section

/-!
# GC blueprint, Chapter 4: numerical lemmas for finite radial comparison

This file supplies the scalar and degenerate-angle steps in AC30.  The
one-sided radial argument uses a nonnegative sum of two comparison cosines,
the hyperbolic addition formulas, and a change of comparison vertex.  All
results here depend only on real side lengths or exact metric equalities;
no paths, compactness, or minimizing-geodesic hypotheses are used.

The final model scaling estimate is already available as
`hyperbolicRadialModelDistance_same_fraction_lower_of_pos` in
`RadialContraction`; that theorem likewise has only scalar hypotheses.
-/

open Set

namespace Poincare.Geometrization.Chapter04

noncomputable section

/-- Two angles in `[0,π]` whose sum is at most `π` have a nonnegative
sum of cosines. -/
theorem cos_add_nonneg_of_add_le_pi
    {α β : ℝ} (hα : α ∈ Set.Icc 0 Real.pi)
    (hβ : β ∈ Set.Icc 0 Real.pi) (hsum : α + β ≤ Real.pi) :
    0 ≤ Real.cos α + Real.cos β := by
  have h := cos_anti_of_mem_Icc hα
    (show Real.pi - β ∈ Set.Icc 0 Real.pi from
      ⟨by linarith [hβ.2], by linarith [hβ.1]⟩)
    (show α ≤ Real.pi - β by linarith)
  rw [Real.cos_pi_sub] at h
  linarith

/-- Repeated noncentral endpoints have comparison cosine one, including
the zero-radius case handled by the definition. -/
theorem hyperbolicComparisonCosine_self_zero (a : ℝ) :
    hyperbolicComparisonCosine a a 0 = 1 := by
  by_cases ha : a = 0
  · simp [hyperbolicComparisonCosine, ha]
  have hsa : Real.sinh a ≠ 0 := Real.sinh_ne_zero.mpr ha
  rw [hyperbolicComparisonCosine, ite_eq_right (by simp [ha]), Real.cosh_zero]
  apply (div_eq_one_iff_eq (mul_ne_zero hsa hsa)).2
  nlinarith [Real.cosh_sq_sub_sinh_sq a]

/-- An angle with equal endpoints is zero, regardless of whether the common
endpoint equals the vertex. -/
@[simp] theorem hyperbolicComparisonAngle_same_endpoint
    {X : Type*} [PseudoMetricSpace X] (q x : X) :
    hyperbolicComparisonAngle q x x = 0 := by
  simp only [hyperbolicComparisonAngle, dist_self,
    hyperbolicComparisonCosine_self_zero, Real.arccos_one]

/-- A triangle whose opposite side is the sum of its positive radial sides
has comparison cosine `-1`. -/
theorem hyperbolicComparisonCosine_add
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    hyperbolicComparisonCosine a b (a + b) = -1 := by
  have h := one_add_hyperbolicComparisonCosine (c := a + b) ha hb
  simp only [sub_self, zero_div] at h
  linarith

/-- A positive radial split has zero comparison angle at its outer
endpoint. -/
theorem hyperbolicComparisonCosine_add_right
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    hyperbolicComparisonCosine a (a + b) b = 1 := by
  have h := one_sub_hyperbolicComparisonCosine (c := b) ha (add_pos ha hb)
  rw [show a - (a + b) = -b by ring, Real.cosh_neg, sub_self, zero_div] at h
  linarith

/-- Exact positive radial splitting forces angle zero at the initial
endpoint, without asserting that the split is realized by a path. -/
theorem hyperbolicComparisonAngle_eq_zero_of_dist_eq_add
    {X : Type*} [PseudoMetricSpace X] {q u x : X}
    (hqu : 0 < dist q u) (hux : 0 < dist u x)
    (hqx : dist q x = dist q u + dist u x) :
    hyperbolicComparisonAngle q u x = 0 := by
  rw [hyperbolicComparisonAngle, hqx,
    hyperbolicComparisonCosine_add_right hqu hux, Real.arccos_one]

/-- Exact positive radial splitting forces angle `π` at the splitting
point, without asserting that the split is realized by a path. -/
theorem hyperbolicComparisonAngle_eq_pi_of_dist_eq_add
    {X : Type*} [PseudoMetricSpace X] {q u x : X}
    (hqu : 0 < dist q u) (hux : 0 < dist u x)
    (hqx : dist q x = dist q u + dist u x) :
    hyperbolicComparisonAngle u q x = Real.pi := by
  rw [hyperbolicComparisonAngle, dist_comm u q, hqx,
    hyperbolicComparisonCosine_add hqu hux, Real.arccos_neg_one]

/-- The weighted hyperbolic-cosine inequality obtained from comparison at
an interior point of a positive radial split. -/
theorem hyperbolic_weighted_cosh_le_of_cosine_sum_nonneg
    {a b l S C : ℝ} (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    (hsum : 0 ≤ hyperbolicComparisonCosine a l S +
      hyperbolicComparisonCosine b l C) :
    Real.sinh b * Real.cosh S + Real.sinh a * Real.cosh C ≤
      Real.sinh (a + b) * Real.cosh l := by
  have hsa : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hsb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have hsl : 0 < Real.sinh l := Real.sinh_pos_iff.mpr hl
  have hid :
      (hyperbolicComparisonCosine a l S + hyperbolicComparisonCosine b l C) *
          (Real.sinh a * Real.sinh b * Real.sinh l) =
        Real.sinh (a + b) * Real.cosh l -
          (Real.sinh b * Real.cosh S + Real.sinh a * Real.cosh C) := by
    simp only [hyperbolicComparisonCosine,
      ite_eq_right (not_or_intro ha.ne' hl.ne'),
      ite_eq_right (not_or_intro hb.ne' hl.ne'), Real.sinh_add]
    field_simp [hsa.ne', hsb.ne', hsl.ne']
    ring
  have h := mul_nonneg hsum (mul_pos (mul_pos hsa hsb) hsl).le
  rw [hid] at h
  linarith

/-- Addition-formula identity for moving the comparison vertex from the
split point to the radial endpoint. -/
theorem sinh_add_mul_cosh_sub_sinh_mul_cosh_add (a b : ℝ) :
    Real.sinh (a + b) * Real.cosh a -
      Real.sinh a * Real.cosh (a + b) = Real.sinh b := by
  calc
    Real.sinh (a + b) * Real.cosh a - Real.sinh a * Real.cosh (a + b) =
        (Real.cosh a ^ 2 - Real.sinh a ^ 2) * Real.sinh b := by
      rw [Real.sinh_add, Real.cosh_add]
      ring
    _ = Real.sinh b := by rw [Real.cosh_sq_sub_sinh_sq, one_mul]

/-- Numerical core of the one-sided assertion in AC30.  A nonnegative
cosine sum at the split point makes the comparison cosine at the radial
endpoint decrease after shortening that radial side. -/
theorem hyperbolicComparisonCosine_radial_le
    {a b l S C : ℝ} (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) (hS : 0 < S)
    (hsum : 0 ≤ hyperbolicComparisonCosine a l S +
      hyperbolicComparisonCosine b l C) :
    hyperbolicComparisonCosine a S l ≤
      hyperbolicComparisonCosine (a + b) S C := by
  have hweighted := hyperbolic_weighted_cosh_le_of_cosine_sum_nonneg ha hb hl hsum
  have hnum :
      (Real.cosh a * Real.cosh S - Real.cosh l) * Real.sinh (a + b) ≤
        (Real.cosh (a + b) * Real.cosh S - Real.cosh C) * Real.sinh a := by
    have hcoeff := congrArg (fun z : ℝ ↦ z * Real.cosh S)
      (sinh_add_mul_cosh_sub_sinh_mul_cosh_add a b)
    nlinarith [hcoeff]
  have hsa : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hsab : 0 < Real.sinh (a + b) := Real.sinh_pos_iff.mpr (add_pos ha hb)
  have hsS : 0 < Real.sinh S := Real.sinh_pos_iff.mpr hS
  simp only [hyperbolicComparisonCosine,
    ite_eq_right (not_or_intro ha.ne' hS.ne'),
    ite_eq_right (not_or_intro (add_pos ha hb).ne' hS.ne')]
  rw [div_le_div_iff₀ (mul_pos hsa hsS) (mul_pos hsab hsS)]
  convert mul_le_mul_of_nonneg_right hnum hsS.le using 1 <;> ring

end

end Poincare.Geometrization.Chapter04
