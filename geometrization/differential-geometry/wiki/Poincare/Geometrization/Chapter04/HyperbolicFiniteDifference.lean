module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Poincare.Geometrization.Chapter04.ZeroDimensional

@[expose] public section

/-!
# GC blueprint, Chapter 4: uniform hyperbolic finite differences

This file formalizes AC19, including the hyperbolic-function remainder bounds
and the exact metric-triangle specialization used by subsequent correction
moves.
-/

open Set

namespace Poincare.Geometrization.Chapter04

/-- The quadratic `sinh` remainder bound used at the short scales of AC19.
The statement is symmetric so it applies directly to `c-r`. -/
theorem abs_sinh_sub_self_le_sq {u : ℝ} (hu : |u| ≤ 1) :
    |Real.sinh u - u| ≤ u ^ 2 := by
  let v : ℝ := |u|
  have hv0 : 0 ≤ v := abs_nonneg u
  have hv1 : v ≤ 1 := hu
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) v,
      HasDerivWithinAt (fun y : ℝ ↦ Real.sinh y - y)
        (Real.cosh x - 1) (Set.Icc (0 : ℝ) v) x := by
    intro x _
    exact (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x) |>.hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ico (0 : ℝ) v,
      ‖Real.cosh x - 1‖ ≤ v := by
    intro x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh x))]
    have hx1 : x ≤ 1 := hx.2.le.trans hv1
    calc
      Real.cosh x - 1 ≤ x ^ 2 := cosh_sub_one_le_sq hx.1 hx1
      _ ≤ x := by
        nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx1)]
      _ ≤ v := hx.2.le
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
    hderiv hbound v ⟨hv0, le_rfl⟩
  have hpos : |Real.sinh v - v| ≤ v ^ 2 := by
    simpa [pow_two, v] using hmv
  by_cases hu0 : 0 ≤ u
  · simpa [v, abs_of_nonneg hu0] using hpos
  · have hule : u ≤ 0 := le_of_not_ge hu0
    have hvEq : v = -u := abs_of_nonpos hule
    rw [hvEq, Real.sinh_neg] at hpos
    have heq : -Real.sinh u - -u = -(Real.sinh u - u) := by ring
    rw [heq, abs_neg] at hpos
    simpa [abs_neg, pow_two] using hpos

/-- The lower range bound for the hyperbolic comparison cosine follows from
the upper triangle inequality. -/
theorem neg_one_le_hyperbolicComparisonCosine
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hsum : c ≤ a + b) :
    -1 ≤ hyperbolicComparisonCosine a b c := by
  have hden : 0 < Real.sinh a * Real.sinh b :=
    mul_pos (Real.sinh_pos_iff.mpr ha) (Real.sinh_pos_iff.mpr hb)
  have hab0 : 0 ≤ a + b := by positivity
  have hcosh : Real.cosh c ≤ Real.cosh (a + b) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg hc, abs_of_nonneg hab0]
    exact hsum
  rw [Real.cosh_add] at hcosh
  rw [hyperbolicComparisonCosine,
    ite_eq_right (by simp [ha.ne', hb.ne']), le_div_iff₀ hden]
  nlinarith

/-- Numerical core of AC19 for nonnegative side lengths satisfying the three
triangle inequalities. -/
theorem uniform_hyperbolic_finite_difference_numeric
    {a A r t c : ℝ}
    (ha : 0 < a) (haA : a ≤ A) (har : a ≤ r) (hrA : r ≤ A)
    (ht : 0 < t) (htsmall : t ≤ min 1 (a / 2)) (hc : 0 ≤ c)
    (hdiff : |r - t| ≤ c) (hsum : c ≤ r + t)
    (hcr : |c - r| ≤ t) :
    let θ := Real.arccos (hyperbolicComparisonCosine r t c)
    |c - r + t * Real.cos θ| ≤
      (4 * Real.cosh (A + 1) / Real.sinh a) * t ^ 2 := by
  dsimp only
  let θ : ℝ := Real.arccos (hyperbolicComparisonCosine r t c)
  let d : ℝ := c - r
  let C : ℝ := Real.cosh (A + 1)
  have htone : t ≤ 1 := htsmall.trans (min_le_left _ _)
  have hrpos : 0 < r := ha.trans_le har
  have hApos : 0 < A := ha.trans_le haA
  have hBpos : 0 < A + 1 := by linarith
  have hcB : c ≤ A + 1 := by linarith
  have hQlo : -1 ≤ hyperbolicComparisonCosine r t c :=
    neg_one_le_hyperbolicComparisonCosine hrpos ht hc hsum
  have hQhi : hyperbolicComparisonCosine r t c ≤ 1 :=
    hyperbolicComparisonCosine_le_one hrpos ht hc hdiff
  have hcosθ : Real.cos θ = hyperbolicComparisonCosine r t c := by
    exact Real.cos_arccos hQlo hQhi
  have hcoslaw : Real.cosh c =
      Real.cosh r * Real.cosh t -
        Real.sinh r * Real.sinh t * Real.cos θ := by
    rw [hcosθ, hyperbolicComparisonCosine,
      ite_eq_right (by simp [hrpos.ne', ht.ne'])]
    field_simp [Real.sinh_ne_zero.mpr hrpos.ne',
      Real.sinh_ne_zero.mpr ht.ne']
    ring
  have hdabs : |d| ≤ t := by simpa [d] using hcr
  have hdabsone : |d| ≤ 1 := hdabs.trans htone
  have hdSq : d ^ 2 ≤ t ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg d) hdabs
    simpa [pow_two] using this
  have hcoshRem : |Real.cosh d - 1| ≤ d ^ 2 := by
    have h := cosh_sub_one_le_sq (abs_nonneg d) hdabsone
    rw [Real.cosh_abs] at h
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh d))]
    simpa [sq_abs] using h
  have hsinhRem : |Real.sinh d - d| ≤ d ^ 2 :=
    abs_sinh_sub_self_le_sq hdabsone
  have hcoshR : Real.cosh r ≤ C := by
    dsimp only [C]
    rw [Real.cosh_le_cosh, abs_of_nonneg hrpos.le,
      abs_of_nonneg hBpos.le]
    linarith
  have hsinhR0 : 0 ≤ Real.sinh r := Real.sinh_nonneg_iff.mpr hrpos.le
  have hsinhR_le_coshR : Real.sinh r ≤ Real.cosh r := by
    have hident := Real.cosh_sq_sub_sinh_sq r
    nlinarith [Real.cosh_pos r]
  have hsinhR : Real.sinh r ≤ C := hsinhR_le_coshR.trans hcoshR
  have hC0 : 0 ≤ C := (Real.cosh_pos _).le
  have hresIdentity :
      Real.cosh c - Real.cosh r - d * Real.sinh r =
        Real.cosh r * (Real.cosh d - 1) +
          Real.sinh r * (Real.sinh d - d) := by
    have hcd : c = r + d := by dsimp [d]; ring
    rw [hcd, Real.cosh_add]
    ring
  have hres :
      |Real.cosh c - Real.cosh r - d * Real.sinh r| ≤
        2 * C * t ^ 2 := by
    rw [hresIdentity]
    calc
      |Real.cosh r * (Real.cosh d - 1) +
          Real.sinh r * (Real.sinh d - d)| ≤
          |Real.cosh r * (Real.cosh d - 1)| +
            |Real.sinh r * (Real.sinh d - d)| := abs_add_le _ _
      _ = Real.cosh r * |Real.cosh d - 1| +
          Real.sinh r * |Real.sinh d - d| := by
        rw [abs_mul, abs_mul,
          abs_of_nonneg (Real.cosh_pos r).le,
          abs_of_nonneg hsinhR0]
      _ ≤ Real.cosh r * d ^ 2 + Real.sinh r * d ^ 2 :=
        add_le_add
          (mul_le_mul_of_nonneg_left hcoshRem (Real.cosh_pos r).le)
          (mul_le_mul_of_nonneg_left hsinhRem hsinhR0)
      _ ≤ C * d ^ 2 + C * d ^ 2 :=
        add_le_add
          (mul_le_mul_of_nonneg_right hcoshR (sq_nonneg d))
          (mul_le_mul_of_nonneg_right hsinhR (sq_nonneg d))
      _ ≤ 2 * C * t ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hdSq hC0
        nlinarith
  have hcoshT : |Real.cosh t - 1| ≤ t ^ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh t))]
    exact cosh_sub_one_le_sq ht.le htone
  have hsinhT : |Real.sinh t - t| ≤ t ^ 2 :=
    abs_sinh_sub_self_le_sq (by simpa [abs_of_pos ht] using htone)
  have hterm2 : |Real.cosh r * (Real.cosh t - 1)| ≤ C * t ^ 2 := by
    rw [abs_mul, abs_of_nonneg (Real.cosh_pos r).le]
    exact (mul_le_mul hcoshR hcoshT (abs_nonneg _) hC0)
  have hterm3 :
      |Real.sinh r * (Real.sinh t - t) * Real.cos θ| ≤ C * t ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hsinhR0]
    calc
      Real.sinh r * |Real.sinh t - t| * |Real.cos θ| ≤
          C * t ^ 2 * |Real.cos θ| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact mul_le_mul hsinhR hsinhT (abs_nonneg _) hC0
      _ ≤ C * t ^ 2 * 1 := by
        exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ)
          (mul_nonneg hC0 (sq_nonneg t))
      _ = C * t ^ 2 := by ring
  have hmainIdentity :
      Real.sinh r * (d + t * Real.cos θ) =
        -(Real.cosh c - Real.cosh r - d * Real.sinh r) +
          Real.cosh r * (Real.cosh t - 1) -
            Real.sinh r * (Real.sinh t - t) * Real.cos θ := by
    rw [hcoslaw]
    ring
  have hnumerator :
      |Real.sinh r * (d + t * Real.cos θ)| ≤ 4 * C * t ^ 2 := by
    rw [hmainIdentity]
    calc
      |-(Real.cosh c - Real.cosh r - d * Real.sinh r) +
          Real.cosh r * (Real.cosh t - 1) -
            Real.sinh r * (Real.sinh t - t) * Real.cos θ| ≤
          |-(Real.cosh c - Real.cosh r - d * Real.sinh r) +
            Real.cosh r * (Real.cosh t - 1)| +
              |Real.sinh r * (Real.sinh t - t) * Real.cos θ| := abs_sub _ _
      _ ≤ (|-(Real.cosh c - Real.cosh r - d * Real.sinh r)| +
            |Real.cosh r * (Real.cosh t - 1)|) +
              |Real.sinh r * (Real.sinh t - t) * Real.cos θ| := by
        gcongr
        exact abs_add_le _ _
      _ ≤ 4 * C * t ^ 2 := by
        rw [abs_neg]
        nlinarith
  have hsinhApos : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hsinhMon : Real.sinh a ≤ Real.sinh r := by
    exact Real.sinh_le_sinh.mpr har
  have hscaled : Real.sinh a * |d + t * Real.cos θ| ≤
      4 * C * t ^ 2 := by
    calc
      Real.sinh a * |d + t * Real.cos θ| ≤
          Real.sinh r * |d + t * Real.cos θ| :=
        mul_le_mul_of_nonneg_right hsinhMon (abs_nonneg _)
      _ = |Real.sinh r * (d + t * Real.cos θ)| := by
        rw [abs_mul, abs_of_nonneg hsinhR0]
      _ ≤ 4 * C * t ^ 2 := hnumerator
  rw [show c - r + t * Real.cos (Real.arccos
      (hyperbolicComparisonCosine r t c)) = d + t * Real.cos θ by rfl]
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hsinhApos).mpr (by
    simpa [mul_comm, mul_left_comm, mul_assoc, C] using hscaled)

/-- The explicit constant `K(a,A)` printed in AC19. -/
noncomputable def hyperbolicFiniteDifferenceConstant (a A : ℝ) : ℝ :=
  4 * Real.cosh (A + 1) / Real.sinh a

/-- **AC19, uniform hyperbolic finite difference.**  The numerical estimate
specialized to the side lengths of an arbitrary metric triangle. -/
theorem uniform_hyperbolic_finite_difference
    {X : Type*} [PseudoMetricSpace X] {x y z : X} {a A : ℝ}
    (ha : 0 < a) (haA : a ≤ A)
    (hrLower : a ≤ dist x z) (hrUpper : dist x z ≤ A)
    (ht : 0 < dist x y)
    (htsmall : dist x y ≤ min 1 (a / 2)) :
    |dist y z - dist x z + dist x y *
        Real.cos (hyperbolicComparisonAngle x z y)| ≤
      hyperbolicFiniteDifferenceConstant a A * dist x y ^ 2 := by
  have hsum : dist y z ≤ dist x z + dist x y := by
    have h := dist_triangle y x z
    rw [dist_comm y x] at h
    linarith
  have hdiff : |dist x z - dist x y| ≤ dist y z := by
    rw [abs_le]
    constructor
    · have h := dist_triangle x z y
      rw [dist_comm z y] at h
      linarith
    · have h := dist_triangle x y z
      linarith
  have hcr : |dist y z - dist x z| ≤ dist x y := by
    rw [abs_le]
    constructor
    · have h := dist_triangle x y z
      linarith
    · have h := dist_triangle y x z
      rw [dist_comm y x] at h
      linarith
  simpa [hyperbolicFiniteDifferenceConstant,
    hyperbolicComparisonAngle, dist_comm] using
    (uniform_hyperbolic_finite_difference_numeric
      ha haA hrLower hrUpper ht htsmall dist_nonneg hdiff hsum hcr)

end Poincare.Geometrization.Chapter04
