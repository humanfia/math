module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Slope
public import Poincare.Geometrization.Chapter04.ControlledRadius

@[expose] public section

/-!
# GC blueprint, Chapter 4: quantitative radial contraction

This file develops the hyperbolic calculation in AC03.  The key scalar
estimate is proved from convexity of `sinh` on the nonnegative ray and the
hyperbolic cosine law encoded by `hyperbolicRadialModelDistance`.
-/

open Set

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

/-- `sinh` is convex on the nonnegative ray. -/
theorem convexOn_sinh_Ici : ConvexOn ℝ (Set.Ici 0) Real.sinh := by
  apply convexOn_of_deriv2_nonneg' (convex_Ici 0)
  · exact Real.differentiable_sinh.differentiableOn
  · rw [Real.deriv_sinh]
    exact Real.differentiable_cosh.differentiableOn
  · intro u hu
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
      Real.deriv_sinh, Real.deriv_cosh]
    exact Real.sinh_nonneg_iff.mpr hu

/-- The secant slopes `sinh u / u` increase on the positive ray, in the
cross-multiplied form that remains meaningful at `u=0`. -/
theorem mul_sinh_le_mul_sinh
    {u S : ℝ} (hu : 0 ≤ u) (huS : u ≤ S) :
    S * Real.sinh u ≤ u * Real.sinh S := by
  by_cases hu0 : u = 0
  · subst u
    simp
  have huPos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  have hSPos : 0 < S := huPos.trans_le huS
  have hslope := convexOn_sinh_Ici.secant_mono
    (a := 0) (x := u) (y := S)
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu)
    (Set.mem_Ici.mpr hSPos.le) hu0 (ne_of_gt hSPos) huS
  simp only [Real.sinh_zero, sub_zero] at hslope
  rw [div_le_div_iff₀ huPos hSPos] at hslope
  nlinarith

/-- Convexity of `sinh` and `sinh 0 = 0`: scaling a nonnegative argument
toward zero scales its hyperbolic sine by at most the same factor. -/
theorem sinh_mul_le_mul_sinh
    {u t : ℝ} (hu : 0 ≤ u) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sinh (t * u) ≤ t * Real.sinh u := by
  have h := mul_sinh_le_mul_sinh (u := t * u) (S := u)
    (mul_nonneg ht0 hu) (by nlinarith)
  by_cases hu0 : u = 0
  · subst u
    simp
  have huPos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  nlinarith

/-- Uniform lower scaling used in the negative-curvature radial estimate.
For `0 ≤ u ≤ S`, the coefficient is independent of `u`. -/
theorem sinh_mul_lower_uniform
    {u S t : ℝ} (hS : 0 < S) (hu : 0 ≤ u) (huS : u ≤ S)
    (ht : 0 ≤ t) :
    (t * S / Real.sinh S) * Real.sinh u ≤ Real.sinh (t * u) := by
  have hsinhS : 0 < Real.sinh S := Real.sinh_pos_iff.mpr hS
  have hcross := mul_sinh_le_mul_sinh hu huS
  have hratio : (S / Real.sinh S) * Real.sinh u ≤ u := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hsinhS]
    nlinarith
  have hscaled : (t * S / Real.sinh S) * Real.sinh u ≤ t * u := by
    calc
      (t * S / Real.sinh S) * Real.sinh u =
          t * ((S / Real.sinh S) * Real.sinh u) := by ring
      _ ≤ t * u := mul_le_mul_of_nonneg_left hratio ht
  exact hscaled.trans (Real.self_le_sinh_iff.mpr (mul_nonneg ht hu))

/-- Squared version of the uniform lower scaling, valid for an argument of
either sign. -/
theorem sq_sinh_mul_lower_uniform
    {u S t : ℝ} (hS : 0 < S) (huS : |u| ≤ S) (ht : 0 ≤ t) :
    (t * S / Real.sinh S) ^ 2 * Real.sinh u ^ 2 ≤
      Real.sinh (t * u) ^ 2 := by
  let lmb := t * S / Real.sinh S
  have hlmb : 0 ≤ lmb := by
    dsimp only [lmb]
    positivity
  have hbase := sinh_mul_lower_uniform hS (abs_nonneg u) huS ht
  have hnonnegLeft : 0 ≤ lmb * Real.sinh |u| :=
    mul_nonneg hlmb (Real.sinh_nonneg_iff.mpr (abs_nonneg u))
  have hnonnegRight : 0 ≤ Real.sinh (t * |u|) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg ht (abs_nonneg u))
  have hsq : (lmb * Real.sinh |u|) ^ 2 ≤ Real.sinh (t * |u|) ^ 2 :=
    (sq_le_sq₀ hnonnegLeft hnonnegRight).mpr hbase
  dsimp only [lmb] at hsq ⊢
  have habsMul : |t * u| = t * |u| := by
    rw [abs_mul, abs_of_nonneg ht]
  rw [← Real.abs_sinh u, ← habsMul, ← Real.abs_sinh (t * u)] at hsq
  simpa only [sq_abs, mul_pow] using hsq

/-- The standard half-angle identity in the normalization used below. -/
theorem cosh_sub_one_eq_two_mul_sinh_sq_half (u : ℝ) :
    Real.cosh u - 1 = 2 * Real.sinh (u / 2) ^ 2 := by
  calc
    Real.cosh u - 1 = Real.cosh (2 * (u / 2)) - 1 := by ring_nf
    _ = Real.cosh (u / 2) ^ 2 + Real.sinh (u / 2) ^ 2 - 1 := by
      rw [Real.cosh_two_mul]
    _ = 2 * Real.sinh (u / 2) ^ 2 := by
      rw [Real.cosh_sq']
      ring

/-- The same-fraction hyperbolic cosine-law argument. -/
def hyperbolicEqualFractionArgument (a b c t : ℝ) : ℝ :=
  Real.cosh (t * a) * Real.cosh (t * b) -
    Real.sinh (t * a) * Real.sinh (t * b) *
      hyperbolicComparisonCosine a b c

/-- The comparison-angle cosine is at most one whenever the opposite side is
at least the difference of the radial side lengths. -/
theorem hyperbolicComparisonCosine_le_one
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hdiff : |a - b| ≤ c) :
    hyperbolicComparisonCosine a b c ≤ 1 := by
  have hden : 0 < Real.sinh a * Real.sinh b :=
    mul_pos (Real.sinh_pos_iff.mpr ha) (Real.sinh_pos_iff.mpr hb)
  have hcosh : Real.cosh (a - b) ≤ Real.cosh c := by
    rw [Real.cosh_le_cosh, abs_of_nonneg hc]
    exact hdiff
  rw [Real.cosh_sub] at hcosh
  rw [hyperbolicComparisonCosine, if_neg (by simp [ha.ne', hb.ne']),
    div_le_iff₀ hden]
  nlinarith

/-- At full scale the cosine-law argument recovers the opposite side. -/
theorem hyperbolicEqualFractionArgument_one
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    hyperbolicEqualFractionArgument a b c 1 = Real.cosh c := by
  have hsa : Real.sinh a ≠ 0 := (Real.sinh_pos_iff.mpr ha).ne'
  have hsb : Real.sinh b ≠ 0 := (Real.sinh_pos_iff.mpr hb).ne'
  rw [hyperbolicEqualFractionArgument, hyperbolicComparisonCosine,
    if_neg (by simp [ha.ne', hb.ne'])]
  simp only [one_mul]
  field_simp
  ring

/-- Half-angle decomposition of the cosine-law argument. -/
theorem hyperbolicEqualFractionArgument_sub_one
    (a b c t : ℝ) :
    hyperbolicEqualFractionArgument a b c t - 1 =
      2 * Real.sinh (t * (a - b) / 2) ^ 2 +
        Real.sinh (t * a) * Real.sinh (t * b) *
          (1 - hyperbolicComparisonCosine a b c) := by
  rw [hyperbolicEqualFractionArgument]
  calc
    Real.cosh (t * a) * Real.cosh (t * b) -
          Real.sinh (t * a) * Real.sinh (t * b) *
            hyperbolicComparisonCosine a b c - 1 =
        (Real.cosh (t * a) * Real.cosh (t * b) -
          Real.sinh (t * a) * Real.sinh (t * b)) - 1 +
        Real.sinh (t * a) * Real.sinh (t * b) *
          (1 - hyperbolicComparisonCosine a b c) := by ring
    _ = Real.cosh (t * a - t * b) - 1 +
        Real.sinh (t * a) * Real.sinh (t * b) *
          (1 - hyperbolicComparisonCosine a b c) := by
      rw [Real.cosh_sub]
    _ = Real.cosh (t * (a - b)) - 1 +
        Real.sinh (t * a) * Real.sinh (t * b) *
          (1 - hyperbolicComparisonCosine a b c) := by ring
    _ = 2 * Real.sinh (t * (a - b) / 2) ^ 2 +
        Real.sinh (t * a) * Real.sinh (t * b) *
          (1 - hyperbolicComparisonCosine a b c) := by
      rw [cosh_sub_one_eq_two_mul_sinh_sq_half]

/-- The same-fraction cosine-law argument grows by at least the square of
the uniform radial factor. -/
theorem hyperbolicEqualFractionArgument_scale
    {a b c S t : ℝ} (hS : 0 < S)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (haS : a ≤ S) (hbS : b ≤ S) (hdiff : |a - b| ≤ c)
    (ht : 0 ≤ t) :
    1 + (t * S / Real.sinh S) ^ 2 * (Real.cosh c - 1) ≤
      hyperbolicEqualFractionArgument a b c t := by
  let lmb := t * S / Real.sinh S
  have hlmb : 0 ≤ lmb := by
    dsimp only [lmb]
    positivity
  have hcos : hyperbolicComparisonCosine a b c ≤ 1 :=
    hyperbolicComparisonCosine_le_one ha hb hc hdiff
  have hgap : 0 ≤ 1 - hyperbolicComparisonCosine a b c := sub_nonneg.mpr hcos
  have ha0 : 0 ≤ a := ha.le
  have hb0 : 0 ≤ b := hb.le
  have habS : |(a - b) / 2| ≤ S := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hab : |a - b| ≤ S := by
      rw [abs_sub_le_iff]
      constructor <;> linarith
    nlinarith
  have hdiffSq := sq_sinh_mul_lower_uniform hS habS ht
  have hdiffSq' :
      lmb ^ 2 * Real.sinh ((a - b) / 2) ^ 2 ≤
        Real.sinh (t * (a - b) / 2) ^ 2 := by
    dsimp only [lmb]
    convert hdiffSq using 1 <;> ring
  have haSinh := sinh_mul_lower_uniform hS ha0 haS ht
  have hbSinh := sinh_mul_lower_uniform hS hb0 hbS ht
  have hsa0 : 0 ≤ Real.sinh a := Real.sinh_nonneg_iff.mpr ha0
  have hsb0 : 0 ≤ Real.sinh b := Real.sinh_nonneg_iff.mpr hb0
  have hsta0 : 0 ≤ Real.sinh (t * a) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg ht ha0)
  have hprod :
      lmb ^ 2 * (Real.sinh a * Real.sinh b) ≤
        Real.sinh (t * a) * Real.sinh (t * b) := by
    have hmul := mul_le_mul haSinh hbSinh
      (mul_nonneg hlmb hsb0) hsta0
    dsimp only [lmb] at hmul ⊢
    nlinarith
  have hprodGap :
      lmb ^ 2 * (Real.sinh a * Real.sinh b *
          (1 - hyperbolicComparisonCosine a b c)) ≤
        Real.sinh (t * a) * Real.sinh (t * b) *
          (1 - hyperbolicComparisonCosine a b c) := by
    calc
      lmb ^ 2 * (Real.sinh a * Real.sinh b *
          (1 - hyperbolicComparisonCosine a b c)) =
        (lmb ^ 2 * (Real.sinh a * Real.sinh b)) *
          (1 - hyperbolicComparisonCosine a b c) := by ring
      _ ≤ (Real.sinh (t * a) * Real.sinh (t * b)) *
          (1 - hyperbolicComparisonCosine a b c) :=
        mul_le_mul_of_nonneg_right hprod hgap
      _ = _ := by ring
  have hscaled :
      lmb ^ 2 * (hyperbolicEqualFractionArgument a b c 1 - 1) ≤
        hyperbolicEqualFractionArgument a b c t - 1 := by
    rw [hyperbolicEqualFractionArgument_sub_one,
      hyperbolicEqualFractionArgument_sub_one]
    simp only [one_mul]
    nlinarith [hdiffSq', hprodGap]
  rw [hyperbolicEqualFractionArgument_one ha hb] at hscaled
  dsimp only [lmb] at hscaled ⊢
  linarith

/-- Scaling toward zero gives the complementary upper estimate for `cosh`.
This is the convexity step that converts the squared radial factor back to a
linear lower bound on distance. -/
theorem cosh_mul_le_one_add_sq_mul_cosh_sub_one
    {c lmb : ℝ} (hc : 0 ≤ c) (hlmb0 : 0 ≤ lmb) (hlmb1 : lmb ≤ 1) :
    Real.cosh (lmb * c) ≤ 1 + lmb ^ 2 * (Real.cosh c - 1) := by
  have hhalf : 0 ≤ c / 2 := by positivity
  have hsinh := sinh_mul_le_mul_sinh hhalf hlmb0 hlmb1
  have hleft0 : 0 ≤ Real.sinh (lmb * (c / 2)) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg hlmb0 hhalf)
  have hright0 : 0 ≤ lmb * Real.sinh (c / 2) :=
    mul_nonneg hlmb0 (Real.sinh_nonneg_iff.mpr hhalf)
  have hsq := (sq_le_sq₀ hleft0 hright0).mpr hsinh
  have heq : lmb * c / 2 = lmb * (c / 2) := by ring
  have hidLeft := cosh_sub_one_eq_two_mul_sinh_sq_half (lmb * c)
  have hidRight := cosh_sub_one_eq_two_mul_sinh_sq_half c
  rw [heq] at hidLeft
  nlinarith [hsq, hidLeft, hidRight]

/-- The hyperbolic comparison distance between equal-fraction radial points
is bounded below by the explicit uniform factor used in AC03. -/
theorem hyperbolicRadialModelDistance_same_fraction_lower_of_pos
    {a b c S t : ℝ} (hS : 0 < S)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (haS : a ≤ S) (hbS : b ≤ S) (hdiff : |a - b| ≤ c)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t * S / Real.sinh S) * c ≤
      hyperbolicRadialModelDistance a b c t t := by
  let lmb := t * S / Real.sinh S
  let A := hyperbolicEqualFractionArgument a b c t
  have hlmb0 : 0 ≤ lmb := by
    dsimp only [lmb]
    positivity
  have hSleSinh : S ≤ Real.sinh S := Real.self_le_sinh_iff.mpr hS.le
  have hlmb1 : lmb ≤ 1 := by
    have hsinhS : 0 < Real.sinh S := Real.sinh_pos_iff.mpr hS
    dsimp only [lmb]
    rw [div_le_one₀ hsinhS]
    nlinarith
  have hscale := hyperbolicEqualFractionArgument_scale hS ha hb hc
    haS hbS hdiff ht0
  have hcoshScale :=
    cosh_mul_le_one_add_sq_mul_cosh_sub_one hc hlmb0 hlmb1
  have hcoshLe : Real.cosh (lmb * c) ≤ A := by
    dsimp only [A]
    exact hcoshScale.trans hscale
  have hA : 1 ≤ A := by
    have hcoshOne : 1 ≤ Real.cosh (lmb * c) := Real.one_le_cosh _
    exact hcoshOne.trans hcoshLe
  have harcosh0 : 0 ≤ Real.arcosh A := Real.arcosh_nonneg hA
  have hlmbc0 : 0 ≤ lmb * c := mul_nonneg hlmb0 hc
  have hdist : lmb * c ≤ Real.arcosh A := by
    rw [← abs_of_nonneg hlmbc0, ← abs_of_nonneg harcosh0,
      ← Real.cosh_le_cosh]
    rw [Real.cosh_arcosh hA]
    exact hcoshLe
  rw [hyperbolicRadialModelDistance, if_neg ha.ne', if_neg hb.ne']
  change lmb * c ≤ Real.arcosh A
  exact hdist

/-- Degenerate-inclusive form of the hyperbolic radial estimate.  The two
triangle inequalities involving the radial vertex identify the opposite side
when either radial length vanishes. -/
theorem hyperbolicRadialModelDistance_same_fraction_lower
    {a b c S t : ℝ} (hS : 0 < S)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (haS : a ≤ S) (hbS : b ≤ S)
    (hdiff : |a - b| ≤ c) (hcUpper : c ≤ a + b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t * S / Real.sinh S) * c ≤
      hyperbolicRadialModelDistance a b c t t := by
  have hsinhS : 0 < Real.sinh S := Real.sinh_pos_iff.mpr hS
  have hSleSinh : S ≤ Real.sinh S := Real.self_le_sinh_iff.mpr hS.le
  have hfactor : t * S / Real.sinh S ≤ t := by
    rw [div_le_iff₀ hsinhS]
    exact mul_le_mul_of_nonneg_left hSleSinh ht0
  by_cases ha0 : a = 0
  · subst a
    have hbc : b = c := by
      have hbc₁ : b ≤ c := by
        simpa [abs_of_nonneg hb] using hdiff
      linarith
    rw [hyperbolicRadialModelDistance, if_pos rfl, hbc,
      abs_of_nonneg (mul_nonneg ht0 hc)]
    exact mul_le_mul_of_nonneg_right hfactor hc
  by_cases hb0 : b = 0
  · subst b
    have hac : a = c := by
      have hac₁ : a ≤ c := by
        simpa [abs_of_nonneg ha] using hdiff
      linarith
    rw [hyperbolicRadialModelDistance, if_neg ha0, if_pos rfl, hac,
      abs_of_nonneg (mul_nonneg ht0 hc)]
    exact mul_le_mul_of_nonneg_right hfactor hc
  exact hyperbolicRadialModelDistance_same_fraction_lower_of_pos hS
    (lt_of_le_of_ne ha (Ne.symm ha0)) (lt_of_le_of_ne hb (Ne.symm hb0))
    hc haS hbS hdiff ht0 ht1

/-- A simultaneous choice of one ambient constant-speed minimizing path from
`q` to each point of `A`.  No continuity in the endpoint is required. -/
structure RadialPathSelection
    {X : Type*} [MetricSpace X] (q : X) (A : Set X) where
  path : A → Curve 0 1 X
  minimizing : ∀ z : A, IsConstantSpeedMinimizing (path z) q z

/-- AC01 supplies a radial path selection on every controlled closed ball. -/
theorem exists_radialPathSelection
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hX : IsMetricLengthSpace X) {p q : X} {R : ℝ}
    (hR : 0 < R)
    [LocallyCompactSpace (Metric.ball p (8 * R))]
    (hq : q ∈ Metric.ball p (R / 2)) :
    Nonempty (RadialPathSelection q (Metric.closedBall p R)) := by
  have hqR : q ∈ Metric.closedBall p R := by
    rw [Metric.mem_closedBall]
    have hqp : dist q p < R / 2 := Metric.mem_ball.mp hq
    linarith
  choose γ hγ _hγmem using fun z : Metric.closedBall p R ↦
    exists_minimizingPath_of_locallyCompact_ball hX p
      (r := R) (L := 8 * R) hR (by nlinarith) hqR z.2
  exact ⟨{ path := γ, minimizing := hγ }⟩

/-- The radial map associated with a path selection and a parameter in the
unit interval. -/
def radialContraction
    {X : Type*} [MetricSpace X] {q : X} {A : Set X}
    (P : RadialPathSelection q A) (t : Set.Icc (0 : ℝ) 1) : A → X :=
  fun z ↦ P.path z t

/-- **AC03, quantitative radial contraction at curvature minus one.**

For any simultaneous choice of ambient radial minimizers, the point at
fraction `δ/(2R)` lies in the ambient `δ`-ball and expands pairwise distances
by at least `δ / sinh(2R)`.  The comparison input is exactly AC02's
source-qualified local Toponogov interface. -/
theorem quantitative_radial_contraction
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hX : IsMetricLengthSpace X) {p q : X} {R δ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hδR : δ < R)
    [LocallyCompactSpace (Metric.ball p (8 * R))]
    (hq : q ∈ Metric.ball p (R / 2))
    (dU : MetricSpace (Metric.ball p (8 * R)))
    (hU : letI := intrinsicRegionMetricSpace dU;
      IsIntrinsicMetricOn (Metric.ball p (8 * R)))
    (hTop : letI := intrinsicRegionMetricSpace dU;
      LocalToponogovMinusOne
        (Z := IntrinsicRegion (Metric.ball p (8 * R))))
    (P : RadialPathSelection q (Metric.closedBall p R)) :
    let τ : Set.Icc (0 : ℝ) 1 :=
      ⟨δ / (2 * R), by
        constructor
        · positivity
        · apply (div_le_one₀ (by positivity)).mpr
          linarith⟩
    (∀ z, radialContraction P τ z ∈ Metric.ball q δ) ∧
      ∀ x y : Metric.closedBall p R,
        (δ / Real.sinh (2 * R)) * dist (x : X) (y : X) ≤
          dist (radialContraction P τ x) (radialContraction P τ y) := by
  letI := intrinsicRegionMetricSpace dU
  let τ : Set.Icc (0 : ℝ) 1 :=
    ⟨δ / (2 * R), by
      constructor
      · positivity
      · apply (div_le_one₀ (by positivity)).mpr
        linarith⟩
  have hτ0 : 0 ≤ (τ : ℝ) := τ.2.1
  have hτpos : 0 < (τ : ℝ) := by
    dsimp only [τ]
    positivity
  have hτ1 : (τ : ℝ) ≤ 1 := τ.2.2
  have hτmul : (τ : ℝ) * (2 * R) = δ := by
    dsimp only [τ]
    field_simp
  have hqz (z : Metric.closedBall p R) : dist q (z : X) < 2 * R := by
    have hqp : dist q p < R / 2 := Metric.mem_ball.mp hq
    have hpz : dist p (z : X) ≤ R := by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp z.2
    calc
      dist q (z : X) ≤ dist q p + dist p (z : X) := dist_triangle _ _ _
      _ < R / 2 + R := add_lt_add_of_lt_of_le hqp hpz
      _ < 2 * R := by linarith
  have hpathAtZero (z : Metric.closedBall p R) :
      P.path z ⟨0, by norm_num⟩ = q := (P.minimizing z).2.1.1
  constructor
  · intro z
    rw [Metric.mem_ball]
    calc
      dist (radialContraction P τ z) q =
          dist (P.path z τ) (P.path z ⟨0, by norm_num⟩) := by
            simp only [radialContraction, hpathAtZero]
      _ = |(τ : ℝ) - 0| * dist q (z : X) :=
        (P.minimizing z).2.2 τ ⟨0, by norm_num⟩
      _ = (τ : ℝ) * dist q (z : X) := by rw [sub_zero, abs_of_pos hτpos]
      _ < (τ : ℝ) * (2 * R) := mul_lt_mul_of_pos_left (hqz z) hτpos
      _ = δ := hτmul
  · intro x y
    obtain ⟨_hpathXTwo, _hpathYTwo, _hdistEq, _hcomplete, hcomparison⟩ :=
      controlled_radial_comparison_of_minimizers hX hR hq x.2 y.2
        (P.path x) (P.path y) (P.minimizing x) (P.minimizing y)
        dU hU hTop
    have hqx : dist q (x : X) ≤ 2 * R := (hqz x).le
    have hqy : dist q (y : X) ≤ 2 * R := (hqz y).le
    have hdiff : |dist q (x : X) - dist q (y : X)| ≤ dist (x : X) (y : X) := by
      simpa only [dist_comm q (x : X), dist_comm q (y : X)] using
        abs_dist_sub_le (x : X) (y : X) q
    have hcUpper : dist (x : X) (y : X) ≤
        dist q (x : X) + dist q (y : X) := by
      calc
        dist (x : X) (y : X) ≤ dist (x : X) q + dist q (y : X) :=
          dist_triangle _ _ _
        _ = dist q (x : X) + dist q (y : X) := by rw [dist_comm (x : X) q]
    have hmodel := hyperbolicRadialModelDistance_same_fraction_lower
      (S := 2 * R) (t := (τ : ℝ)) (by positivity)
      dist_nonneg dist_nonneg dist_nonneg hqx hqy hdiff hcUpper hτ0 hτ1
    have hcompare := hcomparison τ τ
    have hcoefficient :
        (τ : ℝ) * (2 * R) / Real.sinh (2 * R) =
          δ / Real.sinh (2 * R) := by rw [hτmul]
    calc
      (δ / Real.sinh (2 * R)) * dist (x : X) (y : X) =
          ((τ : ℝ) * (2 * R) / Real.sinh (2 * R)) *
            dist (x : X) (y : X) := by rw [hcoefficient]
      _ ≤ hyperbolicRadialModelDistance
          (dist q (x : X)) (dist q (y : X)) (dist (x : X) (y : X))
          (τ : ℝ) (τ : ℝ) := hmodel
      _ ≤ dist (radialContraction P τ x) (radialContraction P τ y) := hcompare

end

end Poincare.Geometrization.Chapter04
