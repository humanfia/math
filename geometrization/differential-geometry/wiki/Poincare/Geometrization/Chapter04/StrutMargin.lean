module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Poincare.Geometrization.Chapter04.DistanceCoordinates

@[expose] public section

/-!
# GC blueprint, Chapter 4: dimension-controlled strut margins

This file formalizes AC11.  Since mathlib currently has no Alexandrov tangent
cone or space-of-directions API, the cone-isometry, density of geodesic
directions, and comparison-angle convergence are exposed in
`EuclideanTangentStrutInput`.  The dimension arithmetic, common-scale choice,
hyperbolic comparison-angle continuity, neighborhood shrinking, and anchor
distance estimate are proved here.
-/

open Filter Set
open scoped Topology

namespace Poincare.Geometrization.Chapter04

noncomputable section

/-- The dimension-dependent angle parameter `θₙ=1/(8n)` from AC11. -/
def dimensionAngle (n : ℕ) : ℝ := 1 / (8 * n)

/-- For `1 ≤ m ≤ n`, the regular-simplex angular excess
`arcsin(1/m)` is at least `1/n = 8θₙ`. -/
theorem inv_dimension_le_arcsin_inv
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    1 / (n : ℝ) ≤ Real.arcsin (1 / (m : ℝ)) := by
  have hmPos : 0 < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hnPos : 0 < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one hm) hmn)
  have hmnReal : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hinv : 1 / (n : ℝ) ≤ 1 / (m : ℝ) :=
    one_div_le_one_div_of_le hmPos hmnReal
  have hx₀ : 0 ≤ 1 / (m : ℝ) := by positivity
  have hx₁ : 1 / (m : ℝ) ≤ 1 := by
    apply (div_le_one₀ hmPos).mpr
    exact_mod_cast hm
  have harcsin₀ : 0 ≤ Real.arcsin (1 / (m : ℝ)) := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hx₀
  have hself : 1 / (m : ℝ) ≤ Real.arcsin (1 / (m : ℝ)) := by
    have hsin := Real.sin_le harcsin₀
    rw [Real.sin_arcsin (by linarith) hx₁] at hsin
    exact hsin
  exact hinv.trans hself

/-- Eight copies of `θₙ` are exactly `1/n` for positive `n`. -/
theorem eight_mul_dimensionAngle {n : ℕ} (hn : 1 ≤ n) :
    8 * dimensionAngle n = 1 / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn))
  rw [dimensionAngle]
  field_simp

/-- `θₙ` lies in the angular range required by AC09 whenever `n≥1`. -/
theorem dimensionAngle_lt_pi_div_two {n : ℕ} (hn : 1 ≤ n) :
    dimensionAngle n < Real.pi / 2 := by
  have hnReal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : (8 : ℝ) ≤ 8 * n := by nlinarith
  have hθle : dimensionAngle n ≤ 1 / 8 := by
    rw [dimensionAngle]
    exact one_div_le_one_div_of_le (by norm_num) hden
  linarith [Real.one_le_pi_div_two]

/-- The hyperbolic comparison angle determined by the three metric side
lengths, with the same curvature `-1` normalization as AC02 and AC09. -/
def hyperbolicComparisonAngle
    {X : Type*} [PseudoMetricSpace X] (x y z : X) : ℝ :=
  Real.arccos
    (hyperbolicComparisonCosine (dist x y) (dist x z) (dist y z))

/-- The comparison angle varies continuously with its vertex as long as the
two radial sides are nonzero.  This includes collinear limiting triangles. -/
theorem continuousAt_hyperbolicComparisonAngle
    {X : Type*} [MetricSpace X] {q y z : X}
    (hqy : q ≠ y) (hqz : q ≠ z) :
    ContinuousAt (fun x ↦ hyperbolicComparisonAngle x y z) q := by
  have hA : ContinuousAt (fun x : X ↦ dist x y) q :=
    (continuous_id.dist continuous_const).continuousAt
  have hB : ContinuousAt (fun x : X ↦ dist x z) q :=
    (continuous_id.dist continuous_const).continuousAt
  have hC : ContinuousAt (fun _x : X ↦ dist y z) q := continuousAt_const
  have hA0 : dist q y ≠ 0 := dist_ne_zero.mpr hqy
  have hB0 : dist q z ≠ 0 := dist_ne_zero.mpr hqz
  have hnum : ContinuousAt (fun x : X ↦
      Real.cosh (dist x y) * Real.cosh (dist x z) - Real.cosh (dist y z)) q :=
    ((Real.continuous_cosh.continuousAt.comp hA).mul
      (Real.continuous_cosh.continuousAt.comp hB)).sub
        (Real.continuous_cosh.continuousAt.comp hC)
  have hden : ContinuousAt (fun x : X ↦
      Real.sinh (dist x y) * Real.sinh (dist x z)) q :=
    (Real.continuous_sinh.continuousAt.comp hA).mul
      (Real.continuous_sinh.continuousAt.comp hB)
  have hden0 : Real.sinh (dist q y) * Real.sinh (dist q z) ≠ 0 := by
    apply mul_ne_zero
    · exact Real.sinh_ne_zero.mpr hA0
    · exact Real.sinh_ne_zero.mpr hB0
  have hquot : ContinuousAt (fun x : X ↦
      (Real.cosh (dist x y) * Real.cosh (dist x z) - Real.cosh (dist y z)) /
        (Real.sinh (dist x y) * Real.sinh (dist x z))) q :=
    hnum.div hden hden0
  have hEq : (fun x : X ↦
      hyperbolicComparisonCosine (dist x y) (dist x z) (dist y z)) =ᶠ[𝓝 q]
      fun x : X ↦
        (Real.cosh (dist x y) * Real.cosh (dist x z) - Real.cosh (dist y z)) /
          (Real.sinh (dist x y) * Real.sinh (dist x z)) := by
    filter_upwards [hA.eventually_ne hA0, hB.eventually_ne hB0] with x hxy hxz
    simp only [hyperbolicComparisonCosine, if_neg (not_or_intro hxy hxz)]
  have hcosine : ContinuousAt (fun x : X ↦
      hyperbolicComparisonCosine (dist x y) (dist x z) (dist y z)) q :=
    hquot.congr_of_eventuallyEq hEq
  exact hcosine.arccos

/-- A finite family of strict comparison-angle inequalities at `q` remains
strict on one common metric neighborhood. -/
theorem exists_ball_comparisonAngle_margin
    {X : Type*} [MetricSpace X] {q : X}
    {ι : Type*} [Finite ι] (z : ι → X) (hneq : ∀ j, q ≠ z j)
    {baseMargin localMargin : ℝ} (hbase : localMargin < baseMargin)
    (hangles : ∀ j k, j ≠ k →
      baseMargin < hyperbolicComparisonAngle q (z j) (z k)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ Metric.ball q ρ, ∀ j k, j ≠ k →
      localMargin < hyperbolicComparisonAngle x (z j) (z k) := by
  have hEventually : ∀ᶠ x in 𝓝 q, ∀ j k, j ≠ k →
      localMargin < hyperbolicComparisonAngle x (z j) (z k) := by
    apply Filter.eventually_all.mpr
    intro j
    apply Filter.eventually_all.mpr
    intro k
    by_cases hjk : j = k
    · exact Eventually.of_forall fun _ hne ↦ (hne hjk).elim
    · have hq : localMargin < hyperbolicComparisonAngle q (z j) (z k) :=
        hbase.trans (hangles j k hjk)
      exact (continuousAt_const.eventually_lt
        (continuousAt_hyperbolicComparisonAngle (hneq j) (hneq k)) hq).mono
          fun _ hx _ ↦ hx
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hEventually
  exact ⟨ρ, hρ, fun x hx ↦ hball (Metric.mem_ball.mp hx)⟩

/-- Source-qualified boundary for AC11's tangent-cone argument.  The first
field is the regular-simplex approximation obtained from a cone isometry and
density of geodesic directions.  The last field is precisely the uniform
finite-family consequence of convergence of shortened comparison angles. -/
structure EuclideanTangentStrutInput
    (X : Type*) [MetricSpace X] (q : X) (m : ℕ) where
  Direction : Type*
  angularDistance : Direction → Direction → ℝ
  endpoint : Direction → ℝ → X
  endpoint_distance : ∀ ξ s, 0 ≤ s → dist q (endpoint ξ s) = s
  approximate_regular_simplex : ∀ ε : ℝ, 0 < ε →
    ∃ ζ : Option (Fin m) → Direction, ∀ j k, j ≠ k →
      Real.pi / 2 + Real.arcsin (1 / (m : ℝ)) - 2 * ε <
        angularDistance (ζ j) (ζ k)
  shortened_comparison_close : ∀ (ζ : Option (Fin m) → Direction)
    (η : ℝ), 0 < η → ∀ S : ℝ, 0 < S →
    ∃ s : ℝ, 0 < s ∧ s < S ∧ ∀ j k, j ≠ k →
      |hyperbolicComparisonAngle q (endpoint (ζ j) s) (endpoint (ζ k) s) -
        angularDistance (ζ j) (ζ k)| < η

/-- The complete output of AC11 at one chosen upper scale. -/
structure DimensionControlledStruts
    (X : Type*) [MetricSpace X] (q : X) (m n : ℕ) (S : ℝ) where
  scale : ℝ
  scale_pos : 0 < scale
  scale_lt : scale < S
  anchor : Option (Fin m) → X
  anchor_radius : ∀ j, dist q (anchor j) = scale
  comparison_at_base : ∀ j k, j ≠ k →
    Real.pi / 2 + 5 * dimensionAngle n <
      hyperbolicComparisonAngle q (anchor j) (anchor k)
  radius : ℝ
  radius_pos : 0 < radius
  comparison_on_ball : ∀ x ∈ Metric.ball q radius, ∀ j k, j ≠ k →
    Real.pi / 2 + 4 * dimensionAngle n <
      hyperbolicComparisonAngle x (anchor j) (anchor k)
  anchor_far_on_ball : ∀ x ∈ Metric.ball q radius, ∀ j,
    scale / 2 < dist x (anchor j)

/-- **AC11, a dimension-controlled strut margin.**

For every prescribed positive upper scale, the tangent input produces `m+1`
anchors at one smaller common scale and one ambient neighborhood with the
printed `5θₙ` and `4θₙ` margins. -/
theorem exists_dimensionControlledStruts
    {X : Type*} [MetricSpace X] {q : X} {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) {S : ℝ} (hS : 0 < S)
    (H : EuclideanTangentStrutInput X q m) :
    Nonempty (DimensionControlledStruts X q m n S) := by
  have hn : 1 ≤ n := hm.trans hmn
  have hθ : 0 < dimensionAngle n := by
    rw [dimensionAngle]
    positivity
  obtain ⟨ζ, hζ⟩ := H.approximate_regular_simplex (dimensionAngle n) hθ
  obtain ⟨s, hs, hsS, hclose⟩ :=
    H.shortened_comparison_close ζ (dimensionAngle n) hθ S hS
  let z : Option (Fin m) → X := fun j ↦ H.endpoint (ζ j) s
  have hzdist : ∀ j, dist q (z j) = s := fun j ↦
    H.endpoint_distance (ζ j) s hs.le
  have harcsin : 8 * dimensionAngle n ≤
      Real.arcsin (1 / (m : ℝ)) := by
    rw [eight_mul_dimensionAngle hn]
    exact inv_dimension_le_arcsin_inv hm hmn
  have hangular : ∀ j k, j ≠ k →
      Real.pi / 2 + 6 * dimensionAngle n <
        H.angularDistance (ζ j) (ζ k) := by
    intro j k hjk
    have h := hζ j k hjk
    linarith
  have hbase : ∀ j k, j ≠ k →
      Real.pi / 2 + 5 * dimensionAngle n <
        hyperbolicComparisonAngle q (z j) (z k) := by
    intro j k hjk
    have hc := hclose j k hjk
    have hlower : H.angularDistance (ζ j) (ζ k) - dimensionAngle n <
        hyperbolicComparisonAngle q (z j) (z k) := by
      have hcLower := (abs_lt.mp hc).1
      dsimp only [z] at hcLower ⊢
      linarith
    linarith [hangular j k hjk]
  have hzneq : ∀ j, q ≠ z j := by
    intro j hqz
    have := hzdist j
    rw [hqz, dist_self] at this
    linarith
  obtain ⟨ρ₀, hρ₀, hlocal⟩ := exists_ball_comparisonAngle_margin z hzneq
    (baseMargin := Real.pi / 2 + 5 * dimensionAngle n)
    (localMargin := Real.pi / 2 + 4 * dimensionAngle n)
    (by linarith) hbase
  let ρ : ℝ := min ρ₀ (s / 2)
  have hρ : 0 < ρ := by
    dsimp only [ρ]
    positivity
  refine ⟨{
    scale := s
    scale_pos := hs
    scale_lt := hsS
    anchor := z
    anchor_radius := hzdist
    comparison_at_base := hbase
    radius := ρ
    radius_pos := hρ
    comparison_on_ball := ?_
    anchor_far_on_ball := ?_ }⟩
  · intro x hx j k hjk
    apply hlocal x (Metric.mem_ball.mpr ?_) j k hjk
    exact (Metric.mem_ball.mp hx).trans_le (min_le_left _ _)
  · intro x hx j
    have hxq : dist x q < s / 2 :=
      (Metric.mem_ball.mp hx).trans_le (min_le_right _ _)
    have htri : s ≤ dist q x + dist x (z j) := by
      rw [← hzdist j]
      exact dist_triangle _ _ _
    rw [dist_comm q x] at htri
    linarith

end

end Poincare.Geometrization.Chapter04
