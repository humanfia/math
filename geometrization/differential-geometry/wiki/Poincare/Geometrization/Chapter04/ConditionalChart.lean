module

public import Poincare.Geometrization.Chapter04.StrutMargin

@[expose] public section

/-!
# GC blueprint, Chapter 4: the conditional uniform chart

This file proves AC12.  It assembles AC11's dimension-controlled struts with
the angular obstruction and the controlled-domain hinge comparisons, applies
AC10 on a quantitatively shortened ball, and pads the resulting `ℝᵐ` chart
isometrically into `ℝⁿ`.
-/

open Set
open scoped ENNReal

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

/-- The canonical index equivalence used to pad the first `m` coordinates
inside `n` coordinates. -/
def finPadEquiv {m n : ℕ} (hmn : m ≤ n) :
    Fin n ≃ Fin m ⊕ Fin (n - m) :=
  (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))).symm

/-- Isometric zero-padding from `ℝᵐ` to `ℝⁿ`. -/
def euclideanPad {m n : ℕ} (hmn : m ≤ n) :
    EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) := fun x ↦
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finPadEquiv hmn)
  let s := PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2
    (fun _ : Fin m ⊕ Fin (n - m) ↦ ℝ)
  e.symm (s.symm
    (WithLp.toLp 2 (x, (0 : EuclideanSpace ℝ (Fin (n - m))))))

@[simp] theorem euclideanPad_zero {m n : ℕ} (hmn : m ≤ n) :
    euclideanPad hmn (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  simp [euclideanPad]

theorem euclideanPad_dist {m n : ℕ} (hmn : m ≤ n)
    (x y : EuclideanSpace ℝ (Fin m)) :
    dist (euclideanPad hmn x) (euclideanPad hmn y) = dist x y := by
  simp [euclideanPad]

/-- The uniform distortion printed in AC12. -/
def conditionalChartDistortion (n : ℕ) : ℝ :=
  max (Real.sqrt n) (2 / Real.sin (dimensionAngle n))

theorem conditionalChartDistortion_one_le
    {n : ℕ} (hn : 1 ≤ n) : 1 ≤ conditionalChartDistortion n := by
  have hθ₀ : 0 < dimensionAngle n := by
    rw [dimensionAngle]
    positivity
  have hθhalf := dimensionAngle_lt_pi_div_two hn
  have hθpi : dimensionAngle n < Real.pi := by
    linarith [Real.pi_pos]
  have hsin : 0 < Real.sin (dimensionAngle n) :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀ hθpi
  have hsinle : Real.sin (dimensionAngle n) ≤ 1 :=
    Real.sin_le_one _
  apply le_trans (b := 2 / Real.sin (dimensionAngle n))
  · rw [le_div_iff₀ hsin]
    linarith
  · exact le_max_right _ _

/-- The inverse distortion is no larger than AC10's lower coefficient. -/
theorem inv_conditionalChartDistortion_le
    {n : ℕ} (hn : 1 ≤ n) :
    (conditionalChartDistortion n)⁻¹ ≤ Real.sin (dimensionAngle n) / 2 := by
  have hθ₀ : 0 < dimensionAngle n := by
    rw [dimensionAngle]
    positivity
  have hθpi : dimensionAngle n < Real.pi := by
    linarith [dimensionAngle_lt_pi_div_two hn, Real.pi_pos]
  have hsin : 0 < Real.sin (dimensionAngle n) :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀ hθpi
  have hLpos : 0 < conditionalChartDistortion n :=
    lt_of_lt_of_le zero_lt_one (conditionalChartDistortion_one_le hn)
  apply (inv_le_iff_one_le_mul₀ hLpos).2
  have hmax : 2 / Real.sin (dimensionAngle n) ≤
      conditionalChartDistortion n := le_max_right _ _
  calc
    1 = (Real.sin (dimensionAngle n) / 2) *
        (2 / Real.sin (dimensionAngle n)) := by field_simp
    _ ≤ (Real.sin (dimensionAngle n) / 2) *
        conditionalChartDistortion n :=
      mul_le_mul_of_nonneg_left hmax (by positivity)

/-- The `√m` Lipschitz constant from AC10 is bounded by AC12's distortion
whenever `m≤n`. -/
theorem sqrt_le_conditionalChartDistortion
    {m n : ℕ} (hmn : m ≤ n) :
    Real.sqrt m ≤ conditionalChartDistortion n := by
  apply (Real.sqrt_le_sqrt ?_).trans (le_max_left _ _)
  exact_mod_cast hmn

/-- The remaining local geometric input used to turn AC11's anchors into the
`DistanceCoordinateInput` of AC10.  These fields expose the chosen ambient
minimizing directions, the actual-angle/comparison-angle inequality, the
angular obstruction, and the controlled-domain hinge comparison. -/
structure ConditionalChartGeometryInput
    (X : Type*) [MetricSpace X] (q : X) (m n : ℕ) {S : ℝ}
    (A : DimensionControlledStruts X q m n S) where
  Direction : X → Type*
  angle : ∀ x, Direction x → Direction x → ℝ
  anchorDirection : ∀ x, x ∈ Metric.ball q A.radius →
    Option (Fin m) → Direction x
  anchorAngle_ge_comparison : ∀ x (hx : x ∈ Metric.ball q A.radius) j k,
    hyperbolicComparisonAngle x (A.anchor j) (A.anchor k) ≤
      angle x (anchorDirection x hx j) (anchorDirection x hx k)
  angularObstruction : ∀ x (hx : x ∈ Metric.ball q A.radius),
    AngularObstruction m (dimensionAngle n) (angle x)
  segmentDirection : ∀ x y, x ∈ Metric.ball q A.radius →
    y ∈ Metric.ball q A.radius → x ≠ y → Direction x
  hingeComparison : ∀ x y (hx : x ∈ Metric.ball q A.radius)
    (hy : y ∈ Metric.ball q A.radius) (hxy : x ≠ y) j,
    angle x (segmentDirection x y hx hy hxy) (anchorDirection x hx j) ≤
      Real.pi / 2 - dimensionAngle n →
    ShortHingeComparisonAtMinusOne x y (A.anchor j) (dimensionAngle n)

/-- Restrict the AC12 geometry to any smaller chart ball and package exactly
the hypotheses consumed by AC10. -/
def ConditionalChartGeometryInput.toDistanceCoordinateInput
    {X : Type*} [MetricSpace X] {q : X} {m n : ℕ} {S δ : ℝ}
    {A : DimensionControlledStruts X q m n S}
    (G : ConditionalChartGeometryInput X q m n A)
    (hn : 1 ≤ n)
    (hδA : δ ≤ A.radius) :
    DistanceCoordinateInput X q m δ (dimensionAngle n) (A.scale / 2) where
  anchor := A.anchor
  Direction := G.Direction
  angle := G.angle
  anchorDirection := fun x hx ↦
    G.anchorDirection x (Metric.ball_subset_ball hδA hx)
  anchorDirections_pairwise := by
    intro x hx j k hjk
    have hxA := Metric.ball_subset_ball hδA hx
    have hcomp := A.comparison_on_ball x hxA j k hjk
    have hactual := G.anchorAngle_ge_comparison x hxA j k
    exact (by
      calc
        Real.pi / 2 + dimensionAngle n <
            Real.pi / 2 + 4 * dimensionAngle n := by
          have hθ : 0 < dimensionAngle n := by
            rw [dimensionAngle]
            positivity
          linarith
        _ < hyperbolicComparisonAngle x (A.anchor j) (A.anchor k) := hcomp
        _ ≤ G.angle x (G.anchorDirection x hxA j)
            (G.anchorDirection x hxA k) := hactual)
  angularObstruction := fun x hx ↦
    G.angularObstruction x (Metric.ball_subset_ball hδA hx)
  segmentDirection := fun x y hx hy hxy ↦
    G.segmentDirection x y (Metric.ball_subset_ball hδA hx)
      (Metric.ball_subset_ball hδA hy) hxy
  hingeComparison := by
    intro x y hx hy hxy j hangle
    exact G.hingeComparison x y
      (Metric.ball_subset_ball hδA hx)
      (Metric.ball_subset_ball hδA hy) hxy j hangle
  anchor_far := by
    intro x hx j
    exact (A.anchor_far_on_ball x
      (Metric.ball_subset_ball hδA hx) j).le

/-- **AC12, conditional uniform chart part of AC07.**

The resulting chart is padded into `ℝⁿ` and has the single distortion
`max{√n,2/sin(1/(8n))}`, independent of the source and chart radius. -/
theorem exists_conditional_uniform_chart
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    {p q : X} {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {R : ℝ} (hR : 0 < R) (_hq : q ∈ Metric.ball p (R / 2))
    (_hX : IsMetricLengthSpace X)
    (T : EuclideanTangentStrutInput X q m)
    (geometry : ∀ {A : DimensionControlledStruts X q m n (R / 8)},
      ConditionalChartGeometryInput X q m n A) :
    Nonempty (AmbientBilipschitzChart X n q
      (conditionalChartDistortion n)) := by
  have hn : 1 ≤ n := hm.trans hmn
  have hθ₀ : 0 < dimensionAngle n := by
    rw [dimensionAngle]
    positivity
  have hθhalf := dimensionAngle_lt_pi_div_two hn
  obtain ⟨A⟩ := exists_dimensionControlledStruts hm hmn
    (S := R / 8) (by positivity) T
  let a₀ : ℝ := A.scale / 2
  have ha₀ : 0 < a₀ := by
    dsimp only [a₀]
    linarith [A.scale_pos]
  have hτ : 0 < shortHingeScale a₀ (dimensionAngle n) :=
    shortHingeScale_pos ha₀ hθ₀ hθhalf
  let δ : ℝ := min (A.radius / 2)
    (min (A.scale / 8) (shortHingeScale a₀ (dimensionAngle n) / 2))
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact lt_min (by linarith [A.radius_pos])
      (lt_min (by linarith [A.scale_pos]) (by linarith))
  have hδA : δ ≤ A.radius := by
    exact (min_le_left _ _).trans (by linarith [A.radius_pos])
  have hδscale : 2 * δ ≤ shortHingeScale a₀ (dimensionAngle n) := by
    have h : δ ≤ shortHingeScale a₀ (dimensionAngle n) / 2 := by
      dsimp only [δ]
      exact (min_le_right (A.radius / 2) _).trans
        (min_le_right (A.scale / 8) _)
    linarith
  let D : DistanceCoordinateInput X q m δ (dimensionAngle n) a₀ :=
    (geometry (A := A)).toDistanceCoordinateInput hn hδA
  have hembed := quantitative_distance_coordinate_embedding
    hm hδ hθ₀ hθhalf ha₀ hδscale D
  let L : ℝ := conditionalChartDistortion n
  have hL : 1 ≤ L := conditionalChartDistortion_one_le hn
  have hinv : L⁻¹ ≤ Real.sin (dimensionAngle n) / 2 :=
    inv_conditionalChartDistortion_le hn
  have hsqrt : Real.sqrt m ≤ L :=
    sqrt_le_conditionalChartDistortion hmn
  refine ⟨{
    radius := δ
    radius_pos := hδ
    toFun := fun x ↦ euclideanPad hmn (distanceCoordinateMap D x)
    map_basepoint := ?_
    lower := ?_
    upper := ?_ }⟩
  · rw [hembed.1, euclideanPad_zero]
  · intro u v
    rw [euclideanPad_dist]
    calc
      L⁻¹ * dist (u : X) (v : X) ≤
          (Real.sin (dimensionAngle n) / 2) * dist (u : X) (v : X) :=
        mul_le_mul_of_nonneg_right hinv dist_nonneg
      _ ≤ dist (distanceCoordinateMap D (u : X))
          (distanceCoordinateMap D (v : X)) :=
        (hembed.2 (u : X) u.2 (v : X) v.2).1
  · intro u v
    rw [euclideanPad_dist]
    calc
      dist (distanceCoordinateMap D (u : X))
          (distanceCoordinateMap D (v : X)) ≤
          Real.sqrt m * dist (u : X) (v : X) :=
        (hembed.2 (u : X) u.2 (v : X) v.2).2
      _ ≤ L * dist (u : X) (v : X) :=
        mul_le_mul_of_nonneg_right hsqrt dist_nonneg

end

end Poincare.Geometrization.Chapter04
