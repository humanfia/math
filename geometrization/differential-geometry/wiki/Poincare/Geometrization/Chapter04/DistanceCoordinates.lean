module

public import Poincare.Geometrization.Chapter04.ShortHinge

@[expose] public section

/-!
# GC blueprint, Chapter 4: quantitative distance coordinates

This file proves AC10.  The angular obstruction is stated independently of a
particular construction of the space of directions.  Given the chosen anchor
and segment directions, it forces a usable hinge; AC09 then gives one large
coordinate difference.  Reversing the segment excludes the possibility that
both witnesses are the omitted base anchor.
-/

open Set

namespace Poincare.Geometrization.Chapter04

noncomputable section

/-- AC10's assertion `H(m,θ;x)`, with `Option (Fin m)` indexing the `m+1`
anchor directions (`none` is the base anchor). -/
def AngularObstruction
    (m : ℕ) (θ : ℝ) {D : Type*} (angle : D → D → ℝ) : Prop :=
  ¬ ∃ (ξ : D) (ζ : Option (Fin m) → D),
      (∀ j k, j ≠ k → Real.pi / 2 + θ < angle (ζ j) (ζ k)) ∧
      ∀ j, Real.pi / 2 - θ < angle ξ (ζ j)

/-- Pairwise-obtuse anchor directions and the angular obstruction force at
least one anchor direction into the required closed hemisphere. -/
theorem AngularObstruction.exists_angle_le
    {m : ℕ} {θ : ℝ} {D : Type*} {angle : D → D → ℝ}
    (H : AngularObstruction m θ angle)
    (ζ : Option (Fin m) → D)
    (hpair : ∀ j k, j ≠ k →
      Real.pi / 2 + θ < angle (ζ j) (ζ k)) (ξ : D) :
    ∃ j, angle ξ (ζ j) ≤ Real.pi / 2 - θ := by
  by_contra h
  push Not at h
  exact H ⟨ξ, ζ, hpair, h⟩

/-- The exact directional and hinge-comparison inputs used by AC10.  It does
not assume the desired coordinate estimate or any topological conclusion. -/
structure DistanceCoordinateInput
    (X : Type*) [MetricSpace X]
    (q : X) (m : ℕ) (ρ θ a₀ : ℝ) where
  anchor : Option (Fin m) → X
  Direction : X → Type*
  angle : ∀ x, Direction x → Direction x → ℝ
  anchorDirection : ∀ x, x ∈ Metric.ball q ρ →
    Option (Fin m) → Direction x
  anchorDirections_pairwise : ∀ x (hx : x ∈ Metric.ball q ρ) j k,
    j ≠ k → Real.pi / 2 + θ <
      angle x (anchorDirection x hx j) (anchorDirection x hx k)
  angularObstruction : ∀ x (hx : x ∈ Metric.ball q ρ),
    AngularObstruction m θ (angle x)
  segmentDirection : ∀ x y, x ∈ Metric.ball q ρ →
    y ∈ Metric.ball q ρ → x ≠ y → Direction x
  hingeComparison : ∀ x y (hx : x ∈ Metric.ball q ρ)
    (hy : y ∈ Metric.ball q ρ) (hxy : x ≠ y) j,
    angle x (segmentDirection x y hx hy hxy) (anchorDirection x hx j) ≤
      Real.pi / 2 - θ →
    ShortHingeComparisonAtMinusOne x y (anchor j) θ
  anchor_far : ∀ x, x ∈ Metric.ball q ρ → ∀ j,
    a₀ ≤ dist x (anchor j)

/-- The distance-coordinate map, omitting the distinguished `none` anchor
and translating the image of `q` to the origin. -/
def distanceCoordinateMap
    {X : Type*} [MetricSpace X] {q : X} {m : ℕ} {ρ θ a₀ : ℝ}
    (H : DistanceCoordinateInput X q m ρ θ a₀) :
    X → EuclideanSpace ℝ (Fin m) := fun x ↦
  WithLp.toLp 2 fun j ↦
    dist x (H.anchor (some j)) - dist q (H.anchor (some j))

@[simp] theorem distanceCoordinateMap_apply
    {X : Type*} [MetricSpace X] {q : X} {m : ℕ} {ρ θ a₀ : ℝ}
    (H : DistanceCoordinateInput X q m ρ θ a₀) (x : X) (j : Fin m) :
    distanceCoordinateMap H x j =
      dist x (H.anchor (some j)) - dist q (H.anchor (some j)) := rfl

@[simp] theorem distanceCoordinateMap_basepoint
    {X : Type*} [MetricSpace X] {q : X} {m : ℕ} {ρ θ a₀ : ℝ}
    (H : DistanceCoordinateInput X q m ρ θ a₀) :
    distanceCoordinateMap H q = 0 := by
  ext j
  simp

/-- At either endpoint of a nonconstant short segment, the angular
obstruction produces an anchor to which AC09 applies. -/
theorem DistanceCoordinateInput.exists_anchor_distance_drop
    {X : Type*} [MetricSpace X] {q : X} {m : ℕ} {ρ θ a₀ : ℝ}
    (H : DistanceCoordinateInput X q m ρ θ a₀)
    (hθ₀ : 0 < θ) (hθhalf : θ < Real.pi / 2) (ha₀ : 0 < a₀)
    (hscale : 2 * ρ ≤ shortHingeScale a₀ θ)
    {x y : X} (hx : x ∈ Metric.ball q ρ) (hy : y ∈ Metric.ball q ρ)
    (hxy : x ≠ y) :
    ∃ j, (Real.sin θ / 2) * dist x y ≤
      dist x (H.anchor j) - dist y (H.anchor j) := by
  let ζ : Option (Fin m) → H.Direction x := H.anchorDirection x hx
  let ξ : H.Direction x := H.segmentDirection x y hx hy hxy
  have hpair : ∀ j k, j ≠ k →
      Real.pi / 2 + θ < H.angle x (ζ j) (ζ k) := by
    intro j k hjk
    exact H.anchorDirections_pairwise x hx j k hjk
  obtain ⟨j, hj⟩ :=
    (H.angularObstruction x hx).exists_angle_le ζ hpair ξ
  have hdist : dist x y < 2 * ρ := by
    have hxq : dist x q < ρ := Metric.mem_ball.mp hx
    have hyq : dist y q < ρ := Metric.mem_ball.mp hy
    calc
      dist x y ≤ dist x q + dist q y := dist_triangle _ _ _
      _ = dist x q + dist y q := by rw [dist_comm q y]
      _ < 2 * ρ := by linarith
  have hshort : dist x y ≤ shortHingeScale a₀ θ :=
    hdist.le.trans hscale
  refine ⟨j, short_hinge_distance_drop hθ₀ hθhalf ha₀
    (H.anchor_far x hx j) (dist_pos.mpr hxy) hshort ?_⟩
  exact H.hingeComparison x y hx hy hxy j hj

/-- Every distance coordinate is one-Lipschitz, so the full coordinate map
has Lipschitz constant `√m`. -/
theorem distanceCoordinateMap_dist_le
    {X : Type*} [MetricSpace X] {q : X} {m : ℕ} {ρ θ a₀ : ℝ}
    (H : DistanceCoordinateInput X q m ρ θ a₀) (x y : X) :
    dist (distanceCoordinateMap H x) (distanceCoordinateMap H y) ≤
      Real.sqrt m * dist x y := by
  rw [dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ j : Fin m, ((distanceCoordinateMap H x -
        distanceCoordinateMap H y) j) ^ 2 ≤
        ∑ _j : Fin m, dist x y ^ 2 := by
      apply Finset.sum_le_sum
      intro j _hj
      have hcoord : |(distanceCoordinateMap H x -
          distanceCoordinateMap H y) j| ≤ dist x y := by
        simpa only [distanceCoordinateMap_apply, PiLp.sub_apply,
          sub_sub_sub_cancel_right, Real.dist_eq] using
          (dist_dist_dist_le_left x y (H.anchor (some j)))
      have hsquare := (sq_le_sq₀ (abs_nonneg _)
        dist_nonneg).mpr hcoord
      simpa only [sq_abs] using hsquare
    _ = (m : ℝ) * dist x y ^ 2 := by simp
    _ = (Real.sqrt m * dist x y) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m)]

/-- **AC10, quantitative distance-coordinate embedding.** -/
theorem quantitative_distance_coordinate_embedding
    {X : Type*} [MetricSpace X] {q : X} {m : ℕ} {ρ θ a₀ : ℝ}
    (hm : 1 ≤ m) (hρ : 0 < ρ)
    (hθ₀ : 0 < θ) (hθhalf : θ < Real.pi / 2) (ha₀ : 0 < a₀)
    (hscale : 2 * ρ ≤ shortHingeScale a₀ θ)
    (H : DistanceCoordinateInput X q m ρ θ a₀) :
    distanceCoordinateMap H q = 0 ∧
      ∀ x ∈ Metric.ball q ρ, ∀ y ∈ Metric.ball q ρ,
        (Real.sin θ / 2) * dist x y ≤
          dist (distanceCoordinateMap H x) (distanceCoordinateMap H y) ∧
        dist (distanceCoordinateMap H x) (distanceCoordinateMap H y) ≤
          Real.sqrt m * dist x y := by
  refine ⟨distanceCoordinateMap_basepoint H, ?_⟩
  intro x hx y hy
  refine ⟨?_, distanceCoordinateMap_dist_le H x y⟩
  by_cases hxy : x = y
  · subst y
    simp
  have hθpi : θ < Real.pi := by
    linarith [Real.pi_pos]
  have hκpos : 0 < Real.sin θ / 2 := by
    positivity [Real.sin_pos_of_pos_of_lt_pi hθ₀ hθpi]
  obtain ⟨jx, hxdrop⟩ := H.exists_anchor_distance_drop
    hθ₀ hθhalf ha₀ hscale hx hy hxy
  obtain ⟨jy, hydrop⟩ := H.exists_anchor_distance_drop
    hθ₀ hθhalf ha₀ hscale hy hx (Ne.symm hxy)
  have hcoord_lower (j : Fin m)
      (hdrop : (Real.sin θ / 2) * dist x y ≤
        |dist x (H.anchor (some j)) - dist y (H.anchor (some j))|) :
      (Real.sin θ / 2) * dist x y ≤
        dist (distanceCoordinateMap H x) (distanceCoordinateMap H y) := by
    rw [dist_eq_norm]
    calc
      (Real.sin θ / 2) * dist x y ≤
          |dist x (H.anchor (some j)) - dist y (H.anchor (some j))| :=
        hdrop
      _ = ‖(distanceCoordinateMap H x - distanceCoordinateMap H y) j‖ := by
        simp only [distanceCoordinateMap_apply, PiLp.sub_apply,
          sub_sub_sub_cancel_right, Real.norm_eq_abs]
      _ ≤ ‖distanceCoordinateMap H x - distanceCoordinateMap H y‖ :=
        PiLp.norm_apply_le _ j
  cases jx with
  | some j => exact hcoord_lower j (hxdrop.trans (le_abs_self _))
  | none =>
      cases jy with
      | some j =>
        apply hcoord_lower j
        calc
          (Real.sin θ / 2) * dist x y =
              (Real.sin θ / 2) * dist y x := by rw [dist_comm x y]
          _ ≤ dist y (H.anchor (some j)) - dist x (H.anchor (some j)) := hydrop
          _ ≤ |dist x (H.anchor (some j)) - dist y (H.anchor (some j))| := by
            rw [abs_sub_comm]
            exact le_abs_self _
      | none =>
          have hdpos : 0 < dist x y := dist_pos.mpr hxy
          have hdropPos : 0 < (Real.sin θ / 2) * dist x y :=
            mul_pos hκpos hdpos
          rw [dist_comm y x] at hydrop
          exfalso
          linarith

end

end Poincare.Geometrization.Chapter04
