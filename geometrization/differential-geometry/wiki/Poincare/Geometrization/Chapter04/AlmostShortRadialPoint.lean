module

public import Poincare.Geometrization.Chapter04.AlmostRadialPoint

@[expose] public section

/-!
# GC blueprint, Chapter 4: finite almost-short radial points

This is the path-selection step used in AC32.  A near-minimizing curve in a
length space is reparameterized to be Lipschitz, and its first hit on the
sphere of radius `t d(q,x)` supplies the required approximate radial split.
No minimizing path, compactness, or completeness is assumed.
-/

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03
open scoped ENNReal NNReal Topology

/-- A point giving an exact initial radial distance and an `η`-accurate
remaining distance. -/
structure AlmostShortRadialPoint
    {X : Type*} [MetricSpace X] (q x : X) (t η : ℝ) where
  point : X
  radial_eq : dist q point = t * dist q x
  remaining_lower : (1 - t) * dist q x ≤ dist point x
  remaining_upper : dist point x < (1 - t) * dist q x + η
  initialPath : Curve 0 1 X
  initialPath_continuous : Continuous initialPath
  initialPath_joins : initialPath.Joins q point
  initialPath_mem_closedBall :
    ∀ z, initialPath z ∈ Metric.closedBall q (t * dist q x)

/-- A length space supplies an almost-short radial point at every strict
fraction of every positive endpoint distance. -/
theorem exists_almostShortRadialPoint
    {X : Type*} [MetricSpace X] (hX : IsMetricLengthSpace X)
    {q x : X} {t η : ℝ} (hqx : 0 < dist q x)
    (ht0 : 0 < t) (ht1 : t < 1) (hη : 0 < η) :
    Nonempty (AlmostShortRadialPoint q x t η) := by
  let s : ℝ := t * dist q x
  have hs : 0 < s := mul_pos ht0 hqx
  have hsr : s < dist q x := by
    dsimp only [s]
    nlinarith
  obtain ⟨γ, hγcont, hγjoins, hγlength⟩ :=
    hX.exists_curve_length_lt q x hη
  have hγfinite : curveLength γ ≠ ∞ := ne_top_of_lt hγlength
  obtain ⟨ξ, hξends, hξlip⟩ :=
    γ.exists_lipschitz_reparameterization hγcont hγfinite
  let q0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let q1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hγ0 : γ q0 = q := by simpa [q0] using hγjoins.1
  have hγ1 : γ q1 = x := by simpa [q1] using hγjoins.2
  have hξ0 : ξ q0 = q := by
    calc
      ξ q0 = γ q0 := by simpa [q0] using hξends.1
      _ = q := hγ0
  have hξ1 : ξ q1 = x := by
    calc
      ξ q1 = γ q1 := by simpa [q1] using hξends.2
      _ = x := hγ1
  have hξjoins : ξ.Joins q x := ⟨hξ0, hξ1⟩
  have hlength :
      ((curveLength γ).toNNReal : ℝ) < dist q x + η := by
    simp only [ENNReal.coe_toNNReal_eq_toReal]
    exact ENNReal.toReal_lt_of_lt_ofReal hγlength
  obtain ⟨hit⟩ := exists_firstSphereHit_of_lipschitz_curve
    hs hsr ξ hξjoins hξlip
  have hlower : (1 - t) * dist q x ≤ dist hit.point x := by
    have htri := dist_triangle q hit.point x
    rw [hit.distance_eq] at htri
    dsimp only [s] at htri
    nlinarith
  have hupper : dist hit.point x < (1 - t) * dist q x + η := by
    have hremain := hit.remaining_le
    change dist hit.point x ≤ ((curveLength γ).toNNReal : ℝ) - s at hremain
    dsimp only [s] at hremain
    linarith
  exact ⟨{
    point := hit.point
    radial_eq := by simpa only [s] using hit.distance_eq
    remaining_lower := hlower
    remaining_upper := hupper
    initialPath := hit.initialPath
    initialPath_continuous := hit.initialPath_continuous
    initialPath_joins := hit.initialPath_joins
    initialPath_mem_closedBall := by
      simpa only [s] using hit.initialPath_mem_closedBall }⟩

end

end Poincare.Geometrization.Chapter04
