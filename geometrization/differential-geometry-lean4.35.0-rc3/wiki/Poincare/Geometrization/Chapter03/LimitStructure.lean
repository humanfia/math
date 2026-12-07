module

public import Poincare.Geometrization.Chapter03.PointedLimitUniqueness

@[expose] public section

/-!
# GC blueprint, Chapter 3: structure of pointed limits

This file formalizes MC14.  MC24 gives uniqueness of proper pointed limits.
For length closure, MC21 transfers arbitrarily accurate midpoints from one
sufficiently late source, and MC22 turns those midpoints into the full
length-space property of the complete limit.  Proper limits are then geodesic
by MC23.
-/

open Filter

namespace Poincare.Geometrization.Chapter03

noncomputable section

/-- The length-space closure assertion of MC14.  Neither properness of the
sources nor continuity of the approximation maps is required. -/
theorem pointed_limit_lengthSpace
    (Z : ℕ → Type*) [∀ n, MetricSpace (Z n)] (o : ∀ n, Z n)
    (X : Type*) [MetricSpace X] [CompleteSpace X] (q : X)
    (hconv : PointedGHConverges Z o X q)
    (hZ : ∀ n, IsMetricLengthSpace (Z n)) : IsMetricLengthSpace X := by
  have hmid : HasApproximateMidpoints X := by
    intro a b h hh
    let ε : ℝ := min (1 / 8 : ℝ) (h / 8)
    have hε : 0 < ε := by
      dsimp only [ε]
      exact lt_min (by norm_num) (by positivity)
    have hεquarter : ε < 1 / 4 := by
      exact (min_le_left _ _).trans_lt (by norm_num)
    have h4εh : 4 * ε < h := by
      have hle : ε ≤ h / 8 := min_le_right _ _
      nlinarith
    let R := midpointTransferRadius q a b
    have hM : 1 ≤ midpointTransferScale q a b := le_max_left _ _
    have hR : 0 < R := by
      dsimp only [R, midpointTransferRadius]
      nlinarith
    have hεR : ε < R := by
      dsimp only [R, midpointTransferRadius]
      nlinarith
    obtain ⟨n, ⟨A⟩⟩ := (hconv R hR ε hε hεR).exists
    obtain ⟨z, haz, hbz⟩ :=
      midpoint_transfer_on_padded_domain (hZ n) (o n) q a b hεquarter A
    exact ⟨z, haz.le.trans (by linarith), hbz.le.trans (by linarith)⟩
  exact isMetricLengthSpace_of_complete_of_approximate_midpoints X hmid

/-- The proper case of length closure in MC14 is geodesic. -/
theorem proper_pointed_limit_geodesic
    (Z : ℕ → Type*) [∀ n, MetricSpace (Z n)] (o : ∀ n, Z n)
    (X : Type*) [MetricSpace X] [ProperSpace X] (q : X)
    (hconv : PointedGHConverges Z o X q)
    (hZ : ∀ n, IsMetricLengthSpace (Z n)) : IsMetricGeodesicSpace X :=
  proper_lengthSpace_geodesic (pointed_limit_lengthSpace Z o X q hconv hZ)

/-- **MC14, limit identification and length closure.**

For two proper limits of the same pointed sequence, the first component is the
pointed isometry of MC24.  When every source is a length space, the selected
limit is itself a length space and hence geodesic. -/
theorem limit_identification_and_length_closure
    (Z : ℕ → Type*) [∀ n, MetricSpace (Z n)] (o : ∀ n, Z n)
    (X Y : Type*) [MetricSpace X] [ProperSpace X]
    [MetricSpace Y] [ProperSpace Y] (p : X) (q : Y)
    (hX : PointedGHConverges Z o X p)
    (hY : PointedGHConverges Z o Y q)
    (hZ : ∀ n, IsMetricLengthSpace (Z n)) :
    (∃ F : X → Y, IsPointedIsometry p q F) ∧
      IsMetricLengthSpace X ∧ IsMetricGeodesicSpace X := by
  exact ⟨proper_pointed_limits_isometric Z o X Y p q hX hY,
    pointed_limit_lengthSpace Z o X p hX hZ,
    proper_pointed_limit_geodesic Z o X p hX hZ⟩

end

end Poincare.Geometrization.Chapter03
