module

public import Poincare.Geometrization.Chapter04.SmoothEventualNets

@[expose] public section

/-!
# GC blueprint, Chapter 4: the local-structure producer interface

This file formalizes the definition AC07.  It records only the two outputs
required inside every sufficiently interior controlled ball: local compactness
and, away from the singleton case, an ambient-distance chart with distortion
depending only on the fixed dimension bound.
-/

open Set

namespace Poincare.Geometrization.Chapter04

noncomputable section

/-- The AC07 output on one fixed `8R`-ball.  The chart is written in the
padded target `ℝⁿ`: a producer whose native chart has dimension `m ≤ n` may
compose it with the standard isometric coordinate inclusion. -/
structure LocalStructureAtScale
    (X : Type*) [MetricSpace X] (p : X) (n : ℕ) (L R : ℝ) where
  localCompact : LocallyCompactSpace (Metric.ball p (8 * R))
  chart_of_nontrivial : Nontrivial X →
    ∃ q : X, q ∈ Metric.ball p (R / 2) ∧
      Nonempty (AmbientBilipschitzChart X n q L)

/-- **AC07, local structure input to be bound.**

There is one distortion `L(n) ≥ 1`, uniform in the sequence index, radius,
and chart radius.  For each fixed positive scale, all sufficiently late
controlled regions supply AC07's two local outputs whenever their ambient
curvature region contains the required `8R`-ball. -/
structure LocalStructureProducer
    (X : ℕ → Type*) [∀ i, MetricSpace (X i)]
    (p : ∀ i, X i) (regionRadius : ℕ → ℝ) (n : ℕ) where
  distortion : ℝ
  distortion_one_le : 1 ≤ distortion
  eventually_at_scale : ∀ R : ℝ, 0 < R →
    ∃ I : ℕ, ∀ i, I ≤ i → 8 * R < regionRadius i →
      Nonempty (LocalStructureAtScale (X i) (p i) n distortion R)

end

end Poincare.Geometrization.Chapter04
