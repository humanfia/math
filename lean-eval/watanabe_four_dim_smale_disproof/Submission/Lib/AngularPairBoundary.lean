import Submission.Lib.ClutchingCylinder

/-!
# Pair forms with a varying angular trace

The angular three-form may have mixed components in the time and sphere
variables. Averaging its evaluations at the two signs of a unit direction
gives a prescription on unoriented chords.
-/

namespace Submission.Lib.AngularPairBoundary

open TetrahedronIntegral ClutchingCylinder Set NormedSpace
open scoped ContDiff

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Evaluate one angular form on time and the two signs of the unit chord. -/
def angular (K : ThreeForm (ℝ × E)) (a : X → ℝ) (v : X → E) : ThreeForm X :=
  (1 / 2 : ℝ) •
    (pull (fun x ↦ (a x, normalize (v x))) K + pull (fun x ↦ (a x, normalize (-v x))) K)

/-- The data needed to extend an edge form near finite or escaping pairs. -/
structure SmoothExterior (p : SmoothLoop) (A : ThreeForm (ℝ × PolarChart))
    (K : ThreeForm (ℝ × E)) : Prop where
  smooth : ∀ a ∈ Icc (0 : ℝ) 1, ∀ z : PolarChart, z.1 ∈ square → 0 ≤ z.2.2.1 →
    ‖z.2.2.2‖ = 1 → ContDiffAt ℝ ∞ A (a,z)
  smooth_angular : ∀ a ∈ Icc (0 : ℝ) 1, ∀ u : E, ‖u‖ = 1 → ContDiffAt ℝ ∞ K (a,u)
  exterior : ∃ R > (1 : ℝ), ∀ z : ℝ × PairChart, z.1 ∈ Icc 0 1 → z.2.1 ∈ square →
    z.2.2.1 ≠ z.2.2.2 → R < max ‖z.2.2.1‖ ‖z.2.2.2‖ →
      pairForm A z = angular K Prod.fst (exteriorDifference p ∘ Prod.snd) z

/-- Tangential restriction to a square side, with the interpolation time free. -/
def Side (A : ThreeForm (ℝ × PolarChart)) (K : ThreeForm (ℝ × E))
    (side : ℝ → Base) (g : ℝ × E → E) : Prop :=
  ∀ z : ℝ × ℝ × E × E, z.1 ∈ Icc 0 1 → z.2.1 ∈ Icc 0 1 → z.2.2.1 ≠ z.2.2.2 →
    pull (fun y : ℝ × ℝ × E × E ↦ (y.1, side y.2.1, y.2.2)) (pairForm A) z =
      angular K Prod.fst (fun y ↦ g (y.2.1,y.2.2.2) - g (y.2.1,y.2.2.1)) z

/-- Exchange and the angular restrictions responsible for vanishing graph flux. -/
structure Traces (p : SmoothLoop) (A : ThreeForm (ℝ × PolarChart)) (K : ThreeForm (ℝ × E))
    : Prop extends SmoothExterior p A K where
  symmetric : ∀ z : ℝ × PairChart, z.1 ∈ Icc 0 1 → z.2.1 ∈ square → z.2.2.1 ≠ z.2.2.2 →
    pull (fun y : ℝ × PairChart ↦ (y.1,y.2.1,y.2.2.swap)) (pairForm A) z = pairForm A z
  collision : ∀ z : ℝ × PairChart, z.1 ∈ Icc 0 1 → z.2.1 ∈ square → z.2.2.2 ≠ 0 →
    pull (fun y : ℝ × PairChart ↦ (y.1,y.2.1,y.2.2.1,0,normalize y.2.2.2)) A z =
      angular K Prod.fst (fun y ↦ p.frame (y.2.1,y.2.2.1) y.2.2.2) z
  bottom : Side A K (fun t ↦ (0,t)) Prod.snd
  top : Side A K (fun t ↦ (1,t)) p.motion
  left : Side A K (fun s ↦ (s,0)) Prod.snd
  right : Side A K (fun s ↦ (s,1)) Prod.snd

end

end Submission.Lib.AngularPairBoundary
