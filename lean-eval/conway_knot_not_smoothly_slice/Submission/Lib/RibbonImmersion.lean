import Submission.Lib.BandedUnlink

/-! Spatial ribbon immersions of planar regions, with a marking on a height level. -/

namespace Submission.Lib.RibbonImmersion

open LeanEval.KnotTheory Function Set
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open scoped ContDiff Topology

/-- All double points are paired middle intervals of disjoint parameter rectangles.
The rectangle indexed by `true` crosses the region from boundary to boundary.
Its partner lies entirely in the interior. The marking by rectangles also records
neatness of the first interval at its two ends. -/
def IsRibbon (K : Set Plane) (g : Plane → R3) : Prop :=
  ContDiff ℝ ∞ g ∧ (∀ x ∈ K, Injective (fderiv ℝ g x)) ∧
  ∃ (n : ℕ) (q : Bool → Fin n → Plane → Plane),
    (∀ b i, ContDiff ℝ ∞ (q b i)) ∧
    (∀ b i, ∀ u ∈ strip, Injective (fderiv ℝ (q b i) u)) ∧
    Injective (fun p : (Bool × Fin n) × ↥strip => q p.1.1 p.1.2 p.2) ∧
    (∀ b i, ∀ u ∈ strip, q b i u ∈ K ∧
      (q b i u ∈ frontier K ↔ b = true ∧ (u.2 = 0 ∨ u.2 = 1))) ∧
    ∀ x ∈ K, ∀ y ∈ K, x ≠ y → (g x = g y ↔
      ∃ (b : Bool) (i : Fin n) (t : ℝ), t ∈ Icc (0 : ℝ) 1 ∧
        x = q b i (1/2,t) ∧ y = q (!b) i (1/2,t))

/-- The upper part of a movie has a ribbon immersion with the original spatial
parametrization on its current level. -/
def RealizedAbove (d : ℕ) (F : Plane → R3 × ℝ) (c : ℝ) : Prop :=
  ∃ g : Plane → R3, IsRibbon {x ∈ domain d | c ≤ (F x).2} g ∧
    EqOn g (Prod.fst ∘ F) {x ∈ domain d | (F x).2 = c}

end Submission.Lib.RibbonImmersion
