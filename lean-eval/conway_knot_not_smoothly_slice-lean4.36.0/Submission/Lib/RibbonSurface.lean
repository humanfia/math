import Mathlib
import ChallengeDeps

/-! Planar ribbon surfaces in the upper half-space with a distinguished knot boundary. -/

namespace Submission.Lib.RibbonSurface

open LeanEval.KnotTheory Set

abbrev Plane := ℝ × ℝ

/-- The d hole disks have centers ((i+1)/(d+1), 0) and radius 1/(4(d+1)). -/
noncomputable def hole {d : ℕ} (i : Fin d) (p : Plane) : Plane :=
  let k := (d : ℝ) + 1
  (((i.val : ℝ) + 1) / k + p.1 / (4 * k), p.2 / (4 * k))

/-- A closed unit disk with the interiors of d disjoint round disks removed. -/
noncomputable def domain (d : ℕ) : Set Plane :=
  disk2 \ ⋃ i : Fin d, hole i '' (disk2 \ circle1)

noncomputable def rim (d : ℕ) : Set Plane := circle1 ∪ ⋃ i : Fin d, hole i '' circle1

/-- The floor is a regular level on the rim. Reading downwards, the critical
points give births and saddles. The Hessian has a negative direction at each. -/
def RibbonHeight (d : ℕ) (h : Plane → ℝ) : Prop :=
  let critical := {p ∈ domain d | fderiv ℝ h p = 0}
  (∀ p ∈ domain d, 0 ≤ h p ∧ (h p = 0 ↔ p ∈ rim d)) ∧
  (∀ p ∈ rim d, fderiv ℝ h p ≠ 0) ∧
  critical.Finite ∧ Set.InjOn h critical ∧
  ∀ p ∈ critical, Function.Injective (fderiv ℝ (fderiv ℝ h) p) ∧
    ∃ v : Plane, (fderiv ℝ (fderiv ℝ h) p v) v < 0

/-- The inner rims bound mutually disjoint smooth disks in the floor, away
from the outer knot. The maps parametrize entire spanning disks. -/
def SplitInnerRims (d : ℕ) (f : Plane → R3) : Prop :=
  ∃ cap : Fin d → Plane → R3,
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (cap i) ∧ Set.InjOn (cap i) disk2 ∧
      (∀ p ∈ disk2, Function.Injective (fderiv ℝ (cap i) p)) ∧
      cap i '' circle1 = f '' (hole i '' circle1) ∧
      Disjoint (cap i '' disk2) (f '' circle1)) ∧
    Pairwise fun i j => Disjoint (cap i '' disk2) (cap j '' disk2)

/-- An embedded ribbon surface of genus zero spans K together with d split
circles. The spatial image of the distinguished rim is the specified knot. -/
def Spans (K : Knot) (d : ℕ) : Prop :=
  ∃ F : Plane → R3 × ℝ,
    ContDiff ℝ (⊤ : ℕ∞) F ∧ Set.InjOn F (domain d) ∧
    (∀ p ∈ domain d, Function.Injective (fderiv ℝ F p)) ∧
    RibbonHeight d (Prod.snd ∘ F) ∧
    (Prod.fst ∘ F) '' circle1 = Set.range K.curve ∧ SplitInnerRims d (Prod.fst ∘ F)

end Submission.Lib.RibbonSurface
