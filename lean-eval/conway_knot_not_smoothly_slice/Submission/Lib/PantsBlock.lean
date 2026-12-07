-- Adapted from: here:o017
import Submission.Lib.MarkedHandles

/-! Product coordinates near a smooth pair of pants and charts with prescribed attaching tubes. -/

namespace Submission.Lib.PantsBlock

open Set LeanEval.KnotTheory
open KnotTrace
open MarkedHandles (redCircle tubeImage carved)

abbrev Tube := Plane × Plane → R3

/-- A thickening of the radius-four disk with two radius-one holes centered at (±2,0).
The enlargement gives room across every cuff. -/
def block : Set (Plane × ℝ) :=
  {p | radius p.1 ≤ 9 / 2 ∧ 1 / 2 ≤ radius (p.1 - (-2, 0)) ∧
    1 / 2 ≤ radius (p.1 - (2, 0)) ∧ |p.2| ≤ 1}

/-- Local tubular coordinates at the old, fixed and outer cuffs respectively.
For a unit angular argument, positive first fiber coordinate points into the pants. -/
noncomputable def collarPoint (i : Fin 3) (u v : Plane) : Plane × ℝ :=
  (![(-2, 0) + (1 + v.1 / 16) • u, (2, 0) + (1 + v.1 / 16) • u,
      (4 - v.1 / 16) • u] i, v.2 / 16)

/-- A smooth coordinate neighborhood of the thickened pants in the complement of red. -/
structure Chart where
  coord : OpenPartialHomeomorph (Plane × ℝ) R3
  definedOn : block ⊆ coord.source
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) coord coord.source
  smooth_inv : ContDiffOn ℝ (⊤ : ℕ∞) coord.symm coord.target
  avoidsRed : Disjoint (coord '' block) redCircle
  knot : Fin 3 → Knot
  cuff : ∀ i, (fun u => coord (collarPoint i u 0)) '' circle1 = range (knot i).curve

/-- The tube of a cuff with its inward surface direction as first normal. -/
noncomputable def Chart.tube (P : Chart) (i : Fin 3) : Tube :=
  fun z => P.coord (collarPoint i z.1 z.2)

/-- The moving cuff is blue and cuff 1 is green. -/
def pair {α : Type*} (f : Fin 3 → α) (moving : Fin 3) : Bool → α
  | false => f moving
  | true => f 1

/-- The core-minus-parallel extension condition on the solid torus. -/
def FillsDifference (a b : Plane → R3) : Prop :=
  ∃ G : Plane × Plane → R3, ContinuousOn G (disk2 ×ˢ circle1) ∧
    (∀ z ∈ disk2 ×ˢ circle1, G z ≠ 0) ∧
    ∀ u ∈ circle1, ∀ v ∈ circle1, G (u, v) = a u - b v

/-- The differences of any two circle maps into these sets have nonzero fillings.
This form of zero linking is independent of the two boundary clocks. -/
def ZeroLinking (A B : Set R3) : Prop :=
  ∀ a b : Plane → R3, ContinuousOn a circle1 → ContinuousOn b circle1 →
    MapsTo a circle1 A → MapsTo b circle1 B → FillsDifference a b

/-- The framing and clearance requirements on the two tubes of a handle atlas. -/
def Admissible (J : Bool → Knot) (t : Bool → Tube) : Prop :=
  (∀ i, IsZeroFraming (J i) (t i)) ∧ Disjoint (tubeImage (t false)) (tubeImage (t true)) ∧
    ∀ i, Disjoint (tubeImage (t i)) redCircle

/-- The open charts of a handle atlas with fixed attaching maps. -/
def Charts (t : Bool → Tube) (T : Set TraceSpace) : Prop :=
  ∃ (b : FourSpace → TraceSpace) (h : Bool → Plane × Plane → TraceSpace),
    IsChartOn carved b ∧ (∀ i, IsChartOn twoHandle (h i)) ∧
    T = b '' carved ∪ (h false '' twoHandle ∪ h true '' twoHandle) ∧
    IsOpen (Subtype.val ⁻¹' (b '' carved) : Set T) ∧
    (∀ i, IsOpen (Subtype.val ⁻¹' (h i '' twoHandle) : Set T)) ∧
    Disjoint (h false '' twoHandle) (h true '' twoHandle) ∧
    ∀ i, MapsTo (attach (t i)) overlap carved ∧
      ∀ a ∈ carved, ∀ p ∈ twoHandle, b a = h i p ↔ p ∈ overlap ∧ a = attach (t i) p

end Submission.Lib.PantsBlock
