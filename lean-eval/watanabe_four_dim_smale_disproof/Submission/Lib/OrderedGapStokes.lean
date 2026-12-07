-- Adapted from: here:o021
import Submission.Lib.SectorCutoffIntegration

/-!
# Ordered gap charts for four-point Stokes

The spatial coordinate map uses the gap orders of o021's Gaps and
ChartCover modules. Each order gives sixteen ratios, with a fixed entry
of size one recovering the absolute scale. The first three coordinates
are interpolation time and the two coordinates of the parameter square.
-/

namespace Submission.Lib.OrderedGapStokes

open Set TetrahedronIntegral CubicalGraphStokes
open scoped ContDiff BigOperators

noncomputable section

abbrev Gap := Fin 4 × Fin 4
abbrev Ratios := Fin 16 → ℝ

/-- Label zero is the fixed origin, followed by the four moving vertices.
The entry `none` is the fixed length 1 in the list of gaps. -/
structure Order where
  place : Fin 4 → Equiv.Perm (Fin 5)
  rank : Option Gap ≃ Fin 17

def segment (a b : ℕ) (s : Ratios) : ℝ :=
  ∏ k ∈ (Finset.univ.filter fun k : Fin 16 ↦ a ≤ k.val ∧ k.val < b), s k

def gapSize (O : Order) (g : Gap) (s : Ratios) : ℝ :=
  segment (O.rank (some g)) (O.rank none) s / segment (O.rank none) (O.rank (some g)) s

def partialSum (f : Fin 4 → ℝ) (i : Fin 5) : ℝ :=
  ∑ k : Fin 4, if k.val < i.val then f k else 0

def position (O : Order) (v : Fin 5) (s : Ratios) : E :=
  WithLp.toLp 2 fun d ↦
    partialSum (fun k ↦ gapSize O (d,k) s) (O.place d v) -
    partialSum (fun k ↦ gapSize O (d,k) s) (O.place d 0)

/-- Preserve the first m parameters and recover four blocks of spatial coordinates. -/
def chart (m : ℕ) (O : Order) (x : Coord (m+16)) : Coord (m+16) :=
  Fin.append (fun i : Fin m ↦ x (i.castAdd 16)) (fun j : Fin 16 ↦
    let v : Fin 4 × Fin 4 := finProdFinEquiv.symm j
    position O v.1.succ (fun i ↦ x (i.natAdd m)) v.2)

/-- Ratios obtained by sorting lie in (0,1]. Enlarging their range to (0,2)
covers equal gaps in the interiors of the chart boxes. -/
def upper (m : ℕ) : Coord (m+16) := Fin.append (fun _ ↦ 1) (fun _ ↦ 2)

abbrev Field := Coord 19 → Coord 19 [⋀^Fin 18]→L[ℝ] ℝ

def total (x : Coord 19) : Total := WithLp.toLp 2 fun i : Fin 18 ↦ x i.succ

/-- The ordered eighteen-form in physical coordinates, including the time coordinate. -/
def graph (A : ThreeForm (ℝ × PolarChart)) : Field :=
  cylinderGraphForm A (fun e x ↦ (x 0, edgeProjection e (total x)))

/-- The representative includes both time ends and all parameter sides. -/
def Extends (O : Order) (A B : Field) : Prop :=
  (∀ x ∈ Icc 0 (upper 3), ContDiffAt ℝ 1 B x) ∧
    EqOn B (SectorCutoffIntegration.pullForm (chart 3 O) A)
      {x ∈ Icc 0 (upper 3) | ∀ i : Fin 16, 0 < x (i.natAdd 3)}

def crosses (O : Order) (v w : Fin 5) (g : Gap) : Prop :=
  min (O.place g.1 v).val (O.place g.1 w).val ≤ g.2.val ∧
    g.2.val < max (O.place g.1 v).val (O.place g.1 w).val

/-- On the relative interior of this lower face at least one vertex escapes
or a pair of moving vertices coincides. -/
def singularFace (O : Order) (i : Fin 16) : Prop :=
  (O.rank none).val ≤ i.val ∨ ∃ v w : Fin 4, v ≠ w ∧
    ∀ g : Gap, crosses O v.succ w.succ g → (O.rank (some g)).val ≤ i.val

def ZeroFaces (O : Order) (B : Field) : Prop :=
  ∀ i : Fin 16, singularFace O i → ∀ x ∈ Icc 0 (upper 3), x (i.natAdd 3) = 0 →
    GraphCutoffFlux.normalCoefficients B (i.natAdd 3) x = 0

/-- Tangential flux on the four sides of the physical parameter square. -/
def ZeroSides (A : Field) : Prop :=
  ∀ x : Coord 19, x 0 ∈ Icc 0 1 → total x ∈ configurations →
    ∀ i : Fin 19, (i = 1 ∨ i = 2) → (x i = 0 ∨ x i = 1) →
      GraphCutoffFlux.normalCoefficients A i x = 0

end

end Submission.Lib.OrderedGapStokes
