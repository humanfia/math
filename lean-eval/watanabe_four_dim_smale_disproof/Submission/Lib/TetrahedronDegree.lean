import Submission.Lib.TetrahedronIntegral
import Mathlib.Algebra.Quaternion
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Powered directions and the signed tetrahedron count

A positive even power of a unit quaternion depends only on its unoriented
line. A map on polar pairs with these boundary values evaluates on the six
edges to a map to six three-spheres. Its signed count uses the outward
sphere frame on each factor and the coordinate orientation of the source.
-/

namespace Submission.Lib.TetrahedronDegree

open Submission.Lib.TetrahedronIntegral
open MeasureTheory NormedSpace
open scoped ContDiff

noncomputable section

/-- Raise a unit direction to a quaternion power, in coordinates 1,i,j,k. -/
def poweredDirection (d : ℕ) (x : E) : E :=
  let u := normalize x
  let a : Quaternion ℝ := ⟨u 0, u 1, u 2, u 3⟩
  let b := a ^ d
  WithLp.toLp 2 ![b.re, b.imI, b.imJ, b.imK]

/-- Evaluate polar data at an ordered pair, using first-endpoint coordinates. -/
def onPair (f : PolarChart → E) (z : PairChart) : E :=
  let v := z.2.2 - z.2.1
  f (z.1, z.2.1, ‖v‖, normalize v)

def SideValue (d : ℕ) (f : PolarChart → E) (side : ℝ → Base) (g : ℝ × E → E) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y : E, x ≠ y →
    onPair f (side t, x, y) = poweredDirection d (g (t, y) - g (t, x))

/-- A sphere-valued direction on unordered polar pairs over a clutched square.
The degree is common to all four kinds of boundary prescriptions. -/
structure DirectionMap (p : SmoothLoop) where
  degree : ℕ
  degree_pos : 0 < degree
  degree_even : Even degree
  toFun : PolarChart → E
  smooth : ∀ z : PolarChart, z.1 ∈ square → 0 ≤ z.2.2.1 → ‖z.2.2.2‖ = 1 →
    ContDiffAt ℝ ∞ toFun z
  unit : ∀ z : PolarChart, z.1 ∈ square → 0 ≤ z.2.2.1 → ‖z.2.2.2‖ = 1 →
    ‖toFun z‖ = 1
  symmetric : ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
    onPair toFun (z.1, z.2.swap) = onPair toFun z
  collision : ∀ q ∈ square, ∀ x u : E, ‖u‖ = 1 →
    toFun (q, x, 0, u) = poweredDirection degree (p.frame (q, x) u)
  exterior : ∃ R > (1 : ℝ), ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
    R < max ‖z.2.1‖ ‖z.2.2‖ → onPair toFun z = poweredDirection degree (exteriorDifference p z)
  bottom : SideValue degree toFun (fun t ↦ (0, t)) Prod.snd
  top : SideValue degree toFun (fun t ↦ (1, t)) p.motion
  left : SideValue degree toFun (fun s ↦ (s, 0)) Prod.snd
  right : SideValue degree toFun (fun s ↦ (s, 1)) Prod.snd

variable {p : SmoothLoop}

def edgeMap (G : DirectionMap p) (e : Fin 6) (z : Total) : E :=
  onPair G.toFun (edgeProjection e z)

/-- The determinant of the six differentials in the oriented product frame.
Its sign at a regular preimage is the local mapping degree. -/
def jacobian (G : DirectionMap p) (z : Total) : ℝ :=
  Matrix.det fun i j : Fin 18 ↦
    let ej : Fin 6 × Fin 3 := finProdFinEquiv.symm i
    inner ℝ (DiskAngular.sphereFrame (edgeMap G ej.1 z) ej.2)
      (fderiv ℝ (edgeMap G ej.1) z (EuclideanSpace.basisFun (Fin 18) ℝ j))

/-- Only interior configurations enter an inverse-image count. -/
def configurationInterior : Set Total :=
  {z | parameter z ∈ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1 ∧ Function.Injective (vertex z)}

/-- For almost every ordered tuple of directions, the entire inverse image
is finite, is regular and has signed cardinality k. -/
def HasSignedCount (G : DirectionMap p) (k : ℤ) : Prop :=
  ∀ᵐ y : Fin 6 → Metric.sphere (0 : E) 1 ∂Measure.pi (fun _ : Fin 6 ↦ (volume : Measure E).toSphere),
    ∃ s : Finset Total,
      (∀ z, z ∈ s ↔ z ∈ configurationInterior ∧ ∀ e, edgeMap G e z = (y e).val) ∧
      (∀ z ∈ s, jacobian G z ≠ 0) ∧
      (∑ z ∈ s, if 0 < jacobian G z then (1 : ℤ) else -1) = k

/-- The integral with the powered angular pullback on all six edges. -/
def pullbackIntegral (G : DirectionMap p) : ℝ :=
  ∫ z in configurations, density (pull G.toFun DiskAngular.normalizedAngular) z

end

end Submission.Lib.TetrahedronDegree
