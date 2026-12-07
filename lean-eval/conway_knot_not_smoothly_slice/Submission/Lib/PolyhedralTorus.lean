-- Adapted from: here:o041
import Mathlib
import ChallengeDeps

/-! Product tube coordinates for an embedded circle in three-space. -/

namespace Submission.Lib.PolyhedralTorus

open LeanEval.KnotTheory Set

/-- Square cross-section coordinates centered at the square of radius two. -/
noncomputable def depth (x : R3) : ℝ :=
  max |max |x 0| |x 1| - 2| |x 2|

/-- The closed prism over the square annulus, with disk fibers. -/
def tube : Set R3 := {x | depth x ≤ 1}

/-- The central polygonal circle in the solid torus. -/
def core : Set R3 := {x | depth x = 0}

/-- A tube chart extends across the entire closed tube, including its boundary. -/
structure Chart (D : Set R3) where
  coord : OpenPartialHomeomorph R3 R3
  definedOn : tube ⊆ coord.source
  inside : coord '' tube ⊆ interior D

/-- Image of the closed model tube. -/
def Chart.carrier {D : Set R3} (c : Chart D) : Set R3 := c.coord '' tube

/-- Image of its core, with no orientation or parametrization prescribed. -/
def Chart.mark {D : Set R3} (c : Chart D) : Set R3 := c.coord '' core

/-- The restriction of the chart to the closed tube. -/
def Chart.param {D : Set R3} (c : Chart D) : tube ≃ₜ c.carrier :=
  c.coord.homeomorphOfImageSubsetSource c.definedOn rfl

/-- On the indicated subset of its domain the map selects among a finite family
of ambient affine maps. -/
def HasAffineFormulas {D E : Set R3} (g : D ≃ₜ E) (S : Set R3) : Prop :=
  ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ x : D, x.val ∈ S →
    ∃ L ∈ F, (g x).val = L x.val

/-- Both directions have finitely many affine formulas on the closed tube. -/
def Chart.HasAffineFormulas {D : Set R3} (c : Chart D) : Prop :=
  PolyhedralTorus.HasAffineFormulas c.param tube ∧
    PolyhedralTorus.HasAffineFormulas c.param.symm c.carrier

end Submission.Lib.PolyhedralTorus
