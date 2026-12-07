import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Diffeomorphisms supported in the closed unit disk

A diffeomorphism is recorded by its displacement from the identity. The subtype
inherits the topology of uniform convergence of the displacement and all its
derivatives from `ContDiffMapSupportedIn`.
-/

namespace Submission.Lib.FixedDisk

open scoped Manifold ContDiff

noncomputable section

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The prescribed compact support of the displacement. -/
def ball (n : ℕ) : TopologicalSpace.Compacts (V n) :=
  ⟨Metric.closedBall 0 1, isCompact_closedBall _ _⟩

/-- The space of diffeomorphisms supported in the unit disk in dimension `n`. -/
abbrev Space (n : ℕ) :=
  {u : ContDiffMapSupportedIn (V n) (V n) ⊤ (ball n) //
    ∃ e : V n ≃ₘ[ℝ] V n, ∀ x, e x = x + u x}

/-- The basepoint in the disk diffeomorphism space. -/
def identity (n : ℕ) : Space n :=
  ⟨0, Diffeomorph.refl _ _ _, fun x ↦ (add_zero x).symm⟩

/-- Evaluation of the diffeomorphism represented by a displacement. -/
def eval {n : ℕ} (g : Space n) (x : V n) : V n := x + g.val x

end

end Submission.Lib.FixedDisk
