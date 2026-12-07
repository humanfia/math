import Submission.Lib.PolyhedralPairs

/-! Smooth nondegenerate parametrizations on the tetrahedra of a finite cover. -/

namespace Submission.Lib.SmoothTetrahedra

open Set LeanEval.KnotTheory Submission.Lib.PolyhedralPairs

/-- On each closed tetrahedron the map agrees with a smooth map of full rank
defined on an open neighborhood, including at the vertices and faces. -/
def RegularCoverOn (v : R3 → R3) (D : Set R3) : Prop :=
  ∃ T : Finset (Fin 4 → R3), (⋃ t ∈ T, solid t) = D ∧
    ∀ t ∈ T, AffineIndependent ℝ t ∧
      ∃ (u : R3 → R3) (V : Set R3), IsOpen V ∧ solid t ⊆ V ∧ EqOn v u (solid t) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) u V ∧ ∀ x ∈ V, Function.Injective (fderiv ℝ u x)

end Submission.Lib.SmoothTetrahedra
