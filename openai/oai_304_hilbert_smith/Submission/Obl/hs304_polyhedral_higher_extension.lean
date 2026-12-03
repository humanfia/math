import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_polyhedral_higher_extension.HigherExtension

/-!
# `Submission.hs304_polyhedral_higher_extension`

Proved in `Submission/Obl/hs304_polyhedral_higher_extension/HigherExtension.lean` (skeleton by
skeleton deformation to a constant map, using homotopy extension over the faces of `K`), from
the o031 branch x0095. The simplex geometry used there (`extendBoundaryHomotopy`,
`glueFaceHomotopies`, `simplexNullHomotopy`) is imported from `LeanPool.HopfProblem`.
-/

theorem Submission.hs304_polyhedral_higher_extension : ∀ (d : ℕ) (Y : Type) [TopologicalSpace Y], (∀ (y : Y) (m : ℕ), d + 2 < m → Subsingleton (HomotopyGroup.Pi m Y y)) → ∀ (y : Y) (N : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)), Set.Finite K.faces → ∀ g : C(K.space, Y), (∀ (s : Finset (Fin N → ℝ)), s ∈ K.faces → s.card ≤ d + 3 → ∀ x : K.space, (x : Fin N → ℝ) ∈ convexHull ℝ (s : Set (Fin N → ℝ)) → g x = y) → g.Nullhomotopic :=
  Submission.Obl.hs304_polyhedral_higher_extension.polyhedral_higher_extension
