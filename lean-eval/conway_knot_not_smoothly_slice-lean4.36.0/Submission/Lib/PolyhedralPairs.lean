-- Adapted from: here:o022
import Mathlib
import ChallengeDeps

/-! Marked edge subcomplexes in a solid tetrahedron and relative PL data for
homeomorphisms of its carrier. -/

namespace Submission.Lib.PolyhedralPairs

open LeanEval.KnotTheory Set

/-- The closed tetrahedron spanned by four vertices. -/
abbrev solid (t : Fin 4 → R3) : Set R3 := convexHull ℝ (range t)

/-- A finite geometric triangulation of D in which C is the carrier of a
subcomplex consisting of vertices and edges. -/
def HasEdgeTriangulation (D C : Set R3) : Prop :=
  ∃ T E : Geometry.SimplicialComplex ℝ R3, T.faces.Finite ∧ T.space = D ∧ E ≤ T ∧
    (∀ s ∈ E.faces, s.card ≤ 2) ∧ E.space = C

/-- A self-homeomorphism of a closed region fixes its ambient frontier. -/
def FixesBoundary {D : Set R3} (h : D ≃ₜ D) : Prop :=
  ∀ x : D, x.val ∈ frontier D → h x = x

/-- The map identifies the two marks within its domain. -/
def Carries {D : Set R3} (h : D ≃ₜ D) (A B : Set R3) : Prop :=
  ∀ x : D, x.val ∈ A ↔ (h x).val ∈ B

/-- The map is affine on the simplices of a finite polyhedral neighborhood
of K contained in the interior of D. Both interiors are taken in ℝ³. -/
def PLNear {D : Set R3} (h : D ≃ₜ D) (K : Set R3) : Prop :=
  ∃ T : Geometry.SimplicialComplex ℝ R3, T.faces.Finite ∧
    K ⊆ interior T.space ∧ T.space ⊆ interior D ∧
    ∀ s ∈ T.faces, ∃ L : R3 →ᵃ[ℝ] R3,
      ∀ x : D, x.val ∈ convexHull ℝ (s : Set R3) → (h x).val = L x.val

/-- A finite cover of D by full tetrahedra with an affine formula on each. -/
def AffineCoverOn (f : R3 → R3) (D : Set R3) : Prop :=
  ∃ T : Finset (Fin 4 → R3), (⋃ t ∈ T, solid t) = D ∧
    ∀ t ∈ T, AffineIndependent ℝ t ∧ ∃ L : R3 →ᵃ[ℝ] R3, EqOn f L (solid t)

end Submission.Lib.PolyhedralPairs
