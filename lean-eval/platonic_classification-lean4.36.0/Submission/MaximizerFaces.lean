import Submission.FaceLattice

namespace Submission.MaximizerFaces

open LeanEval.Geometry.PlatonicClassification
open Submission.FaceLattice
open Submission.PolytopeFaces

/-- The face on which a functional reaches its maximum on a polytope. -/
def maximizerFace {d : ℕ} (P : ConvexPolytope d)
    (l : StrongDual ℝ (E d)) : Set (E d) :=
  {x ∈ P.toSet | ∀ y ∈ P.toSet, l y ≤ l x}

/-- A listed vertex that maximizes a functional over all listed vertices
lies in the corresponding maximizer face. -/
theorem vertex_mem_maximizerFace {d : ℕ}
    (P : ConvexPolytope d) (l : StrongDual ℝ (E d))
    {u : E d} (hu : u ∈ P.vertices)
    (hmax : ∀ v ∈ P.vertices, l v ≤ l u) :
    u ∈ maximizerFace P l := by
  refine
    ⟨subset_convexHull ℝ (P.vertices : Set (E d)) hu, ?_⟩
  exact map_le_on_convexHull l hmax

/-- A nonempty maximizer set is a challenge face. -/
theorem maximizerFace_isFace {d : ℕ}
    (P : ConvexPolytope d) (l : StrongDual ℝ (E d))
    {u : E d} (hu : u ∈ P.vertices)
    (hmax : ∀ v ∈ P.vertices, l v ≤ l u) :
    P.IsFace (maximizerFace P l) := by
  have huFace := vertex_mem_maximizerFace P l hu hmax
  refine ⟨?_, ⟨u, huFace⟩⟩
  intro _hne
  exact ⟨l, rfl⟩

/-- Among listed vertices, membership in a maximizer face is exactly
equality in the defining vertex inequality. -/
theorem mem_faceVertices_maximizerFace_iff {d : ℕ}
    (P : ConvexPolytope d) (l : StrongDual ℝ (E d))
    {u v : E d} (hu : u ∈ P.vertices)
    (hmax : ∀ w ∈ P.vertices, l w ≤ l u) :
    v ∈ faceVertices P (maximizerFace P l) ↔
      v ∈ P.vertices ∧ l v = l u := by
  rw [mem_faceVertices]
  constructor
  · rintro ⟨hv, _hvP, hvMax⟩
    exact
      ⟨hv, le_antisymm (hmax v hv)
        (hvMax u
          (subset_convexHull ℝ (P.vertices : Set (E d)) hu))⟩
  · rintro ⟨hv, hvEq⟩
    refine ⟨hv, subset_convexHull ℝ
      (P.vertices : Set (E d)) hv, ?_⟩
    intro y hy
    simpa only [hvEq] using map_le_on_convexHull l hmax y hy

/-- The maximizer face is the convex hull of the listed vertices where
equality holds. -/
theorem maximizerFace_eq_convexHull_filter {d : ℕ}
    (P : ConvexPolytope d) (l : StrongDual ℝ (E d))
    {u : E d} (hu : u ∈ P.vertices)
    (hmax : ∀ v ∈ P.vertices, l v ≤ l u) :
    maximizerFace P l =
      convexHull ℝ
        ((P.vertices.filter fun v => l v = l u :
          Finset (E d)) : Set (E d)) := by
  rw [exposedFace_eq_convexHull_faceVertices P
    (maximizerFace_isFace P l hu hmax).1
    (maximizerFace_isFace P l hu hmax).2]
  congr 1
  ext v
  simpa only [Finset.mem_coe, Finset.mem_filter] using
    (mem_faceVertices_maximizerFace_iff P l hu hmax (v := v))

end Submission.MaximizerFaces
