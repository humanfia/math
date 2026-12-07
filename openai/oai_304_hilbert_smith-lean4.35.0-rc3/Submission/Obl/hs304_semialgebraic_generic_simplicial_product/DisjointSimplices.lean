import Mathlib

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set

noncomputable section

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The union of pairwise disjoint geometric simplices, with all their faces. -/
def disjointSimplexComplex (S : ι → Finset E)
    (hind : ∀ i, AffineIndependent ℝ ((↑) : S i → E))
    (hdis : Pairwise (fun i j =>
      Disjoint (convexHull ℝ (S i : Set E)) (convexHull ℝ (S j : Set E)))) :
    Geometry.SimplicialComplex ℝ E where
  faces := {s | s.Nonempty ∧ ∃ i, s ⊆ S i}
  isRelLowerSet_faces := by
    rintro s ⟨hs, i, hi⟩
    refine ⟨hs, ?_⟩
    intro t hts ht
    exact ⟨ht, i, hts.trans hi⟩
  indep := by
    rintro s ⟨_, i, hi⟩
    exact (hind i).mono hi
  inter_subset_convexHull := by
    classical
    rintro s t ⟨_, i, hi⟩ ⟨_, j, hj⟩ x ⟨hx, hy⟩
    by_cases hij : i = j
    · subst j
      have h := AffineIndependent.convexHull_inter (R := ℝ) (hind i) hi hj
      have hx' : x ∈ convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) := ⟨hx, hy⟩
      rw [← h] at hx'
      exact hx'
    · exact (Set.disjoint_left.mp (hdis hij)
        (convexHull_mono hi hx) (convexHull_mono hj hy)).elim

theorem disjointSimplexComplex_finite [Finite ι] (S : ι → Finset E)
    (hind : ∀ i, AffineIndependent ℝ ((↑) : S i → E))
    (hdis : Pairwise (fun i j =>
      Disjoint (convexHull ℝ (S i : Set E)) (convexHull ℝ (S j : Set E)))) :
    (disjointSimplexComplex S hind hdis).faces.Finite := by
  classical
  have hfin : (⋃ i : ι, {s : Finset E | s ⊆ S i}).Finite := by
    apply Set.finite_iUnion
    intro i
    convert (S i).powerset.finite_toSet using 1
    ext u
    simp
  apply hfin.subset
  rintro s ⟨_, i, hi⟩
  exact Set.mem_iUnion.mpr ⟨i, hi⟩

theorem disjointSimplexComplex_space (S : ι → Finset E)
    (hind : ∀ i, AffineIndependent ℝ ((↑) : S i → E))
    (hdis : Pairwise (fun i j =>
      Disjoint (convexHull ℝ (S i : Set E)) (convexHull ℝ (S j : Set E))))
    (hS : ∀ i, (S i).Nonempty) :
    (disjointSimplexComplex S hind hdis).space = ⋃ i, convexHull ℝ (S i : Set E) := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, ⟨_, i, hi⟩, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    exact Set.mem_iUnion.mpr ⟨i, convexHull_mono hi hx⟩
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨S i, ⟨hS i, i, Finset.Subset.refl _⟩, hi⟩

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
