import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.DisjointSimplices
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.GeometricModels

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set
open Submission.Lib.HS304SimplicialLocalProducts

/-- Every finite subset of a real normed space is a zero-dimensional geometric
complex, and hence has a finite numbered coefficient model. -/
theorem finite_set_coefficient_model {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (hs : s.Finite) :
    ∃ (m : ℕ) (L : PreAbstractSimplicialComplex (Fin m)),
      Nonempty (s ≃ₜ realization L) := by
  classical
  have : Finite s := hs.to_subtype
  let S : s → Finset E := fun x => {x.val}
  have hind (i : s) : AffineIndependent ℝ ((↑) : S i → E) :=
    affineIndependent_of_subsingleton ℝ _
  have hdis : Pairwise (fun i j : s =>
      Disjoint (convexHull ℝ (S i : Set E)) (convexHull ℝ (S j : Set E))) := by
    intro i j hij
    simp only [S, Finset.coe_singleton, convexHull_singleton, disjoint_singleton]
    exact fun h => hij (Subtype.ext h)
  let K := disjointSimplexComplex S hind hdis
  have hKs : K.space = s := by
    rw [disjointSimplexComplex_space S hind hdis (by intro i; simp [S])]
    simp only [S, Finset.coe_singleton, convexHull_singleton, Set.iUnion_coe_set,
      Set.biUnion_of_singleton]
  obtain ⟨m, L, ⟨e⟩⟩ := exists_geometric_coefficient_model K
    (disjointSimplexComplex_finite S hind hdis)
  exact ⟨m, L, ⟨(Homeomorph.setCongr hKs.symm).trans e⟩⟩

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
