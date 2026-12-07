import Submission.SingularExcision.CellHomology.Sphere

/-!
# The outer pair in the simplex-boundary comparison

The complement of the bottom face is contractible, so positive-dimensional absolute homology of
the simplex boundary agrees with the corresponding relative homology group.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Topology

namespace Submission.SingularExcision
namespace CellHomology

/-- In positive degree, quotienting a simplex boundary by the open complement
of its bottom face does not change homology. -/
def boundaryHomologyIsoRelativeMinusBottomFace
    (n k : ℕ) (hk : k > 0) :
    (singularHomology ℝ k).obj
        (TopCat.of (topologicalSimplexBoundary (n + 1))) ≅
      (singularHomologyOfPair ℝ k).obj
        (Arrow.mk (TopCat.ofHom (ContinuousMap.inclusion
          (Set.inter_subset_left :
            topologicalSimplexBoundaryMinusBottomFace (n + 1) ⊆
              topologicalSimplexBoundary (n + 1))))) := by
  let B := topologicalSimplexBoundaryMinusBottomFace (n + 1)
  let X := topologicalSimplexBoundary (n + 1)
  let hBX : B ⊆ X := Set.inter_subset_left
  let i : TopCat.of B ⟶ TopCat.of X :=
    TopCat.ofHom (ContinuousMap.inclusion hBX)
  let j : Fin (n + 2) := ⟨1, by omega⟩
  letI : ContractibleSpace B :=
    (topologicalSimplexBoundaryMinusBottomFace_starConvex
      (n + 1)).contractibleSpace
      ⟨((vertex (n + 1) 0 : topologicalSimplex (n + 1)) :
        Fin (n + 2) → ℝ), by
        refine ⟨⟨(vertex (n + 1) 0).property,
          ⟨j, vertex_coord_zero (n + 1) 0 j (by simp [j])⟩⟩, ?_⟩
        change 0 <
          ((vertex (n + 1) 0 : topologicalSimplex (n + 1)) :
            Fin (n + 2) → ℝ) 0
        rw [vertex_coord_one]
        norm_num⟩
  have hi : Function.Injective i := Set.inclusion_injective hBX
  have hIso :
      IsIso ((singularHomologyOfBaseToOfPair ℝ k).app (Arrow.mk i)) :=
    singularHomologyOfBaseToOfPair_isIso_of_contractibleSpace
      ℝ (TopCat.of B) (TopCat.of X) i hi inferInstance k hk
  letI :
      IsIso ((singularHomologyOfBaseToOfPair ℝ k).app (Arrow.mk i)) :=
    hIso
  let e :=
    asIso ((singularHomologyOfBaseToOfPair ℝ k).app (Arrow.mk i))
  exact e

end CellHomology
end Submission.SingularExcision
