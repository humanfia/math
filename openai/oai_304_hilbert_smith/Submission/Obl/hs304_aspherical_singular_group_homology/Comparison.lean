import Submission.Obl.hs304_aspherical_singular_group_homology.BoundaryLifting
import Submission.Obl.hs304_aspherical_singular_group_homology.LiftingHomology
import Submission.Obl.hs304_aspherical_singular_group_homology.VertexGroup

/-! Singular homology of an aspherical space agrees with simplicial homology
of its fundamental groupoid nerve. -/

noncomputable section

namespace Submission.Obl.hs304_aspherical_singular_group_homology

open CategoryTheory

/-- The topological half of the aspherical singular/group homology comparison. -/
theorem singular_homology_nerve_equiv (X : Type) [TopologicalSpace X]
    (x : X) (hconn : PathConnectedSpace X)
    (hπ : ∀ i : ℕ, Subsingleton (HomotopyGroup.Pi (i + 2) X x)) (q : ℕ) :
    Nonempty
      (((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) q).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))) ≃ₗ[ℤ]
        (nerve (FundamentalGroupoid X)).homology (C := ModuleCat.{0} ℤ)
          (ModuleCat.of ℤ ℤ) q) := by
  letI := hconn
  exact ⟨(homologyIsoOfBoundaryLifting (singularNerve (TopCat.of X))
    (singularNerve_boundary_lifting (TopCat.of X) x hπ) (ModuleCat.of ℤ ℤ) q).toLinearEquiv⟩

/-- All geometric and vertex-group comparisons, ending at the single-object nerve. -/
theorem singular_homology_group_nerve_equiv (X : Type) [TopologicalSpace X]
    (x : X) (hconn : PathConnectedSpace X)
    (hπ : ∀ i : ℕ, Subsingleton (HomotopyGroup.Pi (i + 2) X x)) (q : ℕ) :
    Nonempty
      (((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) q).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))) ≃ₗ[ℤ]
        (nerve (SingleObj (HomotopyGroup.Pi 1 X x))).homology (C := ModuleCat.{0} ℤ)
          (ModuleCat.of ℤ ℤ) q) := by
  obtain ⟨e⟩ := singular_homology_nerve_equiv X x hconn hπ q
  obtain ⟨p, hp⟩ := fundamental_groupoid_vertex_nerve_lifting X x hconn
  exact ⟨e.trans (homologyIsoOfBoundaryLifting (C := ModuleCat.{0} ℤ) p hp
    (ModuleCat.of ℤ ℤ) q).toLinearEquiv⟩

end Submission.Obl.hs304_aspherical_singular_group_homology
