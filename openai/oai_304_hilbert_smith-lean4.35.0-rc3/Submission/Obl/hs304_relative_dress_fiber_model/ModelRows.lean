import Submission.Obl.hs304_relative_dress_fiber_model.Model
import Submission.Obl.hs304_relative_dress_fiber_model.Cone
import Submission.Obl.hs304_relative_dress_fiber_model.ConstantRows
import Submission.Obl.hs304_relative_dress_fiber_model.SimplexInstances

namespace Submission.Obl.hs304_relative_dress_fiber_model

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace DressModel

variable (R : Type) [Ring R] {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

/-- The actual common-value projection in a horizontal Dress row is a
homology isomorphism whenever the original map is. -/
theorem projectRow_homology_isIso (p : C(E, B))
    (hp : ∀ q : ℕ, IsIso (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} R) q).obj (ModuleCat.of R R)).map (TopCat.ofHom p)))
    (t q : ℕ) : IsIso (HomologicalComplex.homologyMap
      ((chains R).map (TopCat.ofHom (projectRow p (SimplexCategory.mk t)))) q) := by
  let a₀ : Simplex (SimplexCategory.mk t) := Classical.choice inferInstance
  letI : LocallyCompactSpace (Simplex (SimplexCategory.mk t)) :=
    inferInstanceAs (LocallyCompactSpace (Convexity.StdSimplex ℝ (Fin (t + 1))))
  have := hp q
  exact constantRowProjection_homology_isIso (ModuleCat.of R R) q p a₀ (simplexContraction a₀)

/-- Evaluation in vertical degree `t` identifies the horizontal row of
the bicomplex cone with the cone of the corresponding singular row map. -/
def relativeDress_rowIso (p : C(E, B)) (t : ℕ) :
    (HomologicalComplex₂.flip (relativeDress R p)).X t ≅
      HomologicalComplex.homotopyCofiber
        ((chains R).map (TopCat.ofHom (projectRow p (SimplexCategory.mk t)))) :=
  HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjIso
    (dressProjection R p)
    (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) t)

/-- Every horizontal row of the relative Dress bicomplex is acyclic.
Only the homology-equivalence hypothesis on `p` is required. -/
theorem relativeDress_horizontal_rows (p : C(E, B))
    (hp : ∀ q : ℕ, IsIso (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} R) q).obj (ModuleCat.of R R)).map (TopCat.ofHom p)))
    (s t : ℕ) : Subsingleton (((HomologicalComplex₂.flip (relativeDress R p)).X t).homology s) := by
  have h := homotopyCofiber_exactAt_of_isIso_homologyMap
    ((chains R).map (TopCat.ofHom (projectRow p (SimplexCategory.mk t))))
    (projectRow_homology_isIso R p hp t) s
  exact ModuleCat.subsingleton_of_isZero (h.of_iso (relativeDress_rowIso R p t).symm).isZero_homology

end DressModel

end

end Submission.Obl.hs304_relative_dress_fiber_model
