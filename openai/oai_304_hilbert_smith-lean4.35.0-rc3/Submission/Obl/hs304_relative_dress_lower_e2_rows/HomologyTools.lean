/- Adapted from this LOT tree, obligation o094, session x0425,
commit cdba01f93eacaa382271890191555ff68638bc42, Submission/Obl/hs304_relative_dress_fiber_model/HomologyTools.lean.
This helper was shared before gate acceptance and is checked as part of o152.
The original file and its provenance comments are retained below. -/

import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Topology.Homotopy.Equiv

namespace Submission.Obl.hs304_relative_dress_lower_e2_rows

open CategoryTheory CategoryTheory.Limits ContinuousMap

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasCoproducts.{0} C] [CategoryWithHomology C]
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homotopy invariance in the functor form used by the frozen statement. -/
theorem singularHomology_map_eq_of_homotopic (M : C) (q : ℕ)
    {f g : C(X, Y)} (h : f.Homotopic g) :
    ((AlgebraicTopology.singularHomologyFunctor C q).obj M).map (TopCat.ofHom f) =
      ((AlgebraicTopology.singularHomologyFunctor C q).obj M).map (TopCat.ofHom g) := by
  obtain ⟨H⟩ := h
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) H M q

/-- A specified homotopy equivalence induces an isomorphism on singular
homology, whose forward morphism is the induced map of the equivalence. -/
def singularHomologyIsoOfHomotopyEquiv (M : C) (q : ℕ) (e : X ≃ₕ Y) :
    ((AlgebraicTopology.singularHomologyFunctor C q).obj M).obj (TopCat.of X) ≅
      ((AlgebraicTopology.singularHomologyFunctor C q).obj M).obj (TopCat.of Y) where
  hom := ((AlgebraicTopology.singularHomologyFunctor C q).obj M).map (TopCat.ofHom e.toFun)
  inv := ((AlgebraicTopology.singularHomologyFunctor C q).obj M).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← Functor.map_comp]
    change ((AlgebraicTopology.singularHomologyFunctor C q).obj M).map
      (TopCat.ofHom (e.invFun.comp e.toFun)) = _
    rw [singularHomology_map_eq_of_homotopic M q e.left_inv]
    exact CategoryTheory.Functor.map_id _ _
  inv_hom_id := by
    rw [← Functor.map_comp]
    change ((AlgebraicTopology.singularHomologyFunctor C q).obj M).map
      (TopCat.ofHom (e.toFun.comp e.invFun)) = _
    rw [singularHomology_map_eq_of_homotopic M q e.right_inv]
    exact CategoryTheory.Functor.map_id _ _

/-- The forward map of a homotopy equivalence induces an isomorphism on
singular homology. -/
theorem singularHomology_isIso_of_homotopyEquiv (M : C) (q : ℕ) (e : X ≃ₕ Y) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor C q).obj M).map
      (TopCat.ofHom e.toFun)) :=
  (singularHomologyIsoOfHomotopyEquiv M q e).isIso_hom

end

end Submission.Obl.hs304_relative_dress_lower_e2_rows
