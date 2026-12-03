import Mathlib
import Submission.Obl.hs304_dress_row_homology_chains.Rows

/-! The map from the singular simplicial set to the nerve of the fundamental
groupoid records the path classes of the edges of a singular simplex. -/

noncomputable section

namespace Submission.Obl.hs304_aspherical_singular_group_homology

open CategoryTheory Convexity Opposite
open scoped Simplicial

local instance simplexContractible (n : SimplexCategory) :
    ContractibleSpace (SimplexCategory.toTop.{0}.obj n) :=
  Submission.Obl.hs304_dress_row_homology_chains.simplexContractible n

theorem simplexPathSubsingleton (n : SimplexCategory)
    (a b : SimplexCategory.toTop.{0}.obj n) :
    Subsingleton (Path.Homotopic.Quotient a b) := by
  letI : SimplyConnectedSpace (SimplexCategory.toTop.{0}.obj n) := inferInstance
  infer_instance

/-- The vertices of a topological simplex, joined by their unique path classes. -/
def simplexVertexFunctor (n : SimplexCategory) :
    Fin (n.len + 1) ⥤ FundamentalGroupoid (SimplexCategory.toTop.{0}.obj n) where
  obj i := .mk (ULift.up (StdSimplex.single i))
  map {_ _} _ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)
  map_id _ := @Subsingleton.elim _ (simplexPathSubsingleton n _ _) _ _
  map_comp _ _ := @Subsingleton.elim _ (simplexPathSubsingleton n _ _) _ _

/-- Affine simplex maps preserve the canonical vertex functor. -/
theorem simplexVertexFunctor_naturality {n m : SimplexCategory} (f : n ⟶ m) :
    simplexVertexFunctor n ⋙ FundamentalGroupoid.map (SimplexCategory.toTop.map f).hom =
      (SimplexCategory.toCat.map f).toFunctor ⋙ simplexVertexFunctor m := by
  apply CategoryTheory.Functor.ext
  · intro i j h
    exact @Subsingleton.elim _ (simplexPathSubsingleton m _ _) _ _
  · intro i
    apply FundamentalGroupoid.ext
    change ULift.up (StdSimplex.map f (StdSimplex.single i)) =
      ULift.up (StdSimplex.single (f.toOrderHom i))
    simp only [StdSimplex.map_single]
    rfl

/-- The singular edge-class map to the fundamental groupoid nerve. -/
def singularNerve (X : TopCat.{0}) :
    TopCat.toSSet.obj X ⟶ nerve (FundamentalGroupoid X) where
  app n := ↾fun a => simplexVertexFunctor n.unop ⋙ FundamentalGroupoid.map a.down.hom
  naturality n m θ := by
    ext a
    change simplexVertexFunctor m.unop ⋙
      FundamentalGroupoid.map (a.down.hom.comp (SimplexCategory.toTop.map θ.unop).hom) =
      (SimplexCategory.toCat.map θ.unop).toFunctor ⋙ simplexVertexFunctor n.unop ⋙
        FundamentalGroupoid.map a.down.hom
    rw [FundamentalGroupoid.map_comp, ← Functor.assoc, simplexVertexFunctor_naturality]
    rfl

end Submission.Obl.hs304_aspherical_singular_group_homology
