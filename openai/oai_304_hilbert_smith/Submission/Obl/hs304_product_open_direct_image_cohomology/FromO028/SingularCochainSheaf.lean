-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/SingularCochainSheaf.lean.
-- Original provenance comments are retained below.
import Submission.Lib.HS304Transgression.CochainComparison
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainPresheaf
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Sheafify

/-!
The actual singular-cochain presheaf and its degreewise sheafification.

The cochains and their alternating differential are imported from the
accepted `HS304Transgression` library. These definitions only put those
cochains on the open subsets of a space; they assert no comparison with
derived global sections yet.

The presheaf functor and restriction results are imported from x0603's
`SingularCochainPresheaf.lean`, revision 76990ed.
-/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory TopologicalSpace Opposite
open scoped Simplicial

namespace SingularCochainSheaf

open Submission.Lib.HS304Transgression.CupProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

variable (R : Type) [CommRing R] (X : TopCat.{0})

/-- The checked singular-cochain presheaf, including the restriction API. -/
abbrev presheaf (n : ℕ) : TopCat.Presheaf (ModuleCat.{0} R) X :=
  SingularSheaf.cochainPresheaf R X n

/-- The alternating coboundary is natural in the open subset. -/
def differential (n : ℕ) : presheaf R X n ⟶ presheaf R X (n + 1) where
  app U := AlgebraicTopology.AlternatingCofaceMapComplex.objD
    (cosimplicialCochains R (TopCat.toSSet.obj ((Opens.toTopCat X).obj U.unop))) n
  naturality {U V} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change AlgebraicTopology.AlternatingCofaceMapComplex.objD
        (cosimplicialCochains R (TopCat.toSSet.obj ((Opens.toTopCat X).obj V.unop))) n
        (pullback (TopCat.toSSet.map ((Opens.toTopCat X).map f.unop)) c) =
      pullback (TopCat.toSSet.map ((Opens.toTopCat X).map f.unop))
        (AlgebraicTopology.AlternatingCofaceMapComplex.objD
          (cosimplicialCochains R (TopCat.toSSet.obj ((Opens.toTopCat X).obj U.unop))) n c)
    rw [← differential_eq_objD, ← differential_eq_objD]
    change Submission.Lib.HS304Transgression.CupProduct.differential R _
        (pullback (TopCat.toSSet.map ((Opens.toTopCat X).map f.unop)) c) =
      pullback (TopCat.toSSet.map ((Opens.toTopCat X).map f.unop))
        (Submission.Lib.HS304Transgression.CupProduct.differential R _ c)
    exact differential_pullback _ _

theorem differential_squared (n : ℕ) :
    differential R X n ≫ differential R X (n + 1) = 0 := by
  apply NatTrans.ext
  funext U
  change AlgebraicTopology.AlternatingCofaceMapComplex.objD
      (cosimplicialCochains R (TopCat.toSSet.obj ((Opens.toTopCat X).obj U.unop))) n ≫
    AlgebraicTopology.AlternatingCofaceMapComplex.objD
      (cosimplicialCochains R (TopCat.toSSet.obj ((Opens.toTopCat X).obj U.unop))) (n + 1) = 0
  exact AlgebraicTopology.AlternatingCofaceMapComplex.d_squared _ n

/-- A complex of presheaves, rather than a list of unrelated section complexes. -/
def presheafComplex : CochainComplex (TopCat.Presheaf (ModuleCat.{0} R) X) ℕ :=
  CochainComplex.of (presheaf R X) (differential R X) (differential_squared R X)

/-- The singular-cochain complex in the actual category of module sheaves. -/
def sheafComplex : CochainComplex (TopCat.Sheaf (ModuleCat.{0} R) X) ℕ :=
  ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} R)).mapHomologicalComplex
    (.up ℕ)).obj (presheafComplex R X)

/-- The coefficient-one augmentation sends a scalar to the constant zero-cochain. -/
def augmentation :
    (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of R R) ⟶ presheaf R X 0 where
  app _ := ModuleCat.ofHom
    { toFun := fun r _ => r
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  naturality := by intros; rfl

theorem augmentation_differential : augmentation R X ≫ differential R X 0 = 0 := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  funext σ
  change AlgebraicTopology.AlternatingCofaceMapComplex.objD
    (cosimplicialCochains R (TopCat.toSSet.obj ((Opens.toTopCat X).obj U.unop))) 0
    (fun _ => r) σ = 0
  rw [← differential_eq_objD]
  simp [Submission.Lib.HS304Transgression.CupProduct.differential, Fin.sum_univ_succ]

end

end SingularCochainSheaf

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
