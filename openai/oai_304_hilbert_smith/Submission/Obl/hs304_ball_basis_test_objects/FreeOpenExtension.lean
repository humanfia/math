import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304TestTopology.OpenExtension
import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.FreeModels
import Mathlib.CategoryTheory.Generator.Sheaf

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_ball_basis_test_objects

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology

noncomputable section

/-- The canonical free real sheaf representing sections over an open set. -/
def freeOpen {X : TopCat.{0}} (U : Opens X) : RealSheaf X :=
  (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj
    (yoneda.obj U ⋙ ModuleCat.free ℝ)

/-- The coproduct and free-module constructions of the same open generator. -/
def freeOpenYonedaIso {X : TopCat.{0}} (U : Opens X) :
    freeOpen U ≅ Sheaf.freeYoneda (Opens.grothendieckTopology X) U (ModuleCat.of ℝ ℝ) :=
  (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).mapIso
    (Functor.isoWhiskerLeft (yoneda.obj U)
      (Submission.Obl.hs304_rational_bisimplicial_diagonal_total.FreeModels.freeSigmaIso ℝ))

/-- Inclusion of an open subspace. -/
def openInclusion {X : TopCat.{0}} (U : Opens X) : TopCat.of U ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

lemma openInclusion_isOpenEmbedding {X : TopCat.{0}} (U : Opens X) :
    IsOpenEmbedding (openInclusion U) := U.isOpenEmbedding'

lemma openInclusion_top {X : TopCat.{0}} (U : Opens X) :
    (openInclusion_isOpenEmbedding U).functor.obj ⊤ = U := by
  ext x
  change (∃ y : U, y ∈ (⊤ : Opens U) ∧ y.val = x) ↔ x ∈ U
  simp

/-- Constants followed by open extension are left adjoint to sections on the open. -/
def openConstantAdjunction {X : TopCat.{0}} (U : Opens X) :
    constantSheaf (Opens.grothendieckTopology (TopCat.of U)) (ModuleCat.{0} ℝ) ⋙
        openExtensionByZero ℝ (openInclusion U) (openInclusion_isOpenEmbedding U) ⊣
      (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj (op U) := by
  let adj := (constantSheafAdj (Opens.grothendieckTopology (TopCat.of U))
    (ModuleCat.{0} ℝ) (isTerminalTop (α := Opens (TopCat.of U)))).comp
      (openExtensionRestrictionAdjunction ℝ (openInclusion U) (openInclusion_isOpenEmbedding U))
  let e : (openInclusion_isOpenEmbedding U).sheafPullback (ModuleCat.{0} ℝ) ⋙
      (sheafSections (Opens.grothendieckTopology (TopCat.of U)) (ModuleCat.{0} ℝ)).obj (op ⊤) ≅
      (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj (op U) :=
    NatIso.ofComponents (fun F => F.obj.mapIso (eqToIso (openInclusion_top U).symm).op)
      (by intro F G a; exact (a.hom.naturality _).symm)
  exact adj.ofNatIsoRight e

/-- Both constructions corepresent the same section functor. -/
def freeOpenExtensionIso {X : TopCat.{0}} (U : Opens X) :
    freeOpen U ≅ (openExtensionByZero ℝ (openInclusion U)
      (openInclusion_isOpenEmbedding U)).obj (realConstant (TopCat.of U)) := by
  let S := (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj (op U) ⋙
    coyoneda.obj (op (ModuleCat.of ℝ ℝ))
  let hfree : S.CorepresentableBy
      (Sheaf.freeYoneda (Opens.grothendieckTopology X) U (ModuleCat.of ℝ ℝ)) := {
    homEquiv := Sheaf.freeYonedaHomEquiv
    homEquiv_comp f g := by
      change Presheaf.freeYonedaHomEquiv
        (((sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).homEquiv _ _) (g ≫ f)) =
        Presheaf.freeYonedaHomEquiv
          (((sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).homEquiv _ _) g) ≫
            f.hom.app (op U)
      rw [Adjunction.homEquiv_naturality_right, Presheaf.freeYonedaHomEquiv_comp]
      rfl }
  let hext : S.CorepresentableBy
      ((openExtensionByZero ℝ (openInclusion U) (openInclusion_isOpenEmbedding U)).obj
        (realConstant (TopCat.of U))) := {
    homEquiv := (openConstantAdjunction U).homEquiv (ModuleCat.of ℝ ℝ) _
    homEquiv_comp f g := (openConstantAdjunction U).homEquiv_naturality_right g f }
  exact freeOpenYonedaIso U ≪≫ hfree.uniqueUpToIso hext

end
end Submission.Obl.hs304_ball_basis_test_objects
