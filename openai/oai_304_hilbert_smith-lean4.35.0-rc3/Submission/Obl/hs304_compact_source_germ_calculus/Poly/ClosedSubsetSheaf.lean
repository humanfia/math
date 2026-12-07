-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/ClosedSubsetSheaf.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Submission.Lib.HS304CoefficientSheaf.Basic
import Mathlib

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly

open CategoryTheory TopologicalSpace Opposite
open Submission.Lib.HS304CoefficientSheaf

noncomputable section

variable (R : Type) [CommRing R] (X : TopCat.{0})

/-- The actual direct image of constant coefficients on a subspace. -/
def subsetCoefficientSheaf (A : Set X) : X.Sheaf (ModuleCat.{0} R) :=
  locallyConstantPushforward R R
    (show TopCat.of A ⟶ X from TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

/-- Restriction between the actual direct images for nested subspaces. -/
def subsetCoefficientRestriction (A B : Set X) (h : B ⊆ A) :
    subsetCoefficientSheaf R X A ⟶ subsetCoefficientSheaf R X B where
  hom := {
    app U := ModuleCat.ofHom (LocallyConstant.comapₗ R
      (show C({x : B | (x.1 : X) ∈ U.unop}, {x : A | (x.1 : X) ∈ U.unop}) from
        ⟨fun x => ⟨⟨x.1.1, h x.1.2⟩, x.2⟩, by fun_prop⟩))
    naturality := by intro U V i; ext f; rfl }

/-- Restriction from ambient locally constant coefficients to a subspace. -/
def ambientCoefficientRestriction (A : Set X) :
    locallyConstantModuleSheaf R R X ⟶ subsetCoefficientSheaf R X A where
  hom := {
    app U := ModuleCat.ofHom (LocallyConstant.comapₗ R
      (show C({x : A | (x.1 : X) ∈ U.unop}, U.unop) from
        ⟨fun x => ⟨x.1.1, x.2⟩, by fun_prop⟩))
    naturality := by intro U V i; ext f; rfl }

theorem ambientCoefficientRestriction_comp (A B : Set X) (h : B ⊆ A) :
    ambientCoefficientRestriction R X A ≫ subsetCoefficientRestriction R X A B h =
      ambientCoefficientRestriction R X B := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  ext f
  rfl

theorem subsetCoefficientRestriction_comp (A B C : Set X) (hBA : B ⊆ A) (hCB : C ⊆ B) :
    subsetCoefficientRestriction R X A B hBA ≫ subsetCoefficientRestriction R X B C hCB =
      subsetCoefficientRestriction R X A C (hCB.trans hBA) := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  ext f
  rfl

end

end Submission.Obl.hs304_compact_source_germ_calculus.Poly
