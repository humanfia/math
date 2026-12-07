-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/SubsetUnionTriangle.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.ClosedCoverSheaf
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.SubsetFiniteModels
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.SingleTrianglePlus

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace Opposite
open Submission.Lib.HS304CoefficientSheaf Submission.Lib.HS304SheafWitt

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

local instance subsetUnionTriangleDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance subsetUnionTrianglePushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) f).Additive where
  map_add := by intros; rfl

/-- A nested subspace has exactly the topology of its direct subspace. -/
def nestedSubsetHomeomorph (X : TopCat.{0}) (C A : Set X) (hAC : A ⊆ C) :
    ↥((Subtype.val : C → X) ⁻¹' A) ≃ₜ A where
    toFun := fun x => ⟨x.1.1, x.2⟩
    invFun := fun x => ⟨⟨x.1, hAC x.2⟩, x.2⟩
    left_inv := by intro x; rfl
    right_inv := by intro x; rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop

/-- Removing the redundant middle subspace from a nested inclusion gives
the same actual direct-image coefficient sheaf. -/
def nestedSubsetCoefficientIso (X : TopCat.{0}) (C A : Set X) (hAC : A ⊆ C) :
    (TopCat.Sheaf.pushforward (ModuleCat ℝ)
      (show TopCat.of C ⟶ X from TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).obj
        (subsetCoefficientSheaf ℝ (TopCat.of C) (Subtype.val ⁻¹' A)) ≅
      subsetCoefficientSheaf ℝ X A := by
  let e := nestedSubsetHomeomorph X C A hAC
  let f : TopCat.of ↥((Subtype.val : C → X) ⁻¹' A) ⟶ X :=
    TopCat.ofHom ⟨fun x => x.1.1, by fun_prop⟩
  let g : TopCat.of A ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  change locallyConstantPushforward ℝ ℝ f ≅ locallyConstantPushforward ℝ ℝ g
  exact locallyConstantPushIsoOfHomeomorph ℝ e f g (fun _ => rfl)

/-- Closed-cover triangles preserve any fixed triangulated property of the
actual subspace coefficient complexes. -/
theorem subsetCoefficientComplex_union (X : TopCat.{0}) [T2Space X]
    (P : ObjectProperty (Ambient X)) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (A B : Set X) (hA : IsClosed A) (hB : IsClosed B)
    (hPA : P (subsetCoefficientComplex X A)) (hPB : P (subsetCoefficientComplex X B))
    (hPAB : P (subsetCoefficientComplex X (A ∩ B))) :
    P (subsetCoefficientComplex X (A ∪ B)) := by
  let C : Set X := A ∪ B
  let q : TopCat.of C ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let F := TopCat.Sheaf.pushforward (ModuleCat ℝ) q
  have : F.Additive := ⟨by intros; rfl⟩
  have : F.PreservesHomology := closed_injective_pushforward_exact ℝ q (hA.union hB).isClosedMap_subtype_val
    Subtype.val_injective
  have : PreservesFiniteColimits F := F.preservesFiniteColimits_of_preservesHomology
  let A' : Set C := Subtype.val ⁻¹' A
  let B' : Set C := Subtype.val ⁻¹' B
  have hcover : A' ∪ B' = Set.univ := by
    ext x
    exact iff_true_intro x.2
  let S := closedCoverSheafComplex ℝ (TopCat.of C) A' B'
  have hS : (S.map F).ShortExact :=
    (closedCoverSheafComplex_shortExact ℝ (TopCat.of C) A' B'
      (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val) hcover).map_of_exact F
  let J := DerivedCategory.Plus.singleFunctor (RealSheaf X) 0
  have : J.Additive := by dsimp [J]; infer_instance
  have : PreservesBinaryBiproducts (F ⋙ J) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts (F ⋙ J)
  have hFA : P (J.obj (F.obj (subsetCoefficientSheaf ℝ (TopCat.of C) A'))) := by
    exact P.prop_of_iso (J.mapIso (nestedSubsetCoefficientIso X C A Set.subset_union_left)).symm hPA
  have hFB : P (J.obj (F.obj (subsetCoefficientSheaf ℝ (TopCat.of C) B'))) := by
    exact P.prop_of_iso (J.mapIso (nestedSubsetCoefficientIso X C B Set.subset_union_right)).symm hPB
  have hFAB : P (J.obj (F.obj (subsetCoefficientSheaf ℝ (TopCat.of C) (A' ∩ B')))) := by
    exact P.prop_of_iso (J.mapIso (nestedSubsetCoefficientIso X C (A ∩ B)
      (Set.inter_subset_left.trans Set.subset_union_left))).symm hPAB
  have hsum : P (J.obj (F.obj (subsetCoefficientSheaf ℝ (TopCat.of C) A' ⊞
      subsetCoefficientSheaf ℝ (TopCat.of C) B'))) := by
    have hb := P.ext_of_isTriangulatedClosed₂
      (binaryBiproductTriangle (J.obj (F.obj (subsetCoefficientSheaf ℝ (TopCat.of C) A')))
        (J.obj (F.obj (subsetCoefficientSheaf ℝ (TopCat.of C) B'))))
      (binaryBiproductTriangle_distinguished _ _) hFA hFB
    exact P.prop_of_iso ((F ⋙ J).mapBiprod
      (subsetCoefficientSheaf ℝ (TopCat.of C) A')
      (subsetCoefficientSheaf ℝ (TopCat.of C) B')).symm hb
  exact triangulated_property_of_shortExact P hS hsum hFAB

end

end Submission.Obl.hs304_compact_source_germ_calculus.Poly
