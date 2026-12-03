-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/Acyclic.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.ClosedSupport
import Submission.Lib.HS304SheafCharacters

/-!
# Vanishing of higher cohomology for compact-extending sheaves

On a compact Hausdorff space, derived global sections of a sheaf with lib's
compact-section-extension property are its global sections in degree zero.
In particular a point, and the empty set, have no higher cohomology.
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters

noncomputable section

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

local instance dimDerivedChoice' (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

local instance pushAdditive' {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive := ⟨rfl⟩

variable {X : TopCat.{0}}

theorem hasCompactSectionExtension_of_isZero {F : RealSheaf X} (hF : IsZero F) :
    HasCompactSectionExtension F := by
  intro U s C _ hCU
  have hz : ∀ W : Opens X, ∀ a b : F.obj.obj (op W), a = b := by
    intro W a b
    have : IsZero (F.obj.obj (op W)) :=
      ((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op W)).map_isZero hF)
    exact (ModuleCat.isZero_iff_subsingleton.1 this).elim a b
  exact ⟨0, U, le_rfl, hCU, hz _ _ _⟩

/-- Derived global sections of a compact-extending sheaf on a compact Hausdorff space
are its global sections in degree zero. -/
def rΓIsoOfCompactExtension [CompactSpace X] [T2Space X] (F : RealSheaf X)
    (hF : HasCompactSectionExtension F) :
    (RΓ X).obj F ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf pt) 0).obj
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (toPt X)).obj F) := by
  have hcl : IsClosedMap (toPt X) := (toPt X).hom.continuous.isClosedMap
  have hfib : ∀ y : pt, IsCompact ((toPt X) ⁻¹' {y}) := fun _ => isCompact_univ.of_isClosed_subset
    (isClosed_singleton.preimage (toPt X).hom.continuous) (Set.subset_univ _)
  have hterm : ∀ n : ℤ, HasCompactSectionExtension ((singlePlusObject X F).obj.X n) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      exact hasCompactSectionExtension_of_iso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 F).symm hF
    · exact hasCompactSectionExtension_of_isZero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 F n hn)
  have hiso := closed_compact_rightDerivedFunctorPlusUnit_isIso (K := ℝ) (toPt X) hcl hfib
    (singlePlusObject X F) hterm
  exact (derivedPush (toPt X)).mapIso (singlePlusComparison X F).symm ≪≫
    (asIso ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (toPt X)).rightDerivedFunctorPlusUnit.app
      (singlePlusObject X F))).symm ≪≫
    DerivedCategory.Plus.Q.mapIso (mapSingleComparison (toPt X) F) ≪≫
    singlePlusComparison pt _


theorem isZero_homology_single {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (G : C) (q : ℤ) (hq : q ≠ 0) :
    IsZero ((DerivedCategory.Plus.homologyFunctor C q).obj
      ((DerivedCategory.Plus.singleFunctor C 0).obj G)) := by
  rcases lt_or_gt_of_ne hq with h | h
  · exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 q h
  · exact DerivedCategory.Plus.isZero_homology_of_isLE _ 0 q h

/-- Compact-extending sheaves on a compact Hausdorff space have no higher cohomology. -/
theorem isZero_H_of_compactExtension [CompactSpace X] [T2Space X] (F : RealSheaf X)
    (hF : HasCompactSectionExtension F) (q : ℤ) (hq : q ≠ 0) : IsZero ((H q X).obj F) := by
  have : IsZero ((DerivedCategory.Plus.homologyFunctor (RealSheaf pt) q).obj ((RΓ X).obj F)) :=
    (isZero_homology_single _ q hq).of_iso
      ((DerivedCategory.Plus.homologyFunctor (RealSheaf pt) q).mapIso
        (rΓIsoOfCompactExtension F hF))
  exact ptStalk.map_isZero this

/-- The sheaf of a point is compact-extending. -/
theorem hasCompactSectionExtension_L_singleton (x : X) : HasCompactSectionExtension (L {x}) := by
  classical
  intro U s C _ hCU
  by_cases hx : x ∈ U
  · let w₀ : Pre {x} U := ⟨⟨x, rfl⟩, hx⟩
    refine ⟨ofLC (LocallyConstant.const _ (lc s w₀)), U, le_rfl, hCU, ?_⟩
    apply lc_injective
    ext w
    have hw : w = w₀ := by
      apply Subtype.ext; apply Subtype.ext; exact w.1.2
    subst hw
    rfl
  · refine ⟨0, U, le_rfl, hCU, ?_⟩
    apply lc_injective
    ext w
    exact absurd (show x ∈ U from w.1.2 ▸ w.2) hx

theorem isZero_H_singleton [CompactSpace X] [T2Space X] (x : X) (q : ℤ) (hq : q ≠ 0) :
    IsZero ((H q X).obj (L {x})) :=
  isZero_H_of_compactExtension _ (hasCompactSectionExtension_L_singleton x) q hq

theorem isZero_L_empty : IsZero (L (∅ : Set X)) := by
  rw [IsZero.iff_id_eq_zero]
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply lc_injective
  ext w
  exact absurd w.1.2 (Set.notMem_empty _)

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
