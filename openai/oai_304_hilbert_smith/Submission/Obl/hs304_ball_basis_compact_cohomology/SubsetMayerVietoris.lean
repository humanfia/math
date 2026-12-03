import Submission.Obl.hs304_ball_basis_compact_cohomology.TriangleComparison
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.SubsetUnionTriangle
import Submission.Obl.hs304_verdier_core_stability.ClosedSheaves

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology.Cylinder

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_germ_calculus.Poly

noncomputable section

local instance subsetMvDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance subsetMvPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) f).Additive where
  map_add := by intros; rfl

/-- The restriction-and-difference sequence for two closed supports in a fixed ambient space. -/
def subsetUnionComplex (X : TopCat.{0}) (A B : Set X) : ShortComplex (RealSheaf X) where
  X₁ := subsetCoefficientSheaf ℝ X (A ∪ B)
  X₂ := subsetCoefficientSheaf ℝ X A ⊞ subsetCoefficientSheaf ℝ X B
  X₃ := subsetCoefficientSheaf ℝ X (A ∩ B)
  f := biprod.lift
    (subsetCoefficientRestriction ℝ X (A ∪ B) A Set.subset_union_left)
    (subsetCoefficientRestriction ℝ X (A ∪ B) B Set.subset_union_right)
  g := biprod.fst ≫ subsetCoefficientRestriction ℝ X A (A ∩ B) Set.inter_subset_left -
    biprod.snd ≫ subsetCoefficientRestriction ℝ X B (A ∩ B) Set.inter_subset_right
  zero := by
    simp only [Preadditive.comp_sub, ← Category.assoc, biprod.lift_fst, biprod.lift_snd,
      subsetCoefficientRestriction_comp, sub_self]

/-- The ordinary closed-cover sequence remains short exact after its exact closed direct image. -/
theorem subsetUnionComplex_shortExact (X : TopCat.{0}) (A B : Set X)
    (hA : IsClosed A) (hB : IsClosed B) : (subsetUnionComplex X A B).ShortExact := by
  let C := A ∪ B
  let F := TopCat.Sheaf.pushforward (ModuleCat ℝ) (TopCat.closedIncl (hA.union hB))
  haveI : F.PreservesHomology :=
    Submission.Obl.hs304_verdier_core_stability.closedPush_exact (hA.union hB)
  haveI : PreservesFiniteColimits F := F.preservesFiniteColimits_of_preservesHomology
  letI : PreservesBinaryBiproducts F :=
    preservesBinaryBiproducts_of_preservesBinaryProducts F
  let A' : Set C := Subtype.val ⁻¹' A
  let B' : Set C := Subtype.val ⁻¹' B
  let S := closedCoverSheafComplex ℝ (TopCat.of C) A' B'
  have hS : (S.map F).ShortExact :=
    (closedCoverSheafComplex_shortExact ℝ (TopCat.of C) A' B'
      (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val)
      (by ext x; exact iff_true_intro x.property)).map_of_exact F
  let eA := nestedSubsetCoefficientIso X C A Set.subset_union_left
  let eB := nestedSubsetCoefficientIso X C B Set.subset_union_right
  let eAB := nestedSubsetCoefficientIso X C (A ∩ B)
    (Set.inter_subset_left.trans Set.subset_union_left)
  let e₂ : (S.map F).X₂ ≅ (subsetUnionComplex X A B).X₂ :=
    F.mapBiprod _ _ ≪≫ biprod.mapIso eA eB
  apply ShortComplex.shortExact_of_iso (S₁ := S.map F) (S₂ := subsetUnionComplex X A B)
    (ShortComplex.isoMk (Iso.refl _) e₂ eAB ?_ ?_) hS
  · apply biprod.hom_ext
    · dsimp only [e₂, Iso.trans_hom, biprod.mapIso_hom]
      simp only [Iso.refl_hom, Category.id_comp, Category.assoc, biprod.map_fst,
        Functor.mapBiprod_hom, biprod.lift_fst_assoc]
      dsimp only [subsetUnionComplex, ShortComplex.map_f]
      rw [biprod.lift_fst, ← F.map_comp_assoc]
      dsimp only [S, closedCoverSheafComplex]
      rw [biprod.lift_fst]
      change subsetCoefficientRestriction ℝ X C A _ =
        F.map (ambientCoefficientRestriction ℝ (TopCat.of C) A') ≫ eA.hom
      apply CategoryTheory.Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      ext s
      rfl
    · dsimp only [e₂, Iso.trans_hom, biprod.mapIso_hom]
      simp only [Iso.refl_hom, Category.id_comp, Category.assoc, biprod.map_snd,
        Functor.mapBiprod_hom, biprod.lift_snd_assoc]
      dsimp only [subsetUnionComplex, ShortComplex.map_f]
      rw [biprod.lift_snd, ← F.map_comp_assoc]
      dsimp only [S, closedCoverSheafComplex]
      rw [biprod.lift_snd]
      change subsetCoefficientRestriction ℝ X C B _ =
        F.map (ambientCoefficientRestriction ℝ (TopCat.of C) B') ≫ eB.hom
      apply CategoryTheory.Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      ext s
      rfl
  · apply (cancel_epi e₂.inv).1
    simp only [Iso.inv_hom_id_assoc]
    apply biprod.hom_ext'
    · dsimp only [e₂, Iso.trans_inv, biprod.mapIso_inv]
      simp only [Category.assoc, biprod.inl_map_assoc, Functor.mapBiprod_inv,
        biprod.inl_desc_assoc]
      dsimp only [ShortComplex.map_g]
      rw [← F.map_comp_assoc]
      simp only [S, closedCoverSheafComplex, subsetUnionComplex, Preadditive.comp_sub,
        biprod.inl_fst_assoc, biprod.inl_snd_assoc, zero_comp, sub_zero]
      apply CategoryTheory.Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      ext s
      rfl
    · dsimp only [e₂, Iso.trans_inv, biprod.mapIso_inv]
      simp only [Category.assoc, biprod.inr_map_assoc, Functor.mapBiprod_inv,
        biprod.inr_desc_assoc]
      dsimp only [ShortComplex.map_g]
      rw [← F.map_comp_assoc]
      simp only [S, closedCoverSheafComplex, subsetUnionComplex, Preadditive.comp_sub,
        biprod.inr_fst_assoc, biprod.inr_snd_assoc, zero_comp, zero_sub,
        Functor.map_neg, Preadditive.comp_neg, Preadditive.neg_comp, neg_inj]
      apply CategoryTheory.Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      ext s
      rfl

/-- Restriction of the two closed supports induces a canonical map of the cover sequences. -/
def subsetUnionComplexMap (X : TopCat.{0}) {A B A' B' : Set X}
    (hA : A' ⊆ A) (hB : B' ⊆ B) :
    subsetUnionComplex X A B ⟶ subsetUnionComplex X A' B' where
  τ₁ := subsetCoefficientRestriction ℝ X (A ∪ B) (A' ∪ B') (Set.union_subset_union hA hB)
  τ₂ := biprod.map (subsetCoefficientRestriction ℝ X A A' hA)
    (subsetCoefficientRestriction ℝ X B B' hB)
  τ₃ := subsetCoefficientRestriction ℝ X (A ∩ B) (A' ∩ B') (Set.inter_subset_inter hA hB)
  comm₁₂ := by
    apply biprod.hom_ext
    · simp only [subsetUnionComplex, Category.assoc, biprod.map_fst, biprod.lift_fst,
        biprod.lift_fst_assoc, subsetCoefficientRestriction_comp]
    · simp only [subsetUnionComplex, Category.assoc, biprod.map_snd, biprod.lift_snd,
        biprod.lift_snd_assoc, subsetCoefficientRestriction_comp]
  comm₂₃ := by
    apply biprod.hom_ext'
    · simp only [subsetUnionComplex, Category.assoc, Preadditive.comp_sub,
        Preadditive.sub_comp, biprod.inl_map_assoc, biprod.inl_fst_assoc,
        biprod.inl_snd_assoc, zero_comp, comp_zero, sub_zero,
        subsetCoefficientRestriction_comp]
    · simp only [subsetUnionComplex, Category.assoc, Preadditive.comp_sub,
        Preadditive.sub_comp, biprod.inr_map_assoc, biprod.inr_fst_assoc,
        biprod.inr_snd_assoc, zero_comp, comp_zero, zero_sub,
        subsetCoefficientRestriction_comp]

/-- An additive functor maps a diagonal biproduct map to an isomorphism
when it maps both entries to isomorphisms. -/
theorem mappedBiprod_isIso
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (H : C ⥤ D) [H.Additive] {A B A' B' : C} (a : A ⟶ A') (b : B ⟶ B')
    (ha : IsIso (H.map a)) (hb : IsIso (H.map b)) :
    IsIso (H.map (biprod.map a b)) := by
  letI : PreservesBinaryBiproducts H :=
    preservesBinaryBiproducts_of_preservesBiproducts H
  letI : IsIso (H.map a) := ha
  letI : IsIso (H.map b) := hb
  letI : IsIso (biprod.map (H.map a) (H.map b)) :=
    (biprod.mapIso (asIso (H.map a)) (asIso (H.map b))).isIso_hom
  have hn : H.map (biprod.map a b) ≫ (H.mapBiprod A' B').hom =
      (H.mapBiprod A B).hom ≫ biprod.map (H.map a) (H.map b) := by
    apply biprod.hom_ext
    · simp only [Category.assoc, Functor.mapBiprod_hom, biprod.map_fst,
        biprod.lift_fst, biprod.lift_fst_assoc, ← H.map_comp, biprod.map_fst]
    · simp only [Category.assoc, Functor.mapBiprod_hom, biprod.map_snd,
        biprod.lift_snd, biprod.lift_snd_assoc, ← H.map_comp, biprod.map_snd]
  haveI : IsIso (H.map (biprod.map a b) ≫ (H.mapBiprod A' B').hom) := by
    rw [hn]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (H.mapBiprod A' B').hom

/-- Mayer-Vietoris detects isomorphisms of the actual derived restrictions
between two pairs of nested closed supports. -/
theorem derivedRestriction_union_isIso
    {X Y : TopCat.{0}} (p : X ⟶ Y) {A B A' B' : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hA' : IsClosed A') (hB' : IsClosed B')
    (hAA : A' ⊆ A) (hBB : B' ⊆ B)
    (ha : IsIso ((derivedPush p).map
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map
        (subsetCoefficientRestriction ℝ X A A' hAA))))
    (hb : IsIso ((derivedPush p).map
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map
        (subsetCoefficientRestriction ℝ X B B' hBB))))
    (hab : IsIso ((derivedPush p).map
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map
        (subsetCoefficientRestriction ℝ X (A ∩ B) (A' ∩ B')
          (Set.inter_subset_inter hAA hBB))))) :
    IsIso ((derivedPush p).map
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map
        (subsetCoefficientRestriction ℝ X (A ∪ B) (A' ∪ B')
          (Set.union_subset_union hAA hBB)))) := by
  let F := derivedPush p
  letI : F.Additive := by dsimp [F, derivedPush]; infer_instance
  letI : F.CommShift ℤ := by dsimp [F, derivedPush]; infer_instance
  letI : F.IsTriangulated := by dsimp [F, derivedPush]; infer_instance
  apply Submission.Obl.hs304_ball_basis_compact_cohomology.isIso_first_of_shortExact_comparison F
    (subsetUnionComplex_shortExact X A B hA hB)
    (subsetUnionComplex_shortExact X A' B' hA' hB') (subsetUnionComplexMap X hAA hBB)
  · exact mappedBiprod_isIso
      (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0 ⋙ F) _ _ ha hb
  · exact hab

end
end Submission.Obl.hs304_ball_basis_compact_cohomology.Cylinder
