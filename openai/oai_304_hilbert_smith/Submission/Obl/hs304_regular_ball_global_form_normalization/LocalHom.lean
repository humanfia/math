import Submission.Obl.hs304_regular_ball_global_form_normalization.LocalExt
import Submission.Obl.hs304_regular_ball_global_form_normalization.RestrictionDerived
import Submission.Lib.HS304CharacterGeometry.Basic

/-! Local Hom vanishing in the supplied actual local sheaf categories. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_semialgebraic_regular_thick_closure

noncomputable section

local instance localHomDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance localHomDerivedSite (Y : Type) [TopologicalSpace Y] :
    HasDerivedCategory (CategoryTheory.Sheaf (Opens.grothendieckTopology Y)
      (ModuleCat.{0} ℝ)) := derivedChoice (TopCat.of Y)
local instance localHomAdditive {X : TopCat.{0}} (N : Opens X) :
    (coefficientRestriction ℝ N).Additive where
  map_add := by intros; rfl
local instance localHomExact {X : TopCat.{0}} (N : Opens X) :
    (coefficientRestriction ℝ N).PreservesHomology :=
  openRestriction_exact ℝ (openInclusion N) (openInclusion_isOpenEmbedding N)
local instance localHomLimits {X : TopCat.{0}} (N : Opens X) :
    PreservesFiniteLimits (coefficientRestriction ℝ N) :=
  Functor.preservesFiniteLimits_of_preservesHomology _
local instance localHomColimits {X : TopCat.{0}} (N : Opens X) :
    PreservesFiniteColimits (coefficientRestriction ℝ N) :=
  Functor.preservesFiniteColimits_of_preservesHomology _
local instance localHomTri {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- Morphisms between actual ambient objects isomorphic to finite constants
in distinct degrees vanish locally under exact unbounded restriction. -/
theorem ambient_pure_hom_unbounded_vanish_on_subopens {X : TopCat.{0}}
    (A B : Ambient X) (V W : FGModuleCat.{0} ℝ) (r s : ℤ) (hrs : r ≠ s)
    (eA : A ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X) r).obj (constSheaf V.obj))
    (eB : B ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X) s).obj (constSheaf W.obj))
    (f : A ⟶ B) (x : X) :
    ∃ (N : Opens X), x ∈ N ∧ ∀ (Q : Opens X), Q ≤ N →
      (derivedCoefficientRestriction Q).map (DerivedCategory.Plus.ι.map f) = 0 := by
  obtain ⟨N, hxN, hN⟩ := derived_constant_hom_vanish_on_subopens V W r s hrs
    (DerivedCategory.Plus.ι.map (eA.inv ≫ f ≫ eB.hom)) x
  refine ⟨N, hxN, ?_⟩
  intro Q hQN
  let G := derivedCoefficientRestriction Q
  apply (cancel_epi (G.map (DerivedCategory.Plus.ι.map eA.inv))).mp
  apply (cancel_mono (G.map (DerivedCategory.Plus.ι.map eB.hom))).mp
  simpa only [Functor.map_comp, Category.assoc, comp_zero, zero_comp] using hN Q hQN

/-- Single-neighbourhood vanishing for actual ambient pure objects. -/
theorem ambient_pure_hom_unbounded_vanish_near {X : TopCat.{0}}
    (A B : Ambient X) (V W : FGModuleCat.{0} ℝ) (r s : ℤ) (hrs : r ≠ s)
    (eA : A ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X) r).obj (constSheaf V.obj))
    (eB : B ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X) s).obj (constSheaf W.obj))
    (f : A ⟶ B) (x : X) :
    ∃ (N : Opens X), x ∈ N ∧
      (derivedCoefficientRestriction N).map (DerivedCategory.Plus.ι.map f) = 0 := by
  obtain ⟨N, hxN, hN⟩ := ambient_pure_hom_unbounded_vanish_on_subopens A B V W r s hrs eA eB f x
  exact ⟨N, hxN, hN N le_rfl⟩

/-- The same local vanishing for the actual local-category restriction from
`LocalTheory`; its prescribed comparison on all complexes supplies the bridge. -/
theorem local_pure_hom_vanish_on_subopens {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X}
    (M : LocalTheory j L) (X : TestSpace)
    (A B : LocalCategory (L X)) (V W : FGModuleCat.{0} ℝ) (r s : ℤ) (hrs : r ≠ s)
    (eA : A.obj ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) r).obj
      (constSheaf V.obj))
    (eB : B.obj ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) s).obj
      (constSheaf W.obj))
    (f : A ⟶ B) (x : X.top) :
    ∃ (N : Opens X.top), x ∈ N ∧ ∀ (Q : Opens X.top), Q ≤ N →
      (M.restrict X (openSpace X Q)
        (show C((openSpace X Q).top, X.top) from ⟨Subtype.val, continuous_subtype_val⟩)
        (openInclusion_isOpenEmbedding Q)).functor.map f = 0 := by
  obtain ⟨N, hxN, hN⟩ := ambient_pure_hom_unbounded_vanish_on_subopens A.obj B.obj V W r s hrs
    eA eB ((localInclusion (L X)).map f) x
  refine ⟨N, hxN, ?_⟩
  intro Q hQN
  let i : C((openSpace X Q).top, X.top) := ⟨Subtype.val, continuous_subtype_val⟩
  let hi : Topology.IsOpenEmbedding i := openInclusion_isOpenEmbedding Q
  let R := M.ambientRestriction X (openSpace X Q) i hi
  have hR : R.functor.map ((localInclusion (L X)).map f) = 0 :=
    restriction_map_eq_zero_of_unbounded (coefficientRestriction ℝ Q) R.functor R.comparison
      ((localInclusion (L X)).map f) (hN Q hQN)
  apply (localInclusion (L (openSpace X Q))).map_injective
  rw [Functor.map_zero]
  let a := M.restrictionUnderlying X (openSpace X Q) i hi
  apply (cancel_mono (a.hom.app B)).mp
  rw [zero_comp, ← Functor.comp_map, a.hom.naturality]
  change a.hom.app A ≫ R.functor.map ((localInclusion (L X)).map f) = 0
  rw [hR, comp_zero]

/-- Single-neighbourhood vanishing in the actual local categories. -/
theorem local_pure_hom_vanish_near {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X}
    (M : LocalTheory j L) (X : TestSpace)
    (A B : LocalCategory (L X)) (V W : FGModuleCat.{0} ℝ) (r s : ℤ) (hrs : r ≠ s)
    (eA : A.obj ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) r).obj
      (constSheaf V.obj))
    (eB : B.obj ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) s).obj
      (constSheaf W.obj))
    (f : A ⟶ B) (x : X.top) :
    ∃ (N : Opens X.top), x ∈ N ∧
      (M.restrict X (openSpace X N)
        (show C((openSpace X N).top, X.top) from ⟨Subtype.val, continuous_subtype_val⟩)
        (openInclusion_isOpenEmbedding N)).functor.map f = 0 := by
  obtain ⟨N, hxN, hN⟩ := local_pure_hom_vanish_on_subopens M X A B V W r s hrs eA eB f x
  exact ⟨N, hxN, hN N le_rfl⟩

/-- Finitely many predicates that hold on all sufficiently small opens hold
on all subopens of one common neighbourhood. -/
theorem finite_common_open_near {X : TopCat.{0}} {ι : Type} [Fintype ι]
    (x : X) (P : ι → Opens X → Prop)
    (h : ∀ i, ∃ (N : Opens X), x ∈ N ∧ ∀ (Q : Opens X), Q ≤ N → P i Q) :
    ∃ (N : Opens X), x ∈ N ∧ ∀ (Q : Opens X), Q ≤ N → ∀ i, P i Q := by
  classical
  choose N hxN hN using h
  let V := Finset.univ.inf N
  have hVN (i : ι) : V ≤ N i := Finset.inf_le (Finset.mem_univ i)
  have hxV : x ∈ V := by
    change x ∈ ((Finset.univ.inf N : Opens X) : Set X)
    rw [Opens.coe_finset_inf]
    simpa using hxN
  exact ⟨V, hxV, fun Q hQV i => hN i Q (hQV.trans (hVN i))⟩

/-- A finite family of actual morphisms between distinct finite pure degrees
vanishes under actual local restriction on every sufficiently small open set. -/
theorem finite_local_pure_homs_vanish_on_subopens
    {ι : Type} [Fintype ι] {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X}
    (M : LocalTheory j L) (X : TestSpace)
    (A B : ι → LocalCategory (L X)) (V W : ι → FGModuleCat.{0} ℝ)
    (r s : ι → ℤ) (hrs : ∀ i, r i ≠ s i)
    (eA : ∀ i, (A i).obj ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) (r i)).obj
      (constSheaf (V i).obj))
    (eB : ∀ i, (B i).obj ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) (s i)).obj
      (constSheaf (W i).obj))
    (f : ∀ i, A i ⟶ B i) (x : X.top) :
    ∃ (N : Opens X.top), x ∈ N ∧ ∀ (Q : Opens X.top), Q ≤ N → ∀ i,
      (M.restrict X (openSpace X Q)
        (show C((openSpace X Q).top, X.top) from ⟨Subtype.val, continuous_subtype_val⟩)
        (openInclusion_isOpenEmbedding Q)).functor.map (f i) = 0 := by
  apply finite_common_open_near x
  intro i
  exact local_pure_hom_vanish_on_subopens M X (A i) (B i) (V i) (W i) (r i) (s i)
    (hrs i) (eA i) (eB i) (f i) x

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
