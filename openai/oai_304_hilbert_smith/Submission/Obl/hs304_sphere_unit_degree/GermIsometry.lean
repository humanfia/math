-- Reused from this LOT tree, o176, session x0641, commit f7086f16;
-- original source credits are retained below.
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_sphere_unit_degree.GeometryStalks
import Submission.Obl.hs304_sphere_unit_degree.FormPullback
import Submission.Obl.hs304_open_support_localization_kernel.Support

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# Isometric germs give isometric forms in every localization at the open support

Let `U ⊆ X` be open, with `X` compact, and let `N` be an open neighbourhood of the closed
complement of `U`. Assume `GermLocalization T`. If the local restrictions to `N` of two
actual forms `A`, `B` on `X` are isometric, then their images under any duality-preserving
functor inverting the open-support morphisms are isometric.

The roof `A ← C₀ → B` of the germ statement represents the isometry; its second leg is an
open-support morphism because it is invertible after restriction to a neighbourhood of the
complement (stalks of its cone vanish there). The pairings agree after restriction, so their
difference is killed by an open-support denominator.
-/

namespace Submission.Obl.hs304_sphere_unit_degree

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open FormPullback
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance germIsometryDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance germIsometryTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance germIsometryLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated :=
  L.triangulated

variable {j : ℕ} (T : Geometry j)

/-- A test morphism which becomes invertible after restriction to a neighbourhood of the
closed complement of `U` is an open-support morphism. -/
theorem trW_of_restrict_isIso (X U : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) [CompactSpace X.top]
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (V : TestSpace) (l : C(V.top, N.top)) (hl : Topology.IsOpenEmbedding l)
    (hcov : (Set.range i)ᶜ ⊆ Set.range (k.comp l))
    {Y Z : TestCategory X.top} (t : Y ⟶ Z)
    (ht : IsIso ((T.localTheory.restrict N V l hl).functor.map
      ((T.localTheory.restrict X N k hk).functor.map ((T.inclusionDuality X).functor.map t)))) :
    (openSupport X U i).trW t := by
  obtain ⟨W, g, h, hTr⟩ := distinguished_cocone_triangle t
  refine ⟨W, g, h, hTr, ?_⟩
  let I := T.inclusionDuality X
  let R₁ := T.localTheory.restrict X N k hk
  let R₂ := T.localTheory.restrict N V l hl
  have h₁ := (letI := I.commShift; I.distinguished) _ hTr
  have h₂ := (letI := R₁.commShift; R₁.distinguished) _ h₁
  have h₃ := (letI := R₂.commShift; R₂.distinguished) _ h₂
  have hZ : IsZero (R₂.functor.obj (R₁.functor.obj (I.functor.obj W))) :=
    Triangle.isZero₃_of_isIso₁ _ h₃ ht
  have hamb : IsZero ((T.localTheory.ambientRestriction N V l hl).functor.obj
      ((T.localTheory.ambientRestriction X N k hk).functor.obj W.obj)) := by
    refine IsZero.of_iso ((localInclusion (T.localData V)).map_isZero hZ) ?_
    exact ((T.localTheory.restrictionUnderlying N V l hl).app _ ≪≫
      (T.localTheory.ambientRestriction N V l hl).functor.mapIso
        ((T.localTheory.restrictionUnderlying X N k hk).app _ ≪≫
          (T.localTheory.ambientRestriction X N k hk).functor.mapIso
            ((localInclusion (T.localData X)).mapIso ((T.inclusionUnderlying X).app W)))).symm
  have hKsub : (Set.range (k.comp l))ᶜ ⊆ Set.range i := Set.compl_subset_comm.mp hcov
  have hKc : IsCompact (Set.range (k.comp l))ᶜ :=
    (hk.comp hl).isOpen_range.isClosed_compl.isCompact
  refine ⟨i ⁻¹' (Set.range (k.comp l))ᶜ, hi.isInducing.isCompact_preimage' hKc hKsub, ?_⟩
  intro x hx r
  have hxr : x ∈ Set.range (k.comp l) := by
    by_contra hn
    obtain ⟨u, rfl⟩ := hKsub hn
    exact hx ⟨u, hn, rfl⟩
  obtain ⟨v, rfl⟩ := hxr
  have hv := stalkZero_of_isZero hamb v r
  have hN := (geometryRestriction_stalkZero_iff T N V l hl _ v r).1 hv
  exact (geometryRestriction_stalkZero_iff T X N k hk _ (l v) r).1 hN

/-- An actual common roof for isometric germs. Both legs have compact
open-support cones, and their pulled-back pairings agree exactly in the
source category. No localization functor is needed to obtain this roof. -/
theorem germ_form_roof (hG : GermLocalization T)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    [CompactSpace X.top]
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (hcov : (Set.range i)ᶜ ⊆ Set.range k)
    (A B : (T.duality X).Form)
    (a : ((T.localTheory.restrict X N k hk).toDualityFunctor.mapForm
        ((T.inclusionDuality X).toDualityFunctor.mapForm A)).Isometry
      ((T.localTheory.restrict X N k hk).toDualityFunctor.mapForm
        ((T.inclusionDuality X).toDualityFunctor.mapForm B))) :
    ∃ (C₁ : TestCategory X.top) (s₁ : C₁ ⟶ A.obj) (t₁ : C₁ ⟶ B.obj),
      (openSupport X U i).trW s₁ ∧ (openSupport X U i).trW t₁ ∧
      pb B t₁ = pb A s₁ := by
  have hGX := hG X U i hi N k hk hcov
  obtain ⟨V, l, hl, hcov₂, C₀, s, t, hs, hsiso, hts⟩ := hGX.1 A.obj B.obj a.iso.hom
  have hkl : Topology.IsOpenEmbedding (k.comp l) := hk.comp hl
  -- the second leg of the roof is an open-support morphism
  have htiso : IsIso ((T.localTheory.restrict N V l hl).functor.map
      ((T.localTheory.restrict X N k hk).functor.map ((T.inclusionDuality X).functor.map t))) := by
    have h1 := IsIso.comp_isIso' hsiso
      (inferInstance : IsIso ((T.localTheory.restrict N V l hl).functor.map a.iso.hom))
    have hts'' : (T.localTheory.restrict N V l hl).functor.map
        ((T.localTheory.restrict X N k hk).functor.map ((T.inclusionDuality X).functor.map t)) =
        (T.localTheory.restrict N V l hl).functor.map
          (((T.inclusionDuality X).functor ⋙ (T.localTheory.restrict X N k hk).functor).map s) ≫
        (T.localTheory.restrict N V l hl).functor.map a.iso.hom := hts
    rw [hts'']
    exact h1
  have ht : (openSupport X U i).trW t :=
    trW_of_restrict_isIso T X U i hi N k hk V l hl hcov₂ t htiso
  -- the two pulled-back pairings agree after restriction to `V`
  obtain ⟨ε⟩ := T.localTheory.restrictionComposition X N V k l hk hl hkl
  have h₁ := pb_map_isometry (T.localTheory.restrict N V l hl).toDualityFunctor a _ _ hts
  have h₂ := map_pb_eq_of (T.localTheory.restrict N V l hl).toDualityFunctor _ _ _ _ h₁
  have h₃ := comp_map_pb_eq (T.localTheory.restrict X N k hk).toDualityFunctor
    (T.localTheory.restrict N V l hl).toDualityFunctor _ _ _ _ h₂
  have h₄ := pb_map_eq_of ((T.localTheory.restrict X N k hk).toDualityFunctor.comp
    (T.localTheory.restrict N V l hl).toDualityFunctor) _ _ _ _ h₃
  have h₅ := pb_eq_of_compatible ε _ _ _ _ h₄
  have h₆ := map_pb_eq_of (T.localTheory.restrict X V (k.comp l) hkl).toDualityFunctor _ _ _ _ h₅
  have hkey := comp_map_pb_eq (T.inclusionDuality X).toDualityFunctor
    (T.localTheory.restrict X V (k.comp l) hkl).toDualityFunctor _ _ _ _ h₆
  -- the difference of the pairings is killed by an open-support denominator
  have hGV := hG X U i hi V (k.comp l) hkl hcov₂
  have hadd₁ := (T.inclusionDuality X).additive
  have hadd₂ := (T.localTheory.restrict X V (k.comp l) hkl).additive
  have hzero : ((T.inclusionDuality X).functor ⋙
      (T.localTheory.restrict X V (k.comp l) hkl).functor).map (pb B t - pb A s) = 0 := by
    rw [Functor.map_sub, sub_eq_zero]
    exact hkey
  obtain ⟨C₁, s', hs', hs'z⟩ := hGV.2 C₀ ((T.duality X).obj C₀) (pb B t - pb A s) hzero
  letI : (openSupport X U i).IsTriangulated :=
    Submission.Obl.hs304_open_support_localization_kernel.openSupport_triangulated X U i hi
  refine ⟨C₁, s' ≫ s, s' ≫ t,
    (openSupport X U i).trW.comp_mem _ _ hs' hs,
    (openSupport X U i).trW.comp_mem _ _ hs' ht, ?_⟩
  rw [Preadditive.comp_sub, sub_eq_zero] at hs'z
  rw [pb_comp, pb_comp]
  simpa only [Category.assoc] using
    congrArg (fun z => z ≫ (T.duality X).map s') hs'z

/-- **Germ isometry.** Under `GermLocalization T`, isometric local restrictions to a
neighbourhood of the closed complement of `U` give isometric images under every
duality-preserving functor which inverts the open-support morphisms. -/
theorem germ_isometry (hG : GermLocalization T)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    [CompactSpace X.top]
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (hcov : (Set.range i)ᶜ ⊆ Set.range k)
    {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] {D : Duality C}
    (F : DualityFunctor (T.duality X) D)
    (hF : (openSupport X U i).trW.IsInvertedBy F.functor)
    (A B : (T.duality X).Form)
    (a : ((T.localTheory.restrict X N k hk).toDualityFunctor.mapForm
        ((T.inclusionDuality X).toDualityFunctor.mapForm A)).Isometry
      ((T.localTheory.restrict X N k hk).toDualityFunctor.mapForm
        ((T.inclusionDuality X).toDualityFunctor.mapForm B))) :
    Nonempty ((F.mapForm A).Isometry (F.mapForm B)) := by
  obtain ⟨C₀, s, t, hs, ht, hpair⟩ := germ_form_roof T hG X U i hi N k hk hcov A B a
  have hFs : IsIso (F.functor.map s) := hF _ hs
  have hFt : IsIso (F.functor.map t) := hF _ ht
  have hpbF : pb (F.mapForm B) (F.functor.map t) = pb (F.mapForm A) (F.functor.map s) := by
    rw [← map_pb, ← map_pb, hpair]
  let es : F.functor.obj C₀ ≅ F.functor.obj A.obj := asIso (F.functor.map s)
  let et : F.functor.obj C₀ ≅ F.functor.obj B.obj := asIso (F.functor.map t)
  exact ⟨isometryOfPb (F.mapForm A) (F.mapForm B) es et hpbF⟩

end

end Submission.Obl.hs304_sphere_unit_degree
