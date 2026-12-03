import Submission.Obl.hs304_compact_source_germ_calculus.Extension
import Submission.Obl.hs304_compact_source_germ_calculus.TestSpaces
import Submission.Lib.HS304SphereWittInputs

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# The germ functor of a geometry is actual derived restriction

For a `Geometry`, the functor `R` of `GermLocalization` (inclusion into the local
category followed by the specified local restriction) agrees, after the full
inclusion into ambient derived sheaves, with the actual derived open restriction
`derivedRestriction` of `Extension.lean`. The comparison uses only the pinned
fields `restrictionUnderlying`, `inclusionUnderlying` and the cochain-level
comparison of `OpenRestriction` (uniqueness of lifts through the localization).
We translate vanishing, factorization and invertibility of germ morphisms.
-/

namespace Submission.Obl.hs304_compact_source_germ_calculus

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt
open scoped ZeroObject
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance bkDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance bkTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance bkLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

local instance bkOpenRestrictionAdditive {X U : TestSpace} (i : C(U.top, X.top))
    (hi : IsOpenEmbedding i) : (openSheafRestriction i hi).Additive :=
  openRestrictionAdditive i hi

variable {jj : ℕ} (T : Geometry jj)

/-- The pinned ambient restriction of a geometry is the actual derived restriction. -/
def ambientRestrictionIso (X N : TestSpace) (k : C(N.top, X.top)) (hk : IsOpenEmbedding k) :
    (T.localTheory.ambientRestriction X N k hk).functor ≅
      derivedRestriction (TopCat.ofHom k) hk := by
  letI : Localization.Lifting DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _)
      ((openSheafRestriction k hk).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q)
      (T.localTheory.ambientRestriction X N k hk).functor :=
    ⟨(T.localTheory.ambientRestriction X N k hk).comparison.symm⟩
  letI : Localization.Lifting DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _)
      ((openSheafRestriction k hk).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q)
      (derivedRestriction (TopCat.ofHom k) hk) :=
    ⟨(Submission.Lib.HS304DerivedSheaves.exactDerivedFactors _).symm⟩
  exact Localization.liftNatIso DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _)
    ((openSheafRestriction k hk).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q)
    ((openSheafRestriction k hk).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) _ _
    (Iso.refl _)

/-- The germ functor used in `GermLocalization`. -/
abbrev germFunctor (X N : TestSpace) (k : C(N.top, X.top)) (hk : IsOpenEmbedding k) :
    TestCategory X.top ⥤ LocalCategory (T.localData N) :=
  (T.inclusionDuality X).functor ⋙ (T.localTheory.restrict X N k hk).functor

def germFunctorIso (X N : TestSpace) (k : C(N.top, X.top)) (hk : IsOpenEmbedding k) :
    germFunctor T X N k hk ⋙ localInclusion (T.localData N) ≅
      testInclusion X.top ⋙ derivedRestriction (TopCat.ofHom k) hk :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (T.inclusionDuality X).functor
      (T.localTheory.restrictionUnderlying X N k hk) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight (T.inclusionUnderlying X) _ ≪≫ Iso.refl _)
      (T.localTheory.ambientRestriction X N k hk).functor ≪≫
    Functor.isoWhiskerLeft (testInclusion X.top) (ambientRestrictionIso T X N k hk)

variable (X N : TestSpace) (k : C(N.top, X.top)) (hk : IsOpenEmbedding k)

theorem germFunctor_map_eq {A B : TestCategory X.top} (f : A ⟶ B) :
    (localInclusion (T.localData N)).map ((germFunctor T X N k hk).map f) =
      (germFunctorIso T X N k hk).hom.app A ≫
        (derivedRestriction (TopCat.ofHom k) hk).map f.hom ≫
          (germFunctorIso T X N k hk).inv.app B := by
  have := (germFunctorIso T X N k hk).hom.naturality f
  rw [← cancel_mono ((germFunctorIso T X N k hk).hom.app B)]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]
  exact this

theorem germFunctor_map_eq_zero_iff {A B : TestCategory X.top} (f : A ⟶ B) :
    (germFunctor T X N k hk).map f = 0 ↔
      (derivedRestriction (TopCat.ofHom k) hk).map f.hom = 0 := by
  constructor
  · intro h
    have h' := germFunctor_map_eq T X N k hk f
    rw [h, Functor.map_zero] at h'
    have := congrArg (fun z => (germFunctorIso T X N k hk).inv.app A ≫ z ≫
      (germFunctorIso T X N k hk).hom.app B) h'
    simpa using this.symm
  · intro h
    apply (localInclusion (T.localData N)).map_injective
    rw [germFunctor_map_eq, h, Functor.map_zero]
    simp

/-- The ambient representative of a germ morphism. -/
def germAmbient {A B : TestCategory X.top}
    (a : (germFunctor T X N k hk).obj A ⟶ (germFunctor T X N k hk).obj B) :
    (derivedRestriction (TopCat.ofHom k) hk).obj A.obj ⟶
      (derivedRestriction (TopCat.ofHom k) hk).obj B.obj :=
  (germFunctorIso T X N k hk).inv.app A ≫ (localInclusion (T.localData N)).map a ≫
    (germFunctorIso T X N k hk).hom.app B

theorem germFunctor_map_eq_comp {A B C : TestCategory X.top} (s : C ⟶ A) (t : C ⟶ B)
    (a : (germFunctor T X N k hk).obj A ⟶ (germFunctor T X N k hk).obj B)
    (h : (derivedRestriction (TopCat.ofHom k) hk).map t.hom =
      (derivedRestriction (TopCat.ofHom k) hk).map s.hom ≫ germAmbient T X N k hk a) :
    (germFunctor T X N k hk).map t = (germFunctor T X N k hk).map s ≫ a := by
  apply (localInclusion (T.localData N)).map_injective
  rw [Functor.map_comp, germFunctor_map_eq, germFunctor_map_eq, h]
  simp [germAmbient]


theorem isIso_restrict_germ_map (V : TestSpace) (l : C(V.top, N.top)) (hl : IsOpenEmbedding l)
    {A A' : TestCategory X.top} (s : A' ⟶ A) (C : Ambient X.top) (g : A.obj ⟶ C)
    (h : C ⟶ A'.obj⟦(1 : ℤ)⟧) (hT : Triangle.mk s.hom g h ∈ distTriang (Ambient X.top))
    (hC : ∀ (v : V.top) (r : ℤ), StalkZero X.top C (k (l v)) r) :
    IsIso ((T.localTheory.restrict N V l hl).functor.map ((germFunctor T X N k hk).map s)) := by
  let Rk := derivedRestriction (TopCat.ofHom k) hk
  let Rl := derivedRestriction (TopCat.ofHom l) hl
  -- iso of the doubly restricted ambient morphism
  have h1 : IsIso (Rl.map (Rk.map s.hom)) := by
    have hT' := Rk.map_distinguished _ hT
    exact (isIso_derivedRestriction_map_iff (TopCat.ofHom l) hl _ hT').2 (fun v r =>
      (stalkZero_derivedRestriction_iff (TopCat.ofHom k) hk C (l v) r).2 (hC v r))
  -- conjugate by the germ isomorphism
  have h2 : IsIso (Rl.map ((localInclusion (T.localData N)).map ((germFunctor T X N k hk).map s))) := by
    rw [germFunctor_map_eq, Functor.map_comp, Functor.map_comp]
    infer_instance
  -- transport along the pinned restriction from N to V
  have h3 : IsIso ((T.localTheory.ambientRestriction N V l hl).functor.map
      ((localInclusion (T.localData N)).map ((germFunctor T X N k hk).map s))) := by
    have := (ambientRestrictionIso T N V l hl).hom.naturality
      ((localInclusion (T.localData N)).map ((germFunctor T X N k hk).map s))
    rw [← isIso_comp_right_iff _ ((ambientRestrictionIso T N V l hl).hom.app _), this]
    infer_instance
  have h4 : IsIso ((localInclusion (T.localData V)).map
      ((T.localTheory.restrict N V l hl).functor.map ((germFunctor T X N k hk).map s))) := by
    have := (T.localTheory.restrictionUnderlying N V l hl).hom.naturality
      ((germFunctor T X N k hk).map s)
    rw [← isIso_comp_right_iff _ ((T.localTheory.restrictionUnderlying N V l hl).hom.app _)]
    erw [this]
    exact IsIso.comp_isIso' inferInstance h3
  exact isIso_of_fully_faithful (localInclusion (T.localData V)) _

end

end Submission.Obl.hs304_compact_source_germ_calculus
