-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/OpenRestriction.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.OpenRestriction
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.FlabbyFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite

noncomputable section

variable {K : Type} [Field K] {X Y : TopCat.{0}} [T2Space X] [T2Space Y]
    (i : X ⟶ Y) (hi : IsOpenEmbedding i)

/-- Actual compact dual presheaves commute with sectionwise open restriction. -/
def compactDualPresheafOpenRestrictionIso (F : Y.Sheaf (ModuleCat.{0} K)) :
    compactDualPresheaf ((hi.sheafPullback (ModuleCat.{0} K)).obj F) ≅
      hi.functor.op ⋙ compactDualPresheaf F :=
  Functor.isoWhiskerRight (NatIso.op (openRestrictionCompactSectionDiagramIso i hi F).symm)
      (Submission.Lib.HS304Transgression.FieldCohomology.vectorDualFunctor K) ≪≫
    Functor.isoWhiskerRight (Functor.opComp hi.functor (compactSectionDiagram F)) _ ≪≫
    Functor.associator hi.functor.op (compactSectionDiagram F).op
      (Submission.Lib.HS304Transgression.FieldCohomology.vectorDualFunctor K)

theorem compactDualPresheafOpenRestrictionIso_naturality
    {F G : Y.Sheaf (ModuleCat.{0} K)} (a : F ⟶ G) :
    compactDualPresheafMap ((hi.sheafPullback (ModuleCat.{0} K)).map a) ≫
        (compactDualPresheafOpenRestrictionIso i hi F).hom =
      (compactDualPresheafOpenRestrictionIso i hi G).hom ≫
        Functor.whiskerLeft hi.functor.op (compactDualPresheafMap a) := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro s
  rfl

variable [LocallyCompactSpace X] [LocallyCompactSpace Y]

/-- The open comparison is an isomorphism of the actual compact-dual sheaves. -/
def compactDualSheafOpenRestrictionIso (F : Y.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] :
    letI := openRestriction_isFlasque i hi F
    compactDualSheaf ((hi.sheafPullback (ModuleCat.{0} K)).obj F) ≅
      (hi.sheafPullback (ModuleCat.{0} K)).obj (compactDualSheaf F) := by
  letI := openRestriction_isFlasque i hi F
  exact ObjectProperty.isoMk _ (compactDualPresheafOpenRestrictionIso i hi F)

/-- The same open comparison for the functor actually used in total derivation. -/
def rawCompactDualOpenRestrictionIso (F : Y.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] :
    rawCompactDualFunctor.obj (op ((hi.sheafPullback (ModuleCat.{0} K)).obj F)) ≅
      (hi.sheafPullback (ModuleCat.{0} K)).obj (rawCompactDualFunctor.obj (op F)) := by
  letI := openRestriction_isFlasque i hi F
  exact rawCompactDualFunctor_flabbyIso _ ≪≫ compactDualSheafOpenRestrictionIso i hi F ≪≫
    (hi.sheafPullback (ModuleCat.{0} K)).mapIso (rawCompactDualFunctor_flabbyIso F).symm

def flasqueOpenRestriction : FlasqueSheaf K Y ⥤ FlasqueSheaf K X :=
  ObjectProperty.lift (flasqueSheaves K X)
    ((flasqueSheaves K Y).ι ⋙ hi.sheafPullback (ModuleCat.{0} K)) (fun F => by
      letI : TopCat.Sheaf.IsFlasque F.obj := F.property
      exact openRestriction_isFlasque i hi F.obj)

def compactDualSheafOpenRestrictionNatIso :
    (flasqueOpenRestriction (K := K) i hi).op ⋙ flasqueCompactDualFunctor ≅
      flasqueCompactDualFunctor ⋙ hi.sheafPullback (ModuleCat.{0} K) :=
  NatIso.ofComponents (fun F => by
    letI : TopCat.Sheaf.IsFlasque F.unop.obj := F.unop.property
    exact compactDualSheafOpenRestrictionIso i hi F.unop.obj) (by
      intro F G a
      letI : TopCat.Sheaf.IsFlasque F.unop.obj := F.unop.property
      letI : TopCat.Sheaf.IsFlasque G.unop.obj := G.unop.property
      apply ObjectProperty.hom_ext
      exact compactDualPresheafOpenRestrictionIso_naturality i hi a.unop.hom)

/-- Naturality of the actual raw compact-dual open comparison on the full
category of flabby sheaves. -/
def rawCompactDualOpenRestrictionNatIso :
    (flasqueOpenRestriction (K := K) i hi).op ⋙
        ((flasqueSheaves K X).ι.op ⋙ rawCompactDualFunctor) ≅
      ((flasqueSheaves K Y).ι.op ⋙ rawCompactDualFunctor) ⋙
        hi.sheafPullback (ModuleCat.{0} K) :=
  Functor.isoWhiskerLeft (flasqueOpenRestriction (K := K) i hi).op rawCompactDualOnFlasqueIso ≪≫
    compactDualSheafOpenRestrictionNatIso i hi ≪≫
    Functor.isoWhiskerRight rawCompactDualOnFlasqueIso.symm (hi.sheafPullback (ModuleCat.{0} K))

local instance rawOpenDualAdditive (Z : TopCat.{0}) [T2Space Z] :
    (rawCompactDualFunctor (K := K) (X := Z)).Additive := rawCompactDualFunctor_additive

local instance rawOpenRestrictionAdditive : (hi.sheafPullback (ModuleCat.{0} K)).Additive where
  map_add := by intros; rfl

local instance flasqueOpenRestrictionAdditive :
    (flasqueOpenRestriction (K := K) i hi).Additive where
  map_add := by
    intro F G a b
    apply ObjectProperty.hom_ext
    rfl

/-- The open comparison on the same actual compact-dual cochain complexes. -/
def rawCompactDualOpenRestrictionComplexIso (L : CochainComplex (FlasqueSheaf K Y) ℤ) :
    (contravariantComplexFunctor (rawCompactDualFunctor (K := K) (X := X))).obj
        (op (((flasqueOpenRestriction (K := K) i hi ⋙ (flasqueSheaves K X).ι).mapHomologicalComplex
          (.up ℤ)).obj L)) ≅
      ((hi.sheafPullback (ModuleCat.{0} K)).mapHomologicalComplex (.up ℤ)).obj
        ((contravariantComplexFunctor (rawCompactDualFunctor (K := K) (X := Y))).obj
          (op (((flasqueSheaves K Y).ι.mapHomologicalComplex (.up ℤ)).obj L))) :=
  (NatIso.mapHomologicalComplex (rawCompactDualOpenRestrictionNatIso (K := K) i hi) (.up ℤ)).app
    ((CochainComplex.opEquivalence (FlasqueSheaf K Y)).functor.obj (op L))

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
