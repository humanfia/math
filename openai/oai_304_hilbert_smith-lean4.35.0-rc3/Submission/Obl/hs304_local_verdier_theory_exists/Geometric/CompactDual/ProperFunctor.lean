-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/ProperFunctor.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.FlabbyFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

variable {K : Type} [Field K] {X Y : TopCat.{0}} [T2Space X] [T2Space Y]
    (q : X ⟶ Y) (hq : IsProperMap q)

theorem compactDualPresheafProperIso_naturality
    {F G : X.Sheaf (ModuleCat.{0} K)} (a : F ⟶ G) :
    compactDualPresheafMap ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).map a) ≫
        (compactDualPresheafProperIso F q hq).hom =
      (compactDualPresheafProperIso G q hq).hom ≫
        Functor.whiskerLeft (Opens.map q).op (compactDualPresheafMap a) := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro s
  rfl

variable [LocallyCompactSpace X] [LocallyCompactSpace Y]

def flasquePushforward : FlasqueSheaf K X ⥤ FlasqueSheaf K Y :=
  ObjectProperty.lift (flasqueSheaves K Y)
    ((flasqueSheaves K X).ι ⋙ TopCat.Sheaf.pushforward (ModuleCat.{0} K) q) (fun F => by
      letI : TopCat.Sheaf.IsFlasque F.obj := F.property
      exact TopCat.Presheaf.IsFlasque.pushforward_isFlasque F.obj.obj q)

def compactDualSheafProperNatIso :
    (flasquePushforward (K := K) q).op ⋙ flasqueCompactDualFunctor ≅
      flasqueCompactDualFunctor ⋙ TopCat.Sheaf.pushforward (ModuleCat.{0} K) q :=
  NatIso.ofComponents (fun F => by
    letI : TopCat.Sheaf.IsFlasque F.unop.obj := F.unop.property
    exact compactDualSheafProperIso F.unop.obj q hq) (by
      intro F G a
      letI : TopCat.Sheaf.IsFlasque F.unop.obj := F.unop.property
      letI : TopCat.Sheaf.IsFlasque G.unop.obj := G.unop.property
      apply ObjectProperty.hom_ext
      exact compactDualPresheafProperIso_naturality q hq a.unop.hom)

/-- The proper comparison for the actual sheafification-based functor, natural
on every flabby coefficient sheaf. -/
def rawCompactDualProperNatIso :
    (flasquePushforward (K := K) q).op ⋙
        ((flasqueSheaves K Y).ι.op ⋙ rawCompactDualFunctor) ≅
      ((flasqueSheaves K X).ι.op ⋙ rawCompactDualFunctor) ⋙
        TopCat.Sheaf.pushforward (ModuleCat.{0} K) q :=
  Functor.isoWhiskerLeft (flasquePushforward (K := K) q).op rawCompactDualOnFlasqueIso ≪≫
    compactDualSheafProperNatIso q hq ≪≫
    Functor.isoWhiskerRight rawCompactDualOnFlasqueIso.symm
      (TopCat.Sheaf.pushforward (ModuleCat.{0} K) q)

local instance rawProperDualAdditive (Z : TopCat.{0}) [T2Space Z] :
    (rawCompactDualFunctor (K := K) (X := Z)).Additive := rawCompactDualFunctor_additive

local instance flasqueProperPushforwardAdditive : (flasquePushforward (K := K) q).Additive where
  map_add := by
    intro F G a b
    apply ObjectProperty.hom_ext
    rfl

local instance rawProperPushAdditive :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).Additive where
  map_add := by intros; rfl

/-- Proper duality commutes already on the actual opposite-degree complexes of
flabby sheaves, through the same ordinary comparison. -/
def rawCompactDualProperComplexIso (L : CochainComplex (FlasqueSheaf K X) ℤ) :
    (contravariantComplexFunctor (rawCompactDualFunctor (K := K) (X := Y))).obj
        (op (((flasquePushforward (K := K) q ⋙ (flasqueSheaves K Y).ι).mapHomologicalComplex
          (.up ℤ)).obj L)) ≅
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).mapHomologicalComplex (.up ℤ)).obj
        ((contravariantComplexFunctor (rawCompactDualFunctor (K := K) (X := X))).obj
          (op (((flasqueSheaves K X).ι.mapHomologicalComplex (.up ℤ)).obj L))) :=
  (NatIso.mapHomologicalComplex (rawCompactDualProperNatIso (K := K) q hq) (.up ℤ)).app
    ((CochainComplex.opEquivalence (FlasqueSheaf K X)).functor.obj (op L))

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
