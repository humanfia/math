-- Adapted from this LOT tree, obligation o169, session x0622, commit 0da4e964171f6b588d2d6abfda488f2485bcc19b;
-- Original source: Submission/Obl/hs304_compact_support_image_duality/AmbientSupport/PointStalks.lean. Earlier source credits are retained below.
-- Adapted from this LOT tree, obligation o004, session x0100, commit a4ecfb7d85c4c44649e83bb53e994b929b651e9f;
-- Submission/Lib/HS304ProperSheaves/PointStalks.lean. The unadmitted ProperSheaves candidate is copied pending accepted imports.
-- Adapted from: here:o004
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.PullbackStalks
import Submission.Lib.HS304SheafCharacters.CompactSectionsCoproduct

/-! Actual inverse image at a point and the ordinary stalk functor. -/

namespace Submission.Obl.hs304_open_core_image_duality.AmbientSupport

open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters

open scoped Submission.Obl.hs304_open_core_image_duality.AmbientSupport

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {X Y Z : TopCat.{0}}

/-- On a one-point space every neighborhood is the whole space, so the
global germ map is an isomorphism, even before imposing the sheaf condition. -/
def subsingletonGlobalSectionsStalkIso [Subsingleton Z]
    (P : TopCat.Presheaf (ModuleCat.{0} K) Z) (z : Z) :
    P.obj (op ⊤) ≅ P.stalk z where
  hom := P.germ ⊤ z trivial
  inv := colimit.desc ((OpenNhds.inclusion z).op ⋙ P) {
    pt := P.obj (op ⊤)
    ι := {
      app U := P.map (homOfLE (show (⊤ : Opens Z) ≤ U.unop.1 from by
        intro x _
        have hx : x = z := Subsingleton.elim _ _
        simpa only [hx] using U.unop.2)).op
      naturality := by
        intro U V i
        change P.map (homOfLE _).op ≫ P.map (homOfLE _).op = _ ≫ 𝟙 _
        rw [Category.comp_id, ← P.map_comp]
        rfl } }
  hom_inv_id := by
    change colimit.ι ((OpenNhds.inclusion z).op ⋙ P) (op ⟨⊤, trivial⟩) ≫
      colimit.desc _ _ = _
    rw [colimit.ι_desc]
    change P.map (𝟙 (op (⊤ : Opens Z))) = 𝟙 _
    exact P.map_id _
  inv_hom_id := by
    apply TopCat.Presheaf.stalk_hom_ext
    intro U hzU
    dsimp only [TopCat.Presheaf.germ]
    rw [← Category.assoc, colimit.ι_desc, Category.comp_id]
    exact P.germ_res (homOfLE (show (⊤ : Opens Z) ≤ U from by
      intro x _
      have hx : x = z := Subsingleton.elim _ _
      simpa only [hx] using hzU)) z trivial

/-- Global sections and stalks on a one-point space agree naturally. -/
def subsingletonGlobalSectionsStalkNatIso [Subsingleton Z] (z : Z) :
    moduleSheafGlobalSections (K := K) Z ≅ sheafStalk (K := K) z :=
  NatIso.ofComponents (fun F => subsingletonGlobalSectionsStalkIso F.obj z)
    (fun a => (TopCat.Presheaf.stalkFunctor_map_germ ⊤ z trivial a.hom).symm)

/-- The canonical inverse-image stalk comparison is natural in the sheaf. -/
theorem sheafPullbackStalkHom_naturality (f : X ⟶ Y) (x : X)
    {F G : TopCat.Sheaf (ModuleCat.{0} K) Y} (a : F ⟶ G) :
    (sheafStalk (K := K) (f x)).map a ≫ sheafPullbackStalkHom f G x =
      sheafPullbackStalkHom f F x ≫
        (sheafStalk (K := K) x).map ((TopCat.Sheaf.pullback (ModuleCat.{0} K) f).map a) := by
  let T := TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) (f x)
  let η := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) f).unit
  let b := (TopCat.Sheaf.pullback (ModuleCat.{0} K) f).map a
  have hη := congrArg (fun a => a.hom) (η.naturality a)
  change a.hom ≫ (η.app G).hom = (η.app F).hom ≫
    (TopCat.Presheaf.pushforward (ModuleCat.{0} K) f).map b.hom at hη
  change T.map a.hom ≫ (T.map (η.app G).hom ≫
      TopCat.Presheaf.stalkPushforward (ModuleCat.{0} K) f
        ((TopCat.Sheaf.pullback (ModuleCat.{0} K) f).obj G).obj x) = _
  rw [← Category.assoc, ← T.map_comp, hη, T.map_comp, Category.assoc]
  rw [stalkPushforward_naturality (K := K)]
  rfl

/-- The ordinary stalk comparison is an actual natural isomorphism. -/
def sheafPullbackStalkNatIso (f : X ⟶ Y) (x : X) :
    sheafStalk (K := K) (f x) ≅
      TopCat.Sheaf.pullback (ModuleCat.{0} K) f ⋙ sheafStalk (K := K) x := by
  let e (F : TopCat.Sheaf (ModuleCat.{0} K) Y) :
      (sheafStalk (K := K) (f x)).obj F ≅
        (sheafStalk (K := K) x).obj ((TopCat.Sheaf.pullback (ModuleCat.{0} K) f).obj F) := by
    have := sheafPullbackStalkHom_isIso f F x
    exact asIso (sheafPullbackStalkHom f F x)
  exact NatIso.ofComponents e (fun a => sheafPullbackStalkHom_naturality f x a)

/-- The continuous map selecting a point. -/
def pointMap (y : Y) : TopCat.of PUnit ⟶ Y :=
  TopCat.ofHom (ContinuousMap.const _ y)

/-- The actual inverse image to a point, followed by point global sections,
is the ordinary stalk functor. -/
def pointPullbackGlobalSectionsIso (y : Y) :
    sheafStalk (K := K) y ≅
      TopCat.Sheaf.pullback (ModuleCat.{0} K) (pointMap y) ⋙
        moduleSheafGlobalSections (K := K) (TopCat.of PUnit) :=
  sheafPullbackStalkNatIso (pointMap y) PUnit.unit ≪≫
    Functor.isoWhiskerLeft _ (subsingletonGlobalSectionsStalkNatIso
      (K := K) (Z := TopCat.of PUnit.{1}) PUnit.unit).symm

/-- Global sections on a one-point space preserve colimits because they
are naturally the stalk functor. -/
theorem subsingletonGlobalSections_preservesColimits [Subsingleton Z] (z : Z) :
    PreservesColimitsOfSize.{0, 0} (moduleSheafGlobalSections (K := K) Z) :=
  preservesColimits_of_natIso (subsingletonGlobalSectionsStalkNatIso (K := K) z).symm

/-- Global sections on a one-point space are left exact. -/
theorem subsingletonGlobalSections_preservesFiniteLimits [Subsingleton Z] (z : Z) :
    PreservesFiniteLimits (moduleSheafGlobalSections (K := K) Z) :=
  preservesFiniteLimits_of_natIso (subsingletonGlobalSectionsStalkNatIso (K := K) z).symm

end

end Submission.Obl.hs304_open_core_image_duality.AmbientSupport
