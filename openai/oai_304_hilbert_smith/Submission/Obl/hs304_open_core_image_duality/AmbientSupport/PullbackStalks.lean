-- Adapted from this LOT tree, obligation o169, session x0622, commit 0da4e964171f6b588d2d6abfda488f2485bcc19b;
-- Original source: Submission/Obl/hs304_compact_support_image_duality/AmbientSupport/PullbackStalks.lean. Earlier source credits are retained below.
-- Adapted from this LOT tree, obligation o004, session x0100, commit a4ecfb7d85c4c44649e83bb53e994b929b651e9f;
-- Submission/Lib/HS304ProperSheaves/PullbackStalks.lean. The unadmitted ProperSheaves candidate is copied pending accepted imports.
-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.SheafCharacters
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.CategoryTheory.Adjunction.Unique

/-! Stalk comparison for the actual inverse-image adjunction. -/

namespace Submission.Obl.hs304_open_core_image_duality.AmbientSupport

open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters

open scoped Submission.Obl.hs304_open_core_image_duality.AmbientSupport

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {X Y : TopCat.{0}}

/-- The concrete sheafified inverse-image adjunction unit factors through
the presheaf inverse-image unit and the sheafification unit. -/
theorem constructedPullback_unit_hom (f : X ⟶ Y)
    (F : TopCat.Sheaf (ModuleCat.{0} K) Y) :
    ((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
      (Opens.map f) (ModuleCat.{0} K) (Opens.grothendieckTopology Y)
        (Opens.grothendieckTopology X)).unit.app F).hom =
      ((TopCat.Presheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) f).unit.app F.obj) ≫
        (TopCat.Presheaf.pushforward (ModuleCat.{0} K) f).map
          (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
            ((TopCat.Presheaf.pullback (ModuleCat.{0} K) f).obj F.obj)) := by
  rfl

/-- The ordinary stalk comparison for direct image is natural in the presheaf. -/
theorem stalkPushforward_naturality (f : X ⟶ Y)
    {P Q : TopCat.Presheaf (ModuleCat.{0} K) X} (a : P ⟶ Q) (x : X) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) (f x)).map
        ((TopCat.Presheaf.pushforward (ModuleCat.{0} K) f).map a) ≫
      Q.stalkPushforward (ModuleCat.{0} K) f x =
    P.stalkPushforward (ModuleCat.{0} K) f x ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) x).map a := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hU
  simp

/-- The actual inverse-image unit followed by the ordinary direct-image
stalk comparison. -/
def sheafPullbackStalkHom (f : X ⟶ Y)
    (F : TopCat.Sheaf (ModuleCat.{0} K) Y) (x : X) :
    (sheafStalk (K := K) (f x)).obj F ⟶
      (sheafStalk (K := K) x).obj ((TopCat.Sheaf.pullback (ModuleCat.{0} K) f).obj F) :=
  (sheafStalk (K := K) (f x)).map
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) f).unit.app F) ≫
    TopCat.Presheaf.stalkPushforward (ModuleCat.{0} K) f
      ((TopCat.Sheaf.pullback (ModuleCat.{0} K) f).obj F).obj x

/-- Every sheaf inverse-image stalk is the source stalk, through the
canonical comparison defined by the actual adjunction. -/
theorem sheafPullbackStalkHom_isIso (f : X ⟶ Y)
    (F : TopCat.Sheaf (ModuleCat.{0} K) Y) (x : X) :
    IsIso (sheafPullbackStalkHom f F x) := by
  let P := (TopCat.Presheaf.pullback (ModuleCat.{0} K) f).obj F.obj
  let S := TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) x
  let T := TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) (f x)
  let e := (TopCat.Sheaf.pullbackIso (ModuleCat.{0} K) f).app F
  let η := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) f).unit.app F
  let η' := (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (Opens.map f) (ModuleCat.{0} K) (Opens.grothendieckTopology Y)
      (Opens.grothendieckTopology X)).unit.app F
  have hη : η.hom ≫ (TopCat.Presheaf.pushforward (ModuleCat.{0} K) f).map e.hom.hom =
      η'.hom := by
    exact congrArg (fun a => a.hom) (Adjunction.unit_leftAdjointUniq_hom_app
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) f)
      (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
        (Opens.map f) (ModuleCat.{0} K) (Opens.grothendieckTopology Y)
          (Opens.grothendieckTopology X)) F)
  have hcomp : sheafPullbackStalkHom f F x ≫ S.map e.hom.hom =
      (TopCat.Presheaf.stalkPullbackIso (ModuleCat.{0} K) f F.obj x).hom ≫
        S.map (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P) := by
    change (T.map η.hom ≫ TopCat.Presheaf.stalkPushforward (ModuleCat.{0} K) f
      ((TopCat.Sheaf.pullback (ModuleCat.{0} K) f).obj F).obj x) ≫ S.map e.hom.hom = _
    rw [Category.assoc, ← stalkPushforward_naturality (K := K), ← Category.assoc,
      ← T.map_comp, hη, constructedPullback_unit_hom, T.map_comp, Category.assoc]
    change T.map ((TopCat.Presheaf.pullbackPushforwardAdjunction
      (ModuleCat.{0} K) f).unit.app F.obj) ≫
        (T.map ((TopCat.Presheaf.pushforward (ModuleCat.{0} K) f).map
          (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P)) ≫
            TopCat.Presheaf.stalkPushforward (ModuleCat.{0} K) f
              (CategoryTheory.sheafify (Opens.grothendieckTopology X) P) x) = _
    rw [stalkPushforward_naturality (K := K) f
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P) x]
    rfl
  have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{0} K) P
  have : IsIso (sheafPullbackStalkHom f F x ≫ S.map e.hom.hom) := by
    rw [hcomp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (S.map e.hom.hom)

/-- Along an inducing map, the inverse-image unit itself is an
isomorphism on every stalk at a point of the image. -/
theorem sheafPullback_unit_stalk_isIso_of_isInducing
    (f : X ⟶ Y) (hf : IsInducing f)
    (F : TopCat.Sheaf (ModuleCat.{0} K) Y) (x : X) :
    IsIso ((sheafStalk (K := K) (f x)).map
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) f).unit.app F)) := by
  have := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    (ModuleCat.{0} K) hf
    ((TopCat.Sheaf.pullback (ModuleCat.{0} K) f).obj F).obj x
  have : IsIso ((sheafStalk (K := K) (f x)).map
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) f).unit.app F) ≫
    TopCat.Presheaf.stalkPushforward (ModuleCat.{0} K) f
      ((TopCat.Sheaf.pullback (ModuleCat.{0} K) f).obj F).obj x) :=
    sheafPullbackStalkHom_isIso f F x
  exact IsIso.of_isIso_comp_right _
    (TopCat.Presheaf.stalkPushforward (ModuleCat.{0} K) f
      ((TopCat.Sheaf.pullback (ModuleCat.{0} K) f).obj F).obj x)

end

end Submission.Obl.hs304_open_core_image_duality.AmbientSupport
