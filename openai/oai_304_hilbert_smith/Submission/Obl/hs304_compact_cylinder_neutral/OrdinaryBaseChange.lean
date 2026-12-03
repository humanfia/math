import Submission.Obl.hs304_compact_cylinder_neutral.FiberLocality
import Submission.Lib.HS304DerivedSheaves.SheafAdjunction
import Mathlib.CategoryTheory.Adjunction.Mates

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves
open Submission.Obl.hs304_open_core_image_duality.AmbientSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K]

/-- The unit of two successive inverse images is invertible on a stalk
whenever the composite of the underlying maps is inducing. -/
theorem compositePullback_unit_stalk_isIso
    {X W Z : TopCat.{0}} (c : X ⟶ W) (u : W ⟶ Z)
    (hcu : Topology.IsInducing (c ≫ u))
    (F : TopCat.Sheaf (ModuleCat.{0} K) Z) (x : X) :
    IsIso ((sheafStalk (K := K) (u (c x))).map
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) u).unit.app F ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} K) u).map
          ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) c).unit.app
            ((TopCat.Sheaf.pullback (ModuleCat.{0} K) u).obj F)))) := by
  let a := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) (c ≫ u)
  let b := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) u).comp
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) c)
  let e := a.leftAdjointUniq b
  have hn := Adjunction.unit_leftAdjointUniq_hom_app a b F
  rw [Adjunction.comp_unit_app] at hn
  rw [← hn, Functor.map_comp]
  have : IsIso ((sheafStalk (K := K) (u (c x))).map (a.unit.app F)) :=
    sheafPullback_unit_stalk_isIso_of_isInducing (c ≫ u) hcu F x
  infer_instance

/-- Direct-image stalk comparison is invertible on a sheaf supported at
one point, for any map out of that point's ambient space. -/
theorem stalkPushforward_const_image_isIso
    {X W Z : TopCat.{0}} (c : X ⟶ W) (w : W) (hc : ∀ x : X, c x = w)
    (u : W ⟶ Z) (F : TopCat.Sheaf (ModuleCat.{0} K) X) :
    IsIso (TopCat.Presheaf.stalkPushforward (ModuleCat.{0} K) u
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) c).obj F).presheaf w) := by
  let q : X ⟶ TopCat.of PUnit := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  let a : TopCat.of PUnit ⟶ W := TopCat.ofHom (ContinuousMap.const _ w)
  have hca : c = q ≫ a := by ext x; exact hc x
  rw [hca]
  let G := (TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).obj F
  have : IsIso (G.presheaf.stalkPushforward (ModuleCat.{0} K) a PUnit.unit) :=
    TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
      (ModuleCat.{0} K) (Topology.IsInducing.of_subsingleton a) G.presheaf PUnit.unit
  have h := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    (ModuleCat.{0} K) (Topology.IsInducing.of_subsingleton (a ≫ u)) G.presheaf PUnit.unit
  rw [TopCat.Presheaf.stalkPushforward.comp] at h
  exact (isIso_comp_right_iff _ _).mp h

variable {W Y W' Y' : TopCat.{0}}

/-- The ordinary base-change map is the mate of the direct-image square. -/
def sheafBaseChangeOfPushIso
    (f : W ⟶ Y) (f' : W' ⟶ Y') (u : W' ⟶ W) (v : Y' ⟶ Y)
    (e : TopCat.Sheaf.pushforward (ModuleCat.{0} K) u ⋙
        TopCat.Sheaf.pushforward (ModuleCat.{0} K) f ≅
      TopCat.Sheaf.pushforward (ModuleCat.{0} K) f' ⋙
        TopCat.Sheaf.pushforward (ModuleCat.{0} K) v) :
    TopCat.Sheaf.pushforward (ModuleCat.{0} K) f ⋙
        TopCat.Sheaf.pullback (ModuleCat.{0} K) v ⟶
      TopCat.Sheaf.pullback (ModuleCat.{0} K) u ⋙
        TopCat.Sheaf.pushforward (ModuleCat.{0} K) f' :=
  ((mateEquiv (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) u)
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) v)).symm
      (TwoSquare.mk _ _ _ _ e.hom)).natTrans

/-- The unit identity fixes the particular base-change morphism. -/
theorem sheafBaseChangeOfPushIso_unit
    (f : W ⟶ Y) (f' : W' ⟶ Y') (u : W' ⟶ W) (v : Y' ⟶ Y)
    (e : TopCat.Sheaf.pushforward (ModuleCat.{0} K) u ⋙
        TopCat.Sheaf.pushforward (ModuleCat.{0} K) f ≅
      TopCat.Sheaf.pushforward (ModuleCat.{0} K) f' ⋙
        TopCat.Sheaf.pushforward (ModuleCat.{0} K) v)
    (F : TopCat.Sheaf (ModuleCat.{0} K) W) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).map
        ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) u).unit.app F) ≫
        e.hom.app ((TopCat.Sheaf.pullback (ModuleCat.{0} K) u).obj F) =
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) v).unit.app
          ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj F) ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} K) v).map
          ((sheafBaseChangeOfPushIso f f' u v e).app F) :=
  unit_mateEquiv_symm
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) u)
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) v)
    (TwoSquare.mk _ _ _ _ e.hom) F

/-- The ordinary base-change mate is invertible for a cartesian proper
square, expressed by its precise fibre conditions. -/
theorem sheafBaseChangeOfPushIso_app_isIso
    [T2Space W] [T2Space W']
    (f : W ⟶ Y) (f' : W' ⟶ Y') (u : W' ⟶ W) (v : Y' ⟶ Y)
    (hf : IsClosedMap f) (hK : ∀ y : Y, IsCompact (f ⁻¹' {y}))
    (hf' : IsClosedMap f') (hK' : ∀ y : Y', IsCompact (f' ⁻¹' {y}))
    (hu : ∀ y : Y', Topology.IsInducing (fiberInclusion f' y ≫ u))
    (hr : ∀ y : Y', Set.range (fiberInclusion f' y ≫ u) = f ⁻¹' {v y})
    (e : TopCat.Sheaf.pushforward (ModuleCat.{0} K) u ⋙
        TopCat.Sheaf.pushforward (ModuleCat.{0} K) f ≅
      TopCat.Sheaf.pushforward (ModuleCat.{0} K) f' ⋙
        TopCat.Sheaf.pushforward (ModuleCat.{0} K) v)
    (F : TopCat.Sheaf (ModuleCat.{0} K) W) :
    IsIso ((sheafBaseChangeOfPushIso f f' u v e).app F) := by
  rw [TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso]
  intro y
  let c := fiberInclusion f' y
  let G := (TopCat.Sheaf.pullback (ModuleCat.{0} K) u).obj F
  let N := (TopCat.Sheaf.pushforward (ModuleCat.{0} K) c).obj
    ((TopCat.Sheaf.pullback (ModuleCat.{0} K) c).obj G)
  let ηc : G ⟶ N :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) c).unit.app G
  let α : F ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} K) u).obj N :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) u).unit.app F ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{0} K) u).map ηc
  let b := (sheafBaseChangeOfPushIso f f' u v e).app F
  let β := (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f').map ηc
  let S := sheafStalk (K := K) (v y)
  let T := sheafStalk (K := K) y
  have hα : ∀ w ∈ f ⁻¹' {v y}, IsIso ((sheafStalk (K := K) w).map α) := by
    intro w hw
    rw [← hr y] at hw
    obtain ⟨x, rfl⟩ := hw
    exact compositePullback_unit_stalk_isIso c u (hu y) F x
  have : IsIso (S.map ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).map α)) :=
    properPushforward_stalk_map_isIso_of_fiber_stalks f hf hK (v y) α hα
  have : IsIso (T.map β) :=
    properPushforward_stalk_map_isIso_of_fiber_stalks f' hf' hK' y ηc (fun w hw =>
      sheafPullback_unit_stalk_isIso_of_isInducing c (fiberInclusion_isInducing f' y) G ⟨w, hw⟩)
  have : IsIso (TopCat.Presheaf.stalkPushforward (ModuleCat.{0} K) v
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f').obj N).presheaf y) :=
    stalkPushforward_const_image_isIso (c ≫ f') y (fun x => x.2) v
      ((TopCat.Sheaf.pullback (ModuleCat.{0} K) c).obj G)
  have heq : (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).map α ≫ e.hom.app N =
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) v).unit.app
          ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj F) ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} K) v).map (b ≫ β) := by
    have hn := e.hom.naturality ηc
    change (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).map
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) u).map ηc) ≫ e.hom.app N =
      e.hom.app G ≫ (TopCat.Sheaf.pushforward (ModuleCat.{0} K) v).map β at hn
    dsimp only [α]
    rw [Functor.map_comp, Category.assoc, hn, ← Category.assoc,
      sheafBaseChangeOfPushIso_unit, Category.assoc, ← Functor.map_comp]
  have hcalc : S.map ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).map α ≫ e.hom.app N) ≫
      TopCat.Presheaf.stalkPushforward (ModuleCat.{0} K) v
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f').obj N).presheaf y =
      sheafPullbackStalkHom v ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj F) y ≫
        (T.map b ≫ T.map β) := by
    rw [heq, S.map_comp, Category.assoc]
    erw [stalkPushforward_naturality (K := K) v (b ≫ β).hom y]
    rw [← Category.assoc]
    change sheafPullbackStalkHom v
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj F) y ≫ T.map (b ≫ β) = _
    rw [T.map_comp]
  have : IsIso (sheafPullbackStalkHom v
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj F) y) :=
    sheafPullbackStalkHom_isIso _ _ _
  have hchain : IsIso (sheafPullbackStalkHom v
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj F) y ≫ (T.map b ≫ T.map β)) := by
    rw [← hcalc, S.map_comp]
    infer_instance
  exact (isIso_comp_right_iff _ _).mp ((isIso_comp_left_iff _ _).mp hchain)

/-- The direct-image square associated to an actual commutative square
of continuous maps. -/
def sheafPushforwardSquareIso
    (f : W ⟶ Y) (f' : W' ⟶ Y') (u : W' ⟶ W) (v : Y' ⟶ Y)
    (h : f' ≫ v = u ≫ f) :
    TopCat.Sheaf.pushforward (ModuleCat.{0} K) u ⋙
        TopCat.Sheaf.pushforward (ModuleCat.{0} K) f ≅
      TopCat.Sheaf.pushforward (ModuleCat.{0} K) f' ⋙
        TopCat.Sheaf.pushforward (ModuleCat.{0} K) v :=
  pushforwardCompIso K u f ≪≫
    eqToIso (congrArg (TopCat.Sheaf.pushforward (ModuleCat.{0} K)) h.symm) ≪≫
    (pushforwardCompIso K f' v).symm

/-- Proper base change for ordinary module sheaves. The isomorphism is
the specific adjunction mate of the actual direct-image square. -/
def properSheafBaseChangeIso
    [T2Space W] [T2Space W']
    (f : W ⟶ Y) (f' : W' ⟶ Y') (u : W' ⟶ W) (v : Y' ⟶ Y)
    (h : f' ≫ v = u ≫ f)
    (hf : IsClosedMap f) (hK : ∀ y : Y, IsCompact (f ⁻¹' {y}))
    (hf' : IsClosedMap f') (hK' : ∀ y : Y', IsCompact (f' ⁻¹' {y}))
    (hu : ∀ y : Y', Topology.IsInducing (fiberInclusion f' y ≫ u))
    (hr : ∀ y : Y', Set.range (fiberInclusion f' y ≫ u) = f ⁻¹' {v y}) :
    TopCat.Sheaf.pushforward (ModuleCat.{0} K) f ⋙
        TopCat.Sheaf.pullback (ModuleCat.{0} K) v ≅
      TopCat.Sheaf.pullback (ModuleCat.{0} K) u ⋙
        TopCat.Sheaf.pushforward (ModuleCat.{0} K) f' := by
  let t := sheafBaseChangeOfPushIso (K := K) f f' u v
    (sheafPushforwardSquareIso (K := K) f f' u v h)
  have (F : TopCat.Sheaf (ModuleCat.{0} K) W) : IsIso (t.app F) :=
    sheafBaseChangeOfPushIso_app_isIso f f' u v hf hK hf' hK' hu hr
      (sheafPushforwardSquareIso f f' u v h) F
  have : IsIso t := NatIso.isIso_of_isIso_app t
  exact asIso t

end
end Submission.Obl.hs304_compact_cylinder_neutral
