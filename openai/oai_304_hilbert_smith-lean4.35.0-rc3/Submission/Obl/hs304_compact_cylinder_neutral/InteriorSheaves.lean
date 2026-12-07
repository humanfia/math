import Submission.Obl.hs304_ball_dual_constant_envelope.ExtensionByZero
import Submission.Obl.hs304_semialgebraic_sphere_duality.StalkTools
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.PointStalks
import Submission.Obl.hs304_compact_source_germ_calculus.Extension
import Submission.Lib.HS304TestTopology.OpenSquareBaseChange
import Submission.Obl.hs304_verdier_core_stability.ClosedSheaves
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304SheafCharacters.ConstantSheafComparison
import Mathlib.CategoryTheory.Adjunction.Unique
import Submission.Lib.HS304CoefficientSheaf.Basic
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
namespace Submission.Obl.hs304_compact_cylinder_neutral
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_ball_dual_constant_envelope
noncomputable section

/-- The same constant pullback comparison in the concrete coefficient model. -/
def locallyConstantPullbackIso {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) f).obj
        (Submission.Lib.HS304CoefficientSheaf.locallyConstantModuleSheaf ℝ ℝ Y) ≅
      Submission.Lib.HS304CoefficientSheaf.locallyConstantModuleSheaf ℝ ℝ X :=
  (TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) f).mapIso
      (Submission.Lib.HS304SheafCharacters.constantSheafLocallyConstantIso ℝ Y).symm ≪≫
    Submission.Obl.hs304_verdier_core_stability.constantPullbackIso f ≪≫
    Submission.Lib.HS304SheafCharacters.constantSheafLocallyConstantIso ℝ X

/-- Two actual sheaves identified with constants on the same open and zero
elsewhere have the same relative-constant normal form. -/
def interiorSheafIso {X : TopCat.{0}} {I : Opens X} {H G : RealSheaf X}
    (D : InteriorIdentification X I H) (E : InteriorIdentification X I G) : H ≅ G := by
  letI := D.shortExact.mono_f
  letI := E.shortExact.mono_f
  exact D.shortExact.exact.fIsKernel.conePointUniqueUpToIso E.shortExact.exact.fIsKernel

/-- The actual extension morphism is invertible on every open inside its
identified constant region. -/
theorem interiorExtend_app_isIso {X : TopCat.{0}} {I : Opens X} {H : RealSheaf X}
    (D : InteriorIdentification X I H) (W : Opens X) (hW : W ≤ I) :
    IsIso (D.extend.hom.app (op W)) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨D.extend_injective W, fun g => ?_⟩
  exact D.exists_extend_eq g (fun x hx => False.elim (hx (hW x.property)))

/-- The actual extension morphism is invertible on interior stalks. -/
theorem interiorExtend_stalk_isIso {X : TopCat.{0}} {I : Opens X} {H : RealSheaf X}
    (D : InteriorIdentification X I H) (x : X) (hx : x ∈ I) :
    IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).map D.extend.hom) :=
  Submission.Obl.hs304_semialgebraic_sphere_duality.stalk_map_isIso_of_local
    D.extend.hom x I hx (interiorExtend_app_isIso D)

/-- A map to the locally constant sheaf which is invertible on the open,
with zero source stalks off it, supplies an actual interior identification. -/
def interiorIdentificationOfMorphism {X : TopCat.{0}} (I : Opens X)
    {H : RealSheaf X} (φ : H ⟶ LC X)
    (hI : ∀ x : X, x ∈ I →
      IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).map φ.hom))
    (hB : ∀ x : X, x ∉ I → IsZero (sheafStalk X H x)) :
    InteriorIdentification X I H where
  iso := by
    let τ := Functor.whiskerLeft (Over.forget I).op φ.hom
    haveI : ∀ A, IsIso (τ.app A) := by
      intro A
      let W : Opens X := A.unop.left
      have hW : W ≤ I := A.unop.hom.le
      haveI : ∀ x : W,
          IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x.val).map φ.hom) :=
        fun x => hI x.val (hW x.property)
      exact TopCat.Presheaf.app_isIso_of_stalkFunctor_map_iso φ W
    haveI : IsIso τ := (NatTrans.isIso_iff_isIso_app τ).mpr inferInstance
    exact asIso τ
  boundary := hB

/-- Ordinary inverse image carries relative constants to relative constants
on the preimage open. This uses the actual inverse-image stalk comparison. -/
def pullbackInteriorIdentification {X Y : TopCat.{0}} (f : X ⟶ Y)
    {I : Opens Y} {H : RealSheaf Y} (D : InteriorIdentification Y I H) :
    InteriorIdentification X ((Opens.map f).obj I)
      ((TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) f).obj H) := by
  let F := TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) f
  let φ : F.obj H ⟶ LC X := F.map D.extend ≫ (locallyConstantPullbackIso f).hom
  apply interiorIdentificationOfMorphism ((Opens.map f).obj I) φ
  · intro x hx
    let e := Submission.Obl.hs304_open_core_image_duality.AmbientSupport.sheafPullbackStalkNatIso
      (K := ℝ) f x
    haveI : IsIso ((Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) (f x)).map
        D.extend) := interiorExtend_stalk_isIso D (f x) hx
    haveI : IsIso ((Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) x).map
        (F.map D.extend)) := (NatIso.isIso_map_iff e D.extend).mp inferInstance
    change IsIso ((Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) x).map φ)
    dsimp only [φ]
    rw [Functor.map_comp]
    infer_instance
  · intro x hx
    exact (D.boundary (f x) hx).of_iso
      ((Submission.Obl.hs304_open_core_image_duality.AmbientSupport.sheafPullbackStalkNatIso
        (K := ℝ) f x).app H).symm


/-- The ordinary extension/restriction counit is a stalk isomorphism at
every point of the open image. -/
theorem openExtensionCounit_stalk_isIso {X U : TopCat.{0}} (j : U ⟶ X)
    (hj : Topology.IsOpenEmbedding j) (H : RealSheaf X) (u : U) :
    IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) (j u)).map
      ((Submission.Lib.HS304TestTopology.openExtensionRestrictionAdjunction ℝ j hj).counit.app H).hom) := by
  let a := Submission.Lib.HS304TestTopology.openExtensionRestrictionAdjunction ℝ j hj
  let G := hj.sheafPullback (ModuleCat.{0} ℝ)
  let F := TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) j
  haveI : IsIso a.unit :=
    Submission.Obl.hs304_compact_source_germ_calculus.extensionSh_unit_isIso j hj
  haveI : IsIso (G.map (a.counit.app H)) := by
    haveI : IsIso (a.unit.app (G.obj H) ≫ G.map (a.counit.app H)) := by
      rw [a.right_triangle_components H]
      exact IsIso.id _
    exact IsIso.of_isIso_comp_left (a.unit.app (G.obj H)) _
  haveI : IsIso (F.map (a.counit.app H)) :=
    (NatIso.isIso_map_iff
      (Submission.Lib.HS304TestTopology.openRestrictionPullbackIso ℝ j hj)
      (a.counit.app H)).mp inferInstance
  let e := Submission.Obl.hs304_open_core_image_duality.AmbientSupport.sheafPullbackStalkNatIso
    (K := ℝ) j u
  apply (NatIso.isIso_map_iff e (a.counit.app H)).mpr
  change IsIso ((Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) u).map
    (F.map (a.counit.app H)))
  infer_instance

/-- Applying j!j* to a relative constant sheaf intersects its constant region
with the open image of j. The morphism to constants is the actual counit
followed by the given interior extension morphism. -/
def openRelativeInteriorIdentification {X U : TopCat.{0}} (j : U ⟶ X)
    (hj : Topology.IsOpenEmbedding j) {I : Opens X} {H : RealSheaf X}
    (D : InteriorIdentification X I H) :
    InteriorIdentification X (I ⊓ ⟨Set.range j, hj.isOpen_range⟩)
      ((Submission.Lib.HS304TestTopology.openExtensionByZero ℝ j hj).obj
        ((hj.sheafPullback (ModuleCat.{0} ℝ)).obj H)) := by
  let a := Submission.Lib.HS304TestTopology.openExtensionRestrictionAdjunction ℝ j hj
  let φ := a.counit.app H ≫ D.extend
  apply interiorIdentificationOfMorphism (I ⊓ ⟨Set.range j, hj.isOpen_range⟩) φ
  · intro x hx
    obtain ⟨u, rfl⟩ := hx.2
    haveI : IsIso ((Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) (j u)).map
        (a.counit.app H)) := openExtensionCounit_stalk_isIso j hj H u
    haveI : IsIso ((Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) (j u)).map
        D.extend) := interiorExtend_stalk_isIso D (j u) hx.1
    change IsIso ((Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) (j u)).map φ)
    dsimp only [φ]
    rw [Functor.map_comp]
    infer_instance
  · intro x hx
    by_cases hxj : x ∈ Set.range j
    · have hxI : x ∉ I := fun hi => hx ⟨hi, hxj⟩
      obtain ⟨u, rfl⟩ := hxj
      haveI := openExtensionCounit_stalk_isIso j hj H u
      exact (D.boundary (j u) hxI).of_iso
        (asIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) (j u)).map
          (a.counit.app H).hom))
    · exact Submission.Obl.hs304_compact_source_germ_calculus.extensionSh_stalk_isZero
        j hj _ x hxj

end
end Submission.Obl.hs304_compact_cylinder_neutral
