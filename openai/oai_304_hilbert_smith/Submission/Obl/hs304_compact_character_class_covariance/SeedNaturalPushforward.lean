-- Adapted from o215/x1007, commit72a5091 (leaf commitcf83c626), Submission/Obl/hs304_canonical_orbit_spectral_forms/NaturalPushforward.lean.
import Submission.Lib.HS304SheafCharacters.ConstantSheafComparison
import Submission.Lib.HS304SheafCharacters.SheafCharacters
import Mathlib.Topology.Sheaves.Skyscraper
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
Natural comparisons for ordinary sheaf direct image on the constant coefficient
line. Point-skyscraper naturality determines a source-local scalar; when the
source is preconnected, this makes conjugation independent of the natural
comparison. These statements concern ordinary sheaves, not total derived
functors or the native spectral pairing.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

variable {K : Type} [Field K] {X Y : TopCat.{0}}

local instance seedNaturalPushforward1 (P : Prop) : Decidable P := Classical.propDecidable P

/-- Evaluation of locally constant sections at the supported point. -/
def locallyConstantToSkyscraper (x : X) :
    locallyConstantModuleSheaf K X ⟶ skyscraperSheaf x (ModuleCat.of K K) := by
  classical
  refine ObjectProperty.homMk { app := fun U => ?_, naturality := ?_ }
  · exact if h : x ∈ U.unop then
      ModuleCat.ofHom (LocallyConstant.evalₗ K ⟨x, h⟩) ≫ eqToHom (ite_eq_left h).symm
    else 0
  · intro U V i
    by_cases hV : x ∈ V.unop
    · have hU : x ∈ U.unop := i.unop.le hV
      dsimp only [skyscraperSheaf]
      simp only [dite_eq_left hU, skyscraperPresheaf_map,
        dite_eq_left hV, Category.assoc, eqToHom_trans]
      rfl
    · exact (isTerminalSkyscraperSheafObjObjOfNotMem
        (A := ModuleCat.of K K) hV).hom_ext _ _

def skyscraperEvaluation (x : X) (U : Opens X) (h : x ∈ U) :
    (skyscraperSheaf x (ModuleCat.of K K)).obj.obj (op U) ≅ ModuleCat.of K K :=
  eqToIso (ite_eq_left h)

theorem locallyConstantToSkyscraper_evaluation (x : X) (U : Opens X) (h : x ∈ U) :
    (locallyConstantToSkyscraper (K := K) x).hom.app (op U) ≫
      (skyscraperEvaluation x U h).hom =
    ModuleCat.ofHom (LocallyConstant.evalₗ K ⟨x, h⟩) := by
  simp only [locallyConstantToSkyscraper, ObjectProperty.homMk, skyscraperEvaluation,
    dite_eq_left h, eqToIso.hom, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]

theorem skyscraperEvaluation_restriction (x : X) {U V : Opens X} (i : V ⟶ U)
    (hV : x ∈ V) :
    (skyscraperSheaf x (ModuleCat.of K K)).obj.map i.op ≫
      (skyscraperEvaluation x V hV).hom =
    (skyscraperEvaluation x U (i.le hV)).hom := by
  simp only [skyscraperSheaf, skyscraperPresheaf_map,
    dite_eq_left hV, skyscraperEvaluation, eqToIso.hom, eqToHom_trans]

/-- Only naturality with evaluation into point skyscrapers is needed for
scalar rigidity. This also applies to comparisons defined on a full source
subcategory containing these objects and morphisms. -/
structure PointNaturalEnd (f : X ⟶ Y) where
  line : End ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj
    (locallyConstantModuleSheaf K X))
  point (x : X) : End ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj
    (skyscraperSheaf x (ModuleCat.of K K)))
  naturality (x : X) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).map (locallyConstantToSkyscraper x) ≫
      point x = line ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).map (locallyConstantToSkyscraper x)

def PointNaturalEnd.ofNatEnd (f : X ⟶ Y)
    (θ : TopCat.Sheaf.pushforward (ModuleCat.{0} K) f ⟶
      TopCat.Sheaf.pushforward (ModuleCat.{0} K) f) : PointNaturalEnd (K := K) f where
  line := θ.app (locallyConstantModuleSheaf K X)
  point x := θ.app (skyscraperSheaf x (ModuleCat.of K K))
  naturality x := θ.naturality (locallyConstantToSkyscraper x)

def pushforwardPointAction (f : X ⟶ Y)
    (P : PointNaturalEnd (K := K) f)
    (x : X) (U : Opens Y) (h : f x ∈ U) : ModuleCat.of K K ⟶ ModuleCat.of K K :=
  (skyscraperEvaluation x ((Opens.map f).obj U) h).inv ≫
    (P.point x).hom.app (op U) ≫
    (skyscraperEvaluation x ((Opens.map f).obj U) h).hom

theorem pushforwardPointAction_evaluation (f : X ⟶ Y)
    (P : PointNaturalEnd (K := K) f)
    (x : X) (U : Opens Y) (h : f x ∈ U) :
    P.line.hom.app (op U) ≫
        ModuleCat.ofHom (LocallyConstant.evalₗ K ⟨x, h⟩) =
      ModuleCat.ofHom (LocallyConstant.evalₗ K ⟨x, h⟩) ≫
        pushforwardPointAction f P x U h := by
  let e := skyscraperEvaluation (K := K) x ((Opens.map f).obj U) h
  have H := congrArg (fun a => a.hom.app (op U) ≫ e.hom)
    (P.naturality x)
  change (locallyConstantToSkyscraper (K := K) x).hom.app
      (op ((Opens.map f).obj U)) ≫ _ ≫ e.hom =
    P.line.hom.app (op U) ≫
      (locallyConstantToSkyscraper (K := K) x).hom.app
        (op ((Opens.map f).obj U)) ≫ e.hom at H
  rw [locallyConstantToSkyscraper_evaluation] at H
  rw [← H]
  dsimp only [pushforwardPointAction]
  rw [← locallyConstantToSkyscraper_evaluation x ((Opens.map f).obj U) h]
  simp only [e, Category.assoc, Iso.hom_inv_id_assoc]

theorem pushforwardPointAction_restriction (f : X ⟶ Y)
    (P : PointNaturalEnd (K := K) f)
    (x : X) {U V : Opens Y} (i : V ⟶ U) (hV : f x ∈ V) :
    pushforwardPointAction f P x V hV =
      pushforwardPointAction f P x U (i.le hV) := by
  let S := (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj
    (skyscraperSheaf x (ModuleCat.of K K))
  let eU := skyscraperEvaluation (K := K) x ((Opens.map f).obj U) (i.le hV)
  let eV := skyscraperEvaluation (K := K) x ((Opens.map f).obj V) hV
  have he : S.obj.map i.op ≫ eV.hom = eU.hom :=
    skyscraperEvaluation_restriction (K := K) x ((Opens.map f).map i) hV
  have hn := (P.point x).hom.naturality i.op
  change S.obj.map i.op ≫ _ = _ ≫ S.obj.map i.op at hn
  change eV.inv ≫ _ ≫ eV.hom = eU.inv ≫ _ ≫ eU.hom
  apply (cancel_epi eU.hom).mp
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [← he]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, hn]
  simp only [Category.assoc]

/-- The source-local scalar is the image of the global constant section one. -/
def pushforwardNaturalScalar (f : X ⟶ Y)
    (P : PointNaturalEnd (K := K) f) : LocallyConstant X K := by
  let a : LocallyConstant ((Opens.map f).obj (⊤ : Opens Y)) K :=
    P.line.hom.app (op ⊤)
      (LocallyConstant.const _ 1)
  let i : C(X, ((Opens.map f).obj (⊤ : Opens Y))) :=
    ⟨fun x => ⟨x, trivial⟩, continuous_id.subtype_mk _⟩
  exact LocallyConstant.comap i a

def pushforwardNaturalSection (f : X ⟶ Y)
    (P : PointNaturalEnd (K := K) f)
    (U : Opens Y) (s : LocallyConstant ((Opens.map f).obj U) K) :
    LocallyConstant ((Opens.map f).obj U) K :=
  P.line.hom.app (op U) s

theorem pushforwardNaturalScalar_apply (f : X ⟶ Y)
    (P : PointNaturalEnd (K := K) f)
    (U : Opens Y) (s : LocallyConstant ((Opens.map f).obj U) K)
    (x : (Opens.map f).obj U) :
    pushforwardNaturalSection f P U s x =
      pushforwardNaturalScalar f P x.1 * s x := by
  let r := pushforwardPointAction f P x.1 ⊤ (by trivial)
  have hU : pushforwardPointAction f P x.1 U x.2 = r :=
    pushforwardPointAction_restriction f P x.1 (homOfLE le_top) x.2
  have hs := congrArg (fun m => m s)
    (pushforwardPointAction_evaluation f P x.1 U x.2)
  change pushforwardNaturalSection f P U s x =
    (pushforwardPointAction f P x.1 U x.2) (s x) at hs
  rw [hU] at hs
  have ht := congrArg (fun m => m (LocallyConstant.const _ 1))
    (pushforwardPointAction_evaluation f P x.1 ⊤ (by trivial))
  change pushforwardNaturalScalar f P x.1 = r 1 at ht
  rw [hs, ht]
  have hr := r.hom.map_smul (s x) (1 : K)
  simpa only [smul_eq_mul, mul_one, mul_comm, one_mul] using hr

/-- Point-skyscraper naturality alone forces a scalar on the pushed constant
coefficient line when the source is preconnected. -/
theorem pointNaturalEnd_scalar [PreconnectedSpace X] (f : X ⟶ Y)
    (P : PointNaturalEnd (K := K) f) :
    ∃ c : K, P.line =
      c • 𝟙 ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj
        (locallyConstantModuleSheaf K X)) := by
  obtain ⟨c, hc⟩ := (pushforwardNaturalScalar f P).exists_eq_const
  refine ⟨c, ?_⟩
  apply ObjectProperty.hom_ext
  ext U s
  change LocallyConstant ((Opens.map f).obj U.unop) K at s
  change pushforwardNaturalSection f P U.unop s = c • s
  apply LocallyConstant.ext
  intro x
  change pushforwardNaturalSection f P U.unop s x = c * s x
  rw [pushforwardNaturalScalar_apply, hc]
  rfl

/-- An arbitrary natural endomorphism supplies the pointwise naturality
needed for the ordinary direct-image rigidity theorem. -/
theorem pushforward_naturalEnd_scalar [PreconnectedSpace X] (f : X ⟶ Y)
    (θ : TopCat.Sheaf.pushforward (ModuleCat.{0} K) f ⟶
      TopCat.Sheaf.pushforward (ModuleCat.{0} K) f) :
    ∃ c : K, θ.app (locallyConstantModuleSheaf K X) =
      c • 𝟙 ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj
        (locallyConstantModuleSheaf K X)) :=
  pointNaturalEnd_scalar f (PointNaturalEnd.ofNatEnd f θ)

/-- The same rigidity holds at Mathlib's canonical constant sheaf; no
normalization of the comparison with locally constant sections is needed. -/
theorem pushforward_naturalEnd_canonical_scalar [PreconnectedSpace X] (f : X ⟶ Y)
    (θ : TopCat.Sheaf.pushforward (ModuleCat.{0} K) f ⟶
      TopCat.Sheaf.pushforward (ModuleCat.{0} K) f) :
    ∃ c : K, θ.app
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).obj
          (ModuleCat.of K K)) =
      c • 𝟙 ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).obj
          (ModuleCat.of K K))) := by
  obtain ⟨c, hc⟩ := pushforward_naturalEnd_scalar f θ
  refine ⟨c, ?_⟩
  let F := TopCat.Sheaf.pushforward (ModuleCat.{0} K) f
  let e := constantSheafLocallyConstantIso K X
  apply (cancel_mono (F.map e.hom)).mp
  rw [← θ.naturality e.hom, hc]
  simp [F]

theorem pushforward_naturalEnd_commutes [PreconnectedSpace X] (f : X ⟶ Y)
    (θ : TopCat.Sheaf.pushforward (ModuleCat.{0} K) f ⟶
      TopCat.Sheaf.pushforward (ModuleCat.{0} K) f)
    (u : End ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj
      (locallyConstantModuleSheaf K X))) :
    θ.app (locallyConstantModuleSheaf K X) ≫ u =
      u ≫ θ.app (locallyConstantModuleSheaf K X) := by
  obtain ⟨c, hc⟩ := pushforward_naturalEnd_scalar f θ
  rw [hc]
  simp

/-- Any two natural comparison isomorphisms transport every endomorphism of
the pushed constant line to the same endomorphism. -/
theorem pushforward_comparison_conjugate_eq [PreconnectedSpace X] (f : X ⟶ Y)
    (G : TopCat.Sheaf (ModuleCat.{0} K) X ⥤ TopCat.Sheaf (ModuleCat.{0} K) Y)
    (α β : TopCat.Sheaf.pushforward (ModuleCat.{0} K) f ≅ G)
    (u : End ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj
      (locallyConstantModuleSheaf K X))) :
    (α.app (locallyConstantModuleSheaf K X)).inv ≫ u ≫
        (α.app (locallyConstantModuleSheaf K X)).hom =
      (β.app (locallyConstantModuleSheaf K X)).inv ≫ u ≫
        (β.app (locallyConstantModuleSheaf K X)).hom := by
  have h := pushforward_naturalEnd_commutes f (α ≪≫ β.symm).hom u
  change ((α.app (locallyConstantModuleSheaf K X)).hom ≫
      (β.app (locallyConstantModuleSheaf K X)).inv) ≫ u =
    u ≫ ((α.app (locallyConstantModuleSheaf K X)).hom ≫
      (β.app (locallyConstantModuleSheaf K X)).inv) at h
  have h' := congrArg (fun z => (α.app (locallyConstantModuleSheaf K X)).inv ≫ z ≫
    (β.app (locallyConstantModuleSheaf K X)).hom) h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id] using h'.symm

end
end Submission.Obl.hs304_compact_character_class_covariance
