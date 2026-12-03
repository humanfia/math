-- Adapted from o215/x1007, commit72a5091 (leaf commit7ecb9aa4), Submission/Obl/hs304_canonical_orbit_spectral_forms/NonexactDerivedRigidity.lean.
import Submission.Obl.hs304_compact_character_class_covariance.SeedDerivedHeartComparison
import Submission.Obl.hs304_compact_character_class_covariance.SeedNaturalDerivedPushforward
import Submission.Lib.HS304DerivedSheaves.DerivedPullback

/-! Degree-zero rigidity for arbitrary direct image. The adjunction recovers
the ordinary endomorphism without assuming that direct image is exact. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Functor
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304SheafCharacters
open scoped Classical Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304SheafCharacters

noncomputable section

variable {K : Type} [Field K] {X Y : TopCat.{0}}
  [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) X)]
  [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) Y)]

local instance singleFull (Z : TopCat.{0})
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) Z)] (n : ℤ) :
    (DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) Z) n).Full :=
  Functor.Full.of_comp_faithful_iso
    (DerivedCategory.Plus.singleFunctorιIso (TopCat.Sheaf (ModuleCat.{0} K) Z) n)

local instance singleFaithful (Z : TopCat.{0})
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) Z)] (n : ℤ) :
    (DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) Z) n).Faithful :=
  Functor.Faithful.of_comp_iso
    (DerivedCategory.Plus.singleFunctorιIso (TopCat.Sheaf (ModuleCat.{0} K) Z) n)

local instance singleLinear (Z : TopCat.{0})
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) Z)] (n : ℤ) :
    (DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) Z) n).Linear K where
  map_smul f c := by
    apply (DerivedCategory.Plus.ι (C := TopCat.Sheaf (ModuleCat.{0} K) Z)).map_injective
    change (DerivedCategory.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) Z) n).map
      (c • f) = c • (DerivedCategory.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) Z) n).map f
    exact Functor.map_smul _ _ _

/-- The ordinary-to-derived comparison specified by the actual adjunction. -/
def pushHeartComparison (f : X ⟶ Y) (n : ℤ)
    (A : TopCat.Sheaf (ModuleCat.{0} K) X) :
    (DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) Y) n).obj
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj A) ⟶
      (derivedPushforward (R := K) f).obj
        ((DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj A) :=
  heartComparison (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) f)
    (derivedPullbackPushforwardAdjunction (R := K) f)
    (DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) Y) n)
    (DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n)
    (exactDerivedSingleNaturalIso (TopCat.Sheaf.pullback (ModuleCat.{0} K) f) n) A

/-- The ordinary part of an arbitrary derived endomorphism. -/
def pushHeartEnd (f : X ⟶ Y) (n : ℤ)
    (A : TopCat.Sheaf (ModuleCat.{0} K) X)
    (u : End ((derivedPushforward (R := K) f).obj
      ((DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj A))) :
    End ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj A) :=
  heartEnd (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) f)
    (derivedPullbackPushforwardAdjunction (R := K) f)
    (DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) Y) n)
    (DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n)
    (exactDerivedSingleNaturalIso (TopCat.Sheaf.pullback (ModuleCat.{0} K) f) n) A u

theorem pushHeartEnd_factor (f : X ⟶ Y) (n : ℤ)
    (A : TopCat.Sheaf (ModuleCat.{0} K) X)
    (u : End ((derivedPushforward (R := K) f).obj
      ((DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj A))) :
    (DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) Y) n).map
        (pushHeartEnd f n A u) ≫ pushHeartComparison f n A =
      pushHeartComparison f n A ≫ u :=
  heartEnd_factor _ _ _ _ _ _ _

theorem pushHeartEnd_naturality (f : X ⟶ Y) (n : ℤ)
    {A A' : TopCat.Sheaf (ModuleCat.{0} K) X} (s : A ⟶ A')
    (u : End ((derivedPushforward (R := K) f).obj
      ((DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj A)))
    (v : End ((derivedPushforward (R := K) f).obj
      ((DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj A')))
    (h : (derivedPushforward (R := K) f).map
        ((DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).map s) ≫ v =
      u ≫ (derivedPushforward (R := K) f).map
        ((DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).map s)) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).map s ≫ pushHeartEnd f n A' v =
      pushHeartEnd f n A u ≫ (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).map s :=
  heartEnd_naturality _ _ _ _ _ s u v h

/-- Point evaluation already forces the ordinary part of a comparison
defined only on a full native source category to be scalar. -/
theorem nonexactDerivedPush_restricted_heartEnd_scalar
    [PreconnectedSpace X] (f : X ⟶ Y) (n : ℤ)
    {B : Type*} [Category* B]
    (J : B ⥤ DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X)) [J.Full]
    (A : B)
    (eA : J.obj A ≅
      (DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj
        (locallyConstantModuleSheaf K X))
    (P : X → B)
    (eP : ∀ x : X, J.obj (P x) ≅
      (DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj
        (skyscraperSheaf x (ModuleCat.of K K)))
    (θ : J ⋙ derivedPushforward (R := K) f ⟶ J ⋙ derivedPushforward (R := K) f) :
    ∃ c : K,
      pushHeartEnd f n (locallyConstantModuleSheaf K X)
        (((derivedPushforward (R := K) f).mapIso eA).inv ≫ θ.app A ≫
          ((derivedPushforward (R := K) f).mapIso eA).hom) =
      c • 𝟙 ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj
        (locallyConstantModuleSheaf K X)) := by
  let R := derivedPushforward (R := K) f
  let SX := DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n
  let E := R.mapIso eA
  let EP (x : X) := R.mapIso (eP x)
  let L : PointNaturalEnd (K := K) f :=
    { line := pushHeartEnd f n (locallyConstantModuleSheaf K X)
        (E.inv ≫ θ.app A ≫ E.hom)
      point := fun x => pushHeartEnd f n (skyscraperSheaf x (ModuleCat.of K K))
        ((EP x).inv ≫ θ.app (P x) ≫ (EP x).hom)
      naturality := by
        intro x
        apply pushHeartEnd_naturality
        let v := locallyConstantToSkyscraper (K := K) x
        let s := J.preimage (eA.hom ≫ SX.map v ≫ (eP x).inv)
        have hs : R.map (J.map s) = E.hom ≫ R.map (SX.map v) ≫ (EP x).inv := by
          simp only [s, J.map_preimage, R.map_comp, E, EP,
            Functor.mapIso_hom, Functor.mapIso_inv]
        have h := θ.naturality s
        change R.map (J.map s) ≫ θ.app (P x) = θ.app A ≫ R.map (J.map s) at h
        rw [hs] at h
        have h' := congrArg (fun z => E.inv ≫ z ≫ (EP x).hom) h
        simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
          Category.comp_id] using h' }
  exact pointNaturalEnd_scalar f L

/-- The same scalar controls every map from an arbitrary target sheaf in
the fixed single degree. Higher direct images are allowed throughout. -/
theorem nonexactDerivedPush_restricted_maps_scalar
    [PreconnectedSpace X] (f : X ⟶ Y) (n : ℤ)
    {B : Type*} [Category* B]
    (J : B ⥤ DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X)) [J.Full]
    (A : B)
    (eA : J.obj A ≅
      (DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj
        (locallyConstantModuleSheaf K X))
    (P : X → B)
    (eP : ∀ x : X, J.obj (P x) ≅
      (DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj
        (skyscraperSheaf x (ModuleCat.of K K)))
    (θ : J ⋙ derivedPushforward (R := K) f ⟶ J ⋙ derivedPushforward (R := K) f) :
    ∃ c : K, ∀ (V : TopCat.Sheaf (ModuleCat.{0} K) Y)
      (g : (DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) Y) n).obj V ⟶
        (derivedPushforward (R := K) f).obj
          ((DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj
            (locallyConstantModuleSheaf K X))),
      g ≫ ((derivedPushforward (R := K) f).mapIso eA).inv ≫ θ.app A ≫
        ((derivedPushforward (R := K) f).mapIso eA).hom = c • g := by
  obtain ⟨c, hc⟩ := nonexactDerivedPush_restricted_heartEnd_scalar f n J A eA P eP θ
  refine ⟨c, ?_⟩
  intro V g
  exact heartEnd_morphism_eq_smul
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) f)
    (derivedPullbackPushforwardAdjunction (R := K) f)
    (DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) Y) n)
    (DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n)
    (exactDerivedSingleNaturalIso (TopCat.Sheaf.pullback (ModuleCat.{0} K) f) n) _ c hc g

end
end Submission.Obl.hs304_compact_character_class_covariance
