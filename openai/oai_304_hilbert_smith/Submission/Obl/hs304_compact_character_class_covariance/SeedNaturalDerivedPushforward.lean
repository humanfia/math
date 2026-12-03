-- Adapted from o215/x1007, commit72a5091 (leaf commitcf83c626), Submission/Obl/hs304_canonical_orbit_spectral_forms/NaturalDerivedPushforward.lean.
import Submission.Obl.hs304_compact_character_class_covariance.SeedNaturalPushforward
import Submission.Obl.hs304_compact_character_class_covariance.SeedExactSingleNaturality
import Submission.Lib.HS304DerivedSheaves.DerivedSheaves
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
Rigidity of total-derived comparison maps on a single coefficient line when
ordinary direct image is exact. The scalar may depend on the single degree;
no compatibility of the comparison with shifts is assumed.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Functor
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves
open scoped Classical

noncomputable section

section ExactFunctor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

local instance seedNaturalDerivedPushforward1 (n : ℤ) : (DerivedCategory.Plus.singleFunctor D n).Full :=
  Functor.Full.of_comp_faithful_iso (DerivedCategory.Plus.singleFunctorιIso D n)

local instance seedNaturalDerivedPushforward2 (n : ℤ) : (DerivedCategory.Plus.singleFunctor D n).Faithful :=
  Functor.Faithful.of_comp_iso (DerivedCategory.Plus.singleFunctorιIso D n)

/-- The actual single-degree comparisons form a natural isomorphism. -/
def exactDerivedSingleNaturalIso (n : ℤ) :
    DerivedCategory.Plus.singleFunctor C n ⋙ F.rightDerivedFunctorPlus ≅
      F ⋙ DerivedCategory.Plus.singleFunctor D n :=
  NatIso.ofComponents (exactDerivedSingleIso F n)
    (fun f => exactDerivedSingleIso_naturality F n f)

/-- Full faithfulness of the single embedding recovers an ordinary natural
endomorphism from a derived one in each fixed single degree. -/
def exactDerivedHeartEnd (n : ℤ)
    (θ : F.rightDerivedFunctorPlus ⟶ F.rightDerivedFunctorPlus) : F ⟶ F :=
  let e := exactDerivedSingleNaturalIso F n
  ((Functor.whiskeringRight C D (DerivedCategory.Plus D)).obj
    (DerivedCategory.Plus.singleFunctor D n)).preimage
      (e.inv ≫ whiskerLeft (DerivedCategory.Plus.singleFunctor C n) θ ≫ e.hom)

theorem exactDerivedHeartEnd_map (n : ℤ)
    (θ : F.rightDerivedFunctorPlus ⟶ F.rightDerivedFunctorPlus) (A : C) :
    (DerivedCategory.Plus.singleFunctor D n).map ((exactDerivedHeartEnd F n θ).app A) =
      (exactDerivedSingleIso F n A).inv ≫
        θ.app ((DerivedCategory.Plus.singleFunctor C n).obj A) ≫
        (exactDerivedSingleIso F n A).hom := by
  let e := exactDerivedSingleNaturalIso F n
  let W := (Functor.whiskeringRight C D (DerivedCategory.Plus D)).obj
    (DerivedCategory.Plus.singleFunctor D n)
  exact congrArg (fun α => α.app A) (W.map_preimage
    (e.inv ≫ whiskerLeft (DerivedCategory.Plus.singleFunctor C n) θ ≫ e.hom))

end ExactFunctor

section Sheaves

variable {K : Type} [Field K] {X Y : TopCat.{0}}
  [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) X)]
  [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) Y)]

local instance seedNaturalDerivedPushforward3 (n : ℤ) :
    (DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) Y) n).Linear K where
  map_smul a r := by
    apply (DerivedCategory.Plus.ι (C := TopCat.Sheaf (ModuleCat.{0} K) Y)).map_injective
    change (DerivedCategory.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) Y) n).map
      (r • a) = r • (DerivedCategory.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) Y) n).map a
    exact Functor.map_smul _ _ _

/-- Every natural endomorphism of the total derived direct image of an
exact pushforward is scalar at a constant line in any one fixed degree. -/
theorem exactDerivedPush_naturalEnd_scalar [PreconnectedSpace X] (f : X ⟶ Y)
    [(TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).PreservesHomology]
    (n : ℤ)
    (θ : (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).rightDerivedFunctorPlus ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).rightDerivedFunctorPlus) :
    ∃ c : K,
      θ.app ((DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj
        (locallyConstantModuleSheaf K X)) =
      c • 𝟙 ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj
          (locallyConstantModuleSheaf K X))) := by
  let F := TopCat.Sheaf.pushforward (ModuleCat.{0} K) f
  let A := locallyConstantModuleSheaf K X
  let e := exactDerivedSingleIso F n A
  obtain ⟨c, hc⟩ := pushforward_naturalEnd_scalar f (exactDerivedHeartEnd F n θ)
  refine ⟨c, ?_⟩
  have hm := exactDerivedHeartEnd_map F n θ A
  rw [hc] at hm
  rw [Functor.map_smul] at hm
  rw [(DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) Y) n).map_id
    (F.obj A)] at hm
  have h := congrArg (fun z => e.hom ≫ z ≫ e.inv) hm
  simpa only [F, A, e, Functor.map_smul, Functor.map_id, Linear.comp_smul, Linear.smul_comp,
    Category.assoc, Category.id_comp, Category.comp_id, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id] using h.symm

/-- Exact direct image makes arbitrary derived comparison defects central on
the actual constant line, with no condition on the chosen single degree. -/
theorem exactDerivedPush_naturalEnd_commutes [PreconnectedSpace X] (f : X ⟶ Y)
    [(TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).PreservesHomology]
    (n : ℤ)
    (θ : (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).rightDerivedFunctorPlus ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).rightDerivedFunctorPlus)
    (u : End ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj
        (locallyConstantModuleSheaf K X)))) :
    θ.app ((DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj
      (locallyConstantModuleSheaf K X)) ≫ u =
    u ≫ θ.app ((DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj
      (locallyConstantModuleSheaf K X)) := by
  obtain ⟨c, hc⟩ := exactDerivedPush_naturalEnd_scalar f n θ
  rw [hc]
  simp

/-- Two arbitrary natural derived comparisons transport every endomorphism
of this exact pushed constant line identically. -/
theorem exactDerivedPush_comparison_conjugate_eq [PreconnectedSpace X] (f : X ⟶ Y)
    [(TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).PreservesHomology]
    (n : ℤ)
    (G : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X) ⥤
      DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) Y))
    (α β : (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).rightDerivedFunctorPlus ≅ G)
    (u : End ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj
        (locallyConstantModuleSheaf K X)))) :
    let A := (DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj
      (locallyConstantModuleSheaf K X)
    (α.app A).inv ≫ u ≫ (α.app A).hom = (β.app A).inv ≫ u ≫ (β.app A).hom := by
  let A := (DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj
    (locallyConstantModuleSheaf K X)
  have h := exactDerivedPush_naturalEnd_commutes f n (α ≪≫ β.symm).hom u
  change ((α.app A).hom ≫ (β.app A).inv) ≫ u =
    u ≫ ((α.app A).hom ≫ (β.app A).inv) at h
  have h' := congrArg (fun z => (α.app A).inv ≫ z ≫ (β.app A).hom) h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id] using h'.symm

/-- It suffices that the derived comparison is defined on a full source
subcategory containing the single constant line and point skyscrapers.
This does not assume an extension of that comparison to all derived sheaves. -/
theorem exactDerivedPush_restricted_naturalEnd_scalar
    [PreconnectedSpace X] (f : X ⟶ Y)
    [(TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).PreservesHomology]
    (n : ℤ) {B : Type*} [Category* B]
    (J : B ⥤ DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X)) [J.Full]
    (A : B)
    (eA : J.obj A ≅
      (DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj
        (locallyConstantModuleSheaf K X))
    (P : X → B)
    (eP : ∀ x : X, J.obj (P x) ≅
      (DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj
        (skyscraperSheaf x (ModuleCat.of K K)))
    (θ : J ⋙ (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).rightDerivedFunctorPlus ⟶
      J ⋙ (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).rightDerivedFunctorPlus) :
    ∃ c : K, θ.app A =
      c • 𝟙 ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).rightDerivedFunctorPlus.obj
        (J.obj A)) := by
  classical
  let F := TopCat.Sheaf.pushforward (ModuleCat.{0} K) f
  let R := F.rightDerivedFunctorPlus
  let SX := DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n
  let Q := DerivedCategory.Plus.singleFunctor (TopCat.Sheaf (ModuleCat.{0} K) Y) n
  letI : Q.Full :=
    Functor.Full.of_comp_faithful_iso
      (DerivedCategory.Plus.singleFunctorιIso (TopCat.Sheaf (ModuleCat.{0} K) Y) n)
  letI : Q.Faithful :=
    Functor.Faithful.of_comp_iso
      (DerivedCategory.Plus.singleFunctorιIso (TopCat.Sheaf (ModuleCat.{0} K) Y) n)
  let E := R.mapIso eA ≪≫ exactDerivedSingleIso F n (locallyConstantModuleSheaf K X)
  let EP (x : X) := R.mapIso (eP x) ≪≫
    exactDerivedSingleIso F n (skyscraperSheaf x (ModuleCat.of K K))
  let L : PointNaturalEnd (K := K) f :=
    { line := Q.preimage (E.inv ≫ θ.app A ≫ E.hom)
      point := fun x => Q.preimage ((EP x).inv ≫ θ.app (P x) ≫ (EP x).hom)
      naturality := by
        intro x
        let v := locallyConstantToSkyscraper (K := K) x
        let s := J.preimage (eA.hom ≫ SX.map v ≫ (eP x).inv)
        have hs : R.map (J.map s) = E.hom ≫ Q.map (F.map v) ≫ (EP x).inv := by
          have hn := exactDerivedSingleIso_naturality F n v
          have hn' := congrArg (fun z => z ≫
            (exactDerivedSingleIso F n (skyscraperSheaf x (ModuleCat.of K K))).inv) hn
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hn'
          dsimp only [s]
          rw [J.map_preimage, R.map_comp, R.map_comp]
          rw [hn']
          simp only [E, EP, Q, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom,
            Functor.mapIso_inv, Category.assoc]
        apply Q.map_injective
        simp only [Q.map_comp, Q.map_preimage]
        have h := θ.naturality s
        change R.map (J.map s) ≫ θ.app (P x) = θ.app A ≫ R.map (J.map s) at h
        rw [hs] at h
        have h' := congrArg (fun z => E.inv ≫ z ≫ (EP x).hom) h
        simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
          Category.comp_id] using h' }
  obtain ⟨c, hc⟩ := pointNaturalEnd_scalar f L
  have hm := congrArg Q.map hc
  change Q.map (Q.preimage (E.inv ≫ θ.app A ≫ E.hom)) =
    Q.map (c • 𝟙 (F.obj (locallyConstantModuleSheaf K X))) at hm
  rw [Q.map_preimage, Q.map_smul, Q.map_id] at hm
  have h := congrArg (fun z => E.hom ≫ z ≫ E.inv) hm
  refine ⟨c, ?_⟩
  simpa [Category.assoc, Q, F] using h

end Sheaves

end
end Submission.Obl.hs304_compact_character_class_covariance
