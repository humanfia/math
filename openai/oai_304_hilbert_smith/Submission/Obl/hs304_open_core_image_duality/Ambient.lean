-- Adapted from this LOT tree, obligation o169, session x0622, commit 0da4e964171f6b588d2d6abfda488f2485bcc19b;
-- Original source: Submission/Obl/hs304_compact_support_image_duality/Ambient.lean. Earlier source credits are retained below.
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.DerivedClosedSupport
import Submission.Obl.hs304_open_core_image_duality.OpenRestrictionUniqueness

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_open_core_image_duality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite Topology
open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves

noncomputable section

/-- At a target on which the unit is invertible, the left adjoint is fully
faithful on incoming morphisms, with no restriction on the source object. -/
theorem adjoint_map_bijective_of_unit
    {C B : Type*} [Category* C] [Category* B] {L : C ⥤ B} {R : B ⥤ C}
    (adj : L ⊣ R) (M N : C) [IsIso (adj.unit.app N)] :
    Function.Bijective (L.map : (M ⟶ N) → (L.obj M ⟶ L.obj N)) := by
  let e : (M ⟶ N) ≃ (L.obj M ⟶ L.obj N) :=
    (Iso.homCongr (Iso.refl M) (asIso (adj.unit.app N))).trans
      (adj.homEquiv M (L.obj N)).symm
  have he : (L.map : (M ⟶ N) → _) = e := by
    funext f
    apply (adj.homEquiv M (L.obj N)).injective
    dsimp only [e, Equiv.trans_apply]
    calc
      _ = ((Iso.refl M).homCongr (asIso (adj.unit.app N))) f := by
        change (adj.homEquiv M (L.obj N)) (L.map f) = (𝟙 M) ≫ f ≫ adj.unit.app N
        rw [Category.id_comp, Adjunction.homEquiv_unit]
        exact (adj.unit.naturality f).symm
      _ = _ := ((adj.homEquiv M (L.obj N)).apply_symm_apply _).symm
  rw [he]
  exact e.bijective

/-- A natural isomorphism transports bijectivity on each individual Hom set. -/
theorem map_bijective_of_natIso {C B : Type*} [Category* C] [Category* B]
    {F G : C ⥤ B} (c : F ≅ G) (M N : C)
    (hG : Function.Bijective (G.map : (M ⟶ N) → _)) :
    Function.Bijective (F.map : (M ⟶ N) → _) := by
  let a := Iso.homCongr (c.app M) (c.app N)
  have heq : (fun f : M ⟶ N => a (F.map f)) = G.map := by
    funext f
    change (c.app M).inv ≫ F.map f ≫ (c.app N).hom = G.map f
    rw [Iso.app_hom, c.hom.naturality, Iso.app_inv, Iso.inv_hom_id_app_assoc]
  apply (Function.Bijective.of_comp_iff' a.bijective _).mp
  change Function.Bijective (fun f : M ⟶ N => a (F.map f))
  rw [heq]
  exact hG

variable {K : Type} [Field K] {X U : TopCat.{0}}
  [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) X)]
  [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) U)]
  [HasDerivedCategory (ModuleCat.{0} K)]

/-- An object supported on a compact subset of an embedded subspace is in the
essential image of its actual derived direct image. -/
theorem supportedEmbedding_unit_isIso [T2Space X]
    (j : U ⟶ X) (hj : IsEmbedding j)
    (A : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X))
    (S : Set X) (hS : IsCompact S) (hSj : S ⊆ Set.range j)
    (hA : ∀ x : X, x ∉ S → ∀ n : ℤ,
      IsZero ((sheafStalk (K := K) x).obj
        ((DerivedCategory.Plus.homologyFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj A))) :
    IsIso ((Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction
      (R := K) j).unit.app A) := by
  letI : HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) (TopCat.of S)) :=
    HasDerivedCategory.standard _
  let k : TopCat.of S ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hk : IsClosedEmbedding k := hS.isClosed.isClosedEmbedding_subtypeVal
  letI := AmbientSupport.ClosedSupport.derived_unit_isIso_of_cohomology_supported k hk A
    (fun x hx => hA x (fun hxS => hx ⟨⟨x, hxS⟩, rfl⟩))
  let B := (Submission.Lib.HS304DerivedSheaves.derivedPullback (R := K) k).obj A
  let eA : A ≅ (Submission.Lib.HS304DerivedSheaves.derivedPushforward (R := K) k).obj B :=
    asIso ((Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction
      (R := K) k).unit.app A)
  let v : C(S, U) :=
    ⟨fun x => hj.toHomeomorph.symm ⟨x.val, hSj x.property⟩,
      hj.toHomeomorph.symm.continuous.comp
        (continuous_subtype_val.subtype_mk (fun x => hSj x.property))⟩
  let t : TopCat.of S ⟶ U := TopCat.ofHom v
  have htk : t ≫ j = k := by
    ext x
    exact congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply
      ⟨x.val, hSj x.property⟩)
  let c : Submission.Lib.HS304DerivedSheaves.derivedPushforward (R := K) k ≅
      Submission.Lib.HS304DerivedSheaves.derivedPushforward (R := K) t ⋙
        Submission.Lib.HS304DerivedSheaves.derivedPushforward (R := K) j :=
    eqToIso (congrArg (fun f : TopCat.of S ⟶ X =>
      Submission.Lib.HS304DerivedSheaves.derivedPushforward (R := K) f) htk.symm) ≪≫
      Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso (R := K) t j
  let hf := AmbientSupport.Embeddings.derivedInducingFullyFaithful K j hj.isInducing
  letI := hf.full
  letI := hf.faithful
  exact (Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction
    (R := K) j).isIso_unit_app_of_iso (eA ≪≫ c.app B)

/-- The reconstruction uses the specified adjunction unit, so is natural in A. -/
def supportedEmbeddingUnitIso [T2Space X]
    (j : U ⟶ X) (hj : IsEmbedding j)
    (A : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X))
    (S : Set X) (hS : IsCompact S) (hSj : S ⊆ Set.range j)
    (hA : ∀ x : X, x ∉ S → ∀ n : ℤ,
      IsZero ((sheafStalk (K := K) x).obj
        ((DerivedCategory.Plus.homologyFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj A))) :
    A ≅ (Submission.Lib.HS304DerivedSheaves.derivedPushforward (R := K) j).obj
      ((Submission.Lib.HS304DerivedSheaves.derivedPullback (R := K) j).obj A) := by
  letI := supportedEmbedding_unit_isIso j hj A S hS hSj hA
  exact asIso ((Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction
    (R := K) j).unit.app A)

/-- Actual restriction is bijective on Hom into a compactly supported target. -/
theorem supportedEmbedding_pullback_map_bijective [T2Space X]
    (j : U ⟶ X) (hj : IsEmbedding j)
    (M N : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X))
    (S : Set X) (hS : IsCompact S) (hSj : S ⊆ Set.range j)
    (hN : ∀ x : X, x ∉ S → ∀ n : ℤ,
      IsZero ((sheafStalk (K := K) x).obj
        ((DerivedCategory.Plus.homologyFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj N))) :
    Function.Bijective
      ((Submission.Lib.HS304DerivedSheaves.derivedPullback (R := K) j).map :
        (M ⟶ N) → _) := by
  letI := supportedEmbedding_unit_isIso j hj N S hS hSj hN
  exact adjoint_map_bijective_of_unit
    (Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction (R := K) j) M N

/-- Any continuous direct image takes a compact support bound to its compact image. -/
theorem pushforward_cohomology_supported {Y : TopCat.{0}} [T2Space X] [T2Space Y]
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) Y)] (q : X ⟶ Y)
    (A : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X))
    (S : Set X) (hS : IsCompact S)
    (hA : ∀ x : X, x ∉ S → ∀ n : ℤ,
      IsZero ((sheafStalk (K := K) x).obj
        ((DerivedCategory.Plus.homologyFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj A))) :
    ∀ y : Y, y ∉ q '' S → ∀ n : ℤ,
      IsZero ((sheafStalk (K := K) y).obj
        ((DerivedCategory.Plus.homologyFunctor (TopCat.Sheaf (ModuleCat.{0} K) Y) n).obj
          ((Submission.Lib.HS304DerivedSheaves.derivedPushforward (R := K) q).obj A))) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  letI : HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) (TopCat.of S)) :=
    HasDerivedCategory.standard _
  let k : TopCat.of S ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hk : IsClosedEmbedding k := hS.isClosed.isClosedEmbedding_subtypeVal
  letI := AmbientSupport.ClosedSupport.derived_unit_isIso_of_cohomology_supported k hk A
    (fun x hx => hA x (fun hxS => hx ⟨⟨x, hxS⟩, rfl⟩))
  let B := (Submission.Lib.HS304DerivedSheaves.derivedPullback (R := K) k).obj A
  let eA : A ≅ (Submission.Lib.HS304DerivedSheaves.derivedPushforward (R := K) k).obj B :=
    asIso ((Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction
      (R := K) k).unit.app A)
  let e : (Submission.Lib.HS304DerivedSheaves.derivedPushforward (R := K) q).obj A ≅
      (Submission.Lib.HS304DerivedSheaves.derivedPushforward (R := K) (k ≫ q)).obj B :=
    (Submission.Lib.HS304DerivedSheaves.derivedPushforward (R := K) q).mapIso eA ≪≫
      (Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso (R := K) k q).symm.app B
  intro y hy n
  have hy' : y ∉ Set.range (k ≫ q) := by
    rintro ⟨x, rfl⟩
    exact hy ⟨x.val, x.property, rfl⟩
  have hzero := AmbientSupport.compact_source_derivedPushforward_stalk_isZero
    (k ≫ q) B y hy'
  have hD : IsZero ((sheafStalk (K := K) y).rightDerivedFunctorPlus.obj
      ((Submission.Lib.HS304DerivedSheaves.derivedPushforward (R := K) q).obj A)) :=
    hzero.of_iso ((sheafStalk (K := K) y).rightDerivedFunctorPlus.mapIso e)
  exact AmbientSupport.exact_image_homology_isZero_of_derived_isZero
    (sheafStalk (K := K) y) _ hD n

/-- Inverse image vanishes when its image is disjoint from a support bound. -/
theorem pullback_isZero_of_support (i : U ⟶ X)
    (A : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) X)) (S : Set X)
    (hi : ∀ u : U, i u ∉ S)
    (hA : ∀ x : X, x ∉ S → ∀ n : ℤ,
      IsZero ((sheafStalk (K := K) x).obj
        ((DerivedCategory.Plus.homologyFunctor (TopCat.Sheaf (ModuleCat.{0} K) X) n).obj A))) :
    IsZero ((Submission.Lib.HS304DerivedSheaves.derivedPullback (R := K) i).obj A) :=
  (AmbientSupport.ClosedSupport.derivedPullback_isZero_iff_stalks i A).mpr
    (fun u => (AmbientSupport.exactDerived_isZero_iff_image_homology
      (sheafStalk (K := K) (i u)) A).mpr (hA (i u) (hi u)))

end
end Submission.Obl.hs304_open_core_image_duality
