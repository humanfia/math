import Submission.Obl.hs304_proper_germ_quotient_identity.LocalIdentity
import Submission.Obl.hs304_proper_germ_quotient_identity.Naturality
import Submission.Obl.hs304_proper_germ_quotient_identity.PairingRoof

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_proper_germ_quotient_identity

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_compactification_image_descent

noncomputable section

local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

universe u v

/-- A compatible identity germ descends to every genuine open-support
localization. Naturality and pairing compatibility use common actual roofs. -/
theorem compatibleIso_of_germ {j : ℕ} (T : Geometry j) (hT : GermLocalization T)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    {B : Type u} [Category.{v} B] [Preadditive B] [HasShift B ℤ]
    (D : Duality B) (F : DualityFunctor (T.duality X) D) [F.functor.Additive]
    (hF : F.functor.IsLocalization (openSupport X U i).trW)
    (H : DualityFunctor (T.duality X) (T.duality X))
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (hN : (Set.range i)ᶜ ⊆ Set.range k)
    (e : DualityFunctor.CompatibleIso (H.comp (germRestriction T X N k hk))
      (germRestriction T X N k hk)) :
    Nonempty (DualityFunctor.CompatibleIso (H.comp F) F) := by
  classical
  let R := germRestriction T X N k hk
  have hex (A : TestCategory X.top) :
      ∃ q : F.functor.obj (H.functor.obj A) ≅ F.functor.obj A,
        GermRep T X U i N k hk F.functor q.hom (e.iso.app A).hom :=
    exists_iso_rep T hT X U i hi N k hk hN F.functor hF (e.iso.app A)
  choose a ha using hex
  let eta : (H.comp F).functor ≅ F.functor := NatIso.ofComponents a (by
    intro A A' f
    exact (germRep_square T hT X U i hi N k hk hN F.functor hF
      (H.functor.map f) f (ha A) (ha A') (e.iso.hom.naturality f)).symm)
  refine ⟨⟨eta, ?_⟩⟩
  intro A
  change (a ((T.duality X).obj A)).hom ≫ (F.compare A).hom ≫ D.map (a A).hom =
    F.functor.map (H.compare A).hom ≫ (F.compare (H.functor.obj A)).hom
  obtain ⟨V, l, hl, hV, hr₀, hr₁⟩ :=
    common_reps T X U i N k hk hN F.functor (ha A) (ha ((T.duality X).obj A))
  obtain ⟨C₀, s₀, t₀, hs₀F, hs₀R, ht₀, hq₀⟩ := hr₀
  obtain ⟨C₁, s₁, t₁, hs₁F, hs₁R, ht₁, hq₁⟩ := hr₁
  let L := (T.localTheory.restrict N V l hl).toDualityFunctor
  let Rv := R.comp L
  let ev : DualityFunctor.CompatibleIso (H.comp Rv) Rv :=
    CompatibleIso.trans (CompatibleIso.symm (CompatibleIso.assoc H R L))
      (CompatibleIso.whiskerRight e L)
  have hev (Z : TestCategory X.top) :
      (ev.iso.app Z).hom = L.functor.map (e.iso.app Z).hom := by
    simp [ev, CompatibleIso.trans, CompatibleIso.symm, CompatibleIso.assoc,
      CompatibleIso.whiskerRight]
    exact Category.id_comp _
  have ht₀' : Rv.functor.map t₀ = Rv.functor.map s₀ ≫ (ev.iso.app A).hom := by
    rw [hev]
    exact ht₀
  have ht₁' : Rv.functor.map t₁ = Rv.functor.map s₁ ≫
      (ev.iso.app ((T.duality X).obj A)).hom := by
    rw [hev]
    exact ht₁
  haveI : IsIso (Rv.functor.map s₀) := hs₀R
  haveI : IsIso (Rv.functor.map s₁) := hs₁R
  have hlocal := (pairing_roof_iff H Rv A C₀ C₁ s₀ t₀ s₁ t₁
    (ev.iso.app A).hom (ev.iso.app ((T.duality X).obj A)).hom ht₀'.symm ht₁'.symm).mp
      (ev.coherent A)
  have hquot := GermMaps.map_eq_of_iterated_germ_eq T hT X U i hi N k hk
    V l hl hV F.functor hF (t₁ ≫ (T.duality X).map t₀)
      (s₁ ≫ (H.compare A).hom ≫ (T.duality X).map s₀) hlocal
  haveI := hs₀F
  haveI := hs₁F
  exact (pairing_roof_iff H F A C₀ C₁ s₀ t₀ s₁ t₁
    (a A).hom (a ((T.duality X).obj A)).hom hq₀ hq₁).mpr hquot

end
end Submission.Obl.hs304_proper_germ_quotient_identity
