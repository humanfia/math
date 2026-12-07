-- Adapted from this LOT tree, o186, session x0670, commit 7ad4f64,
-- Submission/Obl/hs304_contractible_open_witt_surjectivity/GermMap.lean.
import Submission.Lib.HS304SphereWittInputs

set_option autoImplicit false

namespace Submission.Obl.hs304_proper_germ_quotient_identity.GermMaps

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

universe v u

local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

/-- A global morphism with zero germ is zero in every genuine open-support
localization. This uses only the annihilation half of the germ calculus. -/
theorem map_zero_of_germ_zero {j : ℕ} (T : Geometry j) (hT : GermLocalization T)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (hN : (Set.range i)ᶜ ⊆ Set.range k)
    {B : Type u} [Category.{v} B] [HasZeroMorphisms B]
    (F : TestCategory X.top ⥤ B) [F.PreservesZeroMorphisms]
    (hF : F.IsLocalization (openSupport X U i).trW)
    {A A' : TestCategory X.top} (f : A ⟶ A')
    (hf : ((T.inclusionDuality X).functor ⋙
      (T.localTheory.restrict X N k hk).functor).map f = 0) : F.map f = 0 := by
  let := hF
  obtain ⟨A₀, s, hs, hsf⟩ := (hT X U i hi N k hk hN).2 A A' f hf
  have : IsIso (F.map s) := Localization.inverts F (openSupport X U i).trW s hs
  apply (cancel_epi (F.map s)).mp
  rw [← F.map_comp, hsf, F.map_zero, comp_zero]

/-- Equality of actual morphisms can be checked on any neighborhood of the
closed complement before applying the quotient functor. -/
theorem map_eq_of_germ_eq {j : ℕ} (T : Geometry j) (hT : GermLocalization T)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (hN : (Set.range i)ᶜ ⊆ Set.range k)
    {B : Type u} [Category.{v} B] [Preadditive B]
    (F : TestCategory X.top ⥤ B) [F.Additive]
    (hF : F.IsLocalization (openSupport X U i).trW)
    {A A' : TestCategory X.top} (f g : A ⟶ A')
    (hfg : ((T.inclusionDuality X).functor ⋙
      (T.localTheory.restrict X N k hk).functor).map f =
        ((T.inclusionDuality X).functor ⋙
          (T.localTheory.restrict X N k hk).functor).map g) : F.map f = F.map g := by
  let R := (T.inclusionDuality X).functor ⋙ (T.localTheory.restrict X N k hk).functor
  let : (T.inclusionDuality X).functor.Additive := (T.inclusionDuality X).additive
  let : (T.localTheory.restrict X N k hk).functor.Additive :=
    (T.localTheory.restrict X N k hk).additive
  have hz : R.map (f - g) = 0 := by rw [R.map_sub, hfg, sub_self]
  have h := map_zero_of_germ_zero T hT X U i hi N k hk hN F hF (f - g) hz
  rw [F.map_sub] at h
  exact sub_eq_zero.mp h

/-- The same test works after a further shrinking. The specified composition
comparison transports the iterated restriction to the actual composite open. -/
theorem map_zero_of_iterated_germ_zero {j : ℕ} (T : Geometry j) (hT : GermLocalization T)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (V : TestSpace) (l : C(V.top, N.top)) (hl : Topology.IsOpenEmbedding l)
    (hV : (Set.range i)ᶜ ⊆ Set.range (k.comp l))
    {B : Type u} [Category.{v} B] [HasZeroMorphisms B]
    (F : TestCategory X.top ⥤ B) [F.PreservesZeroMorphisms]
    (hF : F.IsLocalization (openSupport X U i).trW)
    {A A' : TestCategory X.top} (f : A ⟶ A')
    (hf : (T.localTheory.restrict N V l hl).functor.map
      (((T.inclusionDuality X).functor ⋙
        (T.localTheory.restrict X N k hk).functor).map f) = 0) : F.map f = 0 := by
  obtain ⟨e⟩ := T.localTheory.restrictionComposition X N V k l hk hl (hk.comp hl)
  let e' := Functor.associator (T.inclusionDuality X).functor
      (T.localTheory.restrict X N k hk).functor
      (T.localTheory.restrict N V l hl).functor ≪≫
    Functor.isoWhiskerLeft (T.inclusionDuality X).functor e.iso
  have he := e'.hom.naturality f
  change (T.localTheory.restrict N V l hl).functor.map
      (((T.inclusionDuality X).functor ⋙
        (T.localTheory.restrict X N k hk).functor).map f) ≫ (e'.app A').hom =
    (e'.app A).hom ≫ ((T.inclusionDuality X).functor ⋙
      (T.localTheory.restrict X V (k.comp l) (hk.comp hl)).functor).map f at he
  rw [hf, zero_comp] at he
  have hzero : ((T.inclusionDuality X).functor ⋙
      (T.localTheory.restrict X V (k.comp l) (hk.comp hl)).functor).map f = 0 := by
    apply (cancel_epi (e'.app A).hom).mp
    simpa only [comp_zero] using he.symm
  exact map_zero_of_germ_zero T hT X U i hi V (k.comp l) (hk.comp hl) hV F hF f hzero

theorem map_eq_of_iterated_germ_eq {j : ℕ} (T : Geometry j) (hT : GermLocalization T)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (V : TestSpace) (l : C(V.top, N.top)) (hl : Topology.IsOpenEmbedding l)
    (hV : (Set.range i)ᶜ ⊆ Set.range (k.comp l))
    {B : Type u} [Category.{v} B] [Preadditive B]
    (F : TestCategory X.top ⥤ B) [F.Additive]
    (hF : F.IsLocalization (openSupport X U i).trW)
    {A A' : TestCategory X.top} (f g : A ⟶ A')
    (hfg : (T.localTheory.restrict N V l hl).functor.map
      (((T.inclusionDuality X).functor ⋙
        (T.localTheory.restrict X N k hk).functor).map f) =
      (T.localTheory.restrict N V l hl).functor.map
        (((T.inclusionDuality X).functor ⋙
          (T.localTheory.restrict X N k hk).functor).map g)) : F.map f = F.map g := by
  let : (T.inclusionDuality X).functor.Additive := (T.inclusionDuality X).additive
  let : (T.localTheory.restrict X N k hk).functor.Additive :=
    (T.localTheory.restrict X N k hk).additive
  let : (T.localTheory.restrict N V l hl).functor.Additive :=
    (T.localTheory.restrict N V l hl).additive
  have hz : (T.localTheory.restrict N V l hl).functor.map
      (((T.inclusionDuality X).functor ⋙
        (T.localTheory.restrict X N k hk).functor).map (f - g)) = 0 := by
    rw [Functor.map_sub, Functor.map_sub, hfg, sub_self]
  have h := map_zero_of_iterated_germ_zero T hT X U i hi N k hk V l hl hV F hF (f - g) hz
  rw [F.map_sub] at h
  exact sub_eq_zero.mp h

/-- Two actual roofs representing the same local morphism have the same image
in a genuine localization. The first denominator need only be invertible on the
chosen neighborhood; the comparison roof comes from the germ calculus itself. -/
theorem localization_roof_eq_of_germ_eq {j : ℕ} (T : Geometry j) (hT : GermLocalization T)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (hN : (Set.range i)ᶜ ⊆ Set.range k)
    {B : Type u} [Category.{v} B] [Preadditive B]
    (F : TestCategory X.top ⥤ B) [F.Additive]
    (hF : F.IsLocalization (openSupport X U i).trW) :
    let R := (T.inclusionDuality X).functor ⋙ (T.localTheory.restrict X N k hk).functor
    ∀ (A A' C₀ C₁ : TestCategory X.top)
      (s₀ : C₀ ⟶ A) (s₁ : C₁ ⟶ A) (t₀ : C₀ ⟶ A') (t₁ : C₁ ⟶ A')
      (_hs₁ : (openSupport X U i).trW s₁) [IsIso (R.map s₀)]
      (a : R.obj A ⟶ R.obj A')
      (_ht₀ : R.map t₀ = R.map s₀ ≫ a) (_ht₁ : R.map t₁ = R.map s₁ ≫ a)
      (q₀ q₁ : F.obj A ⟶ F.obj A')
      (_hq₀ : F.map s₀ ≫ q₀ = F.map t₀) (_hq₁ : F.map s₁ ≫ q₁ = F.map t₁),
      q₀ = q₁ := by
  intro R A A' C₀ C₁ s₀ s₁ t₀ t₁ hs₁ hs₀ a ht₀ ht₁ q₀ q₁ hq₀ hq₁
  let := hF
  obtain ⟨V, l, hl, hV, C₂, s₂, t₂, hs₂, hs₂loc, ht₂⟩ :=
    (hT X U i hi N k hk hN).1 C₁ C₀ (R.map s₁ ≫ inv (R.map s₀))
  let L := (T.localTheory.restrict N V l hl).functor
  change L.map (R.map t₂) = L.map (R.map s₂) ≫ L.map (R.map s₁ ≫ inv (R.map s₀)) at ht₂
  simp only [Functor.map_comp] at ht₂
  have hden : L.map (R.map (t₂ ≫ s₀)) = L.map (R.map (s₂ ≫ s₁)) := by
    simp only [Functor.map_comp, ht₂, Functor.map_inv, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
  have hnum : L.map (R.map (t₂ ≫ t₀)) = L.map (R.map (s₂ ≫ t₁)) := by
    calc
      _ = L.map (R.map (t₂ ≫ s₀)) ≫ L.map a := by
        simp only [Functor.map_comp, ht₀, Category.assoc]
      _ = L.map (R.map (s₂ ≫ s₁)) ≫ L.map a := by rw [hden]
      _ = _ := by simp only [Functor.map_comp, ht₁, Category.assoc]
  have hden' := map_eq_of_iterated_germ_eq T hT X U i hi N k hk V l hl hV
    F hF (t₂ ≫ s₀) (s₂ ≫ s₁) hden
  have hnum' := map_eq_of_iterated_germ_eq T hT X U i hi N k hk V l hl hV
    F hF (t₂ ≫ t₀) (s₂ ≫ t₁) hnum
  have : IsIso (F.map s₁) := Localization.inverts F (openSupport X U i).trW s₁ hs₁
  have : IsIso (F.map s₂) := Localization.inverts F (openSupport X U i).trW s₂ hs₂
  apply (cancel_epi (F.map s₂ ≫ F.map s₁)).mp
  calc
    (F.map s₂ ≫ F.map s₁) ≫ q₀ = F.map (t₂ ≫ s₀) ≫ q₀ := by
      rw [← F.map_comp, hden']
    _ = F.map (t₂ ≫ t₀) := by rw [F.map_comp, Category.assoc, hq₀, F.map_comp]
    _ = F.map (s₂ ≫ t₁) := hnum'
    _ = (F.map s₂ ≫ F.map s₁) ≫ q₁ := by
      rw [F.map_comp, Category.assoc, hq₁]

/-- An actual morphism invertible on a neighborhood of the complement is
invertible in the open-support localization. Both inverse identities are
checked on actual common refinements supplied by the germ calculus. -/
theorem map_isIso_of_germ_isIso {j : ℕ} (T : Geometry j) (hT : GermLocalization T)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (hN : (Set.range i)ᶜ ⊆ Set.range k)
    {B : Type u} [Category.{v} B] [Preadditive B]
    (F : TestCategory X.top ⥤ B) [F.Additive]
    (hF : F.IsLocalization (openSupport X U i).trW)
    {A A' : TestCategory X.top} (f : A ⟶ A')
    [IsIso (((T.inclusionDuality X).functor ⋙
      (T.localTheory.restrict X N k hk).functor).map f)] : IsIso (F.map f) := by
  let := hF
  let R := (T.inclusionDuality X).functor ⋙ (T.localTheory.restrict X N k hk).functor
  obtain ⟨V, l, hl, hV, C₀, s, t, hs, hsloc, ht⟩ :=
    (hT X U i hi N k hk hN).1 A' A (inv (R.map f))
  let L := (T.localTheory.restrict N V l hl).functor
  change L.map (R.map t) = L.map (R.map s) ≫ L.map (inv (R.map f)) at ht
  have htf : L.map (R.map (t ≫ f)) = L.map (R.map s) := by
    simp only [Functor.map_comp, ht, Functor.map_inv, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
  have htfF := map_eq_of_iterated_germ_eq T hT X U i hi N k hk V l hl hV F hF (t ≫ f) s htf
  let kv := k.comp l
  let hkv : Topology.IsOpenEmbedding kv := hk.comp hl
  let Rv := (T.inclusionDuality X).functor ⋙ (T.localTheory.restrict X V kv hkv).functor
  obtain ⟨e⟩ := T.localTheory.restrictionComposition X N V k l hk hl hkv
  let η : R ⋙ L ≅ Rv := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (T.inclusionDuality X).functor e.iso
  have : IsIso (Rv.map s) := (NatIso.isIso_map_iff η s).mp hsloc
  have : IsIso (R.map f) := inferInstance
  have hfRL : IsIso ((R ⋙ L).map f) := by
    change IsIso (L.map (R.map f))
    infer_instance
  have : IsIso (Rv.map f) := (NatIso.isIso_map_iff η f).mp hfRL
  have htfv : Rv.map t ≫ Rv.map f = Rv.map s := by
    rw [← Rv.map_comp]
    calc
      _ = η.inv.app C₀ ≫ L.map (R.map (t ≫ f)) ≫ η.hom.app A' :=
        (NatIso.naturality_1 η (t ≫ f)).symm
      _ = η.inv.app C₀ ≫ L.map (R.map s) ≫ η.hom.app A' := by rw [htf]
      _ = _ := NatIso.naturality_1 η s
  obtain ⟨W, m, hm, hW, C₁, s₁, t₁, hs₁, hs₁loc, ht₁⟩ :=
    (hT X U i hi V kv hkv hV).1 A C₀ (Rv.map f ≫ inv (Rv.map s))
  let M := (T.localTheory.restrict V W m hm).functor
  change M.map (Rv.map t₁) = M.map (Rv.map s₁) ≫
    M.map (Rv.map f ≫ inv (Rv.map s)) at ht₁
  simp only [Functor.map_comp] at ht₁
  have hden : M.map (Rv.map (t₁ ≫ s)) = M.map (Rv.map (s₁ ≫ f)) := by
    simp only [Functor.map_comp, ht₁, Functor.map_inv, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
  have hnum : M.map (Rv.map (t₁ ≫ t)) = M.map (Rv.map s₁) := by
    apply (cancel_mono (M.map (Rv.map f))).mp
    calc
      _ = M.map (Rv.map t₁) ≫ M.map (Rv.map t ≫ Rv.map f) := by
        simp only [Functor.map_comp, Category.assoc]
      _ = M.map (Rv.map t₁) ≫ M.map (Rv.map s) := by rw [htfv]
      _ = _ := by simpa only [Functor.map_comp] using hden
  have hdenF := map_eq_of_iterated_germ_eq T hT X U i hi V kv hkv W m hm hW
    F hF (t₁ ≫ s) (s₁ ≫ f) hden
  have hnumF := map_eq_of_iterated_germ_eq T hT X U i hi V kv hkv W m hm hW
    F hF (t₁ ≫ t) s₁ hnum
  have : IsIso (F.map s) := Localization.inverts F (openSupport X U i).trW s hs
  have : IsIso (F.map s₁) := Localization.inverts F (openSupport X U i).trW s₁ hs₁
  let r := inv (F.map s) ≫ F.map t
  have hr : r ≫ F.map f = 𝟙 _ := by
    dsimp only [r]
    rw [Category.assoc, ← F.map_comp, htfF, IsIso.inv_hom_id]
  have hl' : F.map f ≫ r = 𝟙 _ := by
    apply (cancel_epi (F.map s₁)).mp
    calc
      _ = (F.map s₁ ≫ F.map f) ≫ inv (F.map s) ≫ F.map t := by
        simp only [r, Category.assoc]
      _ = (F.map t₁ ≫ F.map s) ≫ inv (F.map s) ≫ F.map t := by
        rw [← F.map_comp, ← hdenF, F.map_comp]
      _ = F.map (t₁ ≫ t) := by simp only [Category.assoc, IsIso.hom_inv_id_assoc, F.map_comp]
      _ = F.map s₁ := hnumF
      _ = _ := (Category.comp_id _).symm
  exact ⟨⟨r, hl', hr⟩⟩

/-- The germ roof of a local isomorphism has both arrows invertible after
localization. Thus it yields an actual isomorphism between the quotient objects. -/
theorem exists_iso_germ_roof {j : ℕ} (T : Geometry j) (hT : GermLocalization T)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (hN : (Set.range i)ᶜ ⊆ Set.range k)
    {B : Type u} [Category.{v} B] [Preadditive B]
    (F : TestCategory X.top ⥤ B) [F.Additive]
    (hF : F.IsLocalization (openSupport X U i).trW) :
    let R := (T.inclusionDuality X).functor ⋙ (T.localTheory.restrict X N k hk).functor
    ∀ (A A' : TestCategory X.top) (a : R.obj A ≅ R.obj A'),
      ∃ (V : TestSpace) (l : C(V.top, N.top)) (hl : Topology.IsOpenEmbedding l),
        (Set.range i)ᶜ ⊆ Set.range (k.comp l) ∧
        ∃ (C₀ : TestCategory X.top) (s : C₀ ⟶ A) (t : C₀ ⟶ A'),
          (openSupport X U i).trW s ∧ IsIso (F.map t) ∧
          IsIso ((T.localTheory.restrict N V l hl).functor.map (R.map s)) ∧
          (T.localTheory.restrict N V l hl).functor.map (R.map t) =
            (T.localTheory.restrict N V l hl).functor.map (R.map s) ≫
              (T.localTheory.restrict N V l hl).functor.map a.hom := by
  intro R A A' a
  obtain ⟨V, l, hl, hV, C₀, s, t, hs, hsloc, ht⟩ :=
    (hT X U i hi N k hk hN).1 A A' a.hom
  let L := (T.localTheory.restrict N V l hl).functor
  have : IsIso (L.map (R.map s)) := hsloc
  have htloc : IsIso ((R ⋙ L).map t) := by
    change IsIso (L.map (R.map t))
    change L.map (R.map t) = L.map (R.map s) ≫ L.map a.hom at ht
    rw [ht]
    infer_instance
  obtain ⟨e⟩ := T.localTheory.restrictionComposition X N V k l hk hl (hk.comp hl)
  let η := Functor.associator (T.inclusionDuality X).functor
      (T.localTheory.restrict X N k hk).functor L ≪≫
    Functor.isoWhiskerLeft (T.inclusionDuality X).functor e.iso
  have : IsIso (((T.inclusionDuality X).functor ⋙
      (T.localTheory.restrict X V (k.comp l) (hk.comp hl)).functor).map t) :=
    (NatIso.isIso_map_iff η t).mp htloc
  exact ⟨V, l, hl, hV, C₀, s, t, hs,
    map_isIso_of_germ_isIso T hT X U i hi V (k.comp l) (hk.comp hl) hV F hF t, hsloc, ht⟩

end Submission.Obl.hs304_proper_germ_quotient_identity.GermMaps
