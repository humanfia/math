import Submission.Obl.hs304_proper_germ_quotient_identity.Naturality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1500000

namespace Submission.Obl.hs304_compact_character_class_covariance.NeighborhoodRoofs

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_proper_germ_quotient_identity

noncomputable section

universe u v

local instance neighborhoodRoofTests (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance neighborhoodRoofLocal {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated

/-- The actual core-to-local restriction on the selected neighborhood. -/
abbrev restrictionFunctor {j : ℕ} (T : Geometry j) (X N : TestSpace)
    (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k) :
    TestCategory X.top ⥤ LocalCategory (T.localData N) :=
  (T.inclusionDuality X).functor ⋙ (T.localTheory.restrict X N k hk).functor

variable {j : ℕ} (T : Geometry j) (hT : GermLocalization T)
  (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
  (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
  (hN : (Set.range i)ᶜ ⊆ Set.range k)
  {B : Type u} [Category.{v} B] [Preadditive B]
  (F : TestCategory X.top ⥤ B) [F.Additive]
  (hF : F.IsLocalization (openSupport X U i).trW)

local instance neighborhoodRoofInclusionAdditive : (T.inclusionDuality X).functor.Additive := (T.inclusionDuality X).additive
local instance neighborhoodRoofRestrictionAdditive (Y Z : TestSpace) (f : C(Z.top, Y.top)) (hf : Topology.IsOpenEmbedding f) :
    (T.localTheory.restrict Y Z f hf).functor.Additive :=
  (T.localTheory.restrict Y Z f hf).additive


include hT hi hN hF in
/-- A germ on an arbitrary complement neighborhood determines at most one
arrow in the actual open-support localization. -/
theorem unique {A A' : TestCategory X.top} {q q' : F.obj A ⟶ F.obj A'}
    {a : (restrictionFunctor T X N k hk).obj A ⟶ (restrictionFunctor T X N k hk).obj A'}
    (hq : GermRep T X U i N k hk F q a)
    (hq' : GermRep T X U i N k hk F q' a) : q = q' := by
  simpa only [F.map_id, Category.comp_id, Category.id_comp] using
    (germRep_square T hT X U i hi N k hk hN F hF (𝟙 A) (𝟙 A') hq hq' (by simp))

include hN in
/-- An actual core map is represented by its literal identity roof on any
neighborhood of the closed complement. -/
theorem on_map {A A' : TestCategory X.top} (f : A ⟶ A') :
    GermRep T X U i N k hk F (F.map f) ((restrictionFunctor T X N k hk).map f) := by
  refine ⟨N, ContinuousMap.id N.top, Topology.IsOpenEmbedding.id, ?_, A, 𝟙 A, f, ?_, ?_, ?_, ?_⟩
  · simpa only [ContinuousMap.comp_id] using hN
  · rw [F.map_id]
    infer_instance
  · simp only [restrictionFunctor, Functor.comp_map, Functor.map_id]
    infer_instance
  · let L := (T.localTheory.restrict N N (ContinuousMap.id N.top) Topology.IsOpenEmbedding.id).functor
    change L.map ((restrictionFunctor T X N k hk).map f) =
      L.map ((restrictionFunctor T X N k hk).map (𝟙 A)) ≫
        L.map ((restrictionFunctor T X N k hk).map f)
    rw [(restrictionFunctor T X N k hk).map_id, L.map_id, Category.id_comp]
  · simp only [F.map_id, Category.id_comp]

include hN in
theorem zero (A A' : TestCategory X.top) :
    GermRep T X U i N k hk F (0 : F.obj A ⟶ F.obj A') (0 : (restrictionFunctor T X N k hk).obj A ⟶ (restrictionFunctor T X N k hk).obj A') := by
  simpa only [Functor.map_zero] using on_map T X U i N k hk hN F (0 : A ⟶ A')

include hN in
theorem one (A : TestCategory X.top) :
    GermRep T X U i N k hk F (𝟙 (F.obj A)) (𝟙 ((restrictionFunctor T X N k hk).obj A)) := by
  simpa only [F.map_id, (restrictionFunctor T X N k hk).map_id] using on_map T X U i N k hk hN F (𝟙 A)

include hT hi hN hF in
/-- Composing two actual quotient roofs composes their local representatives.
The middle comparison is cleared by the accepted source germ calculus. -/
theorem comp {A₀ A₁ A₂ : TestCategory X.top}
    {q₀ : F.obj A₀ ⟶ F.obj A₁} {q₁ : F.obj A₁ ⟶ F.obj A₂}
    {a₀ : (restrictionFunctor T X N k hk).obj A₀ ⟶ (restrictionFunctor T X N k hk).obj A₁} {a₁ : (restrictionFunctor T X N k hk).obj A₁ ⟶ (restrictionFunctor T X N k hk).obj A₂}
    (hq₀ : GermRep T X U i N k hk F q₀ a₀)
    (hq₁ : GermRep T X U i N k hk F q₁ a₁) :
    GermRep T X U i N k hk F (q₀ ≫ q₁) (a₀ ≫ a₁) := by
  obtain ⟨V, l, hl, hV, hr₀, hr₁⟩ := common_reps T X U i N k hk hN F hq₀ hq₁
  obtain ⟨M₀, s₀, t₀, hs₀F, hs₀R, ht₀, hq₀eq⟩ := hr₀
  obtain ⟨M₁, s₁, t₁, hs₁F, hs₁R, ht₁, hq₁eq⟩ := hr₁
  let L := (T.localTheory.restrict N V l hl).functor
  let R' := (restrictionFunctor T X N k hk) ⋙ L
  let kv := k.comp l
  let hkv : Topology.IsOpenEmbedding kv := hk.comp hl
  let Rv := (T.inclusionDuality X).functor ⋙ (T.localTheory.restrict X V kv hkv).functor
  let e : R' ≅ Rv := Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
    (Classical.choice (T.localTheory.restrictionComposition X N V k l hk hl hkv)).iso
  haveI := hs₀F
  haveI : IsIso (R'.map s₀) := hs₀R
  haveI : IsIso (R'.map s₁) := hs₁R
  haveI : IsIso (Rv.map s₁) := (NatIso.isIso_map_iff e s₁).mp hs₁R
  let d := Rv.map t₀ ≫ inv (Rv.map s₁)
  obtain ⟨W, m, hm, hW, M₂, s₂, t₂, hs₂, hs₂R, ht₂⟩ :=
    (hT X U i hi V kv hkv hV).1 M₀ M₁ d
  let P := (T.localTheory.restrict V W m hm).functor
  let J := L ⋙ P
  let H := R' ⋙ P
  let eP := Functor.isoWhiskerRight e P
  haveI := hF
  haveI : IsIso (F.map s₂) := Localization.inverts F (openSupport X U i).trW s₂ hs₂
  haveI : IsIso (H.map s₂) := (NatIso.isIso_map_iff eP s₂).mpr hs₂R
  haveI : IsIso (H.map s₀) := by
    change IsIso (P.map (R'.map s₀))
    infer_instance
  change P.map (Rv.map t₂) = P.map (Rv.map s₂) ≫ P.map d at ht₂
  have hden : (Rv ⋙ P).map (t₂ ≫ s₁) = (Rv ⋙ P).map (s₂ ≫ t₀) := by
    simp only [Functor.comp_map, Functor.map_comp, ht₂, d, Functor.map_inv,
      Category.assoc, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id]
  have hdenF := GermMaps.map_eq_of_iterated_germ_eq T hT X U i hi V kv hkv
    W m hm hW F hF (t₂ ≫ s₁) (s₂ ≫ t₀) hden
  have hdenH : H.map (t₂ ≫ s₁) = H.map (s₂ ≫ t₀) := by
    rw [← NatIso.naturality_1 eP.symm (t₂ ≫ s₁),
      ← NatIso.naturality_1 eP.symm (s₂ ≫ t₀), hden]
  have ht₀H : H.map t₀ = H.map s₀ ≫ J.map a₀ := by
    simpa only [H, R', J, L, restrictionFunctor, Functor.comp_map, Functor.map_comp] using congrArg P.map ht₀
  have ht₁H : H.map t₁ = H.map s₁ ≫ J.map a₁ := by
    simpa only [H, R', J, L, restrictionFunctor, Functor.comp_map, Functor.map_comp] using congrArg P.map ht₁
  have hrep : RepAt F (restrictionFunctor T X N k hk) J (q₀ ≫ q₁) (a₀ ≫ a₁) := by
    refine ⟨M₂, s₂ ≫ s₀, t₂ ≫ t₁, ?_, ?_, ?_, ?_⟩
    · rw [F.map_comp]
      infer_instance
    · change IsIso (H.map (s₂ ≫ s₀))
      rw [H.map_comp]
      infer_instance
    · change H.map (t₂ ≫ t₁) = H.map (s₂ ≫ s₀) ≫ J.map (a₀ ≫ a₁)
      calc
        _ = H.map t₂ ≫ H.map s₁ ≫ J.map a₁ := by
          simp only [H.map_comp, ht₁H, Category.assoc]
        _ = H.map s₂ ≫ H.map t₀ ≫ J.map a₁ := by
          rw [← Category.assoc, ← H.map_comp, hdenH, H.map_comp, Category.assoc]
        _ = _ := by rw [ht₀H, H.map_comp, J.map_comp]; simp only [Category.assoc]
    · calc
        F.map (s₂ ≫ s₀) ≫ (q₀ ≫ q₁) = F.map (s₂ ≫ t₀) ≫ q₁ := by
          simp only [F.map_comp, Category.assoc, reassoc_of% hq₀eq]
        _ = F.map (t₂ ≫ s₁) ≫ q₁ := by rw [hdenF]
        _ = F.map (t₂ ≫ t₁) := by simp only [F.map_comp, Category.assoc, hq₁eq]
  refine ⟨W, l.comp m, hl.comp hm, ?_, ?_⟩
  · simpa only [kv, ContinuousMap.comp_assoc] using hW
  · exact hrep.restrict (𝟭 _) (T.localTheory.restrict N W (l.comp m) (hl.comp hm)).functor
      (Functor.rightUnitor J ≪≫
        (Classical.choice (T.localTheory.restrictionComposition N V W l m hl hm (hl.comp hm))).iso)

/-- Negating the numerator negates both representatives of the same roof. -/
theorem neg {A A' : TestCategory X.top} {q : F.obj A ⟶ F.obj A'}
    {a : (restrictionFunctor T X N k hk).obj A ⟶ (restrictionFunctor T X N k hk).obj A'} (hq : GermRep T X U i N k hk F q a) :
    GermRep T X U i N k hk F (-q) (-a) := by
  obtain ⟨V, l, hl, hV, M, s, t, hsF, hsR, ht, he⟩ := hq
  let L := (T.localTheory.restrict N V l hl).functor
  refine ⟨V, l, hl, hV, M, s, -t, hsF, hsR, ?_, ?_⟩
  · simp only [Functor.map_neg, ht, Preadditive.comp_neg]
  · simp only [Functor.map_neg, Preadditive.comp_neg, he]

include hT hi hN hF in
/-- Addition of local representatives is addition in the actual quotient.
A common denominator is supplied by the same accepted germ calculus. -/
theorem add {A A' : TestCategory X.top}
    {q₀ q₁ : F.obj A ⟶ F.obj A'} {a₀ a₁ : (restrictionFunctor T X N k hk).obj A ⟶ (restrictionFunctor T X N k hk).obj A'}
    (hq₀ : GermRep T X U i N k hk F q₀ a₀)
    (hq₁ : GermRep T X U i N k hk F q₁ a₁) :
    GermRep T X U i N k hk F (q₀ + q₁) (a₀ + a₁) := by
  obtain ⟨V, l, hl, hV, hr₀, hr₁⟩ := common_reps T X U i N k hk hN F hq₀ hq₁
  obtain ⟨M₀, s₀, t₀, hs₀F, hs₀R, ht₀, hq₀eq⟩ := hr₀
  obtain ⟨M₁, s₁, t₁, hs₁F, hs₁R, ht₁, hq₁eq⟩ := hr₁
  let L := (T.localTheory.restrict N V l hl).functor
  let R' := (restrictionFunctor T X N k hk) ⋙ L
  let kv := k.comp l
  let hkv : Topology.IsOpenEmbedding kv := hk.comp hl
  let Rv := (T.inclusionDuality X).functor ⋙ (T.localTheory.restrict X V kv hkv).functor
  let e : R' ≅ Rv := Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
    (Classical.choice (T.localTheory.restrictionComposition X N V k l hk hl hkv)).iso
  haveI := hs₀F
  haveI : IsIso (R'.map s₀) := hs₀R
  haveI : IsIso (R'.map s₁) := hs₁R
  haveI : IsIso (Rv.map s₁) := (NatIso.isIso_map_iff e s₁).mp hs₁R
  let d := Rv.map s₀ ≫ inv (Rv.map s₁)
  obtain ⟨W, m, hm, hW, M₂, s₂, t₂, hs₂, hs₂R, ht₂⟩ :=
    (hT X U i hi V kv hkv hV).1 M₀ M₁ d
  let P := (T.localTheory.restrict V W m hm).functor
  let J := L ⋙ P
  let H := R' ⋙ P
  let eP := Functor.isoWhiskerRight e P
  haveI := hF
  haveI : IsIso (F.map s₂) := Localization.inverts F (openSupport X U i).trW s₂ hs₂
  haveI : IsIso (H.map s₂) := (NatIso.isIso_map_iff eP s₂).mpr hs₂R
  haveI : IsIso (H.map s₀) := by
    change IsIso (P.map (R'.map s₀))
    infer_instance
  change P.map (Rv.map t₂) = P.map (Rv.map s₂) ≫ P.map d at ht₂
  have hden : (Rv ⋙ P).map (t₂ ≫ s₁) = (Rv ⋙ P).map (s₂ ≫ s₀) := by
    simp only [Functor.comp_map, Functor.map_comp, ht₂, d, Functor.map_inv,
      Category.assoc, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id]
  have hdenF := GermMaps.map_eq_of_iterated_germ_eq T hT X U i hi V kv hkv
    W m hm hW F hF (t₂ ≫ s₁) (s₂ ≫ s₀) hden
  have hdenH : H.map (t₂ ≫ s₁) = H.map (s₂ ≫ s₀) := by
    rw [← NatIso.naturality_1 eP.symm (t₂ ≫ s₁),
      ← NatIso.naturality_1 eP.symm (s₂ ≫ s₀), hden]
  have ht₀H : H.map t₀ = H.map s₀ ≫ J.map a₀ := by
    simpa only [H, R', J, L, restrictionFunctor, Functor.comp_map, Functor.map_comp] using congrArg P.map ht₀
  have ht₁H : H.map t₁ = H.map s₁ ≫ J.map a₁ := by
    simpa only [H, R', J, L, restrictionFunctor, Functor.comp_map, Functor.map_comp] using congrArg P.map ht₁
  have hrep : RepAt F (restrictionFunctor T X N k hk) J (q₀ + q₁) (a₀ + a₁) := by
    refine ⟨M₂, s₂ ≫ s₀, (s₂ ≫ t₀) + (t₂ ≫ t₁), ?_, ?_, ?_, ?_⟩
    · rw [F.map_comp]
      infer_instance
    · change IsIso (H.map (s₂ ≫ s₀))
      rw [H.map_comp]
      infer_instance
    · change H.map ((s₂ ≫ t₀) + (t₂ ≫ t₁)) = H.map (s₂ ≫ s₀) ≫ J.map (a₀ + a₁)
      rw [H.map_add, J.map_add, Preadditive.comp_add]
      apply congrArg₂ (· + ·)
      · simp only [H.map_comp, ht₀H, Category.assoc]
      · rw [H.map_comp, ht₁H, ← Category.assoc, ← H.map_comp, hdenH]
    · calc
        F.map (s₂ ≫ s₀) ≫ (q₀ + q₁) = F.map (s₂ ≫ t₀) + F.map (s₂ ≫ s₀) ≫ q₁ := by
          simp only [Preadditive.comp_add, F.map_comp, Category.assoc, hq₀eq]
        _ = F.map (s₂ ≫ t₀) + F.map (t₂ ≫ s₁) ≫ q₁ := by rw [hdenF]
        _ = F.map ((s₂ ≫ t₀) + (t₂ ≫ t₁)) := by
          simp only [F.map_add, F.map_comp, Category.assoc, hq₁eq]
  refine ⟨W, l.comp m, hl.comp hm, ?_, ?_⟩
  · simpa only [kv, ContinuousMap.comp_assoc] using hW
  · exact hrep.restrict (𝟭 _) (T.localTheory.restrict N W (l.comp m) (hl.comp hm)).functor
      (Functor.rightUnitor J ≪≫
        (Classical.choice (T.localTheory.restrictionComposition N V W l m hl hm (hl.comp hm))).iso)

include hT hi hN hF in
theorem sub {A A' : TestCategory X.top}
    {q₀ q₁ : F.obj A ⟶ F.obj A'} {a₀ a₁ : (restrictionFunctor T X N k hk).obj A ⟶ (restrictionFunctor T X N k hk).obj A'}
    (hq₀ : GermRep T X U i N k hk F q₀ a₀)
    (hq₁ : GermRep T X U i N k hk F q₁ a₁) :
    GermRep T X U i N k hk F (q₀ - q₁) (a₀ - a₁) := by
  simpa only [sub_eq_add_neg] using
    add T hT X U i hi N k hk hN F hF hq₀ (neg T X U i N k hk F hq₁)

include hT hi hN hF in
/-- Powers of arbitrary neighborhood representatives remain represented by
the corresponding powers of the same actual quotient endomorphism. -/
theorem pow {A : TestCategory X.top} {q : End (F.obj A)} {a : End ((restrictionFunctor T X N k hk).obj A)}
    (hq : GermRep T X U i N k hk F q a) (n : ℕ) :
    GermRep T X U i N k hk F (q ^ n) (a ^ n) := by
  induction n with
  | zero => exact one T X U i N k hk hN F A
  | succ n ih =>
      rw [pow_succ, pow_succ]
      exact comp T hT X U i hi N k hk hN F hF hq ih

include hT hi hN hF in
/-- A nilpotent local representative makes the actual quotient
endomorphism nilpotent, even if it has no extension to the whole puncture. -/
theorem isNilpotent {A : TestCategory X.top} {q : End (F.obj A)} {a : End ((restrictionFunctor T X N k hk).obj A)}
    (hq : GermRep T X U i N k hk F q a) (ha : IsNilpotent a) : IsNilpotent q := by
  obtain ⟨n, hn⟩ := ha
  refine ⟨n, ?_⟩
  have hrep := pow T hT X U i hi N k hk hN F hF hq n
  rw [hn] at hrep
  exact unique T hT X U i hi N k hk hN F hF hrep (zero T X U i N k hk hN F A A)

end
end Submission.Obl.hs304_compact_character_class_covariance.NeighborhoodRoofs
