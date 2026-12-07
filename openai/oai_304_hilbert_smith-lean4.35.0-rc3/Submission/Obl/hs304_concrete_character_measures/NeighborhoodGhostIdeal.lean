import Submission.Obl.hs304_concrete_character_measures.NativeGerms
import Submission.Obl.hs304_concrete_character_measures.NativeGhostRestriction
import Submission.Obl.hs304_compact_character_class_covariance.NeighborhoodGhosts

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1500000

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_proper_germ_quotient_identity
open Submission.Obl.hs304_compact_character_class_covariance
open Submission.Obl.hs304_compact_source_germ_calculus
open NeighborhoodRoofs

noncomputable section

local instance ghostIdealDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance ghostIdealTests (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance ghostIdealLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance ghostIdealRestrictionAdditive {j : ℕ} (T : Geometry j)
    (X N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k) :
    (T.localTheory.restrict X N k hk).functor.Additive :=
  (T.localTheory.restrict X N k hk).additive

private theorem ghostIdealRange (X : TestSpace) (U : Opens X.top) :
    Set.range (openTestInclusion X U) = (U : Set X.top) := Subtype.range_coe

/-- Only the natural underlying comparison is used when two restrictions
are replaced by their composite. -/
def coreRestrictionCompositionIso {j : ℕ} (T : Geometry j) (X N V : TestSpace)
    (k : C(N.top, X.top)) (l : C(V.top, N.top))
    (hk : Topology.IsOpenEmbedding k) (hl : Topology.IsOpenEmbedding l) :
    restrictionFunctor T X N k hk ⋙ (T.localTheory.restrict N V l hl).functor ≅
      restrictionFunctor T X V (k.comp l) (hk.comp hl) :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
    (Classical.choice (T.localTheory.restrictionComposition X N V k l hk hl (hk.comp hl))).iso

/-- A roof can be expressed using a naturally isomorphic source functor. -/
theorem repAt_change_source {X : TestSpace} {B E E' : Type*}
    [Category* B] [Category* E] [Category* E']
    (F : TestCategory X.top ⥤ B) (R : TestCategory X.top ⥤ E)
    (L : E ⥤ E') (S : TestCategory X.top ⥤ E') (e : R ⋙ L ≅ S)
    {A A' : TestCategory X.top} {q : F.obj A ⟶ F.obj A'}
    {a : R.obj A ⟶ R.obj A'} (h : RepAt F R L q a) :
    RepAt F S (𝟭 E') q ((e.app A).inv ≫ L.map a ≫ (e.app A').hom) := by
  obtain ⟨M, s, t, hsF, hsR, ht, hq⟩ := h
  haveI := hsR
  haveI : IsIso ((R ⋙ L).map s) := hsR
  haveI : IsIso (S.map s) := (NatIso.isIso_map_iff e s).mp inferInstance
  refine ⟨M, s, t, hsF, inferInstance, ?_, hq⟩
  change S.map t = S.map s ≫ (e.app A).inv ≫ L.map a ≫ (e.app A').hom
  have hn := e.inv.naturality s
  change S.map s ≫ (e.app A).inv = (e.app M).inv ≫ L.map (R.map s) at hn
  rw [reassoc_of% hn]
  calc
    S.map t = (e.app M).inv ≫ L.map (R.map t) ≫ (e.app A').hom :=
      (NatIso.naturality_1 e t).symm
    _ = _ := by rw [ht]; simp only [Category.assoc]

/-- A literal roof square on a neighborhood gives the accepted germ
representation, using its identity shrinking. -/
theorem germRep_of_local_roof {j : ℕ} (T : Geometry j)
    (X : TestSpace) (U : Opens X.top) (Q : LocalizedTheory T X U)
    [hs : (supportIn T X U).IsTriangulated]
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (hN : (U : Set X.top)ᶜ ⊆ Set.range k)
    {A B M : TestCategory X.top}
    (s : M ⟶ A) (t : M ⟶ B)
    (q : Q.projection.functor.obj A ⟶ Q.projection.functor.obj B)
    (a : (restrictionFunctor T X N k hk).obj A ⟶
      (restrictionFunctor T X N k hk).obj B)
    (hsF : IsIso (Q.projection.functor.map s))
    (hsR : IsIso ((restrictionFunctor T X N k hk).map s))
    (ht : (restrictionFunctor T X N k hk).map t =
      (restrictionFunctor T X N k hk).map s ≫ a)
    (hq : Q.projection.functor.map s ≫ q = Q.projection.functor.map t) :
    GermRep T X (openTestSpace X U) (openTestInclusion X U)
      N k hk Q.projection.functor q a := by
  haveI := hsR
  let L := (T.localTheory.restrict N N (ContinuousMap.id N.top)
    Topology.IsOpenEmbedding.id).functor
  refine ⟨N, ContinuousMap.id N.top, Topology.IsOpenEmbedding.id, ?_, M, s, t,
    hsF, ?_, ?_, hq⟩
  · simpa only [ghostIdealRange, ContinuousMap.comp_id] using hN
  · change IsIso (L.map ((restrictionFunctor T X N k hk).map s))
    infer_instance
  · change L.map ((restrictionFunctor T X N k hk).map t) =
      L.map ((restrictionFunctor T X N k hk).map s) ≫ L.map a
    rw [ht, L.map_comp]

-- Generalized from this obligation's NativeGerms.trW_shrink_isIso,
-- originally o166/x0614/e93eb20, to a neighborhood supplied by the caller.
/-- A support denominator becomes invertible on a smaller part of any
neighborhood of the closed complement. -/
theorem trW_shrink_in_neighborhood {j : ℕ} (T : Geometry j)
    (X : TestSpace) (U : Opens X.top)
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (hN : (U : Set X.top)ᶜ ⊆ Set.range k)
    {M A : TestCategory X.top} (s : M ⟶ A) (hs : (supportIn T X U).trW s) :
    ∃ (V : TestSpace) (l : C(V.top, N.top)) (hl : Topology.IsOpenEmbedding l),
      (U : Set X.top)ᶜ ⊆ Set.range (k.comp l) ∧
      IsIso ((T.localTheory.restrict N V l hl).functor.map
        ((restrictionFunctor T X N k hk).map s)) := by
  have := testSpace_t2 X
  obtain ⟨Z, g, h, hTr, K, hK, hKU, hKz⟩ := hs
  let W : Opens N.top := ⟨{n | k n ∉ K}, (hK.isClosed.preimage k.continuous).isOpen_compl⟩
  let V := openTestSpace N W
  let l := openTestInclusion N W
  have hl := openTestInclusion_isOpenEmbedding N W
  refine ⟨V, l, hl, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy⟩ := hN hx
    exact ⟨⟨y, fun hyK => hx (hKU (hy ▸ hyK))⟩, hy⟩
  · letI := (T.inclusionDuality X).commShift
    letI := (T.localTheory.restrict X N k hk).commShift
    letI := (T.localTheory.restrict N V l hl).commShift
    have := inclusion_isTriangulated (T := T) X
    have := restrict_isTriangulated (T := T) X N k hk
    have := restrict_isTriangulated (T := T) N V l hl
    let F := restrictionFunctor T X N k hk ⋙ (T.localTheory.restrict N V l hl).functor
    have hF : F.mapTriangle.obj (Triangle.mk s g h) ∈ distTriang _ :=
      F.map_distinguished _ hTr
    have hzero : IsZero (F.obj Z) := by
      refine IsZero.of_full_of_faithful_of_isZero (localInclusion (T.localData V)) _ ?_
      let e : (localInclusion (T.localData V)).obj (F.obj Z) ≅
          (T.localTheory.ambientRestriction N V l hl).functor.obj
            ((T.localTheory.ambientRestriction X N k hk).functor.obj Z.obj) :=
        (T.localTheory.restrictionUnderlying N V l hl).app _ ≪≫
          (T.localTheory.ambientRestriction N V l hl).functor.mapIso
            ((T.localTheory.restrictionUnderlying X N k hk).app _ ≪≫
              (T.localTheory.ambientRestriction X N k hk).functor.mapIso
                ((localInclusion (T.localData X)).mapIso ((T.inclusionUnderlying X).app Z)))
      refine IsZero.of_iso ?_ e
      refine isZero_of_forall_stalkZero _ fun r v => ?_
      rw [stalkZero_restriction_iff, stalkZero_restriction_iff]
      exact (hKz _ v.property r).1
    exact (Triangle.isZero₃_iff_isIso₁ _ hF).1 hzero

/-- Any quotient arrow has an actual local representative after shrinking
inside a given neighborhood. -/
theorem quotient_arrow_local_representative {j : ℕ} (T : Geometry j)
    (X : TestSpace) (U : Opens X.top) (Q : LocalizedTheory T X U)
    [hs : (supportIn T X U).IsTriangulated]
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (hN : (U : Set X.top)ᶜ ⊆ Set.range k)
    {A B : TestCategory X.top} (q : Q.projection.functor.obj A ⟶ Q.projection.functor.obj B) :
    ∃ (V : TestSpace) (l : C(V.top, N.top)) (hl : Topology.IsOpenEmbedding l)
      (a : (restrictionFunctor T X V (k.comp l) (hk.comp hl)).obj A ⟶
        (restrictionFunctor T X V (k.comp l) (hk.comp hl)).obj B),
      (U : Set X.top)ᶜ ⊆ Set.range (k.comp l) ∧
      GermRep T X (openTestSpace X U) (openTestInclusion X U)
        V (k.comp l) (hk.comp hl) Q.projection.functor q a := by
  let F := Q.projection.functor
  letI := projection_isLocalization T X U Q
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction F (supportIn T X U).trW q
  have hφsq : F.map φ.s ≫ q = F.map φ.f := by
    rw [hφ]
    exact φ.map_s_comp_map F (Localization.inverts F (supportIn T X U).trW)
  obtain ⟨V, l, hl, hV, hsR⟩ := trW_shrink_in_neighborhood T X U N k hk hN φ.s φ.hs
  let e := coreRestrictionCompositionIso T X N V k l hk hl
  let R := restrictionFunctor T X V (k.comp l) (hk.comp hl)
  haveI : IsIso (R.map φ.s) := (NatIso.isIso_map_iff e φ.s).mp hsR
  haveI : IsIso (F.map φ.s) := Localization.inverts F (supportIn T X U).trW φ.s φ.hs
  let a := inv (R.map φ.s) ≫ R.map φ.f
  refine ⟨V, l, hl, a, hV, germRep_of_local_roof T X U Q V (k.comp l) (hk.comp hl)
    hV φ.s φ.f q a inferInstance inferInstance ?_ hφsq⟩
  change R.map φ.f = R.map φ.s ≫ inv (R.map φ.s) ≫ R.map φ.f
  rw [IsIso.hom_inv_id_assoc]

/-- A ghost representative and any other quotient arrow can be represented
on one neighborhood, retaining the ghost condition on the first arrow. -/
theorem quotient_ghost_companion {j : ℕ} (T : Geometry j)
    (X : TestSpace) (U : Opens X.top) (Q : LocalizedTheory T X U)
    [hs : (supportIn T X U).IsTriangulated]
    (A : TestCategory X.top) (q r : End (Q.projection.functor.obj A))
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (a : End ((restrictionFunctor T X N k hk).obj A))
    (hq : GermRep T X (openTestSpace X U) (openTestInclusion X U)
      N k hk Q.projection.functor q a)
    (ha : ∀ d : ℤ, (localInclusion (T.localData N) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf N.top) d).map a = 0) :
    ∃ (W : TestSpace) (kw : C(W.top, X.top)) (hkw : Topology.IsOpenEmbedding kw)
      (aq ar : End ((restrictionFunctor T X W kw hkw).obj A)),
      (U : Set X.top)ᶜ ⊆ Set.range kw ∧
      GermRep T X (openTestSpace X U) (openTestInclusion X U)
        W kw hkw Q.projection.functor q aq ∧
      GermRep T X (openTestSpace X U) (openTestInclusion X U)
        W kw hkw Q.projection.functor r ar ∧
      ∀ d : ℤ, (localInclusion (T.localData W) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf W.top) d).map aq = 0 := by
  obtain ⟨V, l, hl, hV, hrep⟩ := hq
  have hV' : (U : Set X.top)ᶜ ⊆ Set.range (k.comp l) := by
    simpa only [ghostIdealRange] using hV
  obtain ⟨W, m, hm, ar, hW, hr⟩ :=
    quotient_arrow_local_representative T X U Q V (k.comp l) (hk.comp hl) hV' r
  let R := restrictionFunctor T X N k hk
  let L := (T.localTheory.restrict N V l hl).functor
  let P := (T.localTheory.restrict V W m hm).functor
  let J := L ⋙ P
  let S := restrictionFunctor T X W ((k.comp l).comp m) ((hk.comp hl).comp hm)
  let e : R ⋙ J ≅ S :=
    (Functor.associator R L P).symm ≪≫
      Functor.isoWhiskerRight (coreRestrictionCompositionIso T X N V k l hk hl) P ≪≫
        coreRestrictionCompositionIso T X V W (k.comp l) m (hk.comp hl) hm
  let aq := (e.app A).inv ≫ J.map a ≫ (e.app A).hom
  have hrep' : RepAt Q.projection.functor S (𝟭 _) q aq :=
    repAt_change_source Q.projection.functor R J S e (hrep.restrict P J (Iso.refl _))
  obtain ⟨M, s, t, hsF, hsS, ht, hqeq⟩ := hrep'
  have hq' := germRep_of_local_roof T X U Q W ((k.comp l).comp m)
    ((hk.comp hl).comp hm) hW s t q aq hsF hsS ht hqeq
  refine ⟨W, (k.comp l).comp m, (hk.comp hl).comp hm, aq, ar, hW, hq', hr, ?_⟩
  have hL := nativeRestriction_homology_map_zero T N V l hl _ a ha
  have hP := nativeRestriction_homology_map_zero T V W m hm _ (L.map a) hL
  intro d
  let H := localInclusion (T.localData W) ⋙
    DerivedCategory.Plus.homologyFunctor (RealSheaf W.top) d
  change H.map ((e.app A).inv ≫ J.map a ≫ (e.app A).hom) = 0
  have hz : H.map (J.map a) = 0 := hP d
  simp only [H.map_comp, hz, comp_zero, zero_comp]

/-- An actual quotient arrow represented by a cohomologically zero map
near the closed complement. -/
def HasGhostNeighborhood {j : ℕ} (T : Geometry j) (X : TestSpace)
    (U : Opens X.top) (Q : LocalizedTheory T X U)
    [hs : (supportIn T X U).IsTriangulated]
    (A : TestCategory X.top) (q : End (Q.projection.functor.obj A)) : Prop :=
  ∃ (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k),
    (U : Set X.top)ᶜ ⊆ Set.range k ∧
    ∃ a : End ((restrictionFunctor T X N k hk).obj A),
      GermRep T X (openTestSpace X U) (openTestInclusion X U)
        N k hk Q.projection.functor q a ∧
      ∀ d : ℤ, (localInclusion (T.localData N) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf N.top) d).map a = 0

variable {j : ℕ} {T : Geometry j} {X : TestSpace} {U : Opens X.top}
    {Q : LocalizedTheory T X U} [hs : (supportIn T X U).IsTriangulated]
    {A : TestCategory X.top}

/-- Multiplication on the right by an arbitrary quotient arrow preserves
the existence of a ghost neighborhood. -/
theorem HasGhostNeighborhood.comp_right (hT : GermLocalization T)
    {q : End (Q.projection.functor.obj A)}
    (hq : HasGhostNeighborhood T X U Q A q) (r : End (Q.projection.functor.obj A)) :
    HasGhostNeighborhood T X U Q A (q ≫ r) := by
  obtain ⟨N, k, hk, _, a, hqa, ha⟩ := hq
  obtain ⟨W, kw, hkw, aq, ar, hW, hq', hr', haq⟩ :=
    quotient_ghost_companion T X U Q A q r N k hk a hqa ha
  have hW' : (Set.range (openTestInclusion X U))ᶜ ⊆ Set.range kw := by
    simpa only [ghostIdealRange] using hW
  letI := Q.projection.additive
  have hcomp := NeighborhoodRoofs.comp T hT X (openTestSpace X U)
    (openTestInclusion X U) (openTestInclusion_isOpenEmbedding X U) W kw hkw hW'
    Q.projection.functor (projection_isLocalization_openSupport T X U Q) hq' hr'
  refine ⟨W, kw, hkw, hW, aq ≫ ar, hcomp, ?_⟩
  intro d
  rw [Functor.map_comp, haq d, zero_comp]

/-- The corresponding left multiplication assertion uses the same local
representatives; no lift of the multiplier to the whole puncture is needed. -/
theorem HasGhostNeighborhood.comp_left (hT : GermLocalization T)
    {q : End (Q.projection.functor.obj A)}
    (hq : HasGhostNeighborhood T X U Q A q) (r : End (Q.projection.functor.obj A)) :
    HasGhostNeighborhood T X U Q A (r ≫ q) := by
  obtain ⟨N, k, hk, _, a, hqa, ha⟩ := hq
  obtain ⟨W, kw, hkw, aq, ar, hW, hq', hr', haq⟩ :=
    quotient_ghost_companion T X U Q A q r N k hk a hqa ha
  have hW' : (Set.range (openTestInclusion X U))ᶜ ⊆ Set.range kw := by
    simpa only [ghostIdealRange] using hW
  letI := Q.projection.additive
  have hcomp := NeighborhoodRoofs.comp T hT X (openTestSpace X U)
    (openTestInclusion X U) (openTestInclusion_isOpenEmbedding X U) W kw hkw hW'
    Q.projection.functor (projection_isLocalization_openSupport T X U Q) hr' hq'
  refine ⟨W, kw, hkw, hW, ar ≫ aq, hcomp, ?_⟩
  intro d
  rw [Functor.map_comp, haq d, comp_zero]

/-- The accepted bounded-ghost criterion applies to every member of this
collection, on its actual representing neighborhood. -/
theorem HasGhostNeighborhood.isNilpotent (hT : GermLocalization T)
    {q : End (Q.projection.functor.obj A)}
    (hq : HasGhostNeighborhood T X U Q A q) : IsNilpotent q := by
  obtain ⟨N, k, hk, hN, a, hqa, ha⟩ := hq
  exact quotient_isNilpotent_of_neighborhood_cohomology T hT X U Q N k hk hN A q a hqa ha

/-- Arbitrary sandwiches of a locally ghost quotient arrow are nilpotent. -/
theorem HasGhostNeighborhood.sandwich_isNilpotent (hT : GermLocalization T)
    {q : End (Q.projection.functor.obj A)}
    (hq : HasGhostNeighborhood T X U Q A q)
    (r s : End (Q.projection.functor.obj A)) :
    IsNilpotent (R := End (Q.projection.functor.obj A)) (r ≫ q ≫ s) := by
  simpa only [Category.assoc] using ((hq.comp_left hT r).comp_right hT s).isNilpotent hT

end
end Submission.Obl.hs304_concrete_character_measures
