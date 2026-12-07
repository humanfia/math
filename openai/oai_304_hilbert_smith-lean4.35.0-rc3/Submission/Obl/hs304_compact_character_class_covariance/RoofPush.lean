import Submission.Obl.hs304_compact_source_germ_calculus.CutoffClosure
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.CutoffPushRestriction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace Topology Set
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance roofPushDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance roofPushTests (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance roofPushLocal {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated
local instance roofPushSourceRestriction {X Y : TopCat.{0}} (f : X ⟶ Y) (U : Opens Y) :
    (sourcePreimageRestriction ℝ f U).Additive where
  map_add := by intros; rfl
local instance roofPushTargetRestriction {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).Additive where
  map_add := by intros; rfl

/-- The largest target open whose preimage lies in the source open.
Adapted from o004/x0111, 35b1843, hs304_local_exclusion/CovarianceNeighborhood.lean. -/
def roofTargetOpen {X Y : TopCat.{0}} (f : X ⟶ Y) (hf : IsClosedMap f)
    (N : Opens X) : Opens Y :=
  ⟨Set.kernImage f N, (isClosedMap_iff_kernImage.mp hf) N.isOpen⟩

theorem mem_roofTargetOpen {X Y : TopCat.{0}} (f : X ⟶ Y) (hf : IsClosedMap f)
    (N : Opens X) (y : Y) (h : f ⁻¹' {y} ⊆ N) : y ∈ roofTargetOpen f hf N := by
  intro x hx
  exact h (by simpa using hx)

/-- Proper shrinking and actual open base change transport a denominator
invertible near a whole source fiber to a target neighborhood. -/
theorem derivedPush_isIso_on_roofTargetOpen {X Y : TopCat.{0}}
    (f : X ⟶ Y) (hf : IsClosedMap f) (N : Opens X)
    {A B : Ambient X} (s : A ⟶ B) (hs : IsIso ((restrictTo N).map s)) :
    IsIso ((restrictTo (roofTargetOpen f hf N)).map ((derivedPush f).map s)) := by
  have hpre : (Opens.map f).obj (roofTargetOpen f hf N) ≤ N :=
    (Set.subset_kernImage_iff (f := f)).mp (Set.Subset.rfl :
      (roofTargetOpen f hf N : Set Y) ⊆ Set.kernImage f (N : Set X))
  haveI : IsIso ((sourcePreimageRestriction ℝ f (roofTargetOpen f hf N)).rightDerivedFunctorPlus.map s) :=
    isIso_restrictTo_of_le s hpre hs
  exact Poly.derivedPush_isIso_on_open_of_source f (roofTargetOpen f hf N) s

/-- Invertibility of the specified local germ is invertibility of actual
derived restriction; only the pinned underlying comparison is used. -/
theorem germFunctor_map_isIso_iff {j : ℕ} (T : Geometry j)
    (X N : TestSpace) (k : C(N.top, X.top)) (hk : IsOpenEmbedding k)
    {A B : TestCategory X.top} (s : A ⟶ B) :
    IsIso ((germFunctor T X N k hk).map s) ↔
      IsIso ((derivedRestriction (TopCat.ofHom k) hk).map s.hom) := by
  have h := NatIso.isIso_map_iff (germFunctorIso T X N k hk) s
  change IsIso ((localInclusion (T.localData N)).map
      ((germFunctor T X N k hk).map s)) ↔ _ at h
  constructor
  · intro hs
    letI := hs
    exact h.mp (by infer_instance)
  · intro hs
    haveI := h.mpr hs
    exact isIso_of_fully_faithful (localInclusion (T.localData N)) _

/-- A germ denominator supplied on an arbitrary open embedding is
invertible over its literal open range. -/
theorem germFunctor_map_isIso_on_range {j : ℕ} (T : Geometry j)
    (X N : TestSpace) (k : C(N.top, X.top)) (hk : IsOpenEmbedding k)
    {A B : TestCategory X.top} (s : A ⟶ B)
    (hs : IsIso ((germFunctor T X N k hk).map s)) :
    IsIso ((restrictTo (⟨Set.range k, hk.isOpen_range⟩ : Opens X.top)).map s.hom) := by
  obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle s.hom
  have hkiso := (germFunctor_map_isIso_iff T X N k hk s).mp hs
  have hzero := (isIso_derivedRestriction_map_iff (TopCat.ofHom k) hk _ hT).mp hkiso
  apply (isIso_derivedRestriction_map_iff _ _ _ hT).mpr
  intro x q
  obtain ⟨n, hn⟩ := x.2
  change StalkZero X.top C x.1 q
  rw [← hn]
  exact hzero n q

/-- Successive supplied restrictions agree up to their supplied comparison.
Its value need not be identified with any canonical ambient comparison. -/
def germFunctor_compIso {j : ℕ} (T : Geometry j)
    (X N V : TestSpace) (k : C(N.top, X.top)) (l : C(V.top, N.top))
    (hk : IsOpenEmbedding k) (hl : IsOpenEmbedding l) :
    germFunctor T X N k hk ⋙ (T.localTheory.restrict N V l hl).functor ≅
      germFunctor T X V (k.comp l) (hk.comp hl) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (T.inclusionDuality X).functor
      (Classical.choice (T.localTheory.restrictionComposition X N V k l hk hl (hk.comp hl))).iso

/-- A denominator from the exact nested restriction in GermLocalization
is an actual denominator on the range of the composite embedding. -/
theorem germFunctor_comp_map_isIso_on_range {j : ℕ} (T : Geometry j)
    (X N V : TestSpace) (k : C(N.top, X.top)) (l : C(V.top, N.top))
    (hk : IsOpenEmbedding k) (hl : IsOpenEmbedding l)
    {A B : TestCategory X.top} (s : A ⟶ B)
    (hs : IsIso ((T.localTheory.restrict N V l hl).functor.map
      ((germFunctor T X N k hk).map s))) :
    IsIso ((restrictTo
      (⟨Set.range (k.comp l), (hk.comp hl).isOpen_range⟩ : Opens X.top)).map s.hom) := by
  have h := (NatIso.isIso_map_iff (germFunctor_compIso T X N V k l hk hl) s).mp hs
  exact germFunctor_map_isIso_on_range T X V (k.comp l) (hk.comp hl) s h

/-- The actual direct image of a core germ denominator is invertible near
the target point whenever the germ neighborhood contains its entire fiber. -/
theorem derivedPush_isIso_near_of_germ {j : ℕ} (T : Geometry j)
    (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsClosedMap f)
    (y : Y.top) (N : TestSpace) (k : C(N.top, X.top)) (hk : IsOpenEmbedding k)
    (hfiber : f ⁻¹' {y} ⊆ Set.range k)
    {A B : TestCategory X.top} (s : A ⟶ B)
    (hs : IsIso ((germFunctor T X N k hk).map s)) :
    ∃ V : Opens Y.top, y ∈ V ∧ IsIso ((restrictTo V).map ((derivedPush (TopCat.ofHom f)).map s.hom)) := by
  let O : Opens X.top := ⟨Set.range k, hk.isOpen_range⟩
  exact ⟨roofTargetOpen (TopCat.ofHom f) hf O,
    mem_roofTargetOpen (TopCat.ofHom f) hf O y hfiber,
    derivedPush_isIso_on_roofTargetOpen (TopCat.ofHom f) hf O s.hom
      (germFunctor_map_isIso_on_range T X N k hk s hs)⟩

/-- The same target-neighborhood endpoint for the nested denominator
which the accepted source-fiber germ calculus actually supplies. -/
theorem derivedPush_isIso_near_of_nested_germ {j : ℕ} (T : Geometry j)
    (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsClosedMap f)
    (y : Y.top) (N V : TestSpace) (k : C(N.top, X.top)) (l : C(V.top, N.top))
    (hk : IsOpenEmbedding k) (hl : IsOpenEmbedding l)
    (hfiber : f ⁻¹' {y} ⊆ Set.range (k.comp l))
    {A B : TestCategory X.top} (s : A ⟶ B)
    (hs : IsIso ((T.localTheory.restrict N V l hl).functor.map
      ((germFunctor T X N k hk).map s))) :
    ∃ W : Opens Y.top, y ∈ W ∧ IsIso ((restrictTo W).map
      ((derivedPush (TopCat.ofHom f)).map s.hom)) := by
  have hs' := (NatIso.isIso_map_iff (germFunctor_compIso T X N V k l hk hl) s).mp hs
  exact derivedPush_isIso_near_of_germ T X Y f hf y V (k.comp l) (hk.comp hl) hfiber s hs'

/-- The supplied native pushforward has the same local invertibility;
the actual underlying comparison suffices, without a coherence premise. -/
theorem nativePush_isIso_near_of_nested_germ {j : ℕ} (T : Geometry j)
    (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsClosedMap f)
    (y : Y.top) (N V : TestSpace) (k : C(N.top, X.top)) (l : C(V.top, N.top))
    (hk : IsOpenEmbedding k) (hl : IsOpenEmbedding l)
    (hfiber : f ⁻¹' {y} ⊆ Set.range (k.comp l))
    {A B : TestCategory X.top} (s : A ⟶ B)
    (hs : IsIso ((T.localTheory.restrict N V l hl).functor.map
      ((germFunctor T X N k hk).map s))) :
    ∃ W : Opens Y.top, y ∈ W ∧ IsIso ((restrictTo W).map
      (((T.push X Y f).functor.map s).hom)) := by
  obtain ⟨W, hy, hW⟩ := derivedPush_isIso_near_of_nested_germ T X Y f hf y N V k l hk hl hfiber s hs
  refine ⟨W, hy, ?_⟩
  exact (NatIso.isIso_map_iff
    (Functor.isoWhiskerRight (T.underlyingPush X Y f) (restrictTo W)) s).mpr hW

/-- An isomorphism over an open neighborhood is an isomorphism on each
actual cohomology stalk there. Exact stalk sequences suffice. -/
theorem cohomologyStalk_map_isIso_of_restrictTo {Y : TopCat.{0}}
    (W : Opens Y) (y : Y) (hy : y ∈ W) {A B : Ambient Y} (s : A ⟶ B)
    (hs : IsIso ((restrictTo W).map s)) (q : ℤ) :
    IsIso ((DerivedCategory.Plus.homologyFunctor (RealSheaf Y) q ⋙
      (TopCat.Sheaf.forget (ModuleCat.{0} ℝ) Y ⋙
        TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) y)).map s) := by
  obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle s
  let T := Triangle.mk s a b
  let H := DerivedCategory.Plus.homologyFunctor (RealSheaf Y) q
  let F := H ⋙ (TopCat.Sheaf.forget (ModuleCat.{0} ℝ) Y ⋙
        TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) y)
  have hzero : ∀ r : ℤ, StalkZero Y C y r :=
    (isIso_derivedRestriction_map_iff _ _ _ hT).mp hs ⟨y, hy⟩
  have he := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mp
    (H.map_distinguished_exact T hT) y
  have he' := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mp
    (H.map_distinguished_exact T.invRotate (inv_rot_of_distTriang _ hT)) y
  haveI : Epi (F.map s) := he.epi_f_iff.mpr ((hzero q).eq_of_tgt _ _)
  have hz : StalkZero Y (C⟦(-1 : ℤ)⟧) y q :=
    (stalkZero_shift_iff C (-1) q y).mpr (hzero (-1 + q))
  haveI : Mono (F.map s) := he'.mono_g_iff.mpr (hz.eq_of_src _ _)
  exact isIso_of_mono_of_epi (F.map s)

/-- The nested source-fiber roof denominator induces invertible maps on
all target cohomology stalks of the supplied native pushforward. -/
theorem nativePush_cohomologyStalk_map_isIso_of_nested_germ {j : ℕ} (T : Geometry j)
    (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsClosedMap f)
    (y : Y.top) (N V : TestSpace) (k : C(N.top, X.top)) (l : C(V.top, N.top))
    (hk : IsOpenEmbedding k) (hl : IsOpenEmbedding l)
    (hfiber : f ⁻¹' {y} ⊆ Set.range (k.comp l))
    {A B : TestCategory X.top} (s : A ⟶ B)
    (hs : IsIso ((T.localTheory.restrict N V l hl).functor.map
      ((germFunctor T X N k hk).map s))) (q : ℤ) :
    IsIso ((DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q ⋙
      (TopCat.Sheaf.forget (ModuleCat.{0} ℝ) Y.top ⋙
        TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) y)).map
        (((T.push X Y f).functor.map s).hom)) := by
  obtain ⟨W, hy, hW⟩ := nativePush_isIso_near_of_nested_germ T X Y f hf y N V k l hk hl hfiber s hs
  exact cohomologyStalk_map_isIso_of_restrictTo W y hy _ hW q

end
end Submission.Obl.hs304_compact_character_class_covariance
