-- Adapted from this LOT tree, o192, session x0685, commit 21d23419,
-- Submission/Obl/hs304_semialgebraic_sheet_signature/ClopenGeometry.lean; renamed into the ancestor obligation namespace.
import Submission.Obl.hs304_sphere_unit_degree.ClopenForms
import Submission.Obl.hs304_sphere_unit_degree.ClopenAmbient
import Submission.Obl.hs304_open_core_image_duality.FunctorComparisons
import Submission.Obl.hs304_open_core_image_duality.OpenRestrictionUniqueness

/-!
# Clopen splitting of actual local forms

For the supplied local theory of a `Geometry`, a test space covered by two open
test subspaces with disjoint images is split by the actual local restrictions
and the actual local proper images: every actual local form is the orthogonal
sum of the proper images of its two restrictions.

The identification of each piece's own restriction uses only the supplied
`properOpenBaseChange`, `restrictionIdentity` and `properIdentity`; the vanishing
cross restrictions and the joint full faithfulness are computed in the actual
derived categories of sheaves.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_sphere_unit_degree

open CategoryTheory CategoryTheory.Limits Topology
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_open_core_image_duality
open Submission.Obl.hs304_open_core_image_duality.AmbientSupport
open Submission.Obl.hs304_open_core_image_duality.AmbientSupport.ClosedSupport
open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance clopenChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance clopenGeometryTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance clopenGeometryLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

/-- Two open embeddings with disjoint images covering the target. -/
structure OpenPartition {W W₁ W₂ : TestSpace} (j₁ : C(W₁.top, W.top))
    (j₂ : C(W₂.top, W.top)) : Prop where
  open₁ : IsOpenEmbedding j₁
  open₂ : IsOpenEmbedding j₂
  disjoint : Disjoint (Set.range j₁) (Set.range j₂)
  cover : Set.range j₁ ∪ Set.range j₂ = Set.univ

namespace OpenPartition

variable {W W₁ W₂ : TestSpace} {j₁ : C(W₁.top, W.top)} {j₂ : C(W₂.top, W.top)}
  (hP : OpenPartition j₁ j₂)
include hP

theorem range₁_eq : Set.range j₁ = (Set.range j₂)ᶜ := by
  ext x
  constructor
  · intro hx hx'
    exact Set.disjoint_left.mp hP.disjoint hx hx'
  · intro hx
    have : x ∈ Set.range j₁ ∪ Set.range j₂ := hP.cover ▸ Set.mem_univ x
    exact this.resolve_right hx

theorem range₂_eq : Set.range j₂ = (Set.range j₁)ᶜ := by
  rw [hP.range₁_eq, compl_compl]

theorem isClosed_range₁ : IsClosed (Set.range j₁) := by
  rw [hP.range₁_eq]
  exact hP.open₂.isOpen_range.isClosed_compl

theorem isClosed_range₂ : IsClosed (Set.range j₂) := by
  rw [hP.range₂_eq]
  exact hP.open₁.isOpen_range.isClosed_compl

theorem isProperMap₁ : IsProperMap j₁ :=
  (IsClosedEmbedding.mk hP.open₁.isEmbedding hP.isClosed_range₁).isProperMap

theorem isProperMap₂ : IsProperMap j₂ :=
  (IsClosedEmbedding.mk hP.open₂.isEmbedding hP.isClosed_range₂).isProperMap

/-- The swapped partition. -/
theorem symm : OpenPartition j₂ j₁ where
  open₁ := hP.open₂
  open₂ := hP.open₁
  disjoint := hP.disjoint.symm
  cover := by rw [Set.union_comm]; exact hP.cover

end OpenPartition

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)

/-- The restriction of a local proper image along the same open embedding is the
identity, compatibly with the dualities. -/
def restrictProperSelf {V W : TestSpace} (k : C(V.top, W.top)) (hk : IsOpenEmbedding k)
    (hp : IsProperMap k) :
    ((M.proper V W k hp).toDualityFunctor.comp
      (M.restrict W V k hk).toDualityFunctor).IdentityComparison := by
  have hid : IsOpenEmbedding (ContinuousMap.id V.top) := IsOpenEmbedding.id
  have hpid : IsProperMap (ContinuousMap.id V.top) := isProperMap_id
  have hmono : Mono (TopCat.ofHom k) := by
    rw [TopCat.mono_iff_injective]
    exact hk.injective
  have hsq : IsPullback (TopCat.ofHom (ContinuousMap.id V.top))
      (TopCat.ofHom (ContinuousMap.id V.top)) (TopCat.ofHom k) (TopCat.ofHom k) :=
    IsKernelPair.id_of_mono (TopCat.ofHom k)
  let bc := (M.properOpenBaseChange V W V V k (ContinuousMap.id V.top)
    (ContinuousMap.id V.top) k hp hpid hid hk hsq).some
  let idR := (M.restrictionIdentity V hid).some
  let idP := (M.properIdentity V hpid).some
  exact identityComparisonOfIso (comparisonTrans bc
    (comparisonTrans (comparisonPostcompose (identityComparisonAsIso idR) _)
      (comparisonTrans (comparisonLeftUnitor _) (identityComparisonAsIso idP))))

/-- Local objects are zero when their underlying ambient objects are. -/
theorem local_isZero_of_ambient {V : TestSpace} (X : LocalCategory (L V))
    (h : IsZero ((localInclusion (L V)).obj X)) : IsZero X :=
  IsZero.of_full_of_faithful_of_isZero (localInclusion (L V)) X h

/-- The underlying ambient object of a local restriction is the actual derived
inverse image. -/
def restrictUnderlyingPullback {W V : TestSpace} (k : C(V.top, W.top))
    (hk : IsOpenEmbedding k) :
    (M.restrict W V k hk).functor ⋙ localInclusion (L V) ≅
      localInclusion (L W) ⋙ Submission.Lib.HS304DerivedSheaves.derivedPullback
        (R := ℝ) (TopCat.ofHom k) :=
  M.restrictionUnderlying W V k hk ≪≫
    Functor.isoWhiskerLeft _ (openRestrictionPullbackComparison k hk (M.ambientRestriction W V k hk))

/-- The cross restriction of a local proper image vanishes. -/
theorem cross_isZero {W W₁ W₂ : TestSpace} {j₁ : C(W₁.top, W.top)} {j₂ : C(W₂.top, W.top)}
    (hP : OpenPartition j₁ j₂) (X : LocalCategory (L W₁)) :
    IsZero ((M.restrict W W₂ j₂ hP.open₂).functor.obj
      ((M.proper W₁ W j₁ hP.isProperMap₁).functor.obj X)) := by
  let : HasDerivedCategory (ModuleCat.{0} ℝ) := HasDerivedCategory.standard _
  apply local_isZero_of_ambient
  refine IsZero.of_iso ?_ ((restrictUnderlyingPullback M j₂ hP.open₂).app _)
  refine IsZero.of_iso ?_ ((Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ)
    (TopCat.ofHom j₂)).mapIso ((M.properUnderlying W₁ W j₁ hP.isProperMap₁).app X))
  rw [derivedPullback_isZero_iff_stalks]
  intro y
  exact derivedPushforward_stalk_isZero_of_not_mem_range (TopCat.ofHom j₁)
    hP.isClosed_range₁ _ _ (fun hy => Set.disjoint_left.mp hP.disjoint hy ⟨y, rfl⟩)

/-- The two actual local restrictions are jointly faithful. -/
theorem restrict_jointly_faithful {W W₁ W₂ : TestSpace} {j₁ : C(W₁.top, W.top)}
    {j₂ : C(W₂.top, W.top)} (hP : OpenPartition j₁ j₂) {A A' : LocalCategory (L W)}
    (f g : A ⟶ A')
    (e₁ : (M.restrict W W₁ j₁ hP.open₁).functor.map f =
      (M.restrict W W₁ j₁ hP.open₁).functor.map g)
    (e₂ : (M.restrict W W₂ j₂ hP.open₂).functor.map f =
      (M.restrict W W₂ j₂ hP.open₂).functor.map g) : f = g := by
  let : HasDerivedCategory (ModuleCat.{0} ℝ) := HasDerivedCategory.standard _
  apply (localInclusion (L W)).map_injective
  have c₁ := restrictUnderlyingPullback M j₁ hP.open₁
  have c₂ := restrictUnderlyingPullback M j₂ hP.open₂
  apply pull_jointly_faithful (K := ℝ) (j₁ := TopCat.ofHom j₁) (j₂ := TopCat.ofHom j₂) hP.open₁ hP.open₂ hP.disjoint hP.cover
  · have n₁ := c₁.hom.naturality f
    have m₁ := c₁.hom.naturality g
    simp only [Functor.comp_map] at n₁ m₁
    rw [← cancel_epi (c₁.hom.app A)]
    rw [← n₁, ← m₁, e₁]
  · have n₂ := c₂.hom.naturality f
    have m₂ := c₂.hom.naturality g
    simp only [Functor.comp_map] at n₂ m₂
    rw [← cancel_epi (c₂.hom.app A)]
    rw [← n₂, ← m₂, e₂]

/-- The two actual local restrictions are jointly full. -/
theorem restrict_jointly_full {W W₁ W₂ : TestSpace} {j₁ : C(W₁.top, W.top)}
    {j₂ : C(W₂.top, W.top)} (hP : OpenPartition j₁ j₂) {A A' : LocalCategory (L W)}
    (a₁ : (M.restrict W W₁ j₁ hP.open₁).functor.obj A ⟶
      (M.restrict W W₁ j₁ hP.open₁).functor.obj A')
    (a₂ : (M.restrict W W₂ j₂ hP.open₂).functor.obj A ⟶
      (M.restrict W W₂ j₂ hP.open₂).functor.obj A') :
    ∃ f : A ⟶ A', (M.restrict W W₁ j₁ hP.open₁).functor.map f = a₁ ∧
      (M.restrict W W₂ j₂ hP.open₂).functor.map f = a₂ := by
  let : HasDerivedCategory (ModuleCat.{0} ℝ) := HasDerivedCategory.standard _
  let c₁ := restrictUnderlyingPullback M j₁ hP.open₁
  let c₂ := restrictUnderlyingPullback M j₂ hP.open₂
  obtain ⟨f₀, hf₁, hf₂⟩ := pull_jointly_full (K := ℝ) (j₁ := TopCat.ofHom j₁) (j₂ := TopCat.ofHom j₂) hP.open₁ hP.open₂ hP.disjoint hP.cover
    ((c₁.app A).inv ≫ (localInclusion (L W₁)).map a₁ ≫ (c₁.app A').hom)
    ((c₂.app A).inv ≫ (localInclusion (L W₂)).map a₂ ≫ (c₂.app A').hom)
  let f : A ⟶ A' := (localInclusion (L W)).preimage f₀
  have hf : (localInclusion (L W)).map f = f₀ := (localInclusion (L W)).map_preimage f₀
  refine ⟨f, ?_, ?_⟩
  · apply (localInclusion (L W₁)).map_injective
    have n₁ := c₁.hom.naturality f
    simp only [Functor.comp_map] at n₁
    rw [← cancel_mono (c₁.hom.app A'), n₁, hf, hf₁]
    simp
  · apply (localInclusion (L W₂)).map_injective
    have n₂ := c₂.hom.naturality f
    simp only [Functor.comp_map] at n₂
    rw [← cancel_mono (c₂.hom.app A'), n₂, hf, hf₂]
    simp

/-- The actual local clopen splitting attached to an open partition. -/
def localSplitting {W W₁ W₂ : TestSpace} {j₁ : C(W₁.top, W.top)} {j₂ : C(W₂.top, W.top)}
    (hP : OpenPartition j₁ j₂) :
    ClopenSplitting (M.duality W) (M.duality W₁) (M.duality W₂) where
  R₁ := (M.restrict W W₁ j₁ hP.open₁).toDualityFunctor
  R₂ := (M.restrict W W₂ j₂ hP.open₂).toDualityFunctor
  P₁ := (M.proper W₁ W j₁ hP.isProperMap₁).toDualityFunctor
  P₂ := (M.proper W₂ W j₂ hP.isProperMap₂).toDualityFunctor
  R₁_additive := (M.restrict W W₁ j₁ hP.open₁).additive
  R₂_additive := (M.restrict W W₂ j₂ hP.open₂).additive
  self₁ := restrictProperSelf M j₁ hP.open₁ hP.isProperMap₁
  self₂ := restrictProperSelf M j₂ hP.open₂ hP.isProperMap₂
  cross₁₂ X := cross_isZero M hP X
  cross₂₁ X := cross_isZero M hP.symm X
  faithful f g e₁ e₂ := restrict_jointly_faithful M hP f g e₁ e₂
  full a₁ a₂ := restrict_jointly_full M hP a₁ a₂

/-- **Clopen splitting of actual local forms.** -/
theorem local_isOrthogonalSum {W W₁ W₂ : TestSpace} {j₁ : C(W₁.top, W.top)}
    {j₂ : C(W₂.top, W.top)} (hP : OpenPartition j₁ j₂) (B : (M.duality W).Form) :
    ((M.proper W₁ W j₁ hP.isProperMap₁).toDualityFunctor.mapForm
        ((M.restrict W W₁ j₁ hP.open₁).toDualityFunctor.mapForm B)).IsOrthogonalSum
      ((M.proper W₂ W j₂ hP.isProperMap₂).toDualityFunctor.mapForm
        ((M.restrict W W₂ j₂ hP.open₂).toDualityFunctor.mapForm B)) B :=
  (localSplitting M hP).isOrthogonalSum B

/-- The clopen splitting, with each piece written as the composite duality functor
"restrict, then proper image". -/
theorem local_isOrthogonalSum_comp {W W₁ W₂ : TestSpace} {j₁ : C(W₁.top, W.top)}
    {j₂ : C(W₂.top, W.top)} (hP : OpenPartition j₁ j₂) (B : (M.duality W).Form) :
    (((M.restrict W W₁ j₁ hP.open₁).toDualityFunctor.comp
        (M.proper W₁ W j₁ hP.isProperMap₁).toDualityFunctor).mapForm B).IsOrthogonalSum
      (((M.restrict W W₂ j₂ hP.open₂).toDualityFunctor.comp
        (M.proper W₂ W j₂ hP.isProperMap₂).toDualityFunctor).mapForm B) B := by
  rw [comp_mapForm, comp_mapForm]
  exact local_isOrthogonalSum M hP B

end

end Submission.Obl.hs304_sphere_unit_degree
