import Submission.Obl.hs304_compactification_image_descent.Underlying

set_option autoImplicit false
set_option linter.unusedVariables false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_compactification_image_descent

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated

/-- The three relative-compactification hypotheses used by descent. -/
abbrev CompactificationGeometry : Prop :=
  (∀ (X Y : TestSpace) (f : C(X.top, Y.top)),
    ∃ (W : TestSpace) (a : C(X.top, W.top)) (p : C(W.top, Y.top)),
      Topology.IsOpenEmbedding a ∧ IsProperMap p ∧ p.comp a = f) ∧
  (∀ (X Y W₁ W₂ : TestSpace) (a₁ : C(X.top, W₁.top)) (p₁ : C(W₁.top, Y.top))
      (a₂ : C(X.top, W₂.top)) (p₂ : C(W₂.top, Y.top)),
    Topology.IsOpenEmbedding a₁ → IsProperMap p₁ →
    Topology.IsOpenEmbedding a₂ → IsProperMap p₂ → p₁.comp a₁ = p₂.comp a₂ →
    ∃ (W : TestSpace) (a : C(X.top, W.top)) (r : C(W.top, W₁.top)) (s : C(W.top, W₂.top)),
      Topology.IsOpenEmbedding a ∧ IsProperMap r ∧ IsProperMap s ∧ p₁.comp r = p₂.comp s ∧
      IsPullback (TopCat.ofHom a) (TopCat.ofHom (ContinuousMap.id X.top))
        (TopCat.ofHom r) (TopCat.ofHom a₁) ∧
      IsPullback (TopCat.ofHom a) (TopCat.ofHom (ContinuousMap.id X.top))
        (TopCat.ofHom s) (TopCat.ofHom a₂)) ∧
  (∀ (X Y Z : TestSpace) (p : C(X.top, Y.top)) (i : C(Y.top, Z.top)),
    IsProperMap p → Topology.IsOpenEmbedding i →
    ∃ (W : TestSpace) (a : C(X.top, W.top)) (q : C(W.top, Z.top)),
      Topology.IsOpenEmbedding a ∧ IsProperMap q ∧
      IsPullback (TopCat.ofHom a) (TopCat.ofHom p) (TopCat.ofHom q) (TopCat.ofHom i))

/-- An open/proper factorization of one specified continuous map. -/
structure Compactification (X Y : TestSpace) (f : C(X.top, Y.top)) where
  middle : TestSpace
  openMap : C(X.top, middle.top)
  properMap : C(middle.top, Y.top)
  isOpen : Topology.IsOpenEmbedding openMap
  isProper : IsProperMap properMap
  factors : properMap.comp openMap = f

/-- Choose one compactification, without imposing any density normalization. -/
def Compactification.choose (G : CompactificationGeometry) (X Y : TestSpace)
    (f : C(X.top, Y.top)) : Compactification X Y f :=
  Classical.choice (by
    obtain ⟨W, a, p, ha, hp, h⟩ := G.1 X Y f
    exact ⟨⟨W, a, p, ha, hp, h⟩⟩)

variable (D : ∀ X : TestSpace, Duality (TestCategory X.top))
  {j : ℕ} (L : ∀ X : TestSpace, LocalCategoryData X) (M : LocalTheory j L)
  (e : ∀ X : TestSpace, ExactDualityFunctor (D X) (M.duality X))

/-- The actual proper and fully faithful open core images supplied to descent. -/
structure CoreImages where
  proper : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f),
    ExactDualityFunctor (D X) (D Y)
  properUnderlying : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f),
    (proper X Y f hf).functor ⋙ testInclusion Y.top ≅
      testInclusion X.top ⋙ derivedPush (TopCat.ofHom f)
  properLocal : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f),
    DualityFunctor.CompatibleIso
      ((proper X Y f hf).toDualityFunctor.comp (e Y).toDualityFunctor)
      ((e X).toDualityFunctor.comp (M.proper X Y f hf).toDualityFunctor)
  openImage : ∀ (U X : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i),
    ExactDualityFunctor (D U) (D X)
  openUnderlying : ∀ (U X : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i),
    (openImage U X i hi).functor ⋙ testInclusion X.top ≅
      testInclusion U.top ⋙ derivedPush (TopCat.ofHom i)
  openFullyFaithful : ∀ (U X : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i),
    (openImage U X i hi).functor.FullyFaithful
  openRetraction : ∀ (U X : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i),
    DualityFunctor.CompatibleIso
      (((openImage U X i hi).toDualityFunctor.comp (e X).toDualityFunctor).comp
        (M.restrict X U i hi).toDualityFunctor) (e U).toDualityFunctor

/-- Choose the supplied images and the comparisons witnessing their properties. -/
def CoreImages.ofExists
    (hP : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f),
      ∃ F : ExactDualityFunctor (D X) (D Y),
        Nonempty (F.functor ⋙ testInclusion Y.top ≅
          testInclusion X.top ⋙ derivedPush (TopCat.ofHom f)) ∧
        Nonempty (DualityFunctor.CompatibleIso
          (F.toDualityFunctor.comp (e Y).toDualityFunctor)
          ((e X).toDualityFunctor.comp (M.proper X Y f hf).toDualityFunctor)))
    (hO : ∀ (U X : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i),
      ∃ F : ExactDualityFunctor (D U) (D X),
        Nonempty (F.functor ⋙ testInclusion X.top ≅
          testInclusion U.top ⋙ derivedPush (TopCat.ofHom i)) ∧
        Nonempty F.functor.FullyFaithful ∧
        Nonempty (DualityFunctor.CompatibleIso
          ((F.toDualityFunctor.comp (e X).toDualityFunctor).comp
            (M.restrict X U i hi).toDualityFunctor) (e U).toDualityFunctor)) :
    CoreImages D L M e where
  proper X Y f hf := (hP X Y f hf).choose
  properUnderlying X Y f hf := Classical.choice (hP X Y f hf).choose_spec.1
  properLocal X Y f hf := Classical.choice (hP X Y f hf).choose_spec.2
  openImage U X i hi := (hO U X i hi).choose
  openUnderlying U X i hi := Classical.choice (hO U X i hi).choose_spec.1
  openFullyFaithful U X i hi := Classical.choice (hO U X i hi).choose_spec.2.1
  openRetraction U X i hi := Classical.choice (hO U X i hi).choose_spec.2.2


/-- All six coordinates required by the frozen conclusion. -/
structure AllImages where
  push : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)), ExactDualityFunctor (D X) (D Y)
  underlying : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)),
    (push X Y f).functor ⋙ testInclusion Y.top ≅
      testInclusion X.top ⋙ derivedPush (TopCat.ofHom f)
  identity : ∀ X : TestSpace,
    DualityFunctor.IdentityComparison (push X X (ContinuousMap.id X.top)).toDualityFunctor
  composition : ∀ (X Y Z : TestSpace) (f : C(X.top, Y.top)) (g : C(Y.top, Z.top)),
    DualityFunctor.CompositionComparison (push X Y f).toDualityFunctor
      (push Y Z g).toDualityFunctor (push X Z (g.comp f)).toDualityFunctor
  properLocal : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f),
    DualityFunctor.CompatibleIso
      ((push X Y f).toDualityFunctor.comp (e Y).toDualityFunctor)
      ((e X).toDualityFunctor.comp (M.proper X Y f hf).toDualityFunctor)
  openRetraction : ∀ (U X : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i),
    DualityFunctor.CompatibleIso
      (((push U X i).toDualityFunctor.comp (e X).toDualityFunctor).comp
        (M.restrict X U i hi).toDualityFunctor) (e U).toDualityFunctor

end

end Submission.Obl.hs304_compactification_image_descent
