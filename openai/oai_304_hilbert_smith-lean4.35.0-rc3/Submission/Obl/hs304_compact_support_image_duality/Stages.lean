import Submission.Lib.HS304SheafWitt

set_option autoImplicit false

/-!
Readable names for the three stages of the proper/open compactification
argument. These are only definitions of the hypotheses and conclusions;
they assert no geometric or duality existence theorem.
-/

namespace Submission.Obl.hs304_compact_support_image_duality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

/-- Relative compactification, common refinement, and proper/open exchange,
all in the actual category of locally closed Euclidean test spaces. -/
def Compactifications : Prop :=
  (∀ (X Y : TestSpace) (f : C(X.top, Y.top)),
    ∃ (W : TestSpace) (a : C(X.top, W.top)) (p : C(W.top, Y.top)),
      Topology.IsOpenEmbedding a ∧ IsProperMap p ∧ p.comp a = f) ∧
  (∀ (X Y W₁ W₂ : TestSpace)
    (a₁ : C(X.top, W₁.top)) (p₁ : C(W₁.top, Y.top))
    (a₂ : C(X.top, W₂.top)) (p₂ : C(W₂.top, Y.top)),
    Topology.IsOpenEmbedding a₁ → IsProperMap p₁ →
    Topology.IsOpenEmbedding a₂ → IsProperMap p₂ → p₁.comp a₁ = p₂.comp a₂ →
    ∃ (W : TestSpace) (a : C(X.top, W.top))
      (r : C(W.top, W₁.top)) (s : C(W.top, W₂.top)),
      Topology.IsOpenEmbedding a ∧ IsProperMap r ∧ IsProperMap s ∧
      p₁.comp r = p₂.comp s ∧
      IsPullback (TopCat.ofHom a) (𝟙 X.top) (TopCat.ofHom r) (TopCat.ofHom a₁) ∧
      IsPullback (TopCat.ofHom a) (𝟙 X.top) (TopCat.ofHom s) (TopCat.ofHom a₂)) ∧
  (∀ (X Y Z : TestSpace) (p : C(X.top, Y.top)) (i : C(Y.top, Z.top)),
    IsProperMap p → Topology.IsOpenEmbedding i →
    ∃ (W : TestSpace) (a : C(X.top, W.top)) (q : C(W.top, Z.top)),
      Topology.IsOpenEmbedding a ∧ IsProperMap q ∧
      IsPullback (TopCat.ofHom a) (TopCat.ofHom p) (TopCat.ofHom q) (TopCat.ofHom i))

variable {j : ℕ} (D : ∀ X : TestSpace, Duality (TestCategory X.top))
  {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
  (e : ∀ X : TestSpace, ExactDualityFunctor (D X) (M.duality X))

/-- Proper core images, with their ambient image and local pairing comparison. -/
def ProperImages : Prop :=
  ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f),
    ∃ F : ExactDualityFunctor (D X) (D Y),
      Nonempty (F.functor ⋙ testInclusion Y.top ≅
        testInclusion X.top ⋙ derivedPush (TopCat.ofHom f)) ∧
      Nonempty (DualityFunctor.CompatibleIso
        (F.toDualityFunctor.comp (e Y).toDualityFunctor)
        ((e X).toDualityFunctor.comp (M.proper X Y f hf).toDualityFunctor))

/-- Open core images are fully faithful, and local restriction retracts them
as a comparison of duality functors. -/
def OpenImages : Prop :=
  ∀ (U X : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i),
    ∃ F : ExactDualityFunctor (D U) (D X),
      Nonempty (F.functor ⋙ testInclusion X.top ≅
        testInclusion U.top ⋙ derivedPush (TopCat.ofHom i)) ∧
      Nonempty F.functor.FullyFaithful ∧
      Nonempty (DualityFunctor.CompatibleIso
        ((F.toDualityFunctor.comp (e X).toDualityFunctor).comp
          (M.restrict X U i hi).toDualityFunctor)
        (e U).toDualityFunctor)

/-- The six coordinates of the frozen compact-image conclusion. -/
abbrev AllImages :=
  (Σ' (F : ∀ (X Y : TestSpace) (_f : C(X.top, Y.top)),
    ExactDualityFunctor (D X) (D Y)),
  (Σ' (_ : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)),
    (F X Y f).functor ⋙ testInclusion Y.top ≅
      testInclusion X.top ⋙ derivedPush (TopCat.ofHom f)),
  (Σ' (_ : ∀ X : TestSpace,
    Nonempty (DualityFunctor.IdentityComparison
      (F X X (ContinuousMap.id X.top)).toDualityFunctor)),
  (Σ' (_ : ∀ (X Y Z : TestSpace) (f : C(X.top, Y.top)) (g : C(Y.top, Z.top)),
    Nonempty (DualityFunctor.CompositionComparison
      (F X Y f).toDualityFunctor (F Y Z g).toDualityFunctor
      (F X Z (g.comp f)).toDualityFunctor)),
  (Σ' (_ : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f),
    Nonempty (DualityFunctor.CompatibleIso
      ((F X Y f).toDualityFunctor.comp (e Y).toDualityFunctor)
      ((e X).toDualityFunctor.comp (M.proper X Y f hf).toDualityFunctor))),
  ∀ (U X : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i),
    Nonempty (DualityFunctor.CompatibleIso
      (((F U X i).toDualityFunctor.comp (e X).toDualityFunctor).comp
        (M.restrict X U i hi).toDualityFunctor)
      (e U).toDualityFunctor))))))

end
end Submission.Obl.hs304_compact_support_image_duality
