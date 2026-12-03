import Submission.Obl.hs304_compactification_image_descent.Comparisons
import Submission.Obl.hs304_compactification_image_descent.ExactComposition

set_option autoImplicit false
set_option linter.unusedVariables false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compactification_image_descent

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated

local infixr:80 " ⋄ " => DualityClass.comp

namespace CoreImages

variable {j : ℕ} {D : ∀ X : TestSpace, Duality (TestCategory X.top)}
  {L : ∀ X : TestSpace, LocalCategoryData X} {M : LocalTheory j L}
  {e : ∀ X : TestSpace, ExactDualityFunctor (D X) (M.duality X)}
  (S : CoreImages D L M e)

/-- The exact image of one open/proper factorization. -/
def factorImage {X Y : TestSpace} {f : C(X.top, Y.top)} (c : Compactification X Y f) :
    ExactDualityFunctor (D X) (D Y) :=
  composeExact (S.openImage X c.middle c.openMap c.isOpen)
    (S.proper c.middle Y c.properMap c.isProper)

abbrev factorClass {X Y : TestSpace} {f : C(X.top, Y.top)}
    (c : Compactification X Y f) : DualityClass (D X) (D Y) :=
  S.O X c.middle c.openMap c.isOpen ⋄ S.P c.middle Y c.properMap c.isProper

/-- Actual derived direct image is preserved under factoring. -/
def factorUnderlying {X Y : TestSpace} {f : C(X.top, Y.top)}
    (c : Compactification X Y f) :
    (S.factorImage c).functor ⋙ testInclusion Y.top ≅
      testInclusion X.top ⋙ derivedPush (TopCat.ofHom f) := by
  have h := actualImageComp c.openMap c.properMap
    (S.openImage X c.middle c.openMap c.isOpen).functor
    (S.proper c.middle Y c.properMap c.isProper).functor
    (S.openUnderlying X c.middle c.openMap c.isOpen)
    (S.properUnderlying c.middle Y c.properMap c.isProper)
  simpa only [factorImage, composeExact, DualityFunctor.comp, c.factors] using h

/-- Choose one factorization for each continuous map. -/
def chosenImage (G : CompactificationGeometry) (X Y : TestSpace)
    (f : C(X.top, Y.top)) : ExactDualityFunctor (D X) (D Y) :=
  S.factorImage (Compactification.choose G X Y f)

variable (ce : ∀ X : TestSpace, (e X).functor ≅ coreToLocal (L X))

include ce

/-- A proper refinement does not change an open image. -/
theorem refinement (X W W₁ : TestSpace) (a : C(X.top, W.top))
    (r : C(W.top, W₁.top)) (a₁ : C(X.top, W₁.top))
    (ha : Topology.IsOpenEmbedding a) (hr : IsProperMap r)
    (ha₁ : Topology.IsOpenEmbedding a₁)
    (h : IsPullback (TopCat.ofHom a) (TopCat.ofHom (ContinuousMap.id X.top))
      (TopCat.ofHom r) (TopCat.ofHom a₁)) :
    S.O X W a ha ⋄ S.P W W₁ r hr = S.O X W₁ a₁ ha₁ := by
  have hid : IsProperMap (ContinuousMap.id X.top) := isProperMap_id
  rw [S.baseChange ce W W₁ X X r _ a a₁ hr hid ha ha₁ h,
    S.properIdentity ce X hid, DualityClass.id_comp]

/-- The image is independent of the chosen compactification. -/
theorem factorization_independent (G : CompactificationGeometry)
    (X Y : TestSpace) (f : C(X.top, Y.top))
    (c₁ c₂ : Compactification X Y f) : S.factorClass c₁ = S.factorClass c₂ := by
  obtain ⟨W, a, r, s, ha, hr, hs, heq, h₁, h₂⟩ := G.2.1 X Y c₁.middle c₂.middle
    c₁.openMap c₁.properMap c₂.openMap c₂.properMap c₁.isOpen c₁.isProper
    c₂.isOpen c₂.isProper (c₁.factors.trans c₂.factors.symm)
  have hpr : IsProperMap (c₁.properMap.comp r) := c₁.isProper.comp hr
  have hps : IsProperMap (c₂.properMap.comp s) := c₂.isProper.comp hs
  calc
    S.factorClass c₁ = (S.O X W a ha ⋄ S.P W c₁.middle r hr) ⋄
        S.P c₁.middle Y c₁.properMap c₁.isProper := by
      rw [S.refinement ce X W c₁.middle a r c₁.openMap ha hr c₁.isOpen h₁]
    _ = S.O X W a ha ⋄ S.P W Y (c₁.properMap.comp r) hpr := by
      rw [DualityClass.assoc, S.properComposition ce _ _ _ _ _ _ _ hpr]
    _ = S.O X W a ha ⋄ S.P W Y (c₂.properMap.comp s) hps := by simp only [heq]
    _ = (S.O X W a ha ⋄ S.P W c₂.middle s hs) ⋄
        S.P c₂.middle Y c₂.properMap c₂.isProper := by
      rw [DualityClass.assoc, S.properComposition ce _ _ _ _ _ _ _ hps]
    _ = S.factorClass c₂ := by
      rw [S.refinement ce X W c₂.middle a s c₂.openMap ha hs c₂.isOpen h₂]

/-- The chosen image agrees with the supplied image on proper maps. -/
theorem chosenProper (G : CompactificationGeometry) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    dclass (S.chosenImage G X Y f).toDualityFunctor = S.P X Y f hf := by
  let c : Compactification X Y f :=
    ⟨X, ContinuousMap.id X.top, f, Topology.IsOpenEmbedding.id, hf, by ext; rfl⟩
  change S.factorClass (Compactification.choose G X Y f) = _
  rw [S.factorization_independent ce G X Y f _ c]
  change S.O X X (ContinuousMap.id X.top) _ ⋄ S.P X Y f hf = _
  rw [S.openIdentity ce, DualityClass.id_comp]

/-- The chosen image agrees with the supplied image on open embeddings. -/
theorem chosenOpen (G : CompactificationGeometry) (U X : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    dclass (S.chosenImage G U X i).toDualityFunctor = S.O U X i hi := by
  let c : Compactification U X i :=
    ⟨X, i, ContinuousMap.id X.top, hi, isProperMap_id, by ext; rfl⟩
  change S.factorClass (Compactification.choose G U X i) = _
  rw [S.factorization_independent ce G U X i _ c]
  change S.O U X i hi ⋄ S.P X X (ContinuousMap.id X.top) _ = _
  rw [S.properIdentity ce, DualityClass.comp_id]

/-- The chosen image of the identity preserves the specified pairings. -/
theorem chosenIdentity (G : CompactificationGeometry) (X : TestSpace) :
    dclass (S.chosenImage G X X (ContinuousMap.id X.top)).toDualityFunctor =
      DualityClass.identity (D X) := by
  rw [S.chosenProper ce G X X _ isProperMap_id, S.properIdentity ce]

variable
  (hO : ∀ (V U X : TestSpace) (k : C(V.top, U.top)) (i : C(U.top, X.top))
    (hk : Topology.IsOpenEmbedding k) (hi : Topology.IsOpenEmbedding i)
    (hik : Topology.IsOpenEmbedding (i.comp k)),
    S.O V U k hk ⋄ S.O U X i hi = S.O V X (i.comp k) hik)

include hO

/-- Exchange the middle proper/open pair, then compare compactifications. -/
theorem chosenComposition (G : CompactificationGeometry) (X Y Z : TestSpace)
    (f : C(X.top, Y.top)) (g : C(Y.top, Z.top)) :
    dclass (S.chosenImage G X Y f).toDualityFunctor ⋄
      dclass (S.chosenImage G Y Z g).toDualityFunctor =
        dclass (S.chosenImage G X Z (g.comp f)).toDualityFunctor := by
  let c₁ := Compactification.choose G X Y f
  let c₂ := Compactification.choose G Y Z g
  obtain ⟨W, b, q, hb, hq, sq⟩ := G.2.2 c₁.middle Y c₂.middle
    c₁.properMap c₂.openMap c₁.isProper c₂.isOpen
  have w : q.comp b = c₂.openMap.comp c₁.properMap := congrArg TopCat.Hom.hom sq.w
  let c : Compactification X Z (g.comp f) :=
    { middle := W
      openMap := b.comp c₁.openMap
      properMap := c₂.properMap.comp q
      isOpen := hb.comp c₁.isOpen
      isProper := c₂.isProper.comp hq
      factors := by
        ext x
        change c₂.properMap (q (b (c₁.openMap x))) = g (f x)
        have hx := ContinuousMap.congr_fun w (c₁.openMap x)
        change q (b (c₁.openMap x)) =
          c₂.openMap (c₁.properMap (c₁.openMap x)) at hx
        rw [hx]
        change (c₂.properMap.comp c₂.openMap) (c₁.properMap (c₁.openMap x)) = g (f x)
        rw [c₂.factors]
        change g ((c₁.properMap.comp c₁.openMap) x) = g (f x)
        rw [c₁.factors] }
  change S.factorClass c₁ ⋄ S.factorClass c₂ =
    S.factorClass (Compactification.choose G X Z (g.comp f))
  calc
    S.factorClass c₁ ⋄ S.factorClass c₂ =
        S.O X c₁.middle c₁.openMap c₁.isOpen ⋄
          ((S.P c₁.middle Y c₁.properMap c₁.isProper ⋄
            S.O Y c₂.middle c₂.openMap c₂.isOpen) ⋄
              S.P c₂.middle Z c₂.properMap c₂.isProper) := by
      simp only [factorClass, DualityClass.assoc]
    _ = S.O X c₁.middle c₁.openMap c₁.isOpen ⋄
          ((S.O c₁.middle W b hb ⋄ S.P W c₂.middle q hq) ⋄
            S.P c₂.middle Z c₂.properMap c₂.isProper) := by
      rw [← S.baseChange ce W c₂.middle c₁.middle Y q c₁.properMap b c₂.openMap
        hq c₁.isProper hb c₂.isOpen sq]
    _ = (S.O X c₁.middle c₁.openMap c₁.isOpen ⋄ S.O c₁.middle W b hb) ⋄
          (S.P W c₂.middle q hq ⋄ S.P c₂.middle Z c₂.properMap c₂.isProper) := by
      simp only [DualityClass.assoc]
    _ = S.factorClass c := by
      rw [hO X c₁.middle W c₁.openMap b c₁.isOpen hb (hb.comp c₁.isOpen),
        S.properComposition ce W c₂.middle Z q c₂.properMap hq c₂.isProper
          (c₂.isProper.comp hq)]
    _ = S.factorClass (Compactification.choose G X Z (g.comp f)) :=
      S.factorization_independent ce G X Z (g.comp f) c _

/-- All six required coordinates, assembled from the chosen compactifications. -/
def allImages (G : CompactificationGeometry) : AllImages D L M e where
  push := S.chosenImage G
  underlying X Y f := S.factorUnderlying (Compactification.choose G X Y f)
  identity X := Classical.choice (Compat.identityComparison
    ((DualityClass.eq_iff _ _).1 (S.chosenIdentity ce G X)))
  composition X Y Z f g := Classical.choice (Compat.compositionComparison
    ((DualityClass.eq_iff _ _).1 (S.chosenComposition ce hO G X Y Z f g)))
  properLocal X Y f hf := by
    apply Classical.choice
    apply (DualityClass.eq_iff _ _).1
    change dclass (S.chosenImage G X Y f).toDualityFunctor ⋄
      dclass (e Y).toDualityFunctor =
        dclass (e X).toDualityFunctor ⋄ dclass (M.proper X Y f hf).toDualityFunctor
    rw [S.chosenProper ce G X Y f hf, S.properLocal_eq]
  openRetraction U X i hi := by
    apply Classical.choice
    apply (DualityClass.eq_iff _ _).1
    change (dclass (S.chosenImage G U X i).toDualityFunctor ⋄
      dclass (e X).toDualityFunctor) ⋄ dclass (M.restrict X U i hi).toDualityFunctor =
        dclass (e U).toDualityFunctor
    rw [S.chosenOpen ce G U X i hi, S.openRetraction_eq]

end CoreImages
end
end Submission.Obl.hs304_compactification_image_descent
