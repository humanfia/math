import Submission.Obl.hs304_compactification_image_descent.Data
import Submission.Obl.hs304_compactification_image_descent.DualityClass

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false

namespace Submission.Obl.hs304_compactification_image_descent

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated

local infixr:80 " ⋄ " => DualityClass.comp

namespace CoreImages

variable {D : ∀ X : TestSpace, Duality (TestCategory X.top)}
  {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} {M : LocalTheory j L}
  {e : ∀ X : TestSpace, ExactDualityFunctor (D X) (M.duality X)}
  (S : CoreImages D L M e)

abbrev P (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    DualityClass (D X) (D Y) := dclass (S.proper X Y f hf).toDualityFunctor

abbrev O (U X : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    DualityClass (D U) (D X) := dclass (S.openImage U X i hi).toDualityFunctor

theorem properLocal_eq (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    S.P X Y f hf ⋄ dclass (e Y).toDualityFunctor =
      dclass (e X).toDualityFunctor ⋄ dclass (M.proper X Y f hf).toDualityFunctor :=
  DualityClass.ofIso (S.properLocal X Y f hf)

theorem openRetraction_eq (U X : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) :
    (S.O U X i hi ⋄ dclass (e X).toDualityFunctor) ⋄
      dclass (M.restrict X U i hi).toDualityFunctor = dclass (e U).toDualityFunctor :=
  DualityClass.ofIso (S.openRetraction U X i hi)

variable (ce : ∀ X : TestSpace, (e X).functor ≅ coreToLocal (L X))

include ce

/-- Proper identities follow by fully faithful reflection of the local identity. -/
theorem properIdentity (X : TestSpace) (hf : IsProperMap (ContinuousMap.id X.top)) :
    S.P X X (ContinuousMap.id X.top) hf = DualityClass.identity (D X) := by
  apply DualityClass.cancel_right _ _ (e X).toDualityFunctor
    (coreEmbeddingFullyFaithful (L X) (e X).functor (ce X))
  rw [S.properLocal_eq]
  have h := DualityClass.ofIso (CompatibleIso.ofIdentityComparison
    (Classical.choice (M.properIdentity X hf)))
  rw [h, DualityClass.comp_id, DualityClass.id_comp]

/-- Proper composition follows from the given local proper composition. -/
theorem properComposition (X Y Z : TestSpace)
    (f : C(X.top, Y.top)) (g : C(Y.top, Z.top))
    (hf : IsProperMap f) (hg : IsProperMap g) (hgf : IsProperMap (g.comp f)) :
    S.P X Y f hf ⋄ S.P Y Z g hg = S.P X Z (g.comp f) hgf := by
  apply DualityClass.cancel_right _ _ (e Z).toDualityFunctor
    (coreEmbeddingFullyFaithful (L Z) (e Z).functor (ce Z))
  rw [DualityClass.assoc, S.properLocal_eq, ← DualityClass.assoc, S.properLocal_eq,
    DualityClass.assoc]
  have h : dclass (M.proper X Y f hf).toDualityFunctor ⋄
      dclass (M.proper Y Z g hg).toDualityFunctor =
        dclass (M.proper X Z (g.comp f) hgf).toDualityFunctor :=
    DualityClass.ofIso (Classical.choice (M.properComposition X Y Z f g hf hg hgf))
  rw [h, S.properLocal_eq]

/-- The identity open image is the identity duality image. -/
theorem openIdentity (X : TestSpace)
    (hi : Topology.IsOpenEmbedding (ContinuousMap.id X.top)) :
    S.O X X (ContinuousMap.id X.top) hi = DualityClass.identity (D X) := by
  apply DualityClass.cancel_right _ _ (e X).toDualityFunctor
    (coreEmbeddingFullyFaithful (L X) (e X).functor (ce X))
  have hr := DualityClass.ofIso (CompatibleIso.ofIdentityComparison
    (Classical.choice (M.restrictionIdentity X hi)))
  have h := S.openRetraction_eq X X (ContinuousMap.id X.top) hi
  rw [hr, DualityClass.comp_id] at h
  rw [h, DualityClass.id_comp]

/-- Restriction can be cancelled for functors whose objects lie in the essential
image of the given fully faithful open core image. -/
theorem cancelOpen (U X A : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) (F G : DualityFunctor (D A) (D X))
    (hF : ∀ a : TestCategory A.top,
      (S.openImage U X i hi).functor.essImage (F.functor.obj a))
    (hG : ∀ a : TestCategory A.top,
      (S.openImage U X i hi).functor.essImage (G.functor.obj a))
    (h : (dclass F ⋄ dclass (e X).toDualityFunctor) ⋄
        dclass (M.restrict X U i hi).toDualityFunctor =
      (dclass G ⋄ dclass (e X).toDualityFunctor) ⋄
        dclass (M.restrict X U i hi).toDualityFunctor) : dclass F = dclass G := by
  let Oi := (S.openImage U X i hi).toDualityFunctor
  let K := (e X).toDualityFunctor.comp (M.restrict X U i hi).toDualityFunctor
  have ff : (Oi.functor ⋙ K.functor).FullyFaithful :=
    (coreEmbeddingFullyFaithful (L U) (e U).functor (ce U)).ofIso
      (S.openRetraction U X i hi).iso.symm
  apply DualityClass.cancel_on_image Oi K (S.openFullyFaithful U X i hi) ff F G hF hG
  change dclass F ⋄ (dclass (e X).toDualityFunctor ⋄
      dclass (M.restrict X U i hi).toDualityFunctor) =
    dclass G ⋄ (dclass (e X).toDualityFunctor ⋄
      dclass (M.restrict X U i hi).toDualityFunctor)
  simpa only [DualityClass.assoc] using h

/-- Pairing-compatible proper/open base change on cores. -/
theorem baseChange (X Y U V : TestSpace)
    (f : C(X.top, Y.top)) (g : C(U.top, V.top))
    (i : C(U.top, X.top)) (k : C(V.top, Y.top))
    (hf : IsProperMap f) (hg : IsProperMap g)
    (hi : Topology.IsOpenEmbedding i) (hk : Topology.IsOpenEmbedding k)
    (sq : IsPullback (TopCat.ofHom i) (TopCat.ofHom g) (TopCat.ofHom f) (TopCat.ofHom k)) :
    S.O U X i hi ⋄ S.P X Y f hf = S.P U V g hg ⋄ S.O V Y k hk := by
  let F := (S.openImage U X i hi).toDualityFunctor.comp
    (S.proper X Y f hf).toDualityFunctor
  let G := (S.proper U V g hg).toDualityFunctor.comp
    (S.openImage V Y k hk).toDualityFunctor
  have w : f.comp i = k.comp g := congrArg TopCat.Hom.hom sq.w
  have uF := actualImageComp i f (S.openImage U X i hi).functor
    (S.proper X Y f hf).functor (S.openUnderlying U X i hi) (S.properUnderlying X Y f hf)
  have uG := actualImageComp g k (S.proper U V g hg).functor
    (S.openImage V Y k hk).functor (S.properUnderlying U V g hg) (S.openUnderlying V Y k hk)
  rw [← w] at uG
  let c : F.functor ≅ G.functor := actualImageIso (f.comp i) _ _ uF uG
  have hG (a : TestCategory U.top) :
      (S.openImage V Y k hk).functor.essImage (G.functor.obj a) :=
    ⟨(S.proper U V g hg).functor.obj a, ⟨Iso.refl _⟩⟩
  have hF (a : TestCategory U.top) :
      (S.openImage V Y k hk).functor.essImage (F.functor.obj a) :=
    Functor.essImage.ofIso (c.app a).symm (hG a)
  apply S.cancelOpen ce V Y U k hk F G hF hG
  change ((S.O U X i hi ⋄ S.P X Y f hf) ⋄ dclass (e Y).toDualityFunctor) ⋄
      dclass (M.restrict Y V k hk).toDualityFunctor =
    ((S.P U V g hg ⋄ S.O V Y k hk) ⋄ dclass (e Y).toDualityFunctor) ⋄
      dclass (M.restrict Y V k hk).toDualityFunctor
  have bc : dclass (M.proper X Y f hf).toDualityFunctor ⋄
      dclass (M.restrict Y V k hk).toDualityFunctor =
    dclass (M.restrict X U i hi).toDualityFunctor ⋄
      dclass (M.proper U V g hg).toDualityFunctor :=
    DualityClass.ofIso
      (Classical.choice (M.properOpenBaseChange X Y U V f g i k hf hg hi hk sq))
  calc
    ((S.O U X i hi ⋄ S.P X Y f hf) ⋄ dclass (e Y).toDualityFunctor) ⋄
        dclass (M.restrict Y V k hk).toDualityFunctor =
      (S.O U X i hi ⋄ dclass (e X).toDualityFunctor) ⋄
        (dclass (M.proper X Y f hf).toDualityFunctor ⋄
          dclass (M.restrict Y V k hk).toDualityFunctor) := by
      rw [DualityClass.assoc (S.O U X i hi), S.properLocal_eq]
      simp only [DualityClass.assoc]
    _ = (S.O U X i hi ⋄ dclass (e X).toDualityFunctor) ⋄
        (dclass (M.restrict X U i hi).toDualityFunctor ⋄
          dclass (M.proper U V g hg).toDualityFunctor) := by rw [bc]
    _ = dclass (e U).toDualityFunctor ⋄ dclass (M.proper U V g hg).toDualityFunctor := by
      rw [← DualityClass.assoc, S.openRetraction_eq]
    _ = S.P U V g hg ⋄ dclass (e V).toDualityFunctor := (S.properLocal_eq U V g hg).symm
    _ = ((S.P U V g hg ⋄ S.O V Y k hk) ⋄ dclass (e Y).toDualityFunctor) ⋄
        dclass (M.restrict Y V k hk).toDualityFunctor := by
      simpa only [DualityClass.assoc] using
        congrArg (fun t => S.P U V g hg ⋄ t) (S.openRetraction_eq V Y k hk).symm

end CoreImages

end

end Submission.Obl.hs304_compactification_image_descent
