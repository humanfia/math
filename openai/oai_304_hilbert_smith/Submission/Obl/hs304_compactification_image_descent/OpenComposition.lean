import Submission.Obl.hs304_compactification_image_descent.Comparisons

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false

/-!
# Composition of open core images

Two composable open core images compose to the open core image of the
composite embedding, compatibly with the pairings. Both sides lie in the
essential image of the open image of the composite (the left side by the
actual derived direct images), and after restriction to the source both are
the given core inclusion, by `M.restrictionComposition` and the two open
retractions. Restriction is fully faithful on that essential image.
-/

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
  (ce : ∀ X : TestSpace, (e X).functor ≅ coreToLocal (L X))

include ce

/-- Open core images compose, compatibly with the pairings. -/
theorem openComposition (U X Y : TestSpace) (i : C(U.top, X.top)) (k : C(X.top, Y.top))
    (hi : Topology.IsOpenEmbedding i) (hk : Topology.IsOpenEmbedding k)
    (hki : Topology.IsOpenEmbedding (k.comp i)) :
    S.O U X i hi ⋄ S.O X Y k hk = S.O U Y (k.comp i) hki := by
  let F := (S.openImage U X i hi).toDualityFunctor.comp
    (S.openImage X Y k hk).toDualityFunctor
  let G := (S.openImage U Y (k.comp i) hki).toDualityFunctor
  have uF := actualImageComp i k (S.openImage U X i hi).functor
    (S.openImage X Y k hk).functor (S.openUnderlying U X i hi) (S.openUnderlying X Y k hk)
  let c : F.functor ≅ G.functor :=
    actualImageIso (k.comp i) _ _ uF (S.openUnderlying U Y (k.comp i) hki)
  have hG (a : TestCategory U.top) :
      (S.openImage U Y (k.comp i) hki).functor.essImage (G.functor.obj a) :=
    ⟨a, ⟨Iso.refl _⟩⟩
  have hF (a : TestCategory U.top) :
      (S.openImage U Y (k.comp i) hki).functor.essImage (F.functor.obj a) :=
    Functor.essImage.ofIso (c.app a).symm (hG a)
  apply S.cancelOpen ce U Y U (k.comp i) hki F G hF hG
  change ((S.O U X i hi ⋄ S.O X Y k hk) ⋄ dclass (e Y).toDualityFunctor) ⋄
      dclass (M.restrict Y U (k.comp i) hki).toDualityFunctor =
    (S.O U Y (k.comp i) hki ⋄ dclass (e Y).toDualityFunctor) ⋄
      dclass (M.restrict Y U (k.comp i) hki).toDualityFunctor
  have rc : dclass (M.restrict Y X k hk).toDualityFunctor ⋄
      dclass (M.restrict X U i hi).toDualityFunctor =
    dclass (M.restrict Y U (k.comp i) hki).toDualityFunctor :=
    DualityClass.ofIso (Classical.choice (M.restrictionComposition Y X U k i hk hi hki))
  rw [S.openRetraction_eq U Y (k.comp i) hki, ← rc]
  calc ((S.O U X i hi ⋄ S.O X Y k hk) ⋄ dclass (e Y).toDualityFunctor) ⋄
        (dclass (M.restrict Y X k hk).toDualityFunctor ⋄
          dclass (M.restrict X U i hi).toDualityFunctor) =
      (S.O U X i hi ⋄ ((S.O X Y k hk ⋄ dclass (e Y).toDualityFunctor) ⋄
        dclass (M.restrict Y X k hk).toDualityFunctor)) ⋄
          dclass (M.restrict X U i hi).toDualityFunctor := by
        simp only [DualityClass.assoc]
    _ = (S.O U X i hi ⋄ dclass (e X).toDualityFunctor) ⋄
          dclass (M.restrict X U i hi).toDualityFunctor := by
        rw [S.openRetraction_eq X Y k hk]
    _ = dclass (e U).toDualityFunctor := S.openRetraction_eq U X i hi

end CoreImages

end

end Submission.Obl.hs304_compactification_image_descent
