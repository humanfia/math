import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_compact_cylinder_neutral.EndpointFamily
import Submission.Obl.hs304_compact_cylinder_neutral.RelativeOrthogonality
import Submission.Obl.hs304_compact_cylinder_neutral.CylinderUnitUnconditional
import Submission.Obl.hs304_compact_cylinder_neutral.NativeCylinderData
set_option linter.unusedVariables false

/-!
# `Submission.hs304_compact_cylinder_neutral`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_compact_cylinder_neutral`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_compact_cylinder_neutral/`
belong to this obligation.
-/

open Submission.Obl.hs304_compact_cylinder_neutral

theorem Submission.hs304_compact_cylinder_neutral : ∀ j:ℕ,match Submission.Lib.HS304SheafWitt.TestSpace.point with|p=>match Submission.Lib.HS304SheafWitt.TestSpace.closedBall with|B=>match Submission.Lib.HS304SheafWitt.TestSpace.sphere with|Q=>match Submission.Lib.HS304SheafWitt.TestSpace with|T=>match Submission.Lib.HS304SheafWitt.TestCategory with|C=>match Submission.Lib.HS304SheafWitt.testInclusion with|i=>match Submission.Lib.HS304SheafWitt.realConstantComplex with|k=>match Submission.Lib.HS304SheafWitt.dualCohomology with|h=>match Submission.Lib.HS304SheafWitt.onBallInterior with|b=>match @Submission.Lib.HS304SheafWitt.ExactDualityFunctor with|E=>match @Submission.Lib.HS304SheafWitt.DualityFunctor.CompatibleIso with|I=>(@id (_→_→_→Prop) (fun [_T:∀ X:TopCat.{0},(Submission.Lib.HS304SheafWitt.testObjects X).IsTriangulated] [_L:∀ X:TopCat.{0},CategoryTheory.Linear ℝ (C X)] [_U:∀(X:T) (L:Submission.Lib.HS304SheafWitt.LocalCategoryData X),L.objects.IsTriangulated]=>∀(S:(Σ' (d:∀ X:T,Submission.Lib.HS304SheafWitt.Duality (C X.top)),(Σ' (_:∀ X:T,(d X).IsExact),(Σ' (_:∀(X:T) (A B:C X.top) (r:ℝ) (f:A⟶B),(d X).map (r•f)=r•(d X).map f),(Σ' (l:∀ X:T,Submission.Lib.HS304SheafWitt.LocalCategoryData X),(Σ' (m:Submission.Lib.HS304SheafWitt.LocalTheory j l),(Σ' (_:Submission.Lib.HS304SheafWitt.OrientationTransport j l m),(Σ' (e:∀ X:T,E (d X) (m.duality X)),∀ X:T,(e X).functor≅Submission.Lib.HS304SheafWitt.coreToLocal (l X))))))))) (_N:match S.1 with|dS=>(Σ' (x:C p.top),(Σ' (_:(i p.top).obj x≅k p.top),(Σ' (_:(dS p).obj x≅x⟦(-(2*j+3:ℤ))⟧),(Σ' (v:∀ n:ℕ,C (B n).top),(Σ' (_:∀ n:ℕ,(i (B n).top).obj (v n)≅k (B n).top),(Σ' (_:∀(n:ℕ) (r:ℤ),r≠(2*j+3:ℤ)- n→CategoryTheory.Limits.IsZero (h (B n).top (dS (B n)) (v n) r)),(Σ' (_:∀ n:ℕ,Nonempty (b n (h (B n).top (dS (B n)) (v n) ((2*j+3:ℤ)- n))≅b n (Submission.Lib.HS304SheafWitt.realConstant (B n).top))),(Σ' (_:∀(n:ℕ) (x:(B n).top),x.val ∈ Metric.sphere (0:EuclideanSpace ℝ (Fin n)) 1→CategoryTheory.Limits.IsZero (Submission.Lib.HS304SheafWitt.sheafStalk (B n).top (h (B n).top (dS (B n)) (v n) ((2*j+3:ℤ)- n)) x)),(Σ' (o:(dS (Q (2*j+3))).Form),(i (Q (2*j+3)).top).obj o.obj≅k (Q (2*j+3)).top)))))))))) (P:match S.1 with|dS=>match S.2.2.2.2.1 with|mS=>match S.2.2.2.2.2.2.1 with|eS=>(Σ' (F:∀(X Y:T) (_f:C(X.top,Y.top)),E (dS X) (dS Y)),(Σ' (_:∀(X Y:T) (f:C(X.top,Y.top)),(F X Y f).functor.comp (i Y.top)≅(i X.top).comp (Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom f))),(Σ' (_:∀ X:T,Nonempty (Submission.Lib.HS304SheafWitt.DualityFunctor.IdentityComparison (F X X (ContinuousMap.id X.top)).toDualityFunctor)),(Σ' (_:∀(X Y Z:T) (f:C(X.top,Y.top)) (g:C(Y.top,Z.top)),Nonempty (Submission.Lib.HS304SheafWitt.DualityFunctor.CompositionComparison (F X Y f).toDualityFunctor (F Y Z g).toDualityFunctor (F X Z (g.comp f)).toDualityFunctor)),(Σ' (_:∀(X Y:T) (f:C(X.top,Y.top)) (hf:IsProperMap f),Nonempty (I ((F X Y f).toDualityFunctor.comp (eS Y).toDualityFunctor) ((eS X).toDualityFunctor.comp (mS.proper X Y f hf).toDualityFunctor))),∀(U X:T) (i:C(U.top,X.top)) (hi:Topology.IsOpenEmbedding i),Nonempty (I (((F U X i).toDualityFunctor.comp (eS X).toDualityFunctor).comp (mS.restrict X U i hi).toDualityFunctor) (eS U).toDualityFunctor))))))),match S.1 with|dS=>match P.1 with|F=>∀(X Z:T) (_hX:CompactSpace X.top) (e:unitInterval×X.top≃ₜ Z.top) (s t:C(X.top,Z.top)),(∀ x:X.top,s x=e (0,x))→(∀ x:X.top,t x=e (1,x))→∀ A:(dS X).Form,∃ B E:(dS Z).Form,((F X Z t).toDualityFunctor.mapForm A).IsOpposite B ∧ ((F X Z s).toDualityFunctor.mapForm A).IsOrthogonalSum B E ∧ E.IsNeutral)) Submission.Lib.HS304SheafWitt.testObjects_triangulated Submission.Lib.HS304SheafWitt.testLinear (fun _ L=>L.triangulated) := by
  intro j point ball sphere spaces categories inclusion constant dualH interior exactF isoF
  intro S N P dualities images
  rcases S with ⟨D, hD, hLin, l, m, ho, e, he⟩
  rcases N with ⟨x, xi, xd, v, vi, hc, hI, hB, os, osi⟩
  rcases P with ⟨F, αF, hId, hComp, hProper, hOpen⟩
  apply Submission.Obl.hs304_compact_cylinder_neutral.endpoint_relations_family_ofCylinderData
    D hD F hId hComp
  intro X Z hX ec
  have hOrthogonal :=
    Submission.Obl.hs304_compact_cylinder_neutral.normalizedRelative_kernelRightOrthogonal
      D hD (2 * j + 3 : ℤ) v vi hc hI hB F αF X Z ec
  exact ⟨nativeCylinderData X Z ec
    (F X Z (cylinderSlice ec 0)) (F X Z (cylinderSlice ec 1))
    (F Z X (cylinderProjection ec))
    (αF X Z (cylinderSlice ec 0)) (αF X Z (cylinderSlice ec 1))
    (αF Z X (cylinderProjection ec)) (cylinder_unit_isIso X Z ec) hOrthogonal⟩
