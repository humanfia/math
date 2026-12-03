import Submission.Obl.hs304_local_verdier_theory_exists.FlatCoherence
import Submission.Obl.hs304_local_verdier_theory_exists.FlatUnderlying
import Submission.Obl.hs304_local_verdier_theory_exists.LocalFiniteConstants
import Submission.Lib.HS304CompactSourceFunctors.CanonicalConstants

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt
noncomputable section

local instance rawAssemblyChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance rawAssemblyAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X
local instance rawAssemblyTriangulated {X : TestSpace} (B : LocalCategoryData X) : B.objects.IsTriangulated := B.triangulated

variable (j : ℕ) (B : ∀ X : TestSpace, LocalCategoryData X)
  (D : ∀ X : TestSpace, Submission.Lib.HS304CategoricalForms.Biduality (LocalCategory (B X)))
  [∀ X : TestSpace, (D X).reflexive.IsTriangulated]
  [∀ X : TestSpace, (D X).functor.Additive]
  [∀ X : TestSpace, (D X).functor.CommShift ℤ]
  [∀ X : TestSpace, (D X).functor.IsTriangulated]
  (hTest : ∀ (X : TestSpace) (A : TestCategory X.top), (D X).reflexive ((coreToLocal (B X)).obj A))
  (hEta : ∀ X : TestSpace, letI := rightOpShiftData (D X).functor
    NatTrans.CommShift (D X).evaluation ℤ)
  (hLinear : ∀ (X : TestSpace) (A C : LocalCategory (B X)) (r : ℝ) (f : A ⟶ C),
    (D X).map (r • f) = r • (D X).map f)
  (ambientRestriction : ∀ (X U : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i), OpenRestriction X U i hi)
  (R : ∀ (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i),
    BidualityFunctor (D X) (D U))
  [∀ (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i),
    (R X U i hi).functor.Additive]
  [∀ (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i),
    (R X U i hi).functor.CommShift ℤ]
  [∀ (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i),
    (R X U i hi).functor.IsTriangulated]
  [∀ (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i),
    NatTrans.CommShift (R X U i hi).comparison.hom ℤ]
  (rUnderlying : ∀ (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i),
    (R X U i hi).functor ⋙ localInclusion (B U) ≅
      localInclusion (B X) ⋙ (ambientRestriction X U i hi).functor)
  (rLinear : ∀ (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (A C : LocalCategory (B X)) (r : ℝ) (f : A ⟶ C),
    (R X U i hi).functor.map (r • f) = r • (R X U i hi).functor.map f)
  (rIdentity : ∀ (X : TestSpace) (hi : Topology.IsOpenEmbedding (ContinuousMap.id X.top)),
    Nonempty (DualityFunctor.IdentityComparison (R X X (ContinuousMap.id X.top) hi).native))
  (rComposition : ∀ (X U V : TestSpace) (i : C(U.top, X.top)) (k : C(V.top, U.top))
    (hi : Topology.IsOpenEmbedding i) (hk : Topology.IsOpenEmbedding k)
    (hik : Topology.IsOpenEmbedding (i.comp k)),
    Nonempty (DualityFunctor.CompatibleIso
      ((R X U i hi).native.comp (R U V k hk).native) (R X V (i.comp k) hik).native))
  (P : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f),
    BidualityFunctor (D X) (D Y))
  [∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f),
    (P X Y f hf).functor.Additive]
  [∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f),
    (P X Y f hf).functor.CommShift ℤ]
  [∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f),
    (P X Y f hf).functor.IsTriangulated]
  [∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f),
    NatTrans.CommShift (P X Y f hf).comparison.hom ℤ]
  (pUnderlying : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f),
    (P X Y f hf).functor ⋙ localInclusion (B Y) ≅ localInclusion (B X) ⋙ derivedPush (TopCat.ofHom f))
  (pLinear : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f)
    (A C : LocalCategory (B X)) (r : ℝ) (a : A ⟶ C),
    (P X Y f hf).functor.map (r • a) = r • (P X Y f hf).functor.map a)
  (pIdentity : ∀ (X : TestSpace) (hi : IsProperMap (ContinuousMap.id X.top)),
    Nonempty (DualityFunctor.IdentityComparison (P X X (ContinuousMap.id X.top) hi).native))
  (pComposition : ∀ (X Y Z : TestSpace) (f : C(X.top, Y.top)) (g : C(Y.top, Z.top))
    (hf : IsProperMap f) (hg : IsProperMap g) (hgf : IsProperMap (g.comp f)),
    Nonempty (DualityFunctor.CompatibleIso
      ((P X Y f hf).native.comp (P Y Z g hg).native) (P X Z (g.comp f) hgf).native))
  (baseChange : ∀ (X Y U V : TestSpace)
    (f : C(X.top, Y.top)) (g : C(U.top, V.top)) (i : C(U.top, X.top)) (k : C(V.top, Y.top))
    (hf : IsProperMap f) (hg : IsProperMap g)
    (hi : Topology.IsOpenEmbedding i) (hk : Topology.IsOpenEmbedding k),
    IsPullback (TopCat.ofHom i) (TopCat.ofHom g) (TopCat.ofHom f) (TopCat.ofHom k) →
    Nonempty (DualityFunctor.CompatibleIso
      ((P X Y f hf).native.comp (R Y V k hk).native)
      ((R X U i hi).native.comp (P U V g hg).native)))
  (hLine : ∀ U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))),
    ∃ A : (D (TestSpace.euclideanOpen (2 * j + 3) U)).Form,
      Nonempty ((localInclusion (B (TestSpace.euclideanOpen (2 * j + 3) U))).obj A.obj ≅
        realConstantComplex (TestSpace.euclideanOpen (2 * j + 3) U).top))

include hEta hLinear ambientRestriction R rUnderlying rLinear rIdentity rComposition
  P pUnderlying pLinear pIdentity pComposition baseChange hLine

/-- Assemble the prescribed actual local theory from coherent bounded weak
operations, their original evaluation, test reflexivity, and constant lines. -/
theorem localTheoryOfRawOperations : Nonempty (LocalTheory j
    (fun X => reflexiveLocalCategory (B X) (D X) (hTest X))) := by
  let L := fun X => reflexiveLocalCategory (B X) (D X) (hTest X)
  let A := fun U => Classical.choose (hLine U)
  let e := fun U => Classical.choice (Classical.choose_spec (hLine U))
  let C := fun U => localFiniteConstantDataOfLine
    (L (TestSpace.euclideanOpen (2 * j + 3) U))
    (flatDuality (B (TestSpace.euclideanOpen (2 * j + 3) U))
      (D (TestSpace.euclideanOpen (2 * j + 3) U)) (hTest _))
    (flatDuality_linear _ _ _ (hLinear _))
    (flatFormOfBidual _ _ _ (A U)) (e U)
  refine ⟨{
    duality := fun X => flatDuality (B X) (D X) (hTest X)
    exact := fun X => flatDuality_isExact_of_commShift _ _ _ (hEta X)
    linear := fun X => flatDuality_linear _ _ _ (hLinear X)
    ambientRestriction := ambientRestriction
    restrict := fun X U i hi => flatExactFunctor _ _ _ _ _ _ (R X U i hi)
    restrictionUnderlying := fun X U i hi =>
      flatFunctorAmbientUnderlying _ _ _ _ _ _ (R X U i hi) _ (rUnderlying X U i hi)
    restrictionLinear := fun X U i hi => flatFunctor_linear _ _ _ _ _ _ _ (rLinear X U i hi)
    restrictionIdentity := fun X hi => ⟨flatIdentityComparison _ _ _ _
      (Classical.choice (rIdentity X hi))⟩
    restrictionComposition := fun X U V i k hi hk hik =>
      ⟨flatCompositionComparison _ _ _ _ _ _ _ _ _ _ _ _
        (Classical.choice (rComposition X U V i k hi hk hik))⟩
    proper := fun X Y f hf => flatExactFunctor _ _ _ _ _ _ (P X Y f hf)
    properUnderlying := fun X Y f hf =>
      flatFunctorAmbientUnderlying _ _ _ _ _ _ (P X Y f hf) _ (pUnderlying X Y f hf)
    properLinear := fun X Y f hf => flatFunctor_linear _ _ _ _ _ _ _ (pLinear X Y f hf)
    properIdentity := fun X hi => ⟨flatIdentityComparison _ _ _ _
      (Classical.choice (pIdentity X hi))⟩
    properComposition := fun X Y Z f g hf hg hgf =>
      ⟨flatCompositionComparison _ _ _ _ _ _ _ _ _ _ _ _
        (Classical.choice (pComposition X Y Z f g hf hg hgf))⟩
    properOpenBaseChange := fun X Y U V f g i k hf hg hi hk hbc =>
      ⟨flatCoherenceSquare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (Classical.choice (baseChange X Y U V f g i k hf hg hi hk hbc))⟩
    homeoConstantIso := fun X Y g =>
      Submission.Lib.HS304CompactSourceFunctors.canonicalConstantPush_isIso_of_iso
        (TopCat.isoOfHomeo g)
    finiteConstants := fun U => (C U).functor
    finiteConstantsUnderlying := fun U => (C U).underlying
    finiteDualComparison := fun U => (C U).comparison
    finiteBidualCoherence := fun U V => (C U).coherent V }⟩

end
end Submission.Obl.hs304_local_verdier_theory_exists
