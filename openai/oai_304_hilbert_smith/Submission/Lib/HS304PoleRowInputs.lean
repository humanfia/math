-- Adapted from: here:o242
-- Definitions written by session x1140/x1194 for the split of o242. `sphereObjects`,
-- `sphereSupport` and `DenseDoubling` spell the frozen hypotheses of o242 in the way
-- sessions x1074 and x1094 spelled them on their o242 branches; positive regions follow
-- the centered regions of session x1018 (o194); the remaining definitions are new.
import Submission.Lib.HS304SphereWittInputs
import Submission.Lib.HS304TranslatedDuality
import Submission.Lib.HS304SemialgebraicWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# Inputs for the translated pole localization rows

Definitions only. Neighboring translates of exact dualities and exact
functors, the specified push of a geometry as an exact functor, the literal
native sphere object properties and compact cohomology supports, positive
regions of finitely many linear functionals on the standard sphere, Witt
equality and neutrality inside a full subcategory, the intrinsic range of a
localization boundary, and five propositions: natural Witt localization rows,
centered contraction of positive regions, cover cofinality of two properties,
native cofinality for open covers of open subsets of a sphere, and dense
doubling. Nothing here asserts that any of these propositions holds.
-/

namespace Submission.Lib.HS304PoleRowInputs

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304TranslatedDuality Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304FiniteAlgebra

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

section Iterates

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [HasZeroObject B] [Pretriangulated B]

/-- The `m`-fold neighboring translate of an exact duality, with its
exactness. Degree zero is the duality itself; each step is the accepted
`neighborDuality`, the target of the symmetric-cone boundary. -/
def neighborIterate (D : Duality C) (hD : D.IsExact) : ℕ → {E : Duality C // E.IsExact}
  | 0 => ⟨D, hD⟩
  | m + 1 => ⟨neighborDuality (neighborIterate D hD m).1 (neighborIterate D hD m).2,
      neighborDuality_exact _ _⟩

/-- The same translate of an exact duality functor. Its underlying functor is
the original one in every degree. -/
def neighborIterateFunctor {D : Duality C} {E : Duality B} (hD : D.IsExact) (hE : E.IsExact)
    (F : ExactDualityFunctor D E) :
    ∀ m : ℕ, ExactDualityFunctor (neighborIterate D hD m).1 (neighborIterate E hE m).1
  | 0 => F
  | m + 1 => neighborFunctor (neighborIterate D hD m).2 (neighborIterate E hE m).2
      (neighborIterateFunctor hD hE F m)

end Iterates

section Geometry

/-- The specified push of a geometry, as an exact duality functor. -/
def pushExact {j : ℕ} (T : Geometry j) (X Y : TestSpace) (f : C(X.top, Y.top)) :
    ExactDualityFunctor (T.duality X) (T.duality Y) where
  toDualityFunctor := T.push X Y f
  additive := T.pushAdditive X Y f
  commShift := T.pushShift X Y f
  distinguished := T.pushDistinguished X Y f
  comparisonShift := T.comparisonShift X Y f

/-- The duality of a geometry on a test space, in neighboring degree `m`. -/
def degreeDuality {j : ℕ} (T : Geometry j) (m : ℕ) (X : TestSpace) :
    Duality (TestCategory X.top) :=
  (neighborIterate (T.duality X) (T.exact X) m).1

/-- The push of a geometry along `f`, in neighboring degree `m`. -/
def degreePush {j : ℕ} (T : Geometry j) (m : ℕ) {X Y : TestSpace} (f : C(X.top, Y.top)) :
    ExactDualityFunctor (degreeDuality T m X) (degreeDuality T m Y) :=
  neighborIterateFunctor (T.exact X) (T.exact Y) (pushExact T X Y f) m

end Geometry

section Sphere

/-- The literal native object property on the standard sphere: semialgebraic
objects for `true`, all compact-source tests for `false`. -/
def sphereObjects (n : ℕ) (s : Bool) : ObjectProperty (Ambient (TestSpace.sphere n).top) :=
  if s then semialgebraicObjects n else testObjects (TestSpace.sphere n).top

/-- The frozen compact cohomology-stalk support property in an open set, on a
native sphere category. -/
def sphereSupport (n : ℕ) (s : Bool) (U : TopologicalSpace.Opens (TestSpace.sphere n).top) :
    ObjectProperty (sphereObjects n s).FullSubcategory := fun A =>
  ∃ K : Set (TestSpace.sphere n).top, IsCompact K ∧ K ⊆ U ∧
    ∀ x, x ∉ K → ∀ r : ℤ, IsZero
      (sheafStalk (TestSpace.sphere n).top (cohomologySheaf (TestSpace.sphere n).top A.obj r) x)

/-- Compact cohomology-stalk support inside an arbitrary subset. -/
def CompactSupportIn {X : TopCat.{0}} (W : Set X) : ObjectProperty (Ambient X) := fun A =>
  ∃ K : Set X, IsCompact K ∧ K ⊆ W ∧
    ∀ x, x ∉ K → ∀ r : ℤ, IsZero (sheafStalk X (cohomologySheaf X A r) x)

/-- The open region of the standard sphere where, for some index set in `F`,
all the listed linear functionals are positive. -/
def positiveRegion (n : ℕ) {k : ℕ} (l : Fin k → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (F : Finset (Finset (Fin k))) : Set (TestSpace.sphere n).top :=
  {x | ∃ t ∈ F, ∀ i ∈ t, 0 < l i x.val}

end Sphere

section Neutral

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasBinaryBiproducts C]
  (D : Duality C) (S : ObjectProperty C)

/-- A form whose object lies in `S`, with a lagrangian whose object lies in `S`. -/
def NeutralIn (A : D.Form) : Prop :=
  S A.obj ∧ ∃ L : A.Lagrangian, S L.obj

/-- The form becomes neutral in `S` after adding a form neutral in `S`. For a
duality-stable thick `S`, this is the vanishing of its class in the native
Witt presentation of `S`. -/
def StablyNeutralIn (A : D.Form) : Prop :=
  ∃ N E : D.Form, NeutralIn D S N ∧ A.IsOrthogonalSum N E ∧ NeutralIn D S E

/-- Equality of the two classes inside `S`: the sum of `A` with an opposite of
`B` is stably neutral in `S`. -/
def WittEqIn (A B : D.Form) : Prop :=
  ∃ B' E : D.Form, B.IsOpposite B' ∧ A.IsOrthogonalSum B' E ∧ StablyNeutralIn D S E

/-- The sum of `A` with an opposite of `B` is itself neutral in `S`, with its
object and a lagrangian in `S`. -/
def NeutralDiffIn (A B : D.Form) : Prop :=
  ∃ B' E : D.Form, B.IsOpposite B' ∧ A.IsOrthogonalSum B' E ∧ NeutralIn D S E

end Neutral

section Boundary

variable {J : Type*} [Category* J] [Preadditive J] [HasShift J ℤ] [HasZeroObject J]
  [∀ n : ℤ, (shiftFunctor J n).Additive] [Pretriangulated J] [HasBinaryBiproducts J]
  {K : Type*} [Category* K] [Preadditive K] [HasShift K ℤ] [HasZeroObject K]
  [∀ n : ℤ, (shiftFunctor K n).Additive] [Pretriangulated K] [HasBinaryBiproducts K]
  {DJ : Duality J} {DK : Duality K}

/-- The values of a boundary map are exactly the classes of forms of the
subcategory, for its neighboring duality, whose image in the ambient
category is actually neutral (not only stably neutral). -/
def BoundaryRange {G : Type*} [AddCommGroup G] (hJ : DJ.IsExact) (hK : DK.IsExact)
    (ι : ExactDualityFunctor DJ DK) (δ : G →+ WittGroup (neighborDuality DJ hJ)) : Prop :=
  ∀ x : WittGroup (neighborDuality DJ hJ), x ∈ Set.range δ ↔
    ∃ A : (neighborDuality DJ hJ).Form, wittClass _ A = x ∧
      ((neighborFunctor hJ hK ι).toDualityFunctor.mapForm A).IsNeutral

end Boundary

section Propositions

/-- Natural Witt localization rows. Two localization situations
`J i → K i → Q i` (exact dualities; `ι i` fully faithful with retract-closed
essential image; `π i` a localization at the cones in that image; `K i` fully
faithful and triangulated inside an actual derived sheaf category) and exact
comparison functors whose two squares carry pairing-compatible isomorphisms
that also commute with all shifts. Then there are boundary maps into the
neighboring duality of `J i`: each row is exact at `W(K i)` and `W(Q i)`, the
values of each boundary are exactly the classes of neighboring forms of `J i`
with actually neutral image in `K i` (`BoundaryRange`), and the boundaries are
natural for the comparison. Exactness at the third position is not asserted:
abstractly it needs the enriched octahedral axiom, and for covers by
contractible pieces it follows from a point contraction. -/
def LocalizationRows : Prop :=
  ∀ (X₁ X₂ : TopCat.{0}) (J₁ K₁ Q₁ J₂ K₂ Q₂ : Type 1)
    [Category.{1} J₁] [Preadditive J₁] [HasShift J₁ ℤ] [HasZeroObject J₁]
    [∀ n : ℤ, (shiftFunctor J₁ n).Additive] [Pretriangulated J₁] [HasBinaryBiproducts J₁]
    [Category.{1} K₁] [Preadditive K₁] [HasShift K₁ ℤ] [HasZeroObject K₁]
    [∀ n : ℤ, (shiftFunctor K₁ n).Additive] [Pretriangulated K₁] [HasBinaryBiproducts K₁]
    [Category.{1} Q₁] [Preadditive Q₁] [HasShift Q₁ ℤ] [HasZeroObject Q₁]
    [∀ n : ℤ, (shiftFunctor Q₁ n).Additive] [Pretriangulated Q₁] [HasBinaryBiproducts Q₁]
    [Category.{1} J₂] [Preadditive J₂] [HasShift J₂ ℤ] [HasZeroObject J₂]
    [∀ n : ℤ, (shiftFunctor J₂ n).Additive] [Pretriangulated J₂] [HasBinaryBiproducts J₂]
    [Category.{1} K₂] [Preadditive K₂] [HasShift K₂ ℤ] [HasZeroObject K₂]
    [∀ n : ℤ, (shiftFunctor K₂ n).Additive] [Pretriangulated K₂] [HasBinaryBiproducts K₂]
    [Category.{1} Q₂] [Preadditive Q₂] [HasShift Q₂ ℤ] [HasZeroObject Q₂]
    [∀ n : ℤ, (shiftFunctor Q₂ n).Additive] [Pretriangulated Q₂] [HasBinaryBiproducts Q₂]
    (E₁ : K₁ ⥤ Ambient X₁) (E₂ : K₂ ⥤ Ambient X₂) [E₁.CommShift ℤ] [E₂.CommShift ℤ],
    E₁.Additive → E₂.Additive → E₁.IsTriangulated → E₂.IsTriangulated →
    E₁.Full → E₁.Faithful → E₂.Full → E₂.Faithful →
    ∀ (DJ₁ : Duality J₁) (DK₁ : Duality K₁) (DQ₁ : Duality Q₁)
      (DJ₂ : Duality J₂) (DK₂ : Duality K₂) (DQ₂ : Duality Q₂)
      (hJ₁ : DJ₁.IsExact) (hK₁ : DK₁.IsExact) (_hQ₁ : DQ₁.IsExact)
      (hJ₂ : DJ₂.IsExact) (hK₂ : DK₂.IsExact) (_hQ₂ : DQ₂.IsExact)
      (ι₁ : ExactDualityFunctor DJ₁ DK₁) (π₁ : ExactDualityFunctor DK₁ DQ₁)
      (ι₂ : ExactDualityFunctor DJ₂ DK₂) (π₂ : ExactDualityFunctor DK₂ DQ₂)
      (gJ : ExactDualityFunctor DJ₁ DJ₂) (gK : ExactDualityFunctor DK₁ DK₂)
      (gQ : ExactDualityFunctor DQ₁ DQ₂),
    ι₁.functor.Full → ι₁.functor.Faithful → ι₂.functor.Full → ι₂.functor.Faithful →
    (∀ (Y : K₁) (Z : J₁), Nonempty (Retract Y (ι₁.functor.obj Z)) → ι₁.functor.essImage Y) →
    (∀ (Y : K₂) (Z : J₂), Nonempty (Retract Y (ι₂.functor.obj Z)) → ι₂.functor.essImage Y) →
    π₁.functor.IsLocalization ι₁.functor.essImage.trW →
    π₂.functor.IsLocalization ι₂.functor.essImage.trW →
    (∃ e : DualityFunctor.CompatibleIso (ι₁.toDualityFunctor.comp gK.toDualityFunctor)
        (gJ.toDualityFunctor.comp ι₂.toDualityFunctor),
      letI := ι₁.commShift
      letI := gK.commShift
      letI := gJ.commShift
      letI := ι₂.commShift
      NatTrans.CommShift
        (show ι₁.functor ⋙ gK.functor ⟶ gJ.functor ⋙ ι₂.functor from e.iso.hom) ℤ) →
    (∃ e : DualityFunctor.CompatibleIso (π₁.toDualityFunctor.comp gQ.toDualityFunctor)
        (gK.toDualityFunctor.comp π₂.toDualityFunctor),
      letI := π₁.commShift
      letI := gQ.commShift
      letI := gK.commShift
      letI := π₂.commShift
      NatTrans.CommShift
        (show π₁.functor ⋙ gQ.functor ⟶ gK.functor ⋙ π₂.functor from e.iso.hom) ℤ) →
    ∃ (δ₁ : WittGroup DQ₁ →+ WittGroup (neighborDuality DJ₁ hJ₁))
      (δ₂ : WittGroup DQ₂ →+ WittGroup (neighborDuality DJ₂ hJ₂)),
      Function.Exact (nativeMapWittGroup ι₁) (nativeMapWittGroup π₁) ∧
      Function.Exact (nativeMapWittGroup π₁) δ₁ ∧ BoundaryRange hJ₁ hK₁ ι₁ δ₁ ∧
      Function.Exact (nativeMapWittGroup ι₂) (nativeMapWittGroup π₂) ∧
      Function.Exact (nativeMapWittGroup π₂) δ₂ ∧ BoundaryRange hJ₂ hK₂ ι₂ δ₂ ∧
      ∀ x, nativeMapWittGroup (neighborFunctor hJ₁ hJ₂ gJ) (δ₁ x) =
        δ₂ (nativeMapWittGroup gQ x)

/-- Centered contraction of positive regions, in every neighboring degree, for
the semialgebraic (`true`) and the continuous (`false`) native sphere objects.
Let `Y` be a positive region of nonempty index sets with a common center `c`
(every functional of every index set in `F` is positive at `c`, so `-c ∉ Y`)
and let `p` be any point of `Y`.
Every native form supported in `Y` is Witt-equal, inside the native objects
supported in `Y`, to the push of some form of the point test category to `p`;
and after some exact self-functor whose underlying functor is isomorphic to
the identity, its sum with the opposite of such a pushed point form is
actually neutral there (the pushed cylinder lagrangian).

Only classes reached by the specified pushes are compared, never a push of a
form with the form itself, so the assertions do not depend on how the shift
comparisons of the specified pushes are normalized. -/
def RegionContraction {j : ℕ} (T : Geometry j) : Prop :=
  ∀ (s : Bool) (n m k : ℕ) (l : Fin k → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (F : Finset (Finset (Fin k))) (c p : (TestSpace.sphere n).top),
    (∀ t ∈ F, t.Nonempty) → (∀ t ∈ F, ∀ i ∈ t, 0 < l i c.val) → p ∈ positiveRegion n l F →
    ∀ A : (degreeDuality T m (TestSpace.sphere n)).Form,
      sphereObjects n s A.obj.obj → CompactSupportIn (positiveRegion n l F) A.obj.obj →
      (∃ B : (degreeDuality T m TestSpace.point).Form,
        WittEqIn (degreeDuality T m (TestSpace.sphere n))
          (fun C => sphereObjects n s C.obj ∧ CompactSupportIn (positiveRegion n l F) C.obj) A
          ((degreePush T m (ContinuousMap.const TestSpace.point.top p)).toDualityFunctor.mapForm
            B)) ∧
      ∃ (G : ExactDualityFunctor (degreeDuality T m (TestSpace.sphere n))
          (degreeDuality T m (TestSpace.sphere n)))
        (B : (degreeDuality T m TestSpace.point).Form),
        Nonempty (G.functor ≅ 𝟭 _) ∧
        NeutralDiffIn (degreeDuality T m (TestSpace.sphere n))
          (fun C => sphereObjects n s C.obj ∧ CompactSupportIn (positiveRegion n l F) C.obj)
          (G.toDualityFunctor.mapForm A)
          ((degreePush T m (ContinuousMap.const TestSpace.point.top p)).toDualityFunctor.mapForm
            B)

/-- Cover cofinality of two properties `P` and `Q` of a pretriangulated
category: for arbitrary categorical localizations of `Q` at its cones in `P`
and of the whole category at its cones in `P`, every functor between them
compatible with the inclusion of `Q` is fully faithful, and every target
object is a retract of an image object. -/
def CoverCofinal (C : Type*) [Category C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (P Q : ObjectProperty C) [Q.IsTriangulated] : Prop :=
  ∀ (A B : Type 1) [Category.{1} A] [Category.{1} B]
    (L : Q.FullSubcategory ⥤ A) (R : C ⥤ B) (F : A ⥤ B),
    L.IsLocalization (P.inverseImage Q.ι).trW → R.IsLocalization P.trW →
    Nonempty (L ⋙ F ≅ Q.ι ⋙ R) →
    F.Full ∧ F.Faithful ∧ ∀ Y : B, ∃ X : A, Nonempty (Retract Y (F.obj X))

/-- Native cover cofinality inside the native objects compactly supported in an
open subset `W` of the standard sphere, for every open cover `U ⊔ V = W`. For
`W = ⊤` this is the native cover cofinality of o241. -/
def NativeOpenCoverCofinality : Prop :=
  ∀ (d : ℕ) (s : Bool) [(sphereObjects d s).IsTriangulated]
    (U V W : TopologicalSpace.Opens (TestSpace.sphere d).top), U ⊔ V = W →
    ∀ [(sphereSupport d s W).IsTriangulated]
      [((sphereSupport d s V).inverseImage (sphereSupport d s W).ι).IsTriangulated],
      CoverCofinal (sphereSupport d s W).FullSubcategory
        ((sphereSupport d s U).inverseImage (sphereSupport d s W).ι)
        ((sphereSupport d s V).inverseImage (sphereSupport d s W).ι)

/-- The general dense-doubling hypothesis of o242's conditional middle family. -/
def DenseDoubling : Prop :=
  ∀ (A C : Type 1) [Category.{1} A] [Category.{1} C]
    [Preadditive A] [Preadditive C] [HasShift A ℤ] [HasShift C ℤ]
    [HasZeroObject A] [HasZeroObject C]
    [∀ n : ℤ, (shiftFunctor A n).Additive]
    [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated A] [Pretriangulated C]
    [HasBinaryBiproducts A] [HasBinaryBiproducts C]
    (DA : Duality A) (DC : Duality C) (G : ExactDualityFunctor DA DC),
    G.functor.Full → G.functor.Faithful →
    (∀ Y : C, ∃ X : A, Nonempty (Retract Y (G.functor.obj X))) →
    ∀ q : WittGroup DA →+ WittGroup DC,
    (∀ a : DA.Form, q (wittClass DA a) = wittClass DC (G.toDualityFunctor.mapForm a)) →
      HasExponentBound q 2

end Propositions

end

end Submission.Lib.HS304PoleRowInputs
