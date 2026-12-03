-- Adapted from: here:o028
-- finiteVectorDual and finiteVectorBidual are adapted from the same LOT
-- obligation, session x0121, commit 2310e7b,
-- Submission/Obl/hs304_fixed_lattice_characters/FiniteVectorDuality.lean.
import Submission.Lib.HS304SheafWitt.Canonical
import Submission.Lib.HS304SheafWitt.Forms
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Lib.HS304SheafWitt

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  Opposite TopologicalSpace

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X
local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X

/-- A local reflexive category is a full thick subcategory of actual derived
sheaves. Its objects are bounded, and it contains the fixed compact-source
category. It is auxiliary: the integral sphere carrier remains TestCategory. -/
structure LocalCategoryData (X : TestSpace) where
  objects : ObjectProperty (Ambient X.top)
  triangulated : objects.IsTriangulated
  retracts : objects.IsStableUnderRetracts
  containsTest : testObjects X.top ≤ objects
  bounded : ∀ A : objects.FullSubcategory, ∃ a b : ℤ, ∀ r : ℤ,
    r < a ∨ b < r → IsZero (cohomologySheaf X.top A.obj r)
  testCompactSupport : ∀ A : TestCategory X.top,
    ∃ K : Set X.top, IsCompact K ∧ ∀ x : X.top, x ∉ K → ∀ r : ℤ,
      IsZero (sheafStalk X.top (cohomologySheaf X.top A.obj r) x)

local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

abbrev LocalCategory {X : TestSpace} (L : LocalCategoryData X) := L.objects.FullSubcategory

abbrev localInclusion {X : TestSpace} (L : LocalCategoryData X) :
    LocalCategory L ⥤ Ambient X.top := L.objects.ι

/-- The actual full inclusion from compact-source objects to local objects. -/
def coreToLocal {X : TestSpace} (L : LocalCategoryData X) :
    TestCategory X.top ⥤ LocalCategory L where
  obj A := ⟨A.obj, L.containsTest A.obj A.property⟩
  map f := ObjectProperty.homMk f.hom

/-- Actual finite-dimensional real linear duality. -/
abbrev finiteVectorDual : (FGModuleCat.{0} ℝ)ᵒᵖ ⥤ FGModuleCat.{0} ℝ where
  obj V := FGModuleCat.of ℝ (Module.Dual ℝ V.unop)
  map f := FGModuleCat.ofHom f.unop.hom.hom.dualMap
  map_id V := by apply FGModuleCat.hom_ext; rfl
  map_comp f g := by apply FGModuleCat.hom_ext; ext φ x; rfl

/-- Canonical evaluation, rather than a freely chosen biduality. -/
def finiteVectorBidual :
    𝟭 (FGModuleCat.{0} ℝ) ≅ finiteVectorDual.rightOp ⋙ finiteVectorDual :=
  NatIso.ofComponents (fun V => (Module.evalEquiv ℝ V).toFGModuleCatIso) (by
    intro V W f
    apply FGModuleCat.hom_ext
    ext x
    rfl)

/-- The geometric duality operations on local restrictions. No duality on
all bounded-below sheaves is asserted. Every operation is tied to the actual
sheaf functor in the ambient derived category. -/
structure LocalTheory (j : ℕ) (L : ∀ X : TestSpace, LocalCategoryData X) where
  duality : ∀ X : TestSpace, Duality (LocalCategory (L X))
  exact : ∀ X : TestSpace, (duality X).IsExact
  linear : ∀ (X : TestSpace) (A B : LocalCategory (L X)) (r : ℝ) (f : A ⟶ B),
    (duality X).map (r • f) = r • (duality X).map f
  ambientRestriction : ∀ (X U : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i), OpenRestriction X U i hi
  restrict : ∀ (X U : TestSpace) (i : C(U.top, X.top)) (_hi : Topology.IsOpenEmbedding i),
    ExactDualityFunctor (duality X) (duality U)
  restrictionUnderlying : ∀ (X U : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i),
    (restrict X U i hi).functor ⋙ localInclusion (L U) ≅
      localInclusion (L X) ⋙ (ambientRestriction X U i hi).functor
  restrictionLinear : ∀ (X U : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) (A B : LocalCategory (L X)) (r : ℝ) (a : A ⟶ B),
    (restrict X U i hi).functor.map (r • a) = r • (restrict X U i hi).functor.map a
  restrictionIdentity : ∀ (X : TestSpace) (hi : Topology.IsOpenEmbedding (ContinuousMap.id X.top)),
    Nonempty (DualityFunctor.IdentityComparison
      (restrict X X (ContinuousMap.id X.top) hi).toDualityFunctor)
  restrictionComposition : ∀ (X U V : TestSpace) (i : C(U.top, X.top)) (k : C(V.top, U.top))
    (hi : Topology.IsOpenEmbedding i) (hk : Topology.IsOpenEmbedding k)
    (hik : Topology.IsOpenEmbedding (i.comp k)),
    Nonempty (DualityFunctor.CompatibleIso
      ((restrict X U i hi).toDualityFunctor.comp (restrict U V k hk).toDualityFunctor)
      (restrict X V (i.comp k) hik).toDualityFunctor)
  proper : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (_hf : IsProperMap f),
    ExactDualityFunctor (duality X) (duality Y)
  properUnderlying : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f),
    (proper X Y f hf).functor ⋙ localInclusion (L Y) ≅
      localInclusion (L X) ⋙ derivedPush (TopCat.ofHom f)
  properLinear : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f)
    (A B : LocalCategory (L X)) (r : ℝ) (a : A ⟶ B),
    (proper X Y f hf).functor.map (r • a) = r • (proper X Y f hf).functor.map a
  properIdentity : ∀ (X : TestSpace) (hi : IsProperMap (ContinuousMap.id X.top)),
    Nonempty (DualityFunctor.IdentityComparison
      (proper X X (ContinuousMap.id X.top) hi).toDualityFunctor)
  properComposition : ∀ (X Y Z : TestSpace) (f : C(X.top, Y.top)) (g : C(Y.top, Z.top))
    (hf : IsProperMap f) (hg : IsProperMap g) (hgf : IsProperMap (g.comp f)),
    Nonempty (DualityFunctor.CompatibleIso
      ((proper X Y f hf).toDualityFunctor.comp (proper Y Z g hg).toDualityFunctor)
      (proper X Z (g.comp f) hgf).toDualityFunctor)
  properOpenBaseChange : ∀ (X Y U V : TestSpace)
    (f : C(X.top, Y.top)) (g : C(U.top, V.top))
    (i : C(U.top, X.top)) (k : C(V.top, Y.top))
    (hf : IsProperMap f) (hg : IsProperMap g)
    (hi : Topology.IsOpenEmbedding i) (hk : Topology.IsOpenEmbedding k),
    IsPullback (TopCat.ofHom i) (TopCat.ofHom g) (TopCat.ofHom f) (TopCat.ofHom k) →
    Nonempty (DualityFunctor.CompatibleIso
      ((proper X Y f hf).toDualityFunctor.comp (restrict Y V k hk).toDualityFunctor)
      ((restrict X U i hi).toDualityFunctor.comp (proper U V g hg).toDualityFunctor))
  homeoConstantIso : ∀ (X Y : TestSpace) (g : X.top ≃ₜ Y.top),
    IsIso (canonicalConstantPush (TopCat.ofHom (g : C(X.top, Y.top))))
  finiteConstants : ∀ U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))),
    FGModuleCat.{0} ℝ ⥤ LocalCategory (L (TestSpace.euclideanOpen (2 * j + 3) U))
  finiteConstantsUnderlying : ∀ U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))),
    finiteConstants U ⋙ localInclusion (L (TestSpace.euclideanOpen (2 * j + 3) U)) ≅
      forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ) ⋙
        constantComplexFunctor (TestSpace.euclideanOpen (2 * j + 3) U).top
  finiteDualComparison : ∀ U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))),
    finiteVectorDual ⋙ finiteConstants U ≅ (finiteConstants U).op ⋙
      (duality (TestSpace.euclideanOpen (2 * j + 3) U)).functor
  finiteBidualCoherence : ∀ (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (V : FGModuleCat.{0} ℝ),
    (finiteConstants U).map (finiteVectorBidual.app V).hom ≫
      ((finiteDualComparison U).app (op (finiteVectorDual.obj (op V)))).hom =
      ((duality (TestSpace.euclideanOpen (2 * j + 3) U)).eta
        ((finiteConstants U).obj V)).hom ≫
      (duality (TestSpace.euclideanOpen (2 * j + 3) U)).map
        ((finiteDualComparison U).app (op V)).hom

end
end Submission.Lib.HS304SheafWitt
