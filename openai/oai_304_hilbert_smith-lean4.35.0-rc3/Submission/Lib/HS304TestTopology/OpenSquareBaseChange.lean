-- Adapted from: here:o028
import Submission.Lib.HS304TestTopology.OpenExtension
import Submission.Lib.HS304DerivedSheaves.DerivedSheaves
import Submission.Lib.HS304DerivedSheaves.DerivedComposition
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

namespace Submission.Lib.HS304TestTopology

open CategoryTheory TopologicalSpace Topology Opposite Set
open scoped Submission.Lib.HS304DerivedSheaves

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

/-- The two source opens computing open base change agree for any actual
cartesian square of open embeddings. -/
theorem openSquare_sectionOpens {X Y X' Y' : TopCat.{0}}
    (f : X ⟶ Y) (g : X' ⟶ Y') (i : X' ⟶ X) (k : Y' ⟶ Y)
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k)
    (sq : IsPullback i g f k) (O : Opens Y') :
    (Opens.map f).obj (hk.functor.obj O) =
      hi.functor.obj ((Opens.map g).obj O) := by
  ext x
  change (∃ y : Y', y ∈ O ∧ k y = f x) ↔
    ∃ z : X', g z ∈ O ∧ i z = x
  constructor
  · rintro ⟨y, hy, hxy⟩
    let a : TopCat.of PUnit ⟶ X := TopCat.ofHom (ContinuousMap.const _ x)
    let b : TopCat.of PUnit ⟶ Y' := TopCat.ofHom (ContinuousMap.const _ y)
    obtain ⟨l, hl, hr⟩ := sq.exists_lift a b (by ext; exact hxy.symm)
    refine ⟨l PUnit.unit, ?_, ?_⟩
    · have he : g (l PUnit.unit) = y := ConcreteCategory.congr_hom hr PUnit.unit
      exact he.symm ▸ hy
    · exact ConcreteCategory.congr_hom hl PUnit.unit
  · rintro ⟨z, hz, rfl⟩
    refine ⟨g z, hz, ?_⟩
    exact (ConcreteCategory.congr_hom sq.w z).symm

/-- Sectionwise restriction along an open embedding, with all endpoints
expressed using the same topological sheaf categories. -/
abbrev openModuleRestriction (R : Type) [Ring R] {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    Y.Sheaf (ModuleCat.{0} R) ⥤ X.Sheaf (ModuleCat.{0} R) :=
  hi.sheafPullback (ModuleCat.{0} R)

local instance openSquareRestriction_additive (R : Type) [Ring R] {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : IsOpenEmbedding i) : (openModuleRestriction R i hi).Additive where
  map_add := by intros; rfl

local instance openModuleRestriction_injective (R : Type) [Ring R] {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (openModuleRestriction R i hi).PreservesInjectiveObjects :=
  openRestriction_preservesInjectiveObjects R i hi

local instance openSquarePullback_additive (R : Type) [Ring R] {X Y : TopCat.{0}}
    (i : X ⟶ Y) : (TopCat.Sheaf.pullback (ModuleCat.{0} R) i).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The sectionwise open restriction is Mathlib's actual inverse image. -/
def openRestrictionPullbackIso (R : Type) [Ring R] {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    openModuleRestriction R i hi ≅ TopCat.Sheaf.pullback (ModuleCat.{0} R) i :=
  (hi.sheafPullbackIso (ModuleCat.{0} R)).symm

/-- The same inverse-image identification for the chosen derived functors. -/
def derivedOpenRestrictionPullbackIso (R : Type) [Ring R] {X Y : TopCat.{0}}
    [HasDerivedCategory (X.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory (Y.Sheaf (ModuleCat.{0} R))]
    (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (openModuleRestriction R i hi).rightDerivedFunctorPlus ≅
      (TopCat.Sheaf.pullback (ModuleCat.{0} R) i).rightDerivedFunctorPlus :=
  Submission.Lib.HS304DerivedSheaves.derivedPlusNatIso (openRestrictionPullbackIso R i hi)

/-- Actual ordinary sheaf open base change for an arbitrary cartesian
square; neither map needs to be proper. -/
def pushforwardOpenSquareIso (R : Type) [Ring R] {X Y X' Y' : TopCat.{0}}
    (f : X ⟶ Y) (g : X' ⟶ Y') (i : X' ⟶ X) (k : Y' ⟶ Y)
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (sq : IsPullback i g f k) :
    TopCat.Sheaf.pushforward (ModuleCat.{0} R) f ⋙ openModuleRestriction R k hk ≅
      openModuleRestriction R i hi ⋙ TopCat.Sheaf.pushforward (ModuleCat.{0} R) g := by
  refine NatIso.ofComponents (fun F => ?_) ?_
  · let eta :
        ((openModuleRestriction R k hk).obj
          ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).obj F)).obj ≅
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) g).obj
          ((openModuleRestriction R i hi).obj F)).obj :=
      NatIso.ofComponents
        (fun O => F.obj.mapIso (eqToIso
          (congrArg op (openSquare_sectionOpens f g i k hi hk sq O.unop)))) (by
            intro O P a
            change F.obj.map _ ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map _
            rw [← F.obj.map_comp, ← F.obj.map_comp]
            congr 1)
    exact (fullyFaithfulSheafToPresheaf
      (Opens.grothendieckTopology Y') (ModuleCat.{0} R)).preimageIso eta
  · intro F G a
    apply (TopCat.Sheaf.forget (ModuleCat.{0} R) Y').map_injective
    apply NatTrans.ext
    funext O
    exact (a.hom.naturality _).symm

/-- Open base change between the actual chosen bounded-below derived
functors, for any cartesian square of open embeddings. -/
def derivedPushforwardOpenSquareIso (R : Type) [Ring R] {X Y X' Y' : TopCat.{0}}
    [HasDerivedCategory (X.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory (Y.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory (X'.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory (Y'.Sheaf (ModuleCat.{0} R))]
    (f : X ⟶ Y) (g : X' ⟶ Y') (i : X' ⟶ X) (k : Y' ⟶ Y)
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (sq : IsPullback i g f k) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).rightDerivedFunctorPlus ⋙
        (openModuleRestriction R k hk).rightDerivedFunctorPlus ≅
      (openModuleRestriction R i hi).rightDerivedFunctorPlus ⋙
        (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g).rightDerivedFunctorPlus :=
  (Submission.Lib.HS304DerivedSheaves.derivedCompositionIso _ _).symm ≪≫
    Submission.Lib.HS304DerivedSheaves.derivedPlusNatIso
      (pushforwardOpenSquareIso R f g i k hi hk sq) ≪≫
    Submission.Lib.HS304DerivedSheaves.derivedCompositionIso _ _

/-- Open base change with the actual inverse-image and direct-image functors
of the accepted bounded-below sheaf library. -/
def derivedOpenSquarePullbackIso (R : Type) [Ring R] {X Y X' Y' : TopCat.{0}}
    [HasDerivedCategory (X.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory (Y.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory (X'.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory (Y'.Sheaf (ModuleCat.{0} R))]
    (f : X ⟶ Y) (g : X' ⟶ Y') (i : X' ⟶ X) (k : Y' ⟶ Y)
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (sq : IsPullback i g f k) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).rightDerivedFunctorPlus ⋙
        (TopCat.Sheaf.pullback (ModuleCat.{0} R) k).rightDerivedFunctorPlus ≅
      (TopCat.Sheaf.pullback (ModuleCat.{0} R) i).rightDerivedFunctorPlus ⋙
        (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g).rightDerivedFunctorPlus :=
  Functor.isoWhiskerLeft _ (derivedOpenRestrictionPullbackIso R k hk).symm ≪≫
    derivedPushforwardOpenSquareIso R f g i k hi hk sq ≪≫
    Functor.isoWhiskerRight (derivedOpenRestrictionPullbackIso R i hi) _

end

end Submission.Lib.HS304TestTopology
