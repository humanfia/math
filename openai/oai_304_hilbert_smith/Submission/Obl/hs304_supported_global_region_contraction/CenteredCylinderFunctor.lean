-- Adapted from this LOT tree, o250 session x1221, commit dc79c2a434.
-- Source: Submission/Obl/hs304_translated_region_contraction/CenteredCylinderFunctor.lean. Existing attributions below are retained.
-- Adapted from this LOT tree, o242/x1074, Submission/Obl/hs304_translated_pole_localization_data/PoleCylinderFunctor.lean.
-- Existing source attribution follows.
-- Adapted from this LOT tree, o194 session x0978, commit 1a770f83.
-- Source: Submission/Obl/hs304_geometric_pole_rows/PoleCylinderFunctor.lean.
-- Use the accepted o196 proper-base-change theorem; its five-module copy is omitted.
import Submission.Obl.hs304_supported_global_region_contraction.CenteredGeneratorCylinders
import Submission.Obl.hs304_supported_global_region_contraction.CenteredChartObjects
import Submission.Obl.hs304_compact_cylinder_neutral.ProperBaseChange
import Submission.Obl.hs304_point_duality_hom_bridge.Bridge

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_supported_global_region_contraction

open CategoryTheory CategoryTheory.Limits Set
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves ZeroObject

noncomputable section

local instance poleCylinderDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance poleCylinderModuleDerived : HasDerivedCategory (ModuleCat.{0} ℝ) :=
  HasDerivedCategory.standard _
local instance poleCylinderSphereT2 (n : ℕ) : T2Space (TestSpace.sphere n).top :=
  Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 _
local instance poleCylinderSemiNonempty (n : ℕ) : (semialgebraicGenerators n).Nonempty :=
  ⟨0, Or.inl rfl⟩
local instance poleCylinderSemiTriangulated (n : ℕ) : (semialgebraicObjects n).IsTriangulated := by
  dsimp [semialgebraicObjects]
  infer_instance
local instance poleCylinderSemiRetracts (n : ℕ) : (semialgebraicObjects n).IsStableUnderRetracts := by
  dsimp [semialgebraicObjects]
  infer_instance

def intervalProductProjection (X : TopCat.{0}) : TopCat.of (unitInterval × X) ⟶ X :=
  TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

def intervalProductMap {X Y : TopCat.{0}} (f : X ⟶ Y) :
    TopCat.of (unitInterval × X) ⟶ TopCat.of (unitInterval × Y) :=
  TopCat.ofHom ((ContinuousMap.id unitInterval).prodMap f.hom)

/-- The literal product-source square is Cartesian. -/
theorem intervalProduct_isPullback {X Y : TopCat.{0}} (f : X ⟶ Y) :
    IsPullback (intervalProductProjection X) (intervalProductMap f)
      f (intervalProductProjection Y) := by
  refine ⟨⟨by ext x; rfl⟩, ⟨?_⟩⟩
  apply PullbackCone.isLimitAux'
  intro S
  let l : S.pt ⟶ TopCat.of (unitInterval × X) :=
    TopCat.ofHom ⟨fun x => ((S.snd x).1, S.fst x), by fun_prop⟩
  refine ⟨l, ?_, ?_, ?_⟩
  · ext x
    rfl
  · apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    apply Prod.ext
    · rfl
    · exact ConcreteCategory.congr_hom S.condition x
  · intro m h₁ h₂
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    apply Prod.ext
    · exact congrArg (fun z : unitInterval × Y => z.1) (ConcreteCategory.congr_hom h₂ x)
    · exact ConcreteCategory.congr_hom h₁ x

/-- Actual `H_* p^*` for the rational contraction of the pole chart. -/
def centeredCylinderFunctor (n : ℕ) (c : (TestSpace.sphere n).top) :
    Ambient (TopCat.of (centerChart n c)) ⥤ Ambient (TestSpace.sphere n).top :=
  derivedPullback (R := ℝ) (intervalProductProjection (TopCat.of (centerChart n c))) ⋙
    derivedPush (TopCat.ofHom (centerContractionAlong c (ContinuousMap.id (centerChart n c))))

local instance centeredCylinderFunctorAdditive (n : ℕ) (c : (TestSpace.sphere n).top) : (centeredCylinderFunctor n c).Additive := by
  dsimp [centeredCylinderFunctor, derivedPush]
  infer_instance
local instance centeredCylinderFunctorShift (n : ℕ) (c : (TestSpace.sphere n).top) : (centeredCylinderFunctor n c).CommShift ℤ := by
  dsimp [centeredCylinderFunctor, derivedPush]
  infer_instance
local instance centeredCylinderFunctorTriangulated (n : ℕ) (c : (TestSpace.sphere n).top) :
    (centeredCylinderFunctor n c).IsTriangulated := by
  dsimp [centeredCylinderFunctor, derivedPush]
  infer_instance

/-- Proper base change identifies the actual inverse-image/direct-image
functor on each constant source generator with its actual cylinder image. -/
def centeredCylinderGeneratorIso {m n : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin m → ℝ)) (hK : K.faces.Finite)
    (c : (TestSpace.sphere n).top) (g : C(↥K.space, centerChart n c)) :
    (centeredCylinderFunctor n c).obj ((derivedPush (TopCat.ofHom g)).obj
      (realConstantComplex (TopCat.of ↥K.space))) ≅
      (derivedPush (TopCat.ofHom (centerContractionAlong c g))).obj
        (realConstantComplex (TopCat.of (unitInterval × ↥K.space))) := by
  let X := TopCat.of ↥K.space
  let U := TopCat.of (centerChart n c)
  let f : X ⟶ U := TopCat.ofHom g
  let f' := intervalProductMap f
  let u := intervalProductProjection X
  let v := intervalProductProjection U
  let H := TopCat.ofHom (centerContractionAlong c (ContinuousMap.id (centerChart n c)))
  letI : CompactSpace X := isCompact_iff_compactSpace.mp
    (Submission.Lib.HS304CompactSourceFunctors.polyhedron_isCompact m K hK)
  have hf : IsProperMap f := g.continuous.isProperMap
  have hf' : IsProperMap f' := f'.hom.continuous.isProperMap
  let bc := Submission.Obl.hs304_compact_cylinder_neutral.properDerivedBaseChangeIsoOfIsPullback
    (K := ℝ) f f' u v (intervalProduct_isPullback f)
    hf.isClosedMap (fun _ => hf.isCompact_preimage isCompact_singleton)
    hf'.isClosedMap (fun _ => hf'.isCompact_preimage isCompact_singleton)
  let w := bc.app (realConstantComplex X) ≪≫ (derivedPush f').mapIso
    (Submission.Obl.hs304_point_duality_hom_bridge.derivedConstantPullbackIso u)
  have hc : f' ≫ H = TopCat.ofHom (centerContractionAlong c g) := by ext x; rfl
  exact (derivedPush H).mapIso w ≪≫
    (derivedPushforwardCompIso ℝ f' H).symm.app _ ≪≫
    eqToIso (congrArg (fun h => (derivedPush h).obj
      (realConstantComplex (TopCat.of (unitInterval × ↥K.space)))) hc)

/-- Actual `H_* p^*` preserves the fixed semialgebraic object property on
the entire graph-generated thick category of the pole chart. -/
theorem centeredCylinderFunctor_preserves (n : ℕ) (c : (TestSpace.sphere n).top) :
    centerChartObjects n c ≤ (semialgebraicObjects n).inverseImage (centeredCylinderFunctor n c) := by
  let P := (semialgebraicObjects n).inverseImage (centeredCylinderFunctor n c)
  have : P.IsTriangulated := by dsimp [P]; infer_instance
  have : P.IsStableUnderRetracts :=
    ⟨fun r hr => (semialgebraicObjects n).prop_of_retract (r.map (centeredCylinderFunctor n c)) hr⟩
  change (centerChartGenerators n c).triangEnvelope ≤ P
  apply (ObjectProperty.triangEnvelope_le_iff _ (Q := P)).mpr
  intro A hA
  rcases hA with rfl | ⟨m, K, hK, g, hg, ⟨e⟩⟩
  · exact (semialgebraicObjects n).prop_of_isZero
      ((centeredCylinderFunctor n c).map_isZero (isZero_zero _))
  · exact (semialgebraicObjects n).prop_of_iso
      (((centeredCylinderFunctor n c).mapIso e) ≪≫ centeredCylinderGeneratorIso K hK c g).symm
      (semialgebraic_centerGenerator_cylinder K hK c g hg)

end

end Submission.Obl.hs304_supported_global_region_contraction
