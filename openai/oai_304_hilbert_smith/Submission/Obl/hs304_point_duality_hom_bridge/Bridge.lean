import Submission.Obl.hs304_local_dual_stalk_costalk_zero.ProperHom
import Submission.Obl.hs304_verdier_core_stability.ClosedSheaves
import Submission.Lib.HS304CompactSourceFunctors.DerivedLinear
import Submission.Lib.HS304CompactSourceFunctors.PositiveLine
import Submission.Lib.HS304CompactSourceFunctors.TestTopology

set_option autoImplicit false

/-!
The bridge is a chain of real-linear Hom equivalences. Shift the point model
first, apply the actual derived adjunction and proper duality, then use
biduality and the shift adjunction to recover the requested grading.
-/

namespace Submission.Obl.hs304_point_duality_hom_bridge

open CategoryTheory Opposite
open scoped Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304SheafWitt
noncomputable section

/-- The Hom equivalence of a linear right adjoint is linear. -/
def adjunctionHomLinearEquiv (R : Type*) [Semiring R]
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [Linear R C] [Linear R D] {F : C ⥤ D} {G : D ⥤ C}
    [G.Additive] [G.Linear R] (adj : F ⊣ G) (X : C) (Y : D) :
    (F.obj X ⟶ Y) ≃ₗ[R] (X ⟶ G.obj Y) where
  toEquiv := adj.homEquiv X Y
  map_add' f g := by
    change adj.unit.app X ≫ G.map (f + g) =
      (adj.unit.app X ≫ G.map f) + (adj.unit.app X ≫ G.map g)
    rw [Functor.map_add, Preadditive.comp_add]
  map_smul' r f := by
    change adj.unit.app X ≫ G.map (r • f) = r • (adj.unit.app X ≫ G.map f)
    rw [Functor.map_smul, Linear.comp_smul]

local instance bridgeDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance bridgeAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) :=
  ambientLinear X
local instance bridgePushLinear {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).Linear ℝ :=
  Submission.Lib.HS304CompactSourceFunctors.derivedPush_linear f
local instance bridgePushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).Additive := by
  dsimp [derivedPush]
  infer_instance
local instance bridgePushShift {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).CommShift ℤ := by
  dsimp [derivedPush]
  infer_instance

local instance bridgeSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X

local instance bridgeShiftLinear (X : TopCat.{0}) (r : ℤ) :
    (shiftFunctor (Ambient X) r).Linear ℝ := by
  let I : Ambient X ⥤ DerivedCategory (RealSheaf X) := DerivedCategory.Plus.ι
  have : (shiftFunctor (Ambient X) r ⋙ I).Linear ℝ :=
    Functor.linear_of_iso ℝ (I.commShiftIso r).symm
  constructor
  intro A B f s
  apply I.map_injective
  simpa only [Functor.comp_map, Functor.map_smul] using
    (shiftFunctor (Ambient X) r ⋙ I).map_smul s f

/-- Actual derived inverse image preserves the specified real constant. -/
def derivedConstantPullbackIso {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ) f).obj
      (realConstantComplex Y) ≅ realConstantComplex X :=
  Submission.Lib.HS304DerivedSheaves.derivedPullbackSingleIso f 0 (realConstant Y) ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).mapIso
      (Submission.Obl.hs304_verdier_core_stability.constantPullbackIso f)

/-- The real constant represents the same linear Hom functor through inverse image. -/
def constantPushHomLinearEquiv {X Y : TopCat.{0}} (f : X ⟶ Y) (B : Ambient X) :
    (realConstantComplex X ⟶ B) ≃ₗ[ℝ]
      (realConstantComplex Y ⟶ (derivedPush f).obj B) :=
  (Linear.homCongr ℝ (derivedConstantPullbackIso f).symm (Iso.refl B)).trans
    (adjunctionHomLinearEquiv ℝ (G := derivedPush f)
      (Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction f)
      (realConstantComplex Y) B)

local instance bridgeLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The graded point-duality Hom space is the actual Euclidean costalk Hom space. -/
def pointDualityHomLinearEquiv {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X}
    (M : LocalTheory j L) (x : TestCategory TestSpace.point.top)
    (xi : (testInclusion TestSpace.point.top).obj x ≅ realConstantComplex TestSpace.point.top)
    (r : ℤ) :
    (realConstantComplex TestSpace.point.top ⟶
      ((M.duality TestSpace.point).obj ((coreToLocal (L TestSpace.point)).obj x)).obj⟦r⟧) ≃ₗ[ℝ]
    ((derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top
      (⟨0, Set.mem_univ _⟩ : (TestSpace.euclideanOpen (2 * j + 3) ⊤).top)))).obj
      (realConstantComplex TestSpace.point.top) ⟶
      (realConstantComplex (TestSpace.euclideanOpen (2 * j + 3) ⊤).top)⟦r⟧) := by
  let p := TestSpace.point
  let U := TestSpace.euclideanOpen (2 * j + 3) ⊤
  let P : LocalCategory (L p) := (coreToLocal (L p)).obj x
  let Q : LocalCategory (L p) := P⟦-r⟧
  let B : LocalCategory (L U) := (M.finiteConstants ⊤).obj realLine
  let f : C(p.top, U.top) := ContinuousMap.const p.top ⟨0, Set.mem_univ _⟩
  let F := derivedPush (TopCat.ofHom f)
  letI : CompactSpace p.top := by
    change CompactSpace ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
    exact isCompact_iff_compactSpace.mp isCompact_singleton
  letI : T2Space U.top := Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 U
  have hf : IsProperMap f := f.continuous.isProperMap
  -- Duality reverses the shift on the actual point model.
  let dualQ : ((M.duality p).obj Q).obj ≅ ((M.duality p).obj P).obj⟦r⟧ :=
    (localInclusion (L p)).mapIso
      (Submission.Obl.hs304_local_dual_stalk_costalk_zero.dualShiftObjIso
        (M.duality p) P (-r) ≪≫ eqToIso (by rw [neg_neg])) ≪≫
      ((localInclusion (L p)).commShiftIso r).app ((M.duality p).obj P)
  -- The finite constant line is self-dual on the normalized Euclidean open.
  let dualC : ((M.duality U).obj B).obj ≅ realConstantComplex U.top :=
    (localInclusion (L U)).mapIso
      (Submission.Lib.HS304CompactSourceFunctors.positiveLocalLine M ⊤).pairing.symm ≪≫
      finiteRealIso M ⊤
  let bidualQ : ((M.duality p).obj ((M.duality p).obj Q)).obj ≅ Q.obj :=
    (localInclusion (L p)).mapIso ((M.duality p).eta Q).symm
  let shiftedP : Q.obj ≅ (realConstantComplex p.top)⟦-r⟧ :=
    ((localInclusion (L p)).commShiftIso (-r)).app P ≪≫
      (shiftFunctor _ (-r)).mapIso xi
  -- Biduality and the given point identification recover the shifted source.
  let sourceIso : F.obj ((M.duality p).obj ((M.duality p).obj Q)).obj ≅
      (F.obj (realConstantComplex p.top))⟦-r⟧ :=
    F.mapIso (bidualQ ≪≫ shiftedP) ≪≫
      (F.commShiftIso (-r)).app (realConstantComplex p.top)
  -- Adjunction, proper Hom reversal, and the shift adjunction are all linear.
  exact (Linear.homCongr ℝ (Iso.refl _) dualQ.symm).trans
    ((constantPushHomLinearEquiv (TopCat.ofHom f) ((M.duality p).obj Q).obj).trans
    ((Linear.homCongr ℝ dualC.symm (Iso.refl _)).trans
    ((Submission.Obl.hs304_local_dual_stalk_costalk_zero.properDualHomLinearEquiv
      M p U f hf ((M.duality p).obj Q) B).trans
    ((Linear.homCongr ℝ sourceIso (finiteRealIso M ⊤)).trans
      (adjunctionHomLinearEquiv ℝ (G := shiftFunctor (Ambient U.top) r)
        (shiftEquiv' (Ambient U.top) (-r) r (by omega)).toAdjunction
        (F.obj (realConstantComplex p.top)) (realConstantComplex U.top))))))

end
end Submission.Obl.hs304_point_duality_hom_bridge
