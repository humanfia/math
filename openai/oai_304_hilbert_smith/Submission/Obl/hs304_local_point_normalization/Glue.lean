import Submission.Obl.hs304_local_point_normalization.Interface
import Submission.Lib.HS304DerivedSheaves.DerivedPullback
import Submission.Lib.HS304CompactSourceFunctors.DerivedLinear

/-!
# The categorical reduction of o201

For the origin `i : pt → ℝ^d` (`d = 2j+3`) and any local object `A` on the point,
`probeDualEquiv` is an `ℝ`-linear equivalence

  `Hom(R_pt, (D_pt A)[k]) ≃ Hom(Ri_* A, R_{ℝ^d}[k])`,

built from the derived inverse-image/direct-image adjunction, the proper comparison of the
given `LocalTheory`, the self-duality of the constant line given by `finiteDualComparison`,
and the Hom symmetry of a duality. No geometric input is used here.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_point_normalization

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

/-- Shift functors of a shift-stable full subcategory are linear when those of the
ambient category are. -/
theorem fullSubcategory_shift_linear (R : Type*) [Ring R] {C : Type*} [Category* C]
    [Preadditive C] [Linear R C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Linear R]
    (P : ObjectProperty C) [P.IsStableUnderShift ℤ] (n : ℤ) :
    (shiftFunctor P.FullSubcategory n).Linear R where
  map_smul {X Y} f r := by
    apply P.ι.map_injective
    have e : ∀ g : X ⟶ Y, P.ι.map ((shiftFunctor P.FullSubcategory n).map g) =
        (P.ι.commShiftIso n).hom.app X ≫ (shiftFunctor C n).map (P.ι.map g) ≫
          (P.ι.commShiftIso n).inv.app Y := by
      intro g
      rw [← cancel_mono ((P.ι.commShiftIso n).hom.app Y)]
      have h := (P.ι.commShiftIso n).hom.naturality g
      simp only [Functor.comp_map] at h
      simpa using h
    simp only [Functor.map_smul, e, Linear.smul_comp, Linear.comp_smul]

/-- The hom equivalence of an adjunction with a linear right adjoint is linear. -/
def adjunctionHomLinearEquiv (R : Type*) [Ring R] {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear R C] [Linear R D] {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) [G.Additive] [G.Linear R] (X : C) (Y : D) :
    (F.obj X ⟶ Y) ≃ₗ[R] (X ⟶ G.obj Y) where
  toEquiv := adj.homEquiv X Y
  map_add' f g := by
    simp [Adjunction.homEquiv_unit]
  map_smul' r f := by
    simp [Adjunction.homEquiv_unit]

/-- The pairing of a duality on Homs: `Hom(A, D B) ≃ Hom(B, D A)`, linearly when the
duality is linear. -/
def dualityPairingLinearEquiv (R : Type*) [Ring R] {C : Type*} [Category* C] [Preadditive C]
    [Linear R C] [HasShift C ℤ] (D : Duality C)
    (hD : ∀ (A B : C) (r : R) (f : A ⟶ B), D.map (r • f) = r • D.map f) (A B : C) :
    (A ⟶ D.obj B) ≃ₗ[R] (B ⟶ D.obj A) where
  toFun f := (D.eta B).hom ≫ D.map f
  invFun g := (D.eta A).hom ≫ D.map g
  left_inv f := by
    have h1 : f ≫ (D.eta (D.obj B)).hom = (D.eta A).hom ≫ D.map (D.map f) :=
      D.bidual.hom.naturality f
    have h2 := D.coherence B
    change (D.eta A).hom ≫ D.map ((D.eta B).hom ≫ D.map f) = f
    rw [D.map_comp, ← Category.assoc, ← h1, Category.assoc]
    rw [h2]
    exact Category.comp_id _
  right_inv g := by
    have h1 : g ≫ (D.eta (D.obj A)).hom = (D.eta B).hom ≫ D.map (D.map g) :=
      D.bidual.hom.naturality g
    have h2 := D.coherence A
    change (D.eta B).hom ≫ D.map ((D.eta A).hom ≫ D.map g) = g
    rw [D.map_comp, ← Category.assoc, ← h1, Category.assoc]
    rw [h2]
    exact Category.comp_id _
  map_add' f g := by
    change (D.eta B).hom ≫ D.map (f + g) = (D.eta B).hom ≫ D.map f + (D.eta B).hom ≫ D.map g
    have := D.additive
    rw [← Preadditive.comp_add]
    congr 1
    exact D.functor.map_add
  map_smul' r f := by
    change (D.eta B).hom ≫ D.map (r • f) = r • ((D.eta B).hom ≫ D.map f)
    rw [hD, Linear.comp_smul]

local instance glueDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance glueSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance glueAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) :=
  ambientLinear X
local instance glueLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance glueAmbientShiftLinear (X : TopCat.{0}) (n : ℤ) :
    (shiftFunctor (Ambient X) n).Linear ℝ :=
  fullSubcategory_shift_linear ℝ _ n
local instance glueLocalShiftLinear {X : TestSpace} (L : LocalCategoryData X) (n : ℤ) :
    (shiftFunctor (LocalCategory L) n).Linear ℝ :=
  fullSubcategory_shift_linear ℝ _ n
local instance gluePushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).Additive := by
  dsimp [derivedPush]
  infer_instance
local instance gluePushShift {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).CommShift ℤ := by
  dsimp [derivedPush]
  infer_instance
local instance gluePushLinear {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).Linear ℝ :=
  Submission.Lib.HS304CompactSourceFunctors.derivedPush_linear f

theorem origin_isProperMap (d : ℕ) : IsProperMap (origin d) := by
  have : CompactSpace TestSpace.point.top :=
    isCompact_iff_compactSpace.mp (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin 1))))
  have : T2Space (euclid d).top :=
    show T2Space ↥(⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) by infer_instance
  exact (origin d).continuous.isProperMap

/-- Inverse image preserves the real constant sheaf (uniqueness of left adjoints of
global sections). -/
def pullbackRealConstantIso {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) f).obj (realConstant Y) ≅ realConstant X := by
  let adjX := constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)
    (isTerminalTop (α := Opens X))
  let adjY := constantSheafAdj (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ)
    (isTerminalTop (α := Opens Y))
  let e : TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f ⋙
      (sheafSections (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ)).obj (op ⊤) ≅
      (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj (op ⊤) :=
    NatIso.ofComponents (fun F => Iso.refl _) (by intros; rfl)
  let adj := (adjY.comp (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℝ) f)).ofNatIsoRight e
  exact (adj.leftAdjointUniq adjX).app (ModuleCat.of ℝ ℝ)

/-- Derived inverse image of the real constant complex. -/
def derivedPullbackConstantIso {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ) f).obj
      (realConstantComplex Y) ≅ realConstantComplex X :=
  Submission.Lib.HS304DerivedSheaves.derivedPullbackSingleIso f 0 (realConstant Y) ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).mapIso (pullbackRealConstantIso f)

/-- Constant probes of a direct image: `Hom(R_X, B[k]) ≃ Hom(R_Y, (Rf_* B)[k])`. -/
def constantProbePushEquiv {X Y : TopCat.{0}} (f : X ⟶ Y) (B : Ambient X) (k : ℤ) :
    (realConstantComplex X ⟶ B⟦k⟧) ≃ₗ[ℝ]
      (realConstantComplex Y ⟶ ((derivedPush f).obj B)⟦k⟧) :=
  (Linear.homCongr ℝ (derivedPullbackConstantIso f).symm (Iso.refl _)).trans
    ((adjunctionHomLinearEquiv ℝ
      (F := Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ) f) (G := derivedPush f)
      (Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction (R := ℝ) f)
        _ _).trans
      (Linear.homCongr ℝ (Iso.refl _) (((derivedPush f).commShiftIso k).app B)))

variable {j : ℕ} {l : ∀ X : TestSpace, LocalCategoryData X} (m : LocalTheory j l)

/-- The constant real line on `ℝ^d`, `d = 2j+3`, in the local category. -/
abbrev lineObj : LocalCategory (l (euclid (2 * j + 3))) := (m.finiteConstants ⊤).obj realLine

/-- Its ambient object is the real constant complex. -/
def lineAmbientIso :
    (localInclusion (l (euclid (2 * j + 3)))).obj (lineObj m) ≅
      realConstantComplex (euclid (2 * j + 3)).top :=
  finiteRealIso m ⊤

/-- The real dual of the real line. -/
def dualRealLineIso : finiteVectorDual.obj (op realLine) ≅ realLine :=
  (LinearMap.ringLmapEquivSelf ℝ ℝ ℝ).toFGModuleCatIso

/-- The finite dual comparison makes the constant line self-dual. -/
def lineDualIso : (m.duality (euclid (2 * j + 3))).obj (lineObj m) ≅ lineObj m :=
  ((m.finiteDualComparison ⊤).app (op realLine)).symm ≪≫
    (m.finiteConstants ⊤).mapIso dualRealLineIso

/-- The proper duality functor along the origin of `ℝ^d`. -/
abbrev originProper :
    ExactDualityFunctor (m.duality TestSpace.point) (m.duality (euclid (2 * j + 3))) :=
  m.proper TestSpace.point (euclid (2 * j + 3)) (origin _) (origin_isProperMap _)

/-- From the ambient direct image to the local category of `ℝ^d`. -/
def localStep (A : LocalCategory (l TestSpace.point)) (k : ℤ) :
    (realConstantComplex (euclid (2 * j + 3)).top ⟶
      ((derivedPush (TopCat.ofHom (origin (2 * j + 3)))).obj
        ((localInclusion (l TestSpace.point)).obj A))⟦k⟧) ≃ₗ[ℝ]
      (lineObj m ⟶ ((originProper m).functor.obj A)⟦k⟧) :=
  (Linear.homCongr ℝ (lineAmbientIso m).symm
    ((shiftFunctor _ k).mapIso
        ((m.properUnderlying _ _ _ (origin_isProperMap (2 * j + 3))).app A).symm ≪≫
      ((localInclusion (l (euclid (2 * j + 3)))).commShiftIso k).symm.app _)).trans
    InducedCategory.homLinearEquiv.symm

/-- The shift of the dual of `W` is the dual of the opposite shift of `W`. -/
def dualShiftIso {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] (D : Duality C)
    (W : C) (k : ℤ) : letI := D.commShift
    (D.obj W)⟦k⟧ ≅ D.obj (W⟦-k⟧) :=
  letI := D.commShift
  ((D.functor.commShiftIso k).app (op W)).symm ≪≫
    D.functor.mapIso ((Pretriangulated.shiftFunctorOpIso C k (-k) (by simp)).app (op W))

/-- Duality at `ℝ^d`: `Hom(R, (Rf_* D A)[k]) ≃ Hom((Rf_* A)[-k], R)`. -/
def dualStep (A : LocalCategory (l TestSpace.point)) (k : ℤ) :
    (lineObj m ⟶ ((originProper m).functor.obj ((m.duality _).obj A))⟦k⟧) ≃ₗ[ℝ]
      (((originProper m).functor.obj A)⟦-k⟧ ⟶ lineObj m) :=
  (Linear.homCongr ℝ (Iso.refl _)
    ((shiftFunctor _ k).mapIso ((originProper m).toDualityFunctor.compare A) ≪≫
      dualShiftIso (m.duality (euclid (2 * j + 3))) _ k)).trans
    ((dualityPairingLinearEquiv ℝ (m.duality (euclid (2 * j + 3))) (m.linear _) (lineObj m)
      (((originProper m).functor.obj A)⟦-k⟧)).trans
      (Linear.homCongr ℝ (Iso.refl _) (lineDualIso m)))

/-- Back to the ambient direct image of `A`. -/
def backStep (A : LocalCategory (l TestSpace.point)) (k : ℤ) :
    (((originProper m).functor.obj A)⟦-k⟧ ⟶ lineObj m) ≃ₗ[ℝ]
      ((derivedPush (TopCat.ofHom (origin (2 * j + 3)))).obj
        ((localInclusion (l TestSpace.point)).obj A) ⟶
        (realConstantComplex (euclid (2 * j + 3)).top)⟦k⟧) :=
  (adjunctionHomLinearEquiv ℝ (F := shiftFunctor _ (-k)) (G := shiftFunctor _ k)
    (shiftEquiv' (LocalCategory (l (euclid (2 * j + 3)))) (-k) k (by simp)).toAdjunction
      _ _).trans
    (InducedCategory.homLinearEquiv.trans
      (Linear.homCongr ℝ ((m.properUnderlying _ _ _ (origin_isProperMap (2 * j + 3))).app A)
        (((localInclusion (l (euclid (2 * j + 3)))).commShiftIso k).app _ ≪≫
          (shiftFunctor _ k).mapIso (lineAmbientIso m))))

/-- The whole reduction: constant probes of the local dual of a point object are the
local cohomology classes of its direct image at the origin. -/
def probeDualEquiv (A : LocalCategory (l TestSpace.point)) (k : ℤ) :
    (realConstantComplex TestSpace.point.top ⟶
      ((localInclusion (l TestSpace.point)).obj ((m.duality _).obj A))⟦k⟧) ≃ₗ[ℝ]
      ((derivedPush (TopCat.ofHom (origin (2 * j + 3)))).obj
        ((localInclusion (l TestSpace.point)).obj A) ⟶
        (realConstantComplex (euclid (2 * j + 3)).top)⟦k⟧) :=
  (constantProbePushEquiv (TopCat.ofHom (origin (2 * j + 3))) _ k).trans
    ((localStep m _ k).trans ((dualStep m A k).trans (backStep m A k)))

end
end Submission.Obl.hs304_local_point_normalization
