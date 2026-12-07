import Submission.Lib.CuspCotangentMap
namespace Submission.Lib.AbelSumDetection
open AlgebraicGeometry CategoryTheory MonObj IsLocalRing PowerSeries
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese
open Submission.Lib.CuspTangent Submission.Lib.CuspVelocity Submission.Lib.CuspCotangentMap
open scoped PowerSeries
noncomputable section
abbrev testSpec {T : Type} [CommRing T] (s : BaseRing →+* T) : Over base :=
  Over.mk (Spec.map (CommRingCat.ofHom s))
def testMap {S T : Type} [CommRing S] [CommRing T] (s : BaseRing →+* S) (φ : S →+* T) :
    testSpec (φ.comp s) ⟶ testSpec s :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl)
def chartPoint {p : ℕ} {T : Type} [CommRing T] (s : BaseRing →+* T)
    (f : chartAlgebra p →+* T) (hf : f.comp (algebraMap BaseRing _) = s) :
    testSpec s ⟶ chart p :=
  Over.homMk (Spec.map (CommRingCat.ofHom f)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, Spec.map_inj]
    exact CommRingCat.hom_ext hf)
theorem testMap_chartPoint {p : ℕ} {S T : Type} [CommRing S] [CommRing T]
    (s : BaseRing →+* S) (f : chartAlgebra p →+* S) (hf) (φ : S →+* T) :
    testMap s φ ≫ chartPoint s f hf =
      chartPoint (φ.comp s) (φ.comp f) (congrArg (φ.comp ·) hf) := by
  apply Over.OverMorphism.ext
  exact (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom φ)).symm
/-- The image of one chart point divided by that of the other. -/
def difference {p : ℕ} {J : AbelianScheme base} (a : chart p ⟶ J.group.X)
    {T : Type} [CommRing T] (s : BaseRing →+* T) (f g : chartAlgebra p →+* T)
    (hf : f.comp (algebraMap BaseRing _) = s) (hg : g.comp (algebraMap BaseRing _) = s) :
    testSpec s ⟶ J.group.X :=
  (chartPoint s f hf ≫ a) / (chartPoint s g hg ≫ a)
theorem testMap_difference {p : ℕ} {J : AbelianScheme base} (a : chart p ⟶ J.group.X)
    {S T : Type} [CommRing S] [CommRing T] (s : BaseRing →+* S)
    (f g : chartAlgebra p →+* S) (hf hg) (φ : S →+* T) :
    testMap s φ ≫ difference a s f g hf hg =
      difference a (φ.comp s) (φ.comp f) (φ.comp g) (congrArg (φ.comp ·) hf)
        (congrArg (φ.comp ·) hg) := by
  simp only [difference, GrpObj.comp_div, ← Category.assoc, testMap_chartPoint]
/-- A germ can be evaluated on any point over a local ring with the specified center. -/
def germValue {Y : Scheme} {T : CommRingCat} [IsLocalRing T] (y : Y) (f : Spec T ⟶ Y)
    (hy : f (closedPoint T) = y) : Y.presheaf.stalk y →+* T :=
  hy ▸ (Scheme.stalkClosedPointTo f).hom
theorem spec_germValue {Y : Scheme} {T : CommRingCat} [IsLocalRing T] (y : Y)
    (f : Spec T ⟶ Y) (hy) :
    Spec.map (CommRingCat.ofHom (germValue y f hy)) ≫ Y.fromSpecStalk y = f := by
  subst y
  exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk f
theorem eq_of_spec_germ {Y : Scheme} {T : Type} [CommRing T] (y : Y)
    (f g : Y.presheaf.stalk y →+* T)
    (h : Spec.map (CommRingCat.ofHom f) ≫ Y.fromSpecStalk y =
      Spec.map (CommRingCat.ofHom g) ≫ Y.fromSpecStalk y) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_inj.mp ((cancel_mono (Y.fromSpecStalk y)).mp h))
abbrev integralSeries := PowerSeries BaseRing
abbrev integralDual := DualNumber integralSeries
abbrev integralBase := (TrivSqZeroExt.inlHom integralSeries integralSeries).comp (C (R := BaseRing))
abbrev seriesValue (p : ℕ) := (chartAlgebra p).val.toRingHom
abbrev integralMoving (p : ℕ) := taylorJet.comp (seriesValue p)
abbrev integralConstant (p : ℕ) :=
  (TrivSqZeroExt.inlHom integralSeries integralSeries).comp (seriesValue p)
theorem integralMoving_base (p : ℕ) :
    (integralMoving p).comp (algebraMap BaseRing (chartAlgebra p)) = integralBase :=
  RingHom.ext fun _ ↦ TrivSqZeroExt.ext rfl (derivative_C (R := BaseRing))
theorem spec_velocityGerm {p : ℕ} {J : AbelianScheme base} (a : chart p ⟶ J.group.X) :
    Spec.map (CommRingCat.ofHom (velocityGerm a)) ≫ J.group.X.left.fromSpecStalk (origin J) =
      (velocityPoint a).left := by
  have : IsLocalRing integralDual :=
    IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun z ↦ by
      simpa only [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_sub,
        TrivSqZeroExt.fst_one] using (IsLocalRing.isUnit_or_isUnit_one_sub_self z.fst)
  exact spec_germValue (origin J) (velocityPoint a).left (velocity_center a)
end
end Submission.Lib.AbelSumDetection
