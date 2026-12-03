import Submission.Obl.hs304_sphere_unit_degree.NeutralGermDetection
import Submission.Lib.HS304PointWitt.PointWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_sphere_unit_degree

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304CharacterGeometry Submission.Lib.HS304LocalInterfaces

noncomputable section

local instance surgeryReductionDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance surgeryReductionTestTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance surgeryReductionSupportTriangulated (X : TestSpace) (U : Opens X.top) :
    (nativeSupport X U).IsTriangulated := nativeSupport_isTriangulated X U

/-- The conclusion of the frozen neutral-form reduction theorem, on the
actual source category and exact-duality localization functor. -/
def LocalizedNeutralReduction {j : ℕ} (T : Geometry j) : Prop :=
  ∀ (X U : TestSpace) (i : C(U.top, X.top)), Topology.IsOpenEmbedding i →
  ∀ (C : Type 1) [Category.{1} C] [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [HasBinaryBiproducts C]
    (D : Duality C), D.IsExact →
  ∀ (F : ExactDualityFunctor (T.duality X) D),
    F.functor.IsLocalization (openSupport X U i).trW →
  ∀ A : (T.duality X).Form, (F.toDualityFunctor.mapForm A).IsNeutral →
    ∃ K : (T.duality X).Form, IsZero (F.functor.obj K.obj) ∧
      wittClass (T.duality X) K = wittClass (T.duality X) A

/-- The conclusion of the frozen supported-image theorem for the specified
pushforward and the literal compact open-support property. -/
def SupportedFormImage {j : ℕ} (T : Geometry j) : Prop :=
  ∀ (X U : TestSpace) (i : C(U.top, X.top)), Topology.IsOpenEmbedding i →
    (T.wittPush U X i).range = AddSubgroup.closure
      {x : WittGroup (T.duality X) | ∃ A : (T.duality X).Form,
        openSupport X U i A.obj ∧ wittClass (T.duality X) A = x}

theorem nativeNeutralReduction_of_localizedNeutralReduction {j : ℕ} (T : Geometry j)
    (hR : LocalizedNeutralReduction T) (X : TestSpace) (U : Opens X.top) :
    NativeNeutralReduction T X U :=
  hR X (openSpace X U) (openSpaceInclusion X U) (openSpaceInclusion_open X U)
    (nativeSupport X U).trW.Localization (nativeDuality T X U) (nativeDuality_isExact T X U)
    (nativeProjection T X U) (nativeProjection_isLocalization T X U)

theorem nativeSupportedWittImage_of_supportedFormImage {j : ℕ} (T : Geometry j)
    (hI : SupportedFormImage T) (X : TestSpace) (U : Opens X.top) :
    NativeSupportedWittImage T X U :=
  hI X (openSpace X U) (openSpaceInclusion X U) (openSpaceInclusion_open X U)

/-- The accepted odd-point calculation supplies the point premise used by
contractible-source push vanishing. -/
theorem geometry_pointWitt_subsingleton {j : ℕ} (T : Geometry j) :
    Subsingleton (testWittGroup T TestSpace.point) :=
  ⟨fun x y => (Submission.Lib.HS304PointWitt.geometry_point_wittGroup_eq_zero T x).trans
    (Submission.Lib.HS304PointWitt.geometry_point_wittGroup_eq_zero T y).symm⟩

/-- The only unproved inputs here are precisely the neutral-form reduction
and supported-image conclusions. Point vanishing, germ roofs, the object
kernel, actual clopen splitting, and the degree calculation are proved. -/
theorem sphere_unit_degree_of_localizedNeutralReduction {j : ℕ} (T : Geometry j)
    (hR : LocalizedNeutralReduction T) (hI : SupportedFormImage T)
    (f : C(Sphere (2 * j + 3), Sphere (2 * j + 3))) :
    spherePush T f (sphereUnit T) =
      Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2) f • sphereUnit T :=
  sphere_unit_degree_of_nativeNeutralReduction T (geometry_pointWitt_subsingleton T)
    (nativeNeutralReduction_of_localizedNeutralReduction T hR)
    (nativeSupportedWittImage_of_supportedFormImage T hI) f

/-- The exact positive-multiple conclusion requested by the ancestor. -/
theorem unit_degree_torsion_of_localizedNeutralReduction {j : ℕ} (T : Geometry j)
    (hR : LocalizedNeutralReduction T) (hI : SupportedFormImage T)
    (f : C(Sphere (2 * j + 3), Sphere (2 * j + 3))) :
    ∃ n : ℕ, 0 < n ∧ n • spherePush T f (sphereUnit T) =
      n • (Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2) f • sphereUnit T) :=
  ⟨1, zero_lt_one, by simpa only [one_nsmul] using
    sphere_unit_degree_of_localizedNeutralReduction T hR hI f⟩

end

end Submission.Obl.hs304_sphere_unit_degree
