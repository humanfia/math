import Submission.Obl.hs304_translated_region_contraction.Assembly
import Submission.Obl.hs304_translated_region_contraction.Degree.TrackedTranslatedCylinder
import Submission.Obl.hs304_compact_witt_homotopy.Cylinder

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-!
# The sphere cylinder in every integer degree

The abstract lemma `RegionAlgebra.neutralDiff_of_cylinder`, for the geometric
dualities in integer degree `r` on the standard sphere, the cylinder
`unitInterval × sphere` with its normalized end sections in degree `r`, and the
push along an arbitrary global homotopy `H` starting at the identity. The geometric
inputs are stated on actual derived objects and do not depend on the degree:
the push of the cylinder inverse image of a native object stays in the property
`S`, the `1`-end of a native object is a derived point push at `p`, and point
pushes at `p` lie in `S`.
-/

namespace Submission.Obl.hs304_translated_region_contraction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304PoleRowInputs
open Submission.Obl.hs304_compact_cylinder_neutral

noncomputable section

local instance concreteDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance concreteTest (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance concreteLinear (X : TopCat.{0}) : Linear ℝ (TestCategory X) := testLinear X

namespace RegionCylinder

/-- The cylinder over the sphere, with literal carrier `unitInterval × sphere`. -/
abbrev sphereCylinder (n : ℕ) : TestSpace :=
  Submission.Obl.hs304_compact_witt_homotopy.cylinderSpace (TestSpace.sphere n)

/-- Its identity model. -/
abbrev sphereCylinderModel (n : ℕ) :
    unitInterval × (TestSpace.sphere n).top ≃ₜ (sphereCylinder n).top :=
  Homeomorph.refl _

local instance pointSubsingleton : Subsingleton TestSpace.point.top := by
  change Subsingleton ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  infer_instance

variable {j : ℕ} (T : Geometry j)

/-- A property of objects closed under extensions contains binary biproducts. -/
theorem prop_biprod {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (S : ObjectProperty C) [S.IsTriangulated] [S.IsClosedUnderIsomorphisms] {P Q : C}
    (hP : S P) (hQ : S Q) : S (P ⊞ Q) :=
  S.ext_of_isTriangulatedClosed₂ _ (binaryBiproductTriangle_distinguished P Q) hP hQ

/-- **The sphere cylinder in integer degree `r`.** -/
theorem degree_neutralDiff_of_globalCylinder (r : ℤ) (n : ℕ)
    (S : ObjectProperty (Ambient (TestSpace.sphere n).top)) [S.IsTriangulated]
    [S.IsClosedUnderIsomorphisms]
    (p : (TestSpace.sphere n).top)
    (H : C((sphereCylinder n).top, (TestSpace.sphere n).top))
    (h₀ : H.comp (cylinderSlice (sphereCylinderModel n) 0) = ContinuousMap.id _)
    (hcyl : ∀ A₀ : TestCategory (TestSpace.sphere n).top, S A₀.obj →
      S ((derivedPush (TopCat.ofHom H)).obj
        ((ambientCylinder (TestSpace.sphere n) (sphereCylinder n)
          (sphereCylinderModel n)).obj A₀.obj)))
    (hend : ∀ A₀ : TestCategory (TestSpace.sphere n).top, S A₀.obj →
      ∃ V : TestCategory TestSpace.point.top, Nonempty
        ((derivedPush (TopCat.ofHom (H.comp (cylinderSlice (sphereCylinderModel n) 1)))).obj
            A₀.obj ≅
          (derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top p))).obj V.obj))
    (hpoint : ∀ V : TestCategory TestSpace.point.top,
      S ((derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top p))).obj V.obj))
    (A : ((geometryDegreeData T (TestSpace.sphere n)).degree r).duality.Form)
    (hA : S A.obj.obj) :
    ∃ B : ((geometryDegreeData T TestSpace.point).degree r).duality.Form,
      NeutralDiffIn ((geometryDegreeData T (TestSpace.sphere n)).degree r).duality
        (fun C => S C.obj) A
        ((geometryDegreePush T TestSpace.point (TestSpace.sphere n)
          (ContinuousMap.const TestSpace.point.top p) r).toDualityFunctor.mapForm B) := by
  let X := TestSpace.sphere n
  let Z := sphereCylinder n
  let e := sphereCylinderModel n
  let I := testInclusion X.top
  let S' : ObjectProperty (TestCategory X.top) := S.inverseImage I
  haveI : S'.IsTriangulated := by dsimp [S']; infer_instance
  haveI : S'.IsClosedUnderIsomorphisms :=
    ⟨fun f h => S.prop_of_iso (I.mapIso f) h⟩
  have hSum : ∀ P Q : TestCategory X.top, S' P → S' Q → S' (P ⊞ Q) := fun P Q hP hQ =>
    prop_biprod S' hP hQ
  let s₀ := (geometryDegreeCylinderSection T X Z e r 0).sectionFunctor
  let s₁ := (geometryDegreeCylinderSection T X Z e r 1).sectionFunctor
  let Hd := geometryDegreePush T Z X H r
  let pt : C(TestSpace.point.top, X.top) := ContinuousMap.const TestSpace.point.top p
  let Pp := geometryDegreePush T TestSpace.point X pt r
  have uH : Hd.functor = (T.push Z X H).functor := geometryDegreePush_underlying T Z X H r
  have uP : Pp.functor = (T.push TestSpace.point X pt).functor :=
    geometryDegreePush_underlying T TestSpace.point X pt r
  let hPp : Pp.functor.FullyFaithful :=
    (geometryEmbeddingPushFullyFaithful T TestSpace.point X pt
      (Topology.IsEmbedding.of_subsingleton _)).ofIso (eqToIso uP.symm)
  -- the pushed `0`-end is the identity, as a plain functor
  let a₀ := cylinderSlice e 0
  let c₀ := Classical.choice (T.compositionComparison X Z X a₀ H)
  let i₀ := Classical.choice (T.identityComparison X)
  have hu₀ : (geometryDegreePush T X Z a₀ r).functor = (T.push X Z a₀).functor :=
    geometryDegreePush_underlying T X Z a₀ r
  have hc₀ : (T.push X X (H.comp a₀)).functor = (T.push X X (ContinuousMap.id X.top)).functor := by
    rw [h₀]
  let κ : s₀.functor ⋙ Hd.functor ≅ 𝟭 (TestCategory X.top) :=
    Functor.isoWhiskerRight (geometryDegreeCylinderSection T X Z e r 0).underlying Hd.functor ≪≫
      eqToIso (by rw [hu₀, uH]) ≪≫ c₀.iso ≪≫ eqToIso hc₀ ≪≫ i₀.iso
  refine RegionAlgebra.neutralDiff_of_cylinder S' hSum s₀ s₁ Hd Pp hPp κ ?_ ?_ ?_ A hA
  · -- the pushed cylinder lagrangian
    intro A' hA'
    obtain ⟨L, hL⟩ := geometryNormalizedDegreeCylinder_mapped_lagrangian T X Z X e H r A'
    refine ⟨L, ?_⟩
    change S L.obj.obj
    rw [hL]
    let W := (coreCylinder X Z e (cylinderCore_preserves X Z e)).obj A'.obj
    have hW : S ((derivedPush (TopCat.ofHom H)).obj W.obj) := hcyl A'.obj hA'
    show S (Hd.functor.obj W).obj
    rw [uH]
    exact S.prop_of_iso ((T.underlyingPush Z X H).app W).symm hW
  · -- the `1`-end is a point push
    intro X₀ hX₀
    obtain ⟨V, ⟨b⟩⟩ := hend X₀ hX₀
    refine ⟨V, ⟨?_⟩⟩
    let a₁ := cylinderSlice e 1
    let c₁ := Classical.choice (T.compositionComparison X Z X a₁ H)
    have hu₁ : (geometryDegreePush T X Z a₁ r).functor = (T.push X Z a₁).functor :=
      geometryDegreePush_underlying T X Z a₁ r
    let f₁ : Hd.functor.obj (s₁.functor.obj X₀) ≅ (T.push X X (H.comp a₁)).functor.obj X₀ :=
      Hd.functor.mapIso ((geometryDegreeCylinderSection T X Z e r 1).underlying.app X₀) ≪≫
        eqToIso (by rw [hu₁, uH]; rfl) ≪≫ c₁.iso.app X₀
    let g : I.obj ((T.push X X (H.comp a₁)).functor.obj X₀) ≅
        I.obj ((T.push TestSpace.point X pt).functor.obj V) :=
      (T.underlyingPush X X (H.comp a₁)).app X₀ ≪≫ b ≪≫
        ((T.underlyingPush TestSpace.point X pt).app V).symm
    exact f₁ ≪≫ ((testObjects X.top).fullyFaithfulι.preimageIso g) ≪≫ eqToIso (by rw [uP])
  · -- point pushes lie in the property
    intro V
    show S (Pp.functor.obj V).obj
    rw [uP]
    exact S.prop_of_iso ((T.underlyingPush TestSpace.point X pt).app V).symm (hpoint V)

end RegionCylinder

end

end Submission.Obl.hs304_translated_region_contraction
