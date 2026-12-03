-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/PointSection.lean; only the namespace is renamed.
-- The semialgebraic point images (`polynomialSet_sphereGraph_of_constant`,
-- `semialgebraic_pointPush_preserves`, `semialgebraic_geometryPointPush`) are adapted from
-- this LOT tree, o194 session x0978 (commit 1a770f83, Submission/Obl/hs304_geometric_pole_rows/
-- PointImages.lean), as adapted by o242 session x1074 (branch x1074 at 9b45f530) to import the
-- accepted o172 polynomial and lib derived composition APIs.
import Submission.Obl.hs304_hemisphere_two_region_base.Native
import Submission.Obl.hs304_hemisphere_two_region_base.RestrictedForms
import Submission.Obl.hs304_hemisphere_two_region_base.NativeWittEquivalence
import Submission.Lib.HS304DerivedSheaves.SheafComposition
import Submission.Lib.HS304WittKernel
import Submission.Obl.hs304_semialgebraic_sphere_duality.PolyhedralSets
import Submission.Obl.hs304_compact_witt_homotopy.Descent

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-!
# The point push and the point sections of the native categories

In every neighboring degree `m`, the specified push to the point restricts to
an exact augmentation of every native category, and the specified push from the
point to `p ∈ W` lands in the native category of `W` (its objects are semialgebraic
and supported at `p`), giving an exact point section. Their composite has
underlying functor isomorphic to the identity, hence is bijective on Witt groups.
-/

namespace Submission.Obl.hs304_hemisphere_two_region_base

open CategoryTheory CategoryTheory.Limits Set MvPolynomial
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304DerivedSheaves
open Submission.Obl.hs304_semialgebraic_sphere_duality
open Submission.Obl.hs304_open_core_image_duality
open scoped ZeroObject

noncomputable section

local instance pointSectionPointSubsingleton : Subsingleton TestSpace.point.top := by
  change Subsingleton ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  infer_instance
local instance pointSectionSemiNonempty (n : ℕ) : (semialgebraicGenerators n).Nonempty :=
  ⟨0, Or.inl rfl⟩
local instance pointSectionSemiTriangulated (n : ℕ) :
    (semialgebraicObjects n).IsTriangulated := by
  dsimp [semialgebraicObjects]; infer_instance
local instance pointSectionSemiRetracts (n : ℕ) :
    (semialgebraicObjects n).IsStableUnderRetracts := by
  dsimp [semialgebraicObjects]; infer_instance
local instance pointSectionPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).Additive := by dsimp [derivedPush]; infer_instance
local instance pointSectionPushShift {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).CommShift ℤ := by dsimp [derivedPush]; infer_instance
local instance pointSectionPushTriangulated {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).IsTriangulated := by dsimp [derivedPush]; infer_instance

section PointImages

/-- Constant targets retain the original finite polyhedral source
predicate, so their literal graphs require no projection theorem. -/
theorem polynomialSet_sphereGraph_of_constant {m n : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin m → ℝ)) (hK : K.faces.Finite)
    (f : C(↥K.space, (TestSpace.sphere n).top)) (c : (TestSpace.sphere n).top)
    (hf : ∀ x, f x = c) : PolynomialSet (Fin m ⊕ Fin (n + 1)) (sphereGraph K f) := by
  have hsource := PolynomialSets.coordinate_preimage
    (Sum.inl : Fin m → Fin m ⊕ Fin (n + 1)) (polynomialSet_polyhedron K hK)
  have htarget : PolynomialSet (Fin m ⊕ Fin (n + 1))
      {z | ∀ i, z (Sum.inr i) = c.val i} := by
    apply PolynomialSets.all (fun i => {z | z (Sum.inr i) = c.val i})
    intro i
    simpa only [eval_X, eval_C] using PolynomialSets.equal
      (X (Sum.inr i) : MvPolynomial (Fin m ⊕ Fin (n + 1)) ℝ) (C (c.val i))
  convert hsource.inter htarget using 1
  ext z
  constructor
  · rintro ⟨x, hx, hy⟩
    refine ⟨?_, ?_⟩
    · change (fun i => z (Sum.inl i)) ∈ K.space
      rw [funext hx]
      exact x.property
    · intro i
      rw [hy i, hf x]
  · rintro ⟨hz, ht⟩
    refine ⟨⟨(fun i => z (Sum.inl i)), hz⟩, (fun _ => rfl), ?_⟩
    intro i
    rw [hf]
    exact ht i

/-- Every actual compact-source point object has semialgebraic direct
image under every actual point-to-sphere map. -/
theorem semialgebraic_pointPush_preserves {n : ℕ}
    (g : C(TestSpace.point.top, (TestSpace.sphere n).top)) :
    testObjects TestSpace.point.top ≤
      (semialgebraicObjects n).inverseImage (derivedPush (TopCat.ofHom g)) := by
  let F := derivedPush (TopCat.ofHom g)
  let P := (semialgebraicObjects n).inverseImage F
  have : P.IsTriangulated := by dsimp [P, F]; infer_instance
  have : P.IsStableUnderRetracts :=
    ⟨fun r hr => (semialgebraicObjects n).prop_of_retract (r.map F) hr⟩
  change (generators TestSpace.point.top).triangEnvelope ≤ P
  apply (ObjectProperty.triangEnvelope_le_iff _ (Q := P)).mpr
  intro A hA
  rcases hA with rfl | ⟨m, K, hK, f, ⟨e⟩⟩
  · exact (semialgebraicObjects n).prop_of_isZero (F.map_isZero (isZero_zero _))
  · let c : TestSpace.point.top := ⟨0, Set.mem_singleton 0⟩
    have hg : PolynomialSet (Fin m ⊕ Fin (n + 1)) (sphereGraph K (g.comp f)) :=
      polynomialSet_sphereGraph_of_constant K hK (g.comp f) (g c)
        (fun x => congrArg g (Subsingleton.elim (f x) c))
    have hgen : semialgebraicObjects n ((derivedPush (TopCat.ofHom (g.comp f))).obj
        (realConstantComplex (TopCat.of ↥K.space))) :=
      (semialgebraicGenerators n).le_triangEnvelope _
        (Or.inr ⟨m, K, hK, g.comp f, hg, ⟨Iso.refl _⟩⟩)
    exact (semialgebraicObjects n).prop_of_iso
      (F.mapIso e ≪≫ (derivedPushforwardCompIso ℝ (TopCat.ofHom f) (TopCat.ofHom g)).symm.app _).symm
      hgen

/-- The specified geometric point push has the same preservation
property through its actual underlying direct-image comparison. -/
theorem semialgebraic_geometryPointPush {j n : ℕ} (T : Geometry j)
    (g : C(TestSpace.point.top, (TestSpace.sphere n).top)) (A : TestCategory TestSpace.point.top) :
    semialgebraicObjects n ((T.push TestSpace.point (TestSpace.sphere n) g).functor.obj A).obj :=
  (semialgebraicObjects n).prop_of_iso
    ((T.underlyingPush TestSpace.point (TestSpace.sphere n) g).app A).symm
    (semialgebraic_pointPush_preserves g A.obj A.property)

end PointImages

section Composition

variable {C B A : Type*} [Category* C] [Category* B] [Category* A]
  [Preadditive C] [Preadditive B] [Preadditive A]
  [HasShift C ℤ] [HasShift B ℤ] [HasShift A ℤ]
  [HasZeroObject C] [HasZeroObject B] [HasZeroObject A]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [∀ n : ℤ, (shiftFunctor A n).Additive]
  [Pretriangulated C] [Pretriangulated B] [Pretriangulated A]
  [HasBinaryBiproducts C] [HasBinaryBiproducts B] [HasBinaryBiproducts A]
  {D : Duality C} {E : Duality B} {H : Duality A}

/-- Mapping twice is mapping by the composite, with the literal identity isometry. -/
def mapFormCompIsometry (F : DualityFunctor D E) (G : DualityFunctor E H) (X : D.Form) :
    (G.mapForm (F.mapForm X)).Isometry ((F.comp G).mapForm X) where
  iso := Iso.refl _
  preserves := by
    simp [DualityFunctor.mapForm, DualityFunctor.comp, DualityFunctor.compare]

/-- The Witt map of a composite exact functor is the composite of the Witt maps. -/
theorem nativeMapWittGroup_composeExact (F : ExactDualityFunctor D E)
    (G : ExactDualityFunctor E H) :
    nativeMapWittGroup (composeExact F G) = (nativeMapWittGroup G).comp (nativeMapWittGroup F) := by
  apply nativeWitt_hom_ext
  intro X
  rw [AddMonoidHom.comp_apply, nativeMapWittGroup_class, nativeMapWittGroup_class,
    nativeMapWittGroup_class]
  exact (nativeWittClass_isometry H (mapFormCompIsometry F.toDualityFunctor G.toDualityFunctor X)).symm

end Composition

section Sections

variable {j : ℕ} (T : Geometry j) (hT : SemialgebraicDuality T)

/-- In every neighboring degree the push has the underlying functor of the specified push. -/
theorem degreePush_functor (m : ℕ) {X Y : TestSpace} (f : C(X.top, Y.top)) :
    (degreePush T m f).functor = (T.push X Y f).functor := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

/-- The constant map of the sphere to the point. -/
def toPoint (n : ℕ) : C((TestSpace.sphere n).top, TestSpace.point.top) :=
  ContinuousMap.const _ ⟨0, rfl⟩

/-- The inclusion of the point at `p`. -/
def atPoint (n : ℕ) (p : (TestSpace.sphere n).top) : C(TestSpace.point.top, (TestSpace.sphere n).top) :=
  ContinuousMap.const _ p

theorem toPoint_comp_atPoint (n : ℕ) (p : (TestSpace.sphere n).top) :
    (toPoint n).comp (atPoint n p) = ContinuousMap.id TestSpace.point.top := by
  apply ContinuousMap.ext
  intro x
  exact Subsingleton.elim _ x

/-- Pushed point objects are supported at their point. -/
theorem pointPush_support {n : ℕ} (p : (TestSpace.sphere n).top) (B : TestCategory TestSpace.point.top) :
    CompactSupportIn ({p} : Set (TestSpace.sphere n).top)
      ((T.push TestSpace.point (TestSpace.sphere n) (atPoint n p)).functor.obj B).obj := by
  have h := testPush_supportIn_range (TestSpace.sphere n) TestSpace.point
    (T.localData TestSpace.point) (atPoint n p) B
  have hr : Set.range (atPoint n p) = {p} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff, atPoint, ContinuousMap.const_apply]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨0, rfl⟩, h.symm⟩⟩
  rw [hr] at h
  rw [compactSupportIn_eq]
  exact (compactSupportIn _ _).prop_of_iso
    ((T.underlyingPush TestSpace.point (TestSpace.sphere n) (atPoint n p)).app B).symm h

/-- Pushed point objects are native objects of every set containing the point. -/
theorem pointPush_native (s : Bool) (W : Set (TestSpace.sphere (2 * j + 3)).top)
    (p : (TestSpace.sphere (2 * j + 3)).top) (hp : p ∈ W) (m : ℕ)
    (B : TestCategory TestSpace.point.top) :
    nativeProp (2 * j + 3) s W ((degreePush T m (atPoint (2 * j + 3) p)).functor.obj B) := by
  rw [degreePush_functor]
  refine ⟨?_, compactSupportIn_mono (Set.singleton_subset_iff.mpr hp) _ (pointPush_support T p B)⟩
  cases s
  · exact ((T.push TestSpace.point _ (atPoint _ p)).functor.obj B).property
  · exact semialgebraic_geometryPointPush T (atPoint _ p) B

/-- The exact point section of a native category at a point of its support. -/
def nativePointSection (s : Bool) (W : Set (TestSpace.sphere (2 * j + 3)).top)
    (p : (TestSpace.sphere (2 * j + 3)).top) (hp : p ∈ W) (m : ℕ) :
    ExactDualityFunctor (degreeDuality T m TestSpace.point) (nativeDuality T hT s W m) :=
  reflectExact (nativeInclusion T hT s W m) (nativeProp (2 * j + 3) s W).fullyFaithfulι
    ((nativeProp (2 * j + 3) s W).lift (degreePush T m (atPoint (2 * j + 3) p)).functor
      (pointPush_native T s W p hp m))
    (degreePush T m (atPoint (2 * j + 3) p))
    ((nativeProp (2 * j + 3) s W).liftCompιIso _ _)

/-- The included point section is isometric to the specified point push. -/
def nativePointSectionIsometry (s : Bool) (W : Set (TestSpace.sphere (2 * j + 3)).top)
    (p : (TestSpace.sphere (2 * j + 3)).top) (hp : p ∈ W) (m : ℕ)
    (B : (degreeDuality T m TestSpace.point).Form) :
    ((nativeInclusion T hT s W m).toDualityFunctor.mapForm
      ((nativePointSection T hT s W p hp m).toDualityFunctor.mapForm B)).Isometry
      ((degreePush T m (atPoint (2 * j + 3) p)).toDualityFunctor.mapForm B) :=
  Submission.Lib.HS304SignatureAlgebra.isometryTrans
    (mapFormCompIsometry _ _ B)
    (Submission.Obl.hs304_compact_witt_homotopy.Descent.compatibleIsometry
      (reflectDualityFunctorComparison (nativeInclusion T hT s W m).toDualityFunctor
        (nativeProp (2 * j + 3) s W).fullyFaithfulι
        ((nativeProp (2 * j + 3) s W).lift (degreePush T m (atPoint (2 * j + 3) p)).functor
          (pointPush_native T s W p hp m))
        (degreePush T m (atPoint (2 * j + 3) p)).toDualityFunctor
        ((nativeProp (2 * j + 3) s W).liftCompιIso _ _)) B)

/-- The exact augmentation of a native category: the push to the point. -/
def nativeAugmentation (s : Bool) (W : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ) :
    ExactDualityFunctor (nativeDuality T hT s W m) (degreeDuality T m TestSpace.point) :=
  composeExact (nativeInclusion T hT s W m) (degreePush T m (toPoint (2 * j + 3)))

/-- The underlying functor of the composite of the point section and the point push. -/
def pointCompositeIso (m : ℕ) (p : (TestSpace.sphere (2 * j + 3)).top) :
    (degreePush T m (atPoint (2 * j + 3) p)).functor ⋙
      (degreePush T m (toPoint (2 * j + 3))).functor ≅ 𝟭 _ := by
  rw [degreePush_functor, degreePush_functor]
  exact (T.compositionComparison _ _ _ (atPoint (2 * j + 3) p) (toPoint (2 * j + 3))).some.iso ≪≫
    eqToIso (by rw [toPoint_comp_atPoint]) ≪≫
    (T.identityComparison TestSpace.point).some.iso

/-- The augmentation of a point section is bijective on Witt groups. -/
theorem augmentation_pointSection_bijective (s : Bool) (W : Set (TestSpace.sphere (2 * j + 3)).top)
    (p : (TestSpace.sphere (2 * j + 3)).top) (hp : p ∈ W) (m : ℕ) :
    Function.Bijective ((nativeMapWittGroup (nativeAugmentation T hT s W m)).comp
      (nativeMapWittGroup (nativePointSection T hT s W p hp m))) := by
  rw [← nativeMapWittGroup_composeExact]
  let G := composeExact (nativePointSection T hT s W p hp m) (nativeAugmentation T hT s W m)
  have e : G.functor ≅ 𝟭 _ := pointCompositeIso T m p
  have : G.functor.IsEquivalence := Functor.isEquivalence_of_iso e.symm
  exact nativeMapWittGroup_bijective_of_equivalence G

end Sections

end
end Submission.Obl.hs304_hemisphere_two_region_base
