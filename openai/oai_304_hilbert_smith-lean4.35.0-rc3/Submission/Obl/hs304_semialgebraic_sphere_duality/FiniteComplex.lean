import Submission.Obl.hs304_semialgebraic_sphere_duality.ClosedCover
import Submission.Obl.hs304_semialgebraic_sphere_duality.FiniteClosedCover
import Submission.Obl.hs304_semialgebraic_sphere_duality.GraphRestriction
import Submission.Obl.hs304_semialgebraic_sphere_duality.ThickClosure
import Submission.Obl.hs304_semialgebraic_sphere_duality.Orientation
import Submission.Lib.HS304CompactSourceFunctors.TestTopology
import Submission.Lib.HS304DerivedSheaves.SheafComposition

/-!
# From simplices to finite complexes

If the pushed dual of the constant object is semialgebraic for every finite
complex with a greatest face, then it is semialgebraic for every finite
complex. The property "the pushed dual is semialgebraic" is triangulated on
the actual test category of the source; the constant complexes of the closed
face supports satisfy it by the push comparisons of `Geometry`, and the closed
Mayer–Vietoris triangles propagate it to the whole source (`ClosedCover`,
`FiniteClosedCover.property_of_finite_faces`).
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_sphere_duality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
  Submission.Lib.HS304CoefficientSheaf
open scoped ZeroObject

set_option backward.defeqAttrib.useBackward true

noncomputable section

local instance finiteComplexDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance finiteComplexTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance finiteComplexSemiNonempty (d : ℕ) : (semialgebraicGenerators d).Nonempty :=
  ⟨0, Or.inl rfl⟩
local instance finiteComplexSemiTriangulated (d : ℕ) :
    (semialgebraicObjects d).IsTriangulated := by
  dsimp [semialgebraicObjects]
  infer_instance
local instance finiteComplexSemiRetracts (d : ℕ) :
    (semialgebraicObjects d).IsStableUnderRetracts := by
  dsimp [semialgebraicObjects]
  infer_instance

section Faces

variable {N : ℕ} (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (s : Finset (Fin N → ℝ))

/-- The closure of one face: the faces of `K` contained in it. -/
def faceClosure : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ) where
  faces := {t | t ∈ K.faces ∧ t ⊆ s}
  isRelLowerSet_faces := by
    intro t ht
    refine ⟨(K.isRelLowerSet_faces ht.1).1, ?_⟩
    intro u hut hu
    exact ⟨K.down_closed ht.1 hut hu, (show u ⊆ t from hut).trans ht.2⟩
  indep := fun ht => K.indep ht.1
  inter_subset_convexHull := fun ht hu => K.inter_subset_convexHull ht.1 hu.1

lemma faceClosure_faces_finite (hK : K.faces.Finite) : (faceClosure K s).faces.Finite :=
  hK.subset (fun _ ht => ht.1)

lemma faceClosure_mem (hs : s ∈ K.faces) : s ∈ (faceClosure K s).faces :=
  ⟨hs, Finset.Subset.refl s⟩

lemma faceClosure_le : ∀ t ∈ (faceClosure K s).faces, t ⊆ s := fun _ ht => ht.2

lemma faceClosure_space (hs : s ∈ K.faces) :
    (faceClosure K s).space = convexHull ℝ (s : Set (Fin N → ℝ)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    exact convexHull_mono (Finset.coe_subset.mpr ht.2) hxt
  · exact _root_.Geometry.SimplicialComplex.convexHull_subset_space (faceClosure_mem K s hs)

lemma faceClosure_space_subset (hs : s ∈ K.faces) : (faceClosure K s).space ⊆ K.space := by
  rw [faceClosure_space K s hs]
  exact _root_.Geometry.SimplicialComplex.convexHull_subset_space hs

end Faces

/-- Sections of the subspace coefficient sheaf of the whole space are the
ambient locally constant functions. -/
def subsetCoefficientSheafUnivIso (X : TopCat.{0}) :
    subsetCoefficientSheaf (Set.univ : Set X) ≅ LC X where
  hom := { hom := {
    app U := ModuleCat.ofHom (LocallyConstant.comapₗ ℝ
      (show C(U.unop, {x : (Set.univ : Set X) | (x.1 : X) ∈ U.unop}) from
        ⟨fun y => ⟨⟨y.1, trivial⟩, y.2⟩, by fun_prop⟩))
    naturality := by intro U V i; ext s; rfl } }
  inv := { hom := {
    app U := ModuleCat.ofHom (LocallyConstant.comapₗ ℝ
      (show C({x : (Set.univ : Set X) | (x.1 : X) ∈ U.unop}, U.unop) from
        ⟨fun y => ⟨y.1.1, y.2⟩, by fun_prop⟩))
    naturality := by intro U V i; ext s; rfl } }
  hom_inv_id := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    ext s
    rfl
  inv_hom_id := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    ext s
    rfl

/-- The literal constant complex of a finite polyhedron is a compact-source
test object (identity source generator). -/
lemma polyhedronConstant_mem_test (N : ℕ)
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hK : K.faces.Finite) :
    testObjects (polyhedronTestSpace N K hK).top
      (realConstantComplex (polyhedronTestSpace N K hK).top) := by
  let X := polyhedronTestSpace N K hK
  have eId : realConstantComplex X.top ≅
      (derivedPush (TopCat.ofHom (ContinuousMap.id X.top))).obj (realConstantComplex X.top) :=
    (Submission.Lib.HS304DerivedSheaves.derivedPushforwardIdIso (R := ℝ) (X := X.top)).symm.app _
  exact (generators X.top).le_triangEnvelope _
    (Or.inr ⟨N, K, hK, ContinuousMap.id X.top, ⟨eId⟩⟩)

section Main

variable {j : ℕ} (T : Geometry j)

/-- The constant complex of a closed face support of the source is the
underlying object of the pushed constant complex of that face, and the pushed
dual of the latter is semialgebraic by the simplex case. -/
lemma face_pushed_dual
    (hsimplex : ∀ (N : ℕ) (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
      (_hK : Set.Finite K.faces) (s : Finset (Fin N → ℝ)) (_hs : s ∈ K.faces)
      (_hmax : ∀ t ∈ K.faces, t ⊆ s) (X : TestSpace) (e : X.top ≃ₜ ↥K.space)
      (f : C(↥K.space, (TestSpace.sphere (2 * j + 3)).top))
      (_hf : PolynomialSet (Fin N ⊕ Fin ((2 * j + 3) + 1)) (sphereGraph K f))
      (Q : TestCategory X.top)
      (_hQ : Nonempty ((testInclusion X.top).obj Q ≅ realConstantComplex X.top)),
      semialgebraicObjects (2 * j + 3)
        ((testInclusion (TestSpace.sphere (2 * j + 3)).top).obj
          ((T.push X (TestSpace.sphere (2 * j + 3)) (f.comp (e : C(X.top, ↥K.space)))).functor.obj
            ((T.duality X).obj Q))))
    (N : ℕ) (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hK : Set.Finite K.faces)
    (X : TestSpace) (e : X.top ≃ₜ ↥K.space)
    (f : C(↥K.space, (TestSpace.sphere (2 * j + 3)).top))
    (hf : PolynomialSet (Fin N ⊕ Fin ((2 * j + 3) + 1)) (sphereGraph K f))
    (s : Finset (Fin N → ℝ)) (hs : s ∈ K.faces) :
    ∃ Y : TestCategory X.top,
      semialgebraicObjects (2 * j + 3)
        ((testInclusion (TestSpace.sphere (2 * j + 3)).top).obj
          ((T.push X (TestSpace.sphere (2 * j + 3)) (f.comp (e : C(X.top, ↥K.space)))).functor.obj
            ((T.duality X).obj Y))) ∧
      Nonempty ((testInclusion X.top).obj Y ≅
        subsetCoefficientComplex X.top (e ⁻¹' faceSupport K s)) := by
  let S := TestSpace.sphere (2 * j + 3)
  let g : C(X.top, S.top) := f.comp (e : C(X.top, ↥K.space))
  let L := faceClosure K s
  have hL : L.faces.Finite := faceClosure_faces_finite K s hK
  have hLK : L.space ⊆ K.space := faceClosure_space_subset K s hs
  have hLs : L.space = convexHull ℝ (s : Set (Fin N → ℝ)) := faceClosure_space K s hs
  let X' := polyhedronTestSpace N L hL
  let incl : C(↥L.space, ↥K.space) := polyhedronInclusion L K hLK
  let i : C(X'.top, X.top) := (e.symm : C(↥K.space, X.top)).comp incl
  let Q' : TestCategory X'.top := ⟨realConstantComplex X'.top, polyhedronConstant_mem_test N L hL⟩
  let Y := (T.push X' X i).functor.obj Q'
  refine ⟨Y, ?_, ?_⟩
  · let eL : X'.top ≃ₜ ↥L.space := Homeomorph.refl _
    have h := hsimplex N L hL s (faceClosure_mem K s hs) (faceClosure_le K s) X'
      eL (f.comp incl) (polynomialSet_graph_restrict L K hL hLK f hf) Q'
      ⟨Iso.refl _⟩
    have hg : (f.comp incl).comp (eL : C(X'.top, ↥L.space)) = g.comp i := by
      ext x
      change f (incl x) = f (e (e.symm (incl x)))
      rw [Homeomorph.apply_symm_apply]
    rw [hg] at h
    obtain ⟨cc⟩ := T.compositionComparison X' X S i g
    let e1 : (testInclusion S.top).obj ((T.push X S g).functor.obj ((T.duality X).obj Y)) ≅
        (testInclusion S.top).obj ((T.push X' S (g.comp i)).functor.obj
          ((T.duality X').obj Q')) :=
      (testInclusion S.top).mapIso ((T.push X S g).functor.mapIso
        ((T.push X' X i).compare Q').symm ≪≫ cc.iso.app _)
    exact (semialgebraicObjects (2 * j + 3)).prop_of_iso e1.symm h
  · haveI : T2Space X.top := Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 X
    haveI : T2Space X'.top := by
      change T2Space ↥L.space
      infer_instance
    haveI : CompactSpace X'.top := by
      change CompactSpace ↥L.space
      exact isCompact_iff_compactSpace.mp
        (Submission.Lib.HS304CompactSourceFunctors.polyhedron_isCompact N L hL)
    have hclosed : IsClosedMap (TopCat.ofHom i) := i.continuous.isClosedMap
    have hinj : Function.Injective (TopCat.ofHom i) := by
      intro a b hab
      have h1 : incl a = incl b := e.symm.injective hab
      exact Subtype.ext (show (incl a).1 = (incl b).1 from congrArg Subtype.val h1)
    let A : Set X.top := e ⁻¹' faceSupport K s
    let eA : X'.top ≃ₜ ↥A :=
      { toFun := fun y => ⟨i y, by
          change ((e (e.symm (incl y))) : Fin N → ℝ) ∈ convexHull ℝ (s : Set (Fin N → ℝ))
          rw [e.apply_symm_apply, ← hLs]
          exact y.2⟩
        invFun := fun x => ⟨(e x.1).1, by
          rw [hLs]
          exact x.2⟩
        left_inv := by
          intro y
          apply Subtype.ext
          change ((e (e.symm (incl y))) : Fin N → ℝ) = y.1
          rw [e.apply_symm_apply]
          rfl
        right_inv := by
          intro x
          apply Subtype.ext
          change e.symm ⟨(e x.1).1, _⟩ = x.1
          rw [Subtype.coe_eta, e.symm_apply_apply]
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact ⟨(T.underlyingPush X' X i).app Q' ≪≫
      closedConstantDerivedIso (TopCat.ofHom i) hclosed hinj ≪≫
      (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) 0).mapIso
        (locallyConstantPushIsoOfHomeomorph eA (TopCat.ofHom i)
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) (fun _ => rfl))⟩

/-- **Finite-complex propagation.** If the pushed dual of the constant source
object is semialgebraic for every finite complex with a greatest face, it is
semialgebraic for every finite complex. -/
theorem finite_complex_dual_semialgebraic
    (hsimplex : ∀ (N : ℕ) (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
      (_hK : Set.Finite K.faces) (s : Finset (Fin N → ℝ)) (_hs : s ∈ K.faces)
      (_hmax : ∀ t ∈ K.faces, t ⊆ s) (X : TestSpace) (e : X.top ≃ₜ ↥K.space)
      (f : C(↥K.space, (TestSpace.sphere (2 * j + 3)).top))
      (_hf : PolynomialSet (Fin N ⊕ Fin ((2 * j + 3) + 1)) (sphereGraph K f))
      (Q : TestCategory X.top)
      (_hQ : Nonempty ((testInclusion X.top).obj Q ≅ realConstantComplex X.top)),
      semialgebraicObjects (2 * j + 3)
        ((testInclusion (TestSpace.sphere (2 * j + 3)).top).obj
          ((T.push X (TestSpace.sphere (2 * j + 3)) (f.comp (e : C(X.top, ↥K.space)))).functor.obj
            ((T.duality X).obj Q))))
    (N : ℕ) (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hK : Set.Finite K.faces)
    (X : TestSpace) (e : X.top ≃ₜ ↥K.space)
    (f : C(↥K.space, (TestSpace.sphere (2 * j + 3)).top))
    (hf : PolynomialSet (Fin N ⊕ Fin ((2 * j + 3) + 1)) (sphereGraph K f))
    (Q : TestCategory X.top)
    (hQ : Nonempty ((testInclusion X.top).obj Q ≅ realConstantComplex X.top)) :
    semialgebraicObjects (2 * j + 3)
      ((testInclusion (TestSpace.sphere (2 * j + 3)).top).obj
        ((T.push X (TestSpace.sphere (2 * j + 3)) (f.comp (e : C(X.top, ↥K.space)))).functor.obj
          ((T.duality X).obj Q))) := by
  let S := TestSpace.sphere (2 * j + 3)
  let g : C(X.top, S.top) := f.comp (e : C(X.top, ↥K.space))
  let D := T.duality X
  letI := D.commShift
  letI := D.additive
  letI : D.functor.IsTriangulated := exact_duality_functor D (T.exact X)
  letI := T.pushShift X S g
  letI := T.pushAdditive X S g
  letI : (T.push X S g).functor.IsTriangulated := ⟨T.pushDistinguished X S g⟩
  let G := D.functor ⋙ (T.push X S g).functor ⋙ testInclusion S.top
  let R : ObjectProperty (TestCategory X.top) :=
    ((semialgebraicObjects (2 * j + 3)).inverseImage G).unop
  haveI : R.IsTriangulated := by
    dsimp [R]
    infer_instance
  haveI : R.IsClosedUnderIsomorphisms := by
    dsimp [R]
    infer_instance
  let R' := R.map (testObjects X.top).ι
  haveI : R'.IsTriangulated := by
    dsimp [R']
    infer_instance
  haveI : R'.IsClosedUnderIsomorphisms := by
    dsimp [R']
    infer_instance
  haveI : T2Space X.top := Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 X
  let P : Set ↥K.space → Prop := fun A => R' (subsetCoefficientComplex X.top (e ⁻¹' A))
  have hzero : P ∅ := by
    change R' (subsetCoefficientComplex X.top (e ⁻¹' ∅))
    rw [Set.preimage_empty]
    exact R'.prop_of_isZero (subsetCoefficientComplex_empty_isZero X.top)
  have hunion : ∀ A B, IsClosed A → IsClosed B → P A → P B → P (A ∩ B) → P (A ∪ B) := by
    intro A B hA hB hPA hPB hPAB
    change R' (subsetCoefficientComplex X.top (e ⁻¹' (A ∪ B)))
    rw [Set.preimage_union]
    apply subsetCoefficientComplex_union X.top R' (e ⁻¹' A) (e ⁻¹' B)
      (hA.preimage e.continuous) (hB.preimage e.continuous) hPA hPB
    rw [← Set.preimage_inter]
    exact hPAB
  have hface : ∀ s ∈ K.faces, P (faceSupport K s) := by
    intro s hs
    obtain ⟨Y, hY, ⟨φ⟩⟩ := face_pushed_dual T hsimplex N K hK X e f hf s hs
    exact ⟨Y, hY, ⟨φ⟩⟩
  have huniv := property_of_finite_faces K hK P hzero hface hunion
  change R' (subsetCoefficientComplex X.top (e ⁻¹' Set.univ)) at huniv
  rw [Set.preimage_univ] at huniv
  obtain ⟨Y, hY, ⟨φ⟩⟩ := huniv
  obtain ⟨ψ⟩ := hQ
  let eYQ : Y ≅ Q := (testObjects X.top).ι.preimageIso
    (φ ≪≫ (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) 0).mapIso
      (subsetCoefficientSheafUnivIso X.top ≪≫ (realConstantLCIso X.top).symm) ≪≫ ψ.symm)
  exact R.prop_of_iso eYQ hY

end Main

end
end Submission.Obl.hs304_semialgebraic_sphere_duality
