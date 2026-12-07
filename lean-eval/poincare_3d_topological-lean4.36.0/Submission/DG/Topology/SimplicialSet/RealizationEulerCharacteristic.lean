-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/SimplicialSet/BoundaryHomeomorphism.lean, DifferentialGeometry/Topology/SimplicialSet/EulerCharacteristic.lean, DifferentialGeometry/Topology/Homology/Algebra/QuasiIsoMiddle.lean, DifferentialGeometry/Topology/SimplicialSet/RealizationHomology.lean, DifferentialGeometry/Topology/SimplicialSet/RelativeRealization.lean, DifferentialGeometry/Topology/Simplex/Attachment.lean, DifferentialGeometry/Topology/Simplex/AttachmentRelativeHomology.lean, DifferentialGeometry/Topology/Simplex/ULift.lean, DifferentialGeometry/Topology/SimplicialSet/CellAttachment.lean, DifferentialGeometry/Topology/SimplicialSet/RealizationCellInduction.lean, DifferentialGeometry/Topology/SimplicialSet/FiniteRealizationHomology.lean, DifferentialGeometry/Topology/SimplicialSet/RealizationEulerCharacteristic.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.LocallyFinite
import Submission.DG.Topology.SimplicialSet.BoundaryRealization
import Submission.DG.Topology.Simplex.Face
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Dimension.Constructions
import Submission.DG.Topology.Homology.Algebra.FiniteType
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Submission.DG.Topology.Simplex.Coordinates
import Mathlib.Topology.Homeomorph.Lemmas
import Submission.DG.Topology.Homology.SmallChains.Union
import Submission.DG.Topology.Homology.Relative.Map
import Submission.DG.Topology.Homology.Relative.Excision
import Mathlib.Topology.CompactOpen
import Submission.DG.Topology.Category.TopCat.PushoutClosedEmbedding
import Submission.DG.Topology.Simplex.BoundaryRetraction
import Submission.DG.Topology.Simplex.RelativeHomology
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Submission.DG.Topology.SimplicialSet.FiniteCellInduction
import Submission.DG.Topology.Homology.EulerCharacteristic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/SimplicialSet/BoundaryHomeomorphism.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory Opposite Simplicial
open Convexity.StdSimplex

universe u

namespace DifferentialGeometry.SSet

private def coordinateRealizationHomeomorph (n : SimplexCategory) :
    _root_.SSet.toTop.obj (_root_.SSet.stdSimplex.obj n : _root_.SSet.{u}) ≃ₜ
      coordinateSet ℝ (Fin (n.len + 1)) :=
  (SimplexCategory.toTopHomeo n).trans (coordinateHomeomorph ℝ _)

private theorem coordinateHomeomorph_symm_map {I J : Type*} [Fintype I] [Fintype J]
    (f : I → J) (p : coordinateSet ℝ I) :
    (coordinateHomeomorph ℝ J).symm (coordinateMap f p) =
      Convexity.StdSimplex.map f ((coordinateHomeomorph ℝ I).symm p) := by
  change (coordinateEquiv ℝ J).symm (coordinateMap f p) =
    Convexity.StdSimplex.map f ((coordinateEquiv ℝ I).symm p)
  apply (coordinateEquiv ℝ J).injective
  rw [Equiv.apply_symm_apply, coordinateEquiv_map, Equiv.apply_symm_apply]

private theorem coordinateRealizationHomeomorph_symm_naturality_apply
    {n m : SimplexCategory} (f : n ⟶ m) (p : coordinateSet ℝ (Fin (n.len + 1))) :
    (coordinateRealizationHomeomorph m).symm (coordinateMap f p) =
      _root_.SSet.toTop.{u}.map (_root_.SSet.stdSimplex.map f)
        ((coordinateRealizationHomeomorph n).symm p) := by
  change (SimplexCategory.toTopHomeo m).symm
    ((coordinateHomeomorph ℝ _).symm (coordinateMap f p)) = _
  rw [coordinateHomeomorph_symm_map]
  exact SimplexCategory.toTopHomeo_symm_naturality_apply f _


def boundaryFaceMap {n : ℕ} (i : Fin (n + 2)) :
    C(coordinateSet ℝ (Fin (n + 1)),
      _root_.SSet.toTop.obj (_root_.SSet.boundary (n + 1) : _root_.SSet.{u})) :=
  (_root_.SSet.toTop.map (_root_.SSet.boundary.ι i)).hom.comp
    ⟨(coordinateRealizationHomeomorph ⦋n⦌).symm,
      (coordinateRealizationHomeomorph ⦋n⦌).symm.continuous⟩


theorem boundaryFaceMap_ambient {n : ℕ} (i : Fin (n + 2))
    (p : coordinateSet ℝ (Fin (n + 1))) :
    boundaryRealizationMap (n + 1) (boundaryFaceMap.{u} i p) =
      ULift.up ((coordinateHomeomorph ℝ _).symm (coordinateMap i.succAbove p)) := by
  have h := ConcreteCategory.congr_hom (boundaryRealizationMap_face.{u} i)
    ((coordinateRealizationHomeomorph ⦋n⦌).symm p)
  change boundaryRealizationMap (n + 1) (boundaryFaceMap i p) =
    (SimplexCategory.toTop.map (SimplexCategory.δ i)).hom
      ((_root_.SSet.toTopSimplex.hom.app ⦋n⦌).hom
        ((coordinateRealizationHomeomorph ⦋n⦌).symm p)) at h
  have hp : (_root_.SSet.toTopSimplex.hom.app ⦋n⦌).hom
      ((coordinateRealizationHomeomorph ⦋n⦌).symm p) =
        ULift.up ((coordinateHomeomorph ℝ _).symm p) := by
    apply ULift.ext
    exact (SimplexCategory.toTopHomeo ⦋n⦌).apply_symm_apply _
  rw [hp] at h
  exact h.trans (congrArg ULift.up (coordinateHomeomorph_symm_map i.succAbove p).symm)

private theorem boundary_face_overlap_morphism {n : ℕ}
    (i : Fin (n + 3)) (j : Fin (n + 2)) :
    _root_.SSet.stdSimplex.map (SimplexCategory.δ j) ≫ _root_.SSet.boundary.ι.{u} i =
      _root_.SSet.stdSimplex.map (SimplexCategory.δ (j.predAbove i)) ≫
        _root_.SSet.boundary.ι (i.succAbove j) := by
  apply (cancel_mono (_root_.SSet.boundary (n + 2)).ι).mp
  rw [Category.assoc, Category.assoc, _root_.SSet.boundary.ι_ι, _root_.SSet.boundary.ι_ι]
  change _root_.SSet.stdSimplex.map (SimplexCategory.δ j) ≫
      _root_.SSet.stdSimplex.map (SimplexCategory.δ i) =
    _root_.SSet.stdSimplex.map (SimplexCategory.δ (j.predAbove i)) ≫
      _root_.SSet.stdSimplex.map (SimplexCategory.δ (i.succAbove j))
  have hc : SimplexCategory.δ j ≫ SimplexCategory.δ i =
      SimplexCategory.δ (j.predAbove i) ≫ SimplexCategory.δ (i.succAbove j) := by
    ext k
    exact congrArg Fin.val (Fin.succAbove_succAbove_succAbove_predAbove i j k).symm
  exact (_root_.SSet.stdSimplex.map_comp _ _).symm.trans
    ((congrArg (fun f ↦ _root_.SSet.stdSimplex.map f) hc).trans
      (_root_.SSet.stdSimplex.map_comp _ _))


theorem boundaryFaceMap_overlap {n : ℕ} (i : Fin (n + 3)) (j : Fin (n + 2))
    (p : coordinateSet ℝ (Fin (n + 1))) :
    boundaryFaceMap.{u} i (coordinateMap j.succAbove p) =
      boundaryFaceMap (i.succAbove j) (coordinateMap (j.predAbove i).succAbove p) := by
  change (_root_.SSet.toTop.map (_root_.SSet.boundary.ι i)).hom
      ((coordinateRealizationHomeomorph ⦋n + 1⦌).symm (coordinateMap j.succAbove p)) =
    (_root_.SSet.toTop.map (_root_.SSet.boundary.ι (i.succAbove j))).hom
      ((coordinateRealizationHomeomorph ⦋n + 1⦌).symm
        (coordinateMap (j.predAbove i).succAbove p))
  have hl := coordinateRealizationHomeomorph_symm_naturality_apply.{u} (SimplexCategory.δ j) p
  have hr := coordinateRealizationHomeomorph_symm_naturality_apply.{u}
    (SimplexCategory.δ (j.predAbove i)) p
  change (coordinateRealizationHomeomorph ⦋n + 1⦌).symm (coordinateMap j.succAbove p) = _ at hl
  change (coordinateRealizationHomeomorph ⦋n + 1⦌).symm
    (coordinateMap (j.predAbove i).succAbove p) = _ at hr
  rw [hl, hr]
  have h := congrArg (fun f ↦ _root_.SSet.toTop.map f) (boundary_face_overlap_morphism.{u} i j)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact ConcreteCategory.congr_hom h ((coordinateRealizationHomeomorph ⦋n⦌).symm p)

private theorem coordinate_faceDelete_map {n : ℕ} (i : Fin (n + 2))
    (p : coordinateSet ℝ (Fin (n + 2))) (hi : p.val i = 0) :
    coordinateMap i.succAbove (DifferentialGeometry.Simplex.faceDelete i ⟨p, hi⟩) = p :=
  congrArg Subtype.val (DifferentialGeometry.Simplex.faceInsert_faceDelete i ⟨p, hi⟩)


theorem boundaryFaceMap_delete_eq {n : ℕ} (i j : Fin (n + 2))
    (p : coordinateSet ℝ (Fin (n + 2))) (hi : p.val i = 0) (hj : p.val j = 0) :
    boundaryFaceMap.{u} i (DifferentialGeometry.Simplex.faceDelete i ⟨p, hi⟩) =
      boundaryFaceMap j (DifferentialGeometry.Simplex.faceDelete j ⟨p, hj⟩) := by
  by_cases hji : j = i
  · subst j
    rfl
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hji
  let q := DifferentialGeometry.Simplex.faceDelete i ⟨p, hi⟩
  have hq : q.val j = 0 := hj
  cases n with
  | zero =>
    have he : q.val j = 1 := by
      have hs := q.property.2
      change (∑ k : Fin 1, q.val k) = 1 at hs
      simpa only [Fin.sum_univ_one, Subsingleton.elim (0 : Fin 1) j] using hs
    exact False.elim (zero_ne_one (hq.symm.trans he))
  | succ n =>
    let z := DifferentialGeometry.Simplex.faceDelete j ⟨q, hq⟩
    have hz : coordinateMap j.succAbove z = q := coordinate_faceDelete_map j q hq
    have hother : DifferentialGeometry.Simplex.faceDelete (i.succAbove j) ⟨p, hj⟩ =
        coordinateMap (j.predAbove i).succAbove z := by
      apply (DifferentialGeometry.Simplex.faceHomeomorph (i.succAbove j)).injective
      apply Subtype.ext
      change coordinateMap (i.succAbove j).succAbove
        (DifferentialGeometry.Simplex.faceDelete (i.succAbove j) ⟨p, hj⟩) =
          coordinateMap (i.succAbove j).succAbove (coordinateMap (j.predAbove i).succAbove z)
      rw [coordinate_faceDelete_map]
      calc
        p = coordinateMap i.succAbove q := (coordinate_faceDelete_map i p hi).symm
        _ = coordinateMap i.succAbove (coordinateMap j.succAbove z) := congrArg _ hz.symm
        _ = _ := by
          rw [coordinateMap_comp_apply, coordinateMap_comp_apply]
          congr 1
          funext k
          exact (Fin.succAbove_succAbove_succAbove_predAbove i j k).symm
    rw [hother]
    change boundaryFaceMap i q = _
    rw [← hz]
    exact boundaryFaceMap_overlap i j z

instance isEmpty_simplexBoundarySet_zero : IsEmpty (simplexBoundarySet.{u} 0) :=
  ⟨fun p ↦ by
    obtain ⟨i, hi⟩ := p.property
    have hs := p.val.down.total_of_fintype
    change (∑ j : Fin 1, p.val.down.weights j) = 1 at hs
    have he : p.val.down.weights i = 1 := by
      simpa only [Fin.sum_univ_one, Subsingleton.elim (0 : Fin 1) i] using hs
    exact zero_ne_one (hi.symm.trans he)⟩

instance isEmpty_realization_boundary_zero :
    IsEmpty (_root_.SSet.toTop.obj (_root_.SSet.boundary 0 : _root_.SSet.{u})) :=
  ⟨fun x ↦ isEmptyElim (boundaryRealizationLift 0 x)⟩

private def boundaryInverseSuccPoint (n : ℕ) (p : simplexBoundarySet.{u} (n + 1)) :
    _root_.SSet.toTop.obj (_root_.SSet.boundary (n + 1) : _root_.SSet.{u}) :=
  boundaryFaceMap p.property.choose
    (DifferentialGeometry.Simplex.faceDelete p.property.choose
      ⟨coordinateHomeomorph ℝ _ p.val.down, p.property.choose_spec⟩)

private theorem boundaryInverseSuccPoint_face (n : ℕ) (p : simplexBoundarySet.{u} (n + 1))
    (i : Fin (n + 2)) (hi : p.val.down.weights i = 0) :
    boundaryInverseSuccPoint n p = boundaryFaceMap i
      (DifferentialGeometry.Simplex.faceDelete i ⟨coordinateHomeomorph ℝ _ p.val.down, hi⟩) :=
  boundaryFaceMap_delete_eq _ _ _ _ _

private theorem continuous_boundaryInverseSuccPoint (n : ℕ) :
    Continuous (boundaryInverseSuccPoint.{u} n) := by
  let F (i : Fin (n + 2)) : Set (simplexBoundarySet.{u} (n + 1)) :=
    {p | p.val.down.weights i = 0}
  have hcover : ⋃ i, F i = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    exact Set.mem_iUnion.mpr p.property
  have hclosed (i : Fin (n + 2)) : IsClosed (F i) := by
    have hc : Continuous (fun p : simplexBoundarySet.{u} (n + 1) ↦ p.val.down.weights i) := by
      have hv : Continuous (fun p : simplexBoundarySet.{u} (n + 1) ↦
          (p.val.down : Convexity.StdSimplex ℝ (Fin (n + 2)))) := by fun_prop
      exact (continuous_weights_apply ℝ i).comp hv
    exact isClosed_eq hc continuous_const
  apply (locallyFinite_of_finite F).continuous hcover hclosed
  intro i
  rw [continuousOn_iff_continuous_domRestrict]
  have he : (fun p : F i ↦ boundaryInverseSuccPoint n p.val) =
      fun p : F i ↦ boundaryFaceMap i
        (DifferentialGeometry.Simplex.faceDelete i
          ⟨coordinateHomeomorph ℝ _ p.val.val.down, p.property⟩) := by
    funext p
    exact boundaryInverseSuccPoint_face n p.val i p.property
  change Continuous (fun p : F i ↦ boundaryInverseSuccPoint n p.val)
  rw [he]
  apply (boundaryFaceMap i).continuous.comp
  apply (DifferentialGeometry.Simplex.faceDelete i).continuous.comp
  have hv : Continuous (fun p : F i ↦
      (coordinateHomeomorph ℝ _ p.val.val.down : coordinateSet ℝ (Fin (n + 2)))) := by
    fun_prop
  exact hv.subtype_mk _


def boundaryRealizationInverse (n : ℕ) :
    C(simplexBoundarySet.{u} n,
      _root_.SSet.toTop.obj (_root_.SSet.boundary n : _root_.SSet.{u})) :=
  match n with
  | 0 => ⟨fun p ↦ isEmptyElim p,
      continuous_iff_continuousAt.mpr (fun p ↦ isEmptyElim p)⟩
  | n + 1 => ⟨boundaryInverseSuccPoint n, continuous_boundaryInverseSuccPoint n⟩


theorem boundaryRealizationInverse_face {n : ℕ} (p : simplexBoundarySet.{u} (n + 1))
    (i : Fin (n + 2)) (hi : p.val.down.weights i = 0) :
    boundaryRealizationInverse (n + 1) p =
      boundaryFaceMap i
        (DifferentialGeometry.Simplex.faceDelete i ⟨coordinateHomeomorph ℝ _ p.val.down, hi⟩) :=
  boundaryInverseSuccPoint_face n p i hi


@[simp]
theorem boundaryRealizationLift_inverse (n : ℕ) (p : simplexBoundarySet.{u} n) :
    boundaryRealizationLift n (boundaryRealizationInverse n p) = p := by
  cases n with
  | zero => exact isEmptyElim p
  | succ n =>
    obtain ⟨i, hi⟩ := p.property
    rw [boundaryRealizationInverse_face p i hi]
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom (boundaryRealizationLift_inclusion (n + 1))
      (boundaryFaceMap i
        (DifferentialGeometry.Simplex.faceDelete i ⟨coordinateHomeomorph ℝ _ p.val.down, hi⟩))
    refine h.trans ((boundaryFaceMap_ambient i _).trans ?_)
    apply ULift.ext
    exact (congrArg (coordinateHomeomorph ℝ _).symm
      (coordinate_faceDelete_map i (coordinateHomeomorph ℝ _ p.val.down) hi)).trans
        ((coordinateHomeomorph ℝ _).symm_apply_apply p.val.down)


theorem boundaryRealizationInverse_boundaryFaceMap {n : ℕ} (i : Fin (n + 2))
    (q : coordinateSet ℝ (Fin (n + 1))) :
    boundaryRealizationInverse (n + 1)
        (boundaryRealizationLift (n + 1) (boundaryFaceMap.{u} i q)) = boundaryFaceMap i q := by
  let p := boundaryRealizationLift (n + 1) (boundaryFaceMap.{u} i q)
  have hp : coordinateHomeomorph ℝ _ p.val.down = coordinateMap i.succAbove q := by
    have h := congrArg ULift.down ((ConcreteCategory.congr_hom
      (boundaryRealizationLift_inclusion (n + 1)) (boundaryFaceMap i q)).trans
        (boundaryFaceMap_ambient i q))
    exact (congrArg (coordinateHomeomorph ℝ _) h).trans
      ((coordinateHomeomorph ℝ _).apply_symm_apply _)
  have hpi : p.val.down.weights i = 0 := by
    change (coordinateHomeomorph ℝ _ p.val.down).val i = 0
    rw [hp]
    exact DifferentialGeometry.Simplex.map_succAbove_apply_pivot i q
  rw [boundaryRealizationInverse_face p i hpi]
  have hface :
      (⟨coordinateHomeomorph ℝ _ p.val.down, hpi⟩ : DifferentialGeometry.Simplex.face i) =
        DifferentialGeometry.Simplex.faceInsert i q :=
    Subtype.ext hp
  rw [hface, DifferentialGeometry.Simplex.faceDelete_faceInsert]

theorem boundaryRealization_hom_ext {n : ℕ} {X : TopCat.{u}}
    {f g : _root_.SSet.toTop.obj (_root_.SSet.boundary (n + 1) : _root_.SSet.{u}) ⟶ X}
    (h : ∀ i : Fin (n + 2), _root_.SSet.toTop.map (_root_.SSet.boundary.ι i) ≫ f =
      _root_.SSet.toTop.map (_root_.SSet.boundary.ι i) ≫ g) : f = g := by
  apply (sSetTopAdj.homEquiv _ _).injective
  apply _root_.SSet.boundary.hom_ext
  intro i
  have he := congrArg (sSetTopAdj.homEquiv Δ[n] X) (h i)
  simpa only [sSetTopAdj.homEquiv_naturality_left] using he


@[simp]
theorem boundaryRealizationInverse_lift (n : ℕ)
    (x : _root_.SSet.toTop.obj (_root_.SSet.boundary n : _root_.SSet.{u})) :
    boundaryRealizationInverse n (boundaryRealizationLift n x) = x := by
  cases n with
  | zero => exact isEmptyElim x
  | succ n =>
    have he : boundaryRealizationLift (n + 1) ≫
        TopCat.ofHom (boundaryRealizationInverse (n + 1)) = 𝟙 _ := by
      apply boundaryRealization_hom_ext
      intro i
      apply TopCat.ext
      intro y
      have h := boundaryRealizationInverse_boundaryFaceMap i
        ((coordinateRealizationHomeomorph ⦋n⦌) y)
      change boundaryRealizationInverse (n + 1)
          (boundaryRealizationLift (n + 1)
            ((_root_.SSet.toTop.map (_root_.SSet.boundary.ι i)).hom
              ((coordinateRealizationHomeomorph ⦋n⦌).symm
                ((coordinateRealizationHomeomorph ⦋n⦌) y)))) =
        (_root_.SSet.toTop.map (_root_.SSet.boundary.ι i)).hom
          ((coordinateRealizationHomeomorph ⦋n⦌).symm
            ((coordinateRealizationHomeomorph ⦋n⦌) y)) at h
      rw [Homeomorph.symm_apply_apply] at h
      exact h
    exact ConcreteCategory.congr_hom he x


theorem injective_boundaryRealizationLift (n : ℕ) :
    Function.Injective (boundaryRealizationLift.{u} n) :=
  Function.LeftInverse.injective (boundaryRealizationInverse_lift n)

def boundaryRealizationHomeomorph (n : ℕ) :
    _root_.SSet.toTop.obj (_root_.SSet.boundary n : _root_.SSet.{u}) ≃ₜ simplexBoundarySet n where
  toFun := boundaryRealizationLift n
  invFun := boundaryRealizationInverse n
  left_inv := boundaryRealizationInverse_lift n
  right_inv := boundaryRealizationLift_inverse n
  continuous_toFun := (boundaryRealizationLift n).hom.continuous
  continuous_invFun := (boundaryRealizationInverse n).continuous


@[simp]
theorem boundaryRealizationHomeomorph_apply (n : ℕ)
    (x : _root_.SSet.toTop.obj (_root_.SSet.boundary n : _root_.SSet.{u})) :
    boundaryRealizationHomeomorph n x = boundaryRealizationLift n x := rfl


theorem boundaryRealizationHomeomorph_symm_face {n : ℕ} (p : simplexBoundarySet.{u} (n + 1))
    (i : Fin (n + 2)) (hi : p.val.down.weights i = 0) :
    (boundaryRealizationHomeomorph (n + 1)).symm p =
      boundaryFaceMap i
        (DifferentialGeometry.Simplex.faceDelete i ⟨coordinateHomeomorph ℝ _ p.val.down, hi⟩) :=
  boundaryRealizationInverse_face p i hi


theorem boundaryRealizationHomeomorph_ambient (n : ℕ)
    (x : _root_.SSet.toTop.obj (_root_.SSet.boundary n : _root_.SSet.{u})) :
    (boundaryRealizationHomeomorph n x).val = boundaryRealizationMap n x :=
  ConcreteCategory.congr_hom (boundaryRealizationLift_inclusion n) x


theorem isClosedEmbedding_boundaryRealizationMap (n : ℕ) :
    Topology.IsClosedEmbedding (boundaryRealizationMap.{u} n) := by
  have h := (isClosed_simplexBoundarySet n).isClosedEmbedding_subtypeVal.comp
    (boundaryRealizationHomeomorph.{u} n).isClosedEmbedding
  simpa only [Function.comp_def, boundaryRealizationHomeomorph_ambient] using h

end DifferentialGeometry.SSet
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialSet/BoundaryHomeomorphism.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialSet/EulerCharacteristic.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits DirectSum

universe u

namespace DifferentialGeometry.SSet

variable {k : Type u} [Field k] (X : _root_.SSet.{u}) (R : ModuleCat.{u} k)

private def normalizedChainComplexXIso (n : ℕ) :
    (X.normalizedChainComplex R).X n ≅ ModuleCat.of k (⨁ (_ : X.nonDegenerate n), R) := by
  classical
  exact (X.isColimitCofanNormalizedChainComplex R n).coconePointUniqueUpToIso
    (ModuleCat.coproductCoconeIsColimit (fun _ : X.nonDegenerate n => R))

theorem finiteDimensional_normalizedChainComplex_X (n : ℕ)
    [Finite (X.nonDegenerate n)] [FiniteDimensional k R] :
    FiniteDimensional k ((X.normalizedChainComplex R).X n) := by
  classical
  let : Fintype (X.nonDegenerate n) := Fintype.ofFinite (X.nonDegenerate n)
  let e := (normalizedChainComplexXIso X R n).toLinearEquiv.trans
    (DirectSum.linearEquivFunOnFintype k (X.nonDegenerate n) (fun _ => R))
  exact e.symm.finiteDimensional

theorem finrank_normalizedChainComplex_X (n : ℕ) [Finite (X.nonDegenerate n)] :
    Module.finrank k ((X.normalizedChainComplex R).X n) =
      Nat.card (X.nonDegenerate n) * Module.finrank k R := by
  classical
  let : Fintype (X.nonDegenerate n) := Fintype.ofFinite (X.nonDegenerate n)
  let e := (normalizedChainComplexXIso X R n).toLinearEquiv.trans
    (finsuppLEquivDirectSum k R (X.nonDegenerate n)).symm
  rw [e.finrank_eq, Module.finrank_finsupp]
  simp

theorem finiteDimensional_homology (n : ℕ)
    [Finite (X.nonDegenerate n)] [FiniteDimensional k R] :
    FiniteDimensional k (X.homology (C := ModuleCat.{u} k) R n) := by
  have := finiteDimensional_normalizedChainComplex_X X R n
  have := DifferentialGeometry.HomologicalComplex.finiteDimensional_homology (X.normalizedChainComplex R) n
  exact (isoOfQuasiIsoAt (X.toNormalizedChainComplex R) n).symm.toLinearEquiv.finiteDimensional

theorem homologyEulerChar_chainComplex_eq_normalizedChainComplex :
    (X.chainComplex R).homologyEulerChar = (X.normalizedChainComplex R).homologyEulerChar := by
  unfold _root_.HomologicalComplex.homologyEulerChar GradedObject.eulerChar
  congr 1
  funext n
  congr 2
  exact (isoOfQuasiIsoAt (X.toNormalizedChainComplex R) n).toLinearEquiv.finrank_eq

theorem eulerChar_normalizedChainComplex_eq_homologyEulerChar
    [X.Finite] [FiniteDimensional k R] :
    (X.normalizedChainComplex R).eulerChar = (X.chainComplex R).homologyEulerChar := by
  have : ∀ n : ℕ, FiniteDimensional k ((X.normalizedChainComplex R).X n) :=
    fun n => finiteDimensional_normalizedChainComplex_X X R n
  rw [homologyEulerChar_chainComplex_eq_normalizedChainComplex]
  apply DifferentialGeometry.HomologicalComplex.eulerChar_eq_homologyEulerChar
  obtain ⟨d, _⟩ := X.hasDimensionLT_of_finite
  exact ⟨d, fun n hn => X.isZero_normalizedChainComplex_X_of_hasDimensionLT R n d hn.le⟩

variable (k)

theorem homologyEulerChar_eq_sum_card_nonDegenerate [X.Finite]
    (d : ℕ) [X.HasDimensionLT d] :
    (X.chainComplex (ModuleCat.of k k)).homologyEulerChar =
      ∑ n ∈ Finset.range d, (-1 : ℤ) ^ n * Nat.card (X.nonDegenerate n) := by
  rw [← eulerChar_normalizedChainComplex_eq_homologyEulerChar]
  have hs : GradedObject.finrankSupport (X.normalizedChainComplex (ModuleCat.of k k)).X ⊆
      Finset.range d := by
    rw [GradedObject.finrankSupport_subset_iff]
    intro n hn
    have := ModuleCat.subsingleton_of_isZero
      (X.isZero_normalizedChainComplex_X_of_hasDimensionLT (ModuleCat.of k k) n d
        (by simpa [Finset.mem_range] using hn))
    exact Module.finrank_zero_of_subsingleton
  rw [_root_.HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ hs]
  simp [finrank_normalizedChainComplex_X, ComplexShape.χ]

theorem homologyEulerChar_eq_finsum_card_nonDegenerate [X.Finite] :
    (X.chainComplex (ModuleCat.of k k)).homologyEulerChar =
      ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * Nat.card (X.nonDegenerate n) := by
  obtain ⟨d, _⟩ := X.hasDimensionLT_of_finite
  rw [homologyEulerChar_eq_sum_card_nonDegenerate (X := X) (k := k) d]
  symm
  apply finsum_eq_sum_of_support_subset
  intro n hn
  by_contra hnd
  have hdn : d ≤ n := by simpa [Finset.mem_range] using hnd
  have : IsEmpty (X.nonDegenerate n) := by
    rw [X.nonDegenerate_eq_empty_of_hasDimensionLT d n hdn]
    infer_instance
  simp only [Function.mem_support, Nat.card_of_isEmpty, Nat.cast_zero, mul_zero,
    ne_eq, not_true_eq_false] at hn

theorem homologyEulerChar_eq_of_coefficients [X.Finite] (K : Type u) [Field K] :
    (X.chainComplex (ModuleCat.of k k)).homologyEulerChar =
      (X.chainComplex (ModuleCat.of K K)).homologyEulerChar := by
  rw [homologyEulerChar_eq_finsum_card_nonDegenerate,
    homologyEulerChar_eq_finsum_card_nonDegenerate]

end DifferentialGeometry.SSet
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialSet/EulerCharacteristic.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Algebra/QuasiIsoMiddle.lean ======
section


set_option autoImplicit false
open CategoryTheory ComposableArrows Abelian
open _root_.HomologicalComplex _root_.HomologicalComplex.HomologySequence
noncomputable section
namespace DifferentialGeometry.HomologicalComplex
variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}
  {S₁ S₂ : ShortComplex (_root_.HomologicalComplex C c)}
  (φ : S₁ ⟶ S₂) (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)

include hS₁ hS₂

theorem mono_homologyMap_middle (i : ι)
    (h₁ : Mono (homologyMap φ.τ₁ i)) (h₃ : Mono (homologyMap φ.τ₃ i))
    (hprev : ∀ j, c.Rel j i → Epi (homologyMap φ.τ₃ j)) :
    Mono (homologyMap φ.τ₂ i) := by
  by_cases hi : ∃ j, c.Rel j i
  · obtain ⟨j, hji⟩ := hi
    apply mono_of_epi_of_mono_of_mono
      ((δ₀Functor ⋙ δ₀Functor).map (mapComposableArrows₅ φ hS₁ hS₂ j i hji))
    · exact (composableArrows₅_exact hS₁ j i hji).δ₀.δ₀
    · exact (composableArrows₅_exact hS₂ j i hji).δ₀.δ₀
    · exact hprev j hji
    · exact h₁
    · exact h₃
  · apply mono_of_mono_of_mono_of_mono (mapComposableArrows₂ φ i)
      (composableArrows₂_exact hS₁ i) _ h₁ h₃
    have := hS₂.mono_f
    apply mono_homologyMap_of_mono_of_not_rel
    simpa using hi

theorem epi_homologyMap_middle (i : ι)
    (h₁ : Epi (homologyMap φ.τ₁ i)) (h₃ : Epi (homologyMap φ.τ₃ i))
    (hnext : ∀ j, c.Rel i j → Mono (homologyMap φ.τ₁ j)) :
    Epi (homologyMap φ.τ₂ i) := by
  by_cases hi : ∃ j, c.Rel i j
  · obtain ⟨j, hij⟩ := hi
    apply epi_of_epi_of_epi_of_mono
      ((δlastFunctor ⋙ δlastFunctor).map (mapComposableArrows₅ φ hS₁ hS₂ i j hij))
    · exact (composableArrows₅_exact hS₁ i j hij).δlast.δlast
    · exact (composableArrows₅_exact hS₂ i j hij).δlast.δlast
    · exact h₁
    · exact h₃
    · exact hnext j hij
  · apply epi_of_epi_of_epi_of_epi (mapComposableArrows₂ φ i)
      (composableArrows₂_exact hS₂ i) _ h₁ h₃
    have := hS₁.epi_g
    apply epi_homologyMap_of_epi_of_not_rel
    simpa using hi

theorem isIso_homologyMap_middle (i : ι)
    (h₁ : IsIso (homologyMap φ.τ₁ i)) (h₃ : IsIso (homologyMap φ.τ₃ i))
    (hprev : ∀ j, c.Rel j i → Epi (homologyMap φ.τ₃ j))
    (hnext : ∀ j, c.Rel i j → Mono (homologyMap φ.τ₁ j)) :
    IsIso (homologyMap φ.τ₂ i) := by
  have := mono_homologyMap_middle φ hS₁ hS₂ i inferInstance inferInstance hprev
  have := epi_homologyMap_middle φ hS₁ hS₂ i inferInstance inferInstance hnext
  exact isIso_of_mono_of_epi _

theorem quasiIso_middle (h₁ : QuasiIso φ.τ₁) (h₃ : QuasiIso φ.τ₃) : QuasiIso φ.τ₂ := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply isIso_homologyMap_middle φ hS₁ hS₂ i
  all_goals infer_instance

end DifferentialGeometry.HomologicalComplex
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Algebra/QuasiIsoMiddle.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialSet/RealizationHomology.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial

universe u

namespace DifferentialGeometry.SSet

variable {k : Type u} [Ring k]

def realizationChainMap (X : _root_.SSet.{u}) (R : ModuleCat.{u} k) :
    X.chainComplex R ⟶
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} k)).obj R).obj
        (_root_.SSet.toTop.obj X) :=
  _root_.SSet.chainComplexMap (sSetTopAdj.unit.app X) R


theorem realizationChainMap_naturality {X Y : _root_.SSet.{u}} (f : X ⟶ Y)
    (R : ModuleCat.{u} k) :
    _root_.SSet.chainComplexMap f R ≫ realizationChainMap Y R =
      realizationChainMap X R ≫
        ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map
          (_root_.SSet.toTop.map f) := by
  have h : f ≫ sSetTopAdj.unit.app Y = sSetTopAdj.unit.app X ≫
      TopCat.toSSet.map (_root_.SSet.toTop.map f) := sSetTopAdj.unit.naturality f
  change (((_root_.SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).map f) ≫
    (((_root_.SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).map
      (sSetTopAdj.unit.app Y)) = _
  rw [← Functor.map_comp, h]
  exact Functor.map_comp _ _ _

theorem ι_realizationChainMap_f (X : _root_.SSet.{u}) (R : ModuleCat.{u} k)
    {n : ℕ} (x : X _⦋n⦌) :
    X.ιChainComplex x ≫ (realizationChainMap X R).f n =
      (TopCat.toSSet.obj (_root_.SSet.toTop.obj X)).ιChainComplex
        ((sSetTopAdj.unit.app X).app _ x) :=
  _root_.SSet.ι_chainComplexMap_f _ _ _ R x


theorem homologyMap_homology₀ε {X Y : _root_.SSet.{u}} (f : X ⟶ Y) (R : ModuleCat.{u} k) :
    _root_.SSet.homologyMap f R 0 ≫ Y.homology₀ε R = X.homology₀ε R := by
  apply (cancel_epi ((X.chainComplex R).homologyπ 0)).mp
  apply (cancel_epi ((X.chainComplex R).cycles₀Iso.inv)).mp
  apply X.chainComplex_hom_ext
  intro x
  have hX : X.ιChainComplex x ≫ (X.chainComplex R).cycles₀Iso.inv =
      (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) := by
    apply (cancel_mono ((X.chainComplex R).iCycles 0)).mp
    simp
  rw [← Category.assoc, hX]
  simp only [_root_.SSet.homologyMap, HomologicalComplex.homologyπ_naturality_assoc]
  rw [← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap]
  simp only [_root_.SSet.ι_chainComplexMap_f,
    _root_.SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε]
  rw [← Category.assoc, hX]
  simp


theorem isConnected_stdSimplex (n : ℕ) : (Δ[n] : _root_.SSet.{u}).IsConnected := by
  let ed := _root_.SSet.Augmented.StandardSimplex.extraDegeneracy.{u} ⦋n⦌
  let v : (Δ[n] : _root_.SSet.{u}) _⦋0⦌ := ed.s' (default : terminal (Type u))
  have hv (x : (Δ[n] : _root_.SSet.{u}) _⦋0⦌) : _root_.SSet.π₀.mk v = _root_.SSet.π₀.mk x := by
    have h := _root_.SSet.π₀.sound (_root_.SSet.Edge.mk' (ed.s 0 x))
    have h0 : (Δ[n] : _root_.SSet.{u}).δ 0 (ed.s 0 x) = x :=
      ConcreteCategory.congr_hom (ed.s_comp_δ₀ 0) x
    have h1 : (Δ[n] : _root_.SSet.{u}).δ 1 (ed.s 0 x) = v := by
      have h := ConcreteCategory.congr_hom ed.s₀_comp_δ₁ x
      have ha : @Eq (terminal (Type u))
          ((_root_.SSet.Augmented.stdSimplex.obj ⦋n⦌).hom.app (Opposite.op ⦋0⦌) x) default :=
        Subsingleton.elim _ _
      exact h.trans (congrArg (fun p : terminal (Type u) => ed.s' p) ha)
    change _root_.SSet.π₀.mk ((Δ[n] : _root_.SSet.{u}).δ 1 (ed.s 0 x)) =
      _root_.SSet.π₀.mk ((Δ[n] : _root_.SSet.{u}).δ 0 (ed.s 0 x)) at h
    rwa [h0, h1] at h
  refine { allEq := ?_, nonempty := ⟨v⟩ }
  intro x y
  obtain ⟨x, rfl⟩ := _root_.SSet.π₀.mk_surjective x
  obtain ⟨y, rfl⟩ := _root_.SSet.π₀.mk_surjective y
  exact (hv x).symm.trans (hv y)

theorem isZero_homology_stdSimplex (n m : ℕ) (hm : m ≠ 0) (R : ModuleCat.{u} k) :
    IsZero ((Δ[n] : _root_.SSet.{u}).homology (C := ModuleCat.{u} k) R m) := by
  let e : HomotopyEquiv ((Δ[n] : _root_.SSet.{u}).chainComplex R)
      ((ChainComplex.single₀ (ModuleCat.{u} k)).obj (∐ fun (_ : terminal (Type u)) => R)) :=
    ((_root_.SSet.Augmented.StandardSimplex.extraDegeneracy ⦋n⦌).map (sigmaConst.obj R)).homotopyEquiv
  have hz : IsZero (((ChainComplex.single₀ (ModuleCat.{u} k)).obj
      (∐ fun (_ : terminal (Type u)) => R)).X m) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 _ m hm
  exact (HomologicalComplex.ExactAt.of_isZero hz).isZero_homology.of_iso (e.toHomologyIso m)

private theorem isZero_homology_toSSet_of_contractible (X : TopCat.{u}) [ContractibleSpace X]
    (R : ModuleCat.{u} k) (n : ℕ) (hn : n ≠ 0) :
    IsZero ((TopCat.toSSet.obj X).homology (C := ModuleCat.{u} k) R n) := by
  let Y : TopCat.{u} := TopCat.of PUnit.{u + 1}
  obtain ⟨e⟩ := ContractibleSpace.hequiv X Y
  let F := (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} k)).obj R
  let ec : HomotopyEquiv (F.obj X) (F.obj Y) :=
    { hom := F.map (TopCat.ofHom e.toFun)
      inv := F.map (TopCat.ofHom e.invFun)
      homotopyHomInvId := by
        have H : TopCat.Homotopy
            (TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun) (𝟙 X) := e.left_inv.some
        have h : Homotopy (F.map (TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun))
            (F.map (𝟙 X)) := H.singularChainComplexFunctorObjMap R
        rwa [F.map_comp, F.map_id] at h
      homotopyInvHomId := by
        have H : TopCat.Homotopy
            (TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun) (𝟙 Y) := e.right_inv.some
        have h : Homotopy (F.map (TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun))
            (F.map (𝟙 Y)) := H.singularChainComplexFunctorObjMap R
        rwa [F.map_comp, F.map_id] at h }
  exact (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{u} k) n R Y hn).of_iso (ec.toHomologyIso n)

theorem contractibleSpace_realization_stdSimplex (n : ℕ) :
    ContractibleSpace (_root_.SSet.toTop.obj (Δ[n] : _root_.SSet.{u})) := by
  exact (SimplexCategory.toTopHomeo ⦋n⦌).contractibleSpace

theorem quasiIso_realizationChainMap_stdSimplex (n : ℕ) (R : ModuleCat.{u} k) :
    QuasiIso (realizationChainMap (Δ[n] : _root_.SSet.{u}) R) := by
  have : (Δ[n] : _root_.SSet.{u}).IsConnected := isConnected_stdSimplex n
  have : ContractibleSpace (_root_.SSet.toTop.obj (Δ[n] : _root_.SSet.{u})) :=
    contractibleSpace_realization_stdSimplex n
  have : (TopCat.toSSet.obj (_root_.SSet.toTop.obj (Δ[n] : _root_.SSet.{u}))).IsConnected :=
    inferInstance
  rw [quasiIso_iff]
  intro m
  rw [quasiIsoAt_iff_isIso_homologyMap]
  by_cases hm : m = 0
  · subst m
    have : IsIso ((TopCat.toSSet.obj
        (_root_.SSet.toTop.obj (Δ[n] : _root_.SSet.{u}))).homology₀ε
          (C := ModuleCat.{u} k) R) := inferInstance
    have h := homologyMap_homology₀ε (X := Δ[n])
      (Y := TopCat.toSSet.obj (_root_.SSet.toTop.obj (Δ[n] : _root_.SSet.{u})))
      (sSetTopAdj.unit.app (Δ[n] : _root_.SSet.{u})) R
    have : IsIso (_root_.SSet.homologyMap (sSetTopAdj.unit.app (Δ[n] : _root_.SSet.{u})) R 0 ≫
        (TopCat.toSSet.obj (_root_.SSet.toTop.obj (Δ[n] : _root_.SSet.{u}))).homology₀ε R) := by
      rw [h]
      infer_instance
    exact IsIso.of_isIso_comp_right
      (_root_.SSet.homologyMap (sSetTopAdj.unit.app (Δ[n] : _root_.SSet.{u})) R 0)
      ((TopCat.toSSet.obj (_root_.SSet.toTop.obj (Δ[n] : _root_.SSet.{u}))).homology₀ε
        (C := ModuleCat.{u} k) R)
  · exact (isZero_homology_stdSimplex n m hm R).isIso
      (isZero_homology_toSSet_of_contractible _ R m hm) _

end DifferentialGeometry.SSet
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialSet/RealizationHomology.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialSet/RelativeRealization.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Topology

universe u

namespace DifferentialGeometry.SSet

variable {A B X Y : _root_.SSet.{u}}


def realizationToRange (f : A ⟶ X) :
    _root_.SSet.toTop.obj A ⟶ TopCat.of (Set.range (_root_.SSet.toTop.map f)) :=
  TopCat.ofHom ⟨fun a ↦ ⟨(_root_.SSet.toTop.map f) a, ⟨a, rfl⟩⟩,
    (_root_.SSet.toTop.map f).hom.continuous.subtype_mk _⟩


@[reassoc (attr := simp)]
theorem realizationToRange_inclusion (f : A ⟶ X) :
    realizationToRange f ≫
      TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
        C(Set.range (_root_.SSet.toTop.map f), _root_.SSet.toTop.obj X)) =
      _root_.SSet.toTop.map f := rfl


theorem isIso_realizationToRange (f : A ⟶ X) (hf : IsEmbedding (_root_.SSet.toTop.map f)) :
    IsIso (realizationToRange f) := by
  let e : _root_.SSet.toTop.obj A ≅ TopCat.of (Set.range (_root_.SSet.toTop.map f)) :=
    TopCat.isoOfHomeo hf.toHomeomorph
  change IsIso e.hom
  infer_instance

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)

theorem relativeRealizationSquare (f : A ⟶ X) :
    _root_.SSet.chainComplexMap f R ≫ realizationChainMap X R =
      (realizationChainMap A R ≫
        ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map (realizationToRange f)) ≫
      DifferentialGeometry.Homology.relativeInclusion (_root_.SSet.toTop.obj X)
        (Set.range (_root_.SSet.toTop.map f)) R := by
  rw [realizationChainMap_naturality]
  unfold DifferentialGeometry.Homology.relativeInclusion
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp, realizationToRange_inclusion]

def relativeRealizationChainMap (f : A ⟶ X) :
    cokernel (_root_.SSet.chainComplexMap f R) ⟶
      DifferentialGeometry.Homology.relativeChainComplex (_root_.SSet.toTop.obj X)
        (Set.range (_root_.SSet.toTop.map f)) R :=
  cokernel.map (_root_.SSet.chainComplexMap f R)
    (DifferentialGeometry.Homology.relativeInclusion (_root_.SSet.toTop.obj X)
      (Set.range (_root_.SSet.toTop.map f)) R)
    (realizationChainMap A R ≫
      ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map (realizationToRange f))
    (realizationChainMap X R) (relativeRealizationSquare R f)

@[reassoc (attr := simp)]
theorem relativeRealizationProjection (f : A ⟶ X) :
    cokernel.π (_root_.SSet.chainComplexMap f R) ≫ relativeRealizationChainMap R f =
      realizationChainMap X R ≫ DifferentialGeometry.Homology.relativeProjection (_root_.SSet.toTop.obj X)
        (Set.range (_root_.SSet.toTop.map f)) R :=
  cokernel.π_desc _ _ _

theorem quasiIso_relativeRealizationChainMap (f : A ⟶ X) [Mono f]
    (hf : IsEmbedding (_root_.SSet.toTop.map f))
    (hA : QuasiIso (realizationChainMap A R)) (hX : QuasiIso (realizationChainMap X R)) :
    QuasiIso (relativeRealizationChainMap R f) := by
  have : Mono (_root_.SSet.chainComplexMap f R) := by
    unfold _root_.SSet.chainComplexMap
    infer_instance
  have : IsIso (realizationToRange f) := isIso_realizationToRange f hf
  have : QuasiIso (realizationChainMap A R) := hA
  unfold relativeRealizationChainMap
  exact DifferentialGeometry.HomologicalComplex.quasiIso_cokernel_map _ _ _ _ _
    (quasiIso_comp (realizationChainMap A R)
      (((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map (realizationToRange f))) hX

def relativeRealizationShortComplexMap (f : A ⟶ X) :
    DifferentialGeometry.HomologicalComplex.cokernelSequence (_root_.SSet.chainComplexMap f R) ⟶
      DifferentialGeometry.Homology.relativeShortComplex (_root_.SSet.toTop.obj X)
        (Set.range (_root_.SSet.toTop.map f)) R where
  τ₁ := realizationChainMap A R ≫
    ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map (realizationToRange f)
  τ₂ := realizationChainMap X R
  τ₃ := relativeRealizationChainMap R f
  comm₁₂ := (relativeRealizationSquare R f).symm
  comm₂₃ := (relativeRealizationProjection R f).symm

variable {f : A ⟶ X} {g : B ⟶ Y} {a : A ⟶ B} {b : X ⟶ Y}
  (w : f ≫ b = a ≫ g)

include w


theorem simplicialChainSquare :
    _root_.SSet.chainComplexMap f R ≫ _root_.SSet.chainComplexMap b R =
      _root_.SSet.chainComplexMap a R ≫ _root_.SSet.chainComplexMap g R := by
  change (((_root_.SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).map f) ≫
      (((_root_.SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).map b) =
    (((_root_.SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).map a) ≫
      (((_root_.SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).map g)
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, w]


def relativeSimplicialChainMap :
    cokernel (_root_.SSet.chainComplexMap f R) ⟶ cokernel (_root_.SSet.chainComplexMap g R) :=
  cokernel.map _ _ (_root_.SSet.chainComplexMap a R) (_root_.SSet.chainComplexMap b R)
    (simplicialChainSquare R w)


@[reassoc (attr := simp)]
theorem relativeSimplicialProjection :
    cokernel.π (_root_.SSet.chainComplexMap f R) ≫ relativeSimplicialChainMap R w =
      _root_.SSet.chainComplexMap b R ≫ cokernel.π (_root_.SSet.chainComplexMap g R) :=
  cokernel.π_desc _ _ _


theorem realizationRange_mapsTo :
    Set.MapsTo (_root_.SSet.toTop.map b) (Set.range (_root_.SSet.toTop.map f))
      (Set.range (_root_.SSet.toTop.map g)) := by
  rintro x ⟨z, rfl⟩
  have hw := congrArg (fun v ↦ _root_.SSet.toTop.map v) w
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hw
  exact ⟨(_root_.SSet.toTop.map a) z, (ConcreteCategory.congr_hom hw z).symm⟩

theorem relativeRealizationChainMap_naturality :
    relativeSimplicialChainMap R w ≫ relativeRealizationChainMap R g =
      relativeRealizationChainMap R f ≫
        DifferentialGeometry.Homology.relativeChainMap R (_root_.SSet.toTop.map b)
          (realizationRange_mapsTo w) := by
  apply (cancel_epi (cokernel.π (_root_.SSet.chainComplexMap f R))).mp
  simp only [relativeSimplicialProjection_assoc, relativeRealizationProjection,
    relativeRealizationProjection_assoc,
    DifferentialGeometry.Homology.relativeProjection_chainMap]
  exact congrArg (fun v ↦ v ≫ DifferentialGeometry.Homology.relativeProjection (_root_.SSet.toTop.obj Y)
      (Set.range (_root_.SSet.toTop.map g)) R) (realizationChainMap_naturality b R)

end DifferentialGeometry.SSet
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialSet/RelativeRealization.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/Attachment.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology

universe u

open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex.Attachment

variable {I : Type u} [Fintype I] [Nonempty I]


def boundaryι : TopCat.of (boundary I) ⟶ TopCat.of (coordinateSet ℝ I) :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

omit [Nonempty I] in
theorem isClosedEmbedding_boundaryι : IsClosedEmbedding (boundaryι (I := I)) :=
  isClosed_boundary.isClosedEmbedding_subtypeVal

variable {X P : TopCat.{u}} {g : TopCat.of (boundary I) ⟶ X}
  {r : TopCat.of (coordinateSet ℝ I) ⟶ P} {b : X ⟶ P}
  (h : IsPushout boundaryι g r b)


def puncturedNeighborhood : Set P := {p | p ≠ r coordinateBarycenter}

include h


theorem inl_eq_barycenter_iff (d : coordinateSet ℝ I) :
    r d = r coordinateBarycenter ↔ d = coordinateBarycenter := by
  constructor
  · intro hd
    rcases (DifferentialGeometry.TopCat.Pushout.inl_eq_inl_iff h Subtype.val_injective
      d coordinateBarycenter).mp hd with hd | ⟨_, a, _, _, ha⟩
    · exact hd
    · exact (boundary_ne_barycenter a.property ha.symm).elim
  · rintro rfl
    rfl


theorem inr_ne_barycenter (x : X) : b x ≠ r coordinateBarycenter := by
  intro hx
  obtain ⟨a, ha, _⟩ := (DifferentialGeometry.TopCat.Pushout.inl_eq_inr_iff h Subtype.val_injective
    coordinateBarycenter x).mp hx.symm
  exact boundary_ne_barycenter a.property ha


theorem preimage_inl_puncturedNeighborhood :
    r ⁻¹' puncturedNeighborhood (r := r) = punctured I := by
  ext d
  exact not_congr (inl_eq_barycenter_iff h d)


theorem preimage_inr_puncturedNeighborhood :
    b ⁻¹' puncturedNeighborhood (r := r) = Set.univ :=
  Set.eq_univ_of_forall (inr_ne_barycenter h)


theorem isOpen_puncturedNeighborhood : IsOpen (puncturedNeighborhood (r := r)) := by
  rw [DifferentialGeometry.TopCat.Pushout.isOpen_iff_preimages h,
    preimage_inl_puncturedNeighborhood h, preimage_inr_puncturedNeighborhood h]
  exact ⟨isOpen_punctured, isOpen_univ⟩


def cellToNeighborhood : C(punctured I, puncturedNeighborhood (r := r)) :=
  ⟨fun d ↦ ⟨r d.val, fun hd ↦ d.property ((inl_eq_barycenter_iff h d.val).mp hd)⟩,
    (r.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩


def oldToNeighborhood : C(X, puncturedNeighborhood (r := r)) :=
  ⟨fun x ↦ ⟨b x, inr_ne_barycenter h x⟩, b.hom.continuous.subtype_mk _⟩

theorem isClosedEmbedding_oldToNeighborhood : IsClosedEmbedding (oldToNeighborhood h) := by
  have hb := DifferentialGeometry.TopCat.Pushout.isClosedEmbedding_inr h isClosedEmbedding_boundaryι
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap (oldToNeighborhood h).continuous
    (fun x y hxy ↦ hb.injective (congrArg Subtype.val hxy))
    (hb.isClosedMap.subtype_mk (inr_ne_barycenter h))

theorem range_oldToNeighborhood :
    Set.range (oldToNeighborhood h) =
      {p : puncturedNeighborhood (r := r) | p.val ∈ Set.range b} := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩


def neighborhoodQuotient : C(punctured I ⊕ X, puncturedNeighborhood (r := r)) :=
  ⟨Sum.elim (cellToNeighborhood h) (oldToNeighborhood h),
    (cellToNeighborhood h).continuous.sumElim (oldToNeighborhood h).continuous⟩


theorem cellToNeighborhood_boundary (a : boundary I) :
    cellToNeighborhood h (boundaryInclusion a) = oldToNeighborhood h (g a) := by
  apply Subtype.ext
  change r a.val = b (g a)
  exact ConcreteCategory.congr_hom h.w a


theorem isQuotientMap_neighborhoodQuotient : IsQuotientMap (neighborhoodQuotient h) := by
  refine ⟨?_, ?_⟩
  · apply IsCoinducing.of_isOpen_preimage_iff_isOpen
    intro s
    constructor
    · intro hs
      have hparts := isOpen_sum_iff.mp hs
      apply (isOpen_puncturedNeighborhood h).isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mpr
      apply (DifferentialGeometry.TopCat.Pushout.isOpen_iff_preimages h _).mpr
      constructor
      · have heq : r ⁻¹' (Subtype.val '' s) =
            Subtype.val '' ((cellToNeighborhood h) ⁻¹' s) := by
          ext d
          constructor
          · rintro ⟨p, hp, hpd⟩
            have hd : d ∈ punctured I := by
              intro he
              exact p.property (hpd.trans (congrArg r he))
            refine ⟨⟨d, hd⟩, ?_, rfl⟩
            have he : cellToNeighborhood h ⟨d, hd⟩ = p := Subtype.ext hpd.symm
            exact show cellToNeighborhood h ⟨d, hd⟩ ∈ s from he.symm ▸ hp
          · rintro ⟨d, hd, rfl⟩
            exact ⟨cellToNeighborhood h d, hd, rfl⟩
        rw [heq]
        exact isOpen_punctured.isOpenMap_subtype_val _ hparts.1
      · have heq : b ⁻¹' (Subtype.val '' s) = (oldToNeighborhood h) ⁻¹' s := by
          ext x
          constructor
          · rintro ⟨p, hp, hpx⟩
            have he : oldToNeighborhood h x = p := Subtype.ext hpx.symm
            exact show oldToNeighborhood h x ∈ s from he.symm ▸ hp
          · intro hx
            exact ⟨oldToNeighborhood h x, hx, rfl⟩
        rw [heq]
        exact hparts.2
    · exact fun hs ↦ hs.preimage (neighborhoodQuotient h).continuous
  · intro p
    rcases DifferentialGeometry.TopCat.Pushout.jointly_surjective h p.val with ⟨d, hd⟩ | ⟨x, hx⟩
    · have hdc : d ∈ punctured I := by
        intro he
        exact p.property (hd.symm.trans (congrArg r he))
      exact ⟨Sum.inl ⟨d, hdc⟩, Subtype.ext hd⟩
    · exact ⟨Sum.inr x, Subtype.ext hx⟩

private def retractionOnSum : C(punctured I ⊕ X, X) :=
  ⟨Sum.elim (fun d ↦ g (radialRetraction d)) id,
    (g.hom.continuous.comp radialRetraction.continuous).sumElim continuous_id⟩

omit h in
private theorem retractionOnSum_boundary (a : boundary I) :
    retractionOnSum (g := g) (Sum.inl (boundaryInclusion a)) = g a := by
  change g (radialRetraction (boundaryInclusion a)) = g a
  rw [radialRetraction_boundary]

private theorem retractionOnSum_fiber (z z' : punctured I ⊕ X)
    (hz : neighborhoodQuotient h z = neighborhoodQuotient h z') :
    retractionOnSum (g := g) z = retractionOnSum (g := g) z' := by
  have he := congrArg Subtype.val hz
  rcases z with d | x <;> rcases z' with e | y
  · rcases (DifferentialGeometry.TopCat.Pushout.inl_eq_inl_iff h Subtype.val_injective d.val e.val).mp he
      with hde | ⟨a, a', haa', ha, ha'⟩
    · exact congrArg (fun d ↦ retractionOnSum (g := g) (Sum.inl d)) (Subtype.ext hde)
    · have hd : d = boundaryInclusion a := Subtype.ext ha
      have he : e = boundaryInclusion a' := Subtype.ext ha'
      rw [hd, he, retractionOnSum_boundary, retractionOnSum_boundary]
      exact haa'
  · obtain ⟨a, ha, hax⟩ :=
      (DifferentialGeometry.TopCat.Pushout.inl_eq_inr_iff h Subtype.val_injective d.val y).mp he
    have hd : d = boundaryInclusion a := Subtype.ext ha.symm
    rw [hd, retractionOnSum_boundary]
    exact hax
  · obtain ⟨a, ha, hax⟩ :=
      (DifferentialGeometry.TopCat.Pushout.inl_eq_inr_iff h Subtype.val_injective e.val x).mp he.symm
    have he : e = boundaryInclusion a := Subtype.ext ha.symm
    rw [he, retractionOnSum_boundary]
    exact hax.symm
  · exact DifferentialGeometry.TopCat.Pushout.injective_inr h Subtype.val_injective he

private def neighborhoodRetractionPoint (p : puncturedNeighborhood (r := r)) : X :=
  retractionOnSum (g := g)
    (Function.surjInv (isQuotientMap_neighborhoodQuotient h).surjective p)

private theorem neighborhoodRetractionPoint_quotient (z : punctured I ⊕ X) :
    neighborhoodRetractionPoint h (neighborhoodQuotient h z) = retractionOnSum (g := g) z :=
  retractionOnSum_fiber h _ _ (Function.surjInv_eq _ _)

def neighborhoodRetraction : C(puncturedNeighborhood (r := r), X) :=
  ⟨neighborhoodRetractionPoint h, by
    apply (isQuotientMap_neighborhoodQuotient h).continuous_iff.mpr
    have he : neighborhoodRetractionPoint h ∘ neighborhoodQuotient h =
        retractionOnSum (g := g) := funext (neighborhoodRetractionPoint_quotient h)
    rw [he]
    exact (retractionOnSum (g := g)).continuous⟩

theorem neighborhoodRetraction_cell (d : punctured I) :
    neighborhoodRetraction h (cellToNeighborhood h d) = g (radialRetraction d) :=
  neighborhoodRetractionPoint_quotient h (Sum.inl d)


@[simp]
theorem neighborhoodRetraction_old (x : X) :
    neighborhoodRetraction h (oldToNeighborhood h x) = x :=
  neighborhoodRetractionPoint_quotient h (Sum.inr x)

private def deformationOnSum :
    C(unitInterval × (punctured I ⊕ X), puncturedNeighborhood (r := r)) :=
  ⟨fun tz ↦ Sum.elim
    (fun d ↦ cellToNeighborhood h (radialDeformation (tz.1, d)))
    (oldToNeighborhood h) tz.2, by
    have hc := ((cellToNeighborhood h).continuous.comp
      (radialDeformation (I := I)).continuous).sumElim ((oldToNeighborhood h).continuous.comp
        (continuous_snd : Continuous (Prod.snd : unitInterval × X → X)))
    convert hc.comp (Homeomorph.prodSumDistrib
      (X := unitInterval) (Y := punctured I) (Z := X)).continuous using 1
    funext tz
    rcases tz with ⟨t, d | x⟩ <;> rfl⟩

private theorem deformationOnSum_boundary (t : unitInterval) (a : boundary I) :
    deformationOnSum h (t, Sum.inl (boundaryInclusion a)) = oldToNeighborhood h (g a) := by
  change cellToNeighborhood h (radialDeformation (t, boundaryInclusion a)) = _
  have ha : radialDeformation (t, boundaryInclusion a) = boundaryInclusion a :=
    (radialDeformation (I := I)).prop' t (boundaryInclusion a) a.property
  rw [ha]
  exact cellToNeighborhood_boundary h a

private theorem deformationOnSum_fiber (t : unitInterval) (z z' : punctured I ⊕ X)
    (hz : neighborhoodQuotient h z = neighborhoodQuotient h z') :
    deformationOnSum h (t, z) = deformationOnSum h (t, z') := by
  have he := congrArg Subtype.val hz
  rcases z with d | x <;> rcases z' with e | y
  · rcases (DifferentialGeometry.TopCat.Pushout.inl_eq_inl_iff h Subtype.val_injective d.val e.val).mp he
      with hde | ⟨a, a', haa', ha, ha'⟩
    · exact congrArg (fun d ↦ deformationOnSum h (t, Sum.inl d)) (Subtype.ext hde)
    · have hd : d = boundaryInclusion a := Subtype.ext ha
      have he : e = boundaryInclusion a' := Subtype.ext ha'
      rw [hd, he, deformationOnSum_boundary, deformationOnSum_boundary, haa']
  · obtain ⟨a, ha, hax⟩ :=
      (DifferentialGeometry.TopCat.Pushout.inl_eq_inr_iff h Subtype.val_injective d.val y).mp he
    have hd : d = boundaryInclusion a := Subtype.ext ha.symm
    rw [hd, deformationOnSum_boundary, hax]
    rfl
  · obtain ⟨a, ha, hax⟩ :=
      (DifferentialGeometry.TopCat.Pushout.inl_eq_inr_iff h Subtype.val_injective e.val x).mp he.symm
    have he : e = boundaryInclusion a := Subtype.ext ha.symm
    rw [he, deformationOnSum_boundary, hax]
    rfl
  · exact hz

private def neighborhoodDeformationPoint
    (tp : unitInterval × puncturedNeighborhood (r := r)) : puncturedNeighborhood (r := r) :=
  deformationOnSum h (tp.1,
    Function.surjInv (isQuotientMap_neighborhoodQuotient h).surjective tp.2)

private theorem neighborhoodDeformationPoint_quotient (t : unitInterval) (z : punctured I ⊕ X) :
    neighborhoodDeformationPoint h (t, neighborhoodQuotient h z) = deformationOnSum h (t, z) :=
  deformationOnSum_fiber h t _ _ (Function.surjInv_eq _ _)

def neighborhoodDeformation : ContinuousMap.HomotopyRel
    (ContinuousMap.id (puncturedNeighborhood (r := r)))
    ((oldToNeighborhood h).comp (neighborhoodRetraction h)) (Set.range (oldToNeighborhood h)) where
  toFun := neighborhoodDeformationPoint h
  continuous_toFun := by
    apply (isQuotientMap_neighborhoodQuotient h).continuous_lift_prod_right
    have he : (fun tz : unitInterval × (punctured I ⊕ X) ↦
        neighborhoodDeformationPoint h (tz.1, neighborhoodQuotient h tz.2)) =
          deformationOnSum h :=
      funext (fun tz ↦ neighborhoodDeformationPoint_quotient h tz.1 tz.2)
    rw [he]
    exact (deformationOnSum h).continuous
  map_zero_left p := by
    obtain ⟨z, rfl⟩ := (isQuotientMap_neighborhoodQuotient h).surjective p
    rw [neighborhoodDeformationPoint_quotient]
    rcases z with d | x
    · exact congrArg (cellToNeighborhood h) ((radialDeformation (I := I)).map_zero_left d)
    · rfl
  map_one_left p := by
    obtain ⟨z, rfl⟩ := (isQuotientMap_neighborhoodQuotient h).surjective p
    rw [neighborhoodDeformationPoint_quotient]
    rcases z with d | x
    · change cellToNeighborhood h (radialDeformation (1, d)) =
        oldToNeighborhood h (neighborhoodRetraction h (cellToNeighborhood h d))
      rw [neighborhoodRetraction_cell]
      exact (congrArg (cellToNeighborhood h) ((radialDeformation (I := I)).map_one_left d)).trans
        (cellToNeighborhood_boundary h (radialRetraction d))
    · change oldToNeighborhood h x =
        oldToNeighborhood h (neighborhoodRetraction h (oldToNeighborhood h x))
      rw [neighborhoodRetraction_old]
  prop' t := by
    rintro p ⟨x, rfl⟩
    exact neighborhoodDeformationPoint_quotient h t (Sum.inr x)

theorem neighborhoodDeformation_cell (t : unitInterval) (d : punctured I) :
    neighborhoodDeformation h (t, cellToNeighborhood h d) =
      cellToNeighborhood h (radialDeformation (t, d)) :=
  neighborhoodDeformationPoint_quotient h t (Sum.inl d)


@[simp]
theorem neighborhoodDeformation_old (t : unitInterval) (x : X) :
    neighborhoodDeformation h (t, oldToNeighborhood h x) = oldToNeighborhood h x :=
  neighborhoodDeformationPoint_quotient h t (Sum.inr x)

def neighborhoodHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (puncturedNeighborhood (r := r)) X where
  toFun := neighborhoodRetraction h
  invFun := oldToNeighborhood h
  left_inv := ⟨(neighborhoodDeformation h).toHomotopy.symm⟩
  right_inv := by
    have he : (neighborhoodRetraction h).comp (oldToNeighborhood h) = ContinuousMap.id X := by
      apply ContinuousMap.ext
      intro x
      exact neighborhoodRetraction_old h x
    rw [he]

end DifferentialGeometry.Simplex.Attachment
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/Attachment.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/AttachmentRelativeHomology.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology AlgebraicTopology

universe u

open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex.Attachment

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)

private def singularChainHomotopyEquiv {Y Z : TopCat.{u}}
    (e : ContinuousMap.HomotopyEquiv Y Z) :
    HomotopyEquiv
      (((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).obj Y)
      (((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).obj Z) := by
  let F := (singularChainComplexFunctor (ModuleCat.{u} k)).obj R
  refine {
    hom := F.map (TopCat.ofHom e.toFun)
    inv := F.map (TopCat.ofHom e.invFun)
    homotopyHomInvId := ?_
    homotopyInvHomId := ?_ }
  · have H : TopCat.Homotopy (TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun) (𝟙 Y) :=
      e.left_inv.some
    have hh := H.singularChainComplexFunctorObjMap R
    rwa [F.map_comp, F.map_id] at hh
  · have H : TopCat.Homotopy (TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun) (𝟙 Z) :=
      e.right_inv.some
    have hh := H.singularChainComplexFunctorObjMap R
    rwa [F.map_comp, F.map_id] at hh

private theorem quasiIso_relativeChainMap_openEmbedding {Y Z : TopCat.{u}}
    (j : Y ⟶ Z) (hj : IsOpenEmbedding j) (s : Set Y) (t : Set Z)
    (he : ∀ x, x ∈ s ↔ j x ∈ t) (ht : IsOpen t) (hcover : Set.range j ∪ t = Set.univ) :
    QuasiIso (DifferentialGeometry.Homology.relativeChainMap R j (fun x hx ↦ (he x).mp hx)) := by
  let e := hj.isEmbedding.toHomeomorph
  let q := DifferentialGeometry.Homology.relativeChainIso (X := Y) (Y := TopCat.of (Set.range j))
    (s := s) (t := {x : Set.range j | x.val ∈ t}) R e (fun x ↦ he x)
  let i : TopCat.of (Set.range j) ⟶ Z :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let q' := DifferentialGeometry.Homology.relativeChainMap R i
    (show Set.MapsTo i {x : Set.range j | x.val ∈ t} t from fun _ hx ↦ hx)
  have : QuasiIso q' := DifferentialGeometry.Homology.quasiIso_relativeChainMap_of_openCover
    Z (Set.range j) t R hj.isOpen_range ht hcover
  have heq : DifferentialGeometry.Homology.relativeChainMap R j (fun x hx ↦ (he x).mp hx) = q.hom ≫ q' := by
    exact DifferentialGeometry.Homology.relativeChainMap_comp R
      (TopCat.ofHom (⟨e, e.continuous⟩ : C(Y, Set.range j)))
      (fun x hx ↦ (he x).mp hx) i (fun _ hx ↦ hx)
  rw [heq]
  exact quasiIso_comp _ _

variable {I : Type u} [Fintype I] [Nonempty I]
  {X P : TopCat.{u}} {g : TopCat.of (boundary I) ⟶ X}
  {r : TopCat.of (coordinateSet ℝ I) ⟶ P} {b : X ⟶ P}
  (h : IsPushout boundaryι g r b)

include h

omit [Nonempty I] in
theorem mapsTo_boundary_range_inr : Set.MapsTo r (boundary I) (Set.range b) := by
  intro d hd
  exact ⟨g ⟨d, hd⟩, (ConcreteCategory.congr_hom h.w ⟨d, hd⟩).symm⟩


def cellRelativeChainMap :
    DifferentialGeometry.Homology.relativeChainComplex (TopCat.of (coordinateSet ℝ I)) (boundary I) R ⟶
      DifferentialGeometry.Homology.relativeChainComplex P (Set.range b) R :=
  DifferentialGeometry.Homology.relativeChainMap R r (mapsTo_boundary_range_inr h)


def openCellMap : TopCat.of (openCell I) ⟶ P :=
  TopCat.ofHom ⟨fun d ↦ r d.val, r.hom.continuous.comp continuous_subtype_val⟩

omit h [Nonempty I] in
private theorem range_boundaryι : Set.range (boundaryι (I := I)) = boundary I := by
  ext d
  constructor
  · rintro ⟨a, rfl⟩
    exact a.property
  · intro hd
    exact ⟨⟨d, hd⟩, rfl⟩

omit [Nonempty I] in
theorem isOpenEmbedding_openCellMap : IsOpenEmbedding (openCellMap (r := r)) := by
  let e : openCell I ≃ₜ {d : coordinateSet ℝ I // d ∉ Set.range (boundaryι (I := I))} :=
    Homeomorph.setCongr (t := {d : coordinateSet ℝ I | d ∉ Set.range (boundaryι (I := I))})
      (by rw [range_boundaryι, openCell_eq_compl_boundary]; rfl)
  exact (DifferentialGeometry.TopCat.Pushout.isOpenEmbedding_inlComplement h
    isClosedEmbedding_boundaryι).comp e.isOpenEmbedding

omit h in
theorem openCellMap_range_union_neighborhood :
    Set.range (openCellMap (r := r)) ∪ puncturedNeighborhood (r := r) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  by_cases hp : p = r coordinateBarycenter
  · exact Or.inl ⟨⟨coordinateBarycenter, barycenter_mem_openCell⟩, hp.symm⟩
  · exact Or.inr hp


theorem mapsTo_punctured_neighborhood :
    Set.MapsTo r (punctured I) (puncturedNeighborhood (r := r)) := by
  intro d hd he
  exact hd ((inl_eq_barycenter_iff h d).mp he)


def puncturedCellRelativeChainMap :
    DifferentialGeometry.Homology.relativeChainComplex (TopCat.of (coordinateSet ℝ I)) (punctured I) R ⟶
      DifferentialGeometry.Homology.relativeChainComplex P (puncturedNeighborhood (r := r)) R :=
  DifferentialGeometry.Homology.relativeChainMap R r (mapsTo_punctured_neighborhood h)


theorem quasiIso_puncturedCellRelativeChainMap :
    QuasiIso (puncturedCellRelativeChainMap R h) := by
  let j : TopCat.of (openCell I) ⟶ TopCat.of (coordinateSet ℝ I) :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hlocal : ∀ d : openCell I, d.val ∈ punctured I ↔
      openCellMap (r := r) d ∈ puncturedNeighborhood (r := r) :=
    fun d ↦ (not_congr (inl_eq_barycenter_iff h d.val)).symm
  have hq := quasiIso_relativeChainMap_openEmbedding R (openCellMap (r := r))
    (isOpenEmbedding_openCellMap h) {d : openCell I | d.val ∈ punctured I}
    (puncturedNeighborhood (r := r)) hlocal (isOpen_puncturedNeighborhood h)
    openCellMap_range_union_neighborhood
  have heq : openCellExcisionChainMap (I := I) R ≫ puncturedCellRelativeChainMap R h =
      DifferentialGeometry.Homology.relativeChainMap R (openCellMap (r := r))
        (fun d hd ↦ (hlocal d).mp hd) :=
    (DifferentialGeometry.Homology.relativeChainMap_comp R j (fun _ hx ↦ hx) r
      (mapsTo_punctured_neighborhood h)).symm
  have : QuasiIso (openCellExcisionChainMap (I := I) R) := quasiIso_openCellExcisionChainMap R
  have : QuasiIso (openCellExcisionChainMap (I := I) R ≫ puncturedCellRelativeChainMap R h) := by
    rw [heq]
    exact hq
  exact quasiIso_of_comp_left (openCellExcisionChainMap R) _


theorem mapsTo_range_inr_neighborhood :
    Set.MapsTo (𝟙 P) (Set.range b) (puncturedNeighborhood (r := r)) := by
  rintro p ⟨x, rfl⟩
  exact inr_ne_barycenter h x

def neighborhoodRelativeChainMap :
    DifferentialGeometry.Homology.relativeChainComplex P (Set.range b) R ⟶
      DifferentialGeometry.Homology.relativeChainComplex P (puncturedNeighborhood (r := r)) R :=
  DifferentialGeometry.Homology.relativeChainMap R (𝟙 P) (mapsTo_range_inr_neighborhood h)

theorem quasiIso_neighborhoodRelativeChainMap :
    QuasiIso (neighborhoodRelativeChainMap R h) := by
  let F := (singularChainComplexFunctor (ModuleCat.{u} k)).obj R
  let a := DifferentialGeometry.Homology.relativeSubspaceMap (𝟙 P) (mapsTo_range_inr_neighborhood h)
  let e : X ≃ₜ Set.range b :=
    (DifferentialGeometry.TopCat.Pushout.isClosedEmbedding_inr h
      isClosedEmbedding_boundaryι).isEmbedding.toHomeomorph
  let i : X ⟶ TopCat.of (Set.range b) := (TopCat.isoOfHomeo e).hom
  have hia : i ≫ a = TopCat.ofHom (oldToNeighborhood h) := by
    ext x
    rfl
  have : IsIso i := by dsimp [i]; infer_instance
  have : QuasiIso (F.map i ≫ F.map a) := by
    rw [← F.map_comp, hia]
    exact (singularChainHomotopyEquiv (Y := TopCat.of (puncturedNeighborhood (r := r)))
      (Z := X) R (neighborhoodHomotopyEquiv h)).quasiIso_inv
  have ha : QuasiIso (F.map a) := quasiIso_of_comp_left (F.map i) (F.map a)
  unfold neighborhoodRelativeChainMap DifferentialGeometry.Homology.relativeChainMap
  exact DifferentialGeometry.HomologicalComplex.quasiIso_cokernel_map _ _ _ _ _ ha (quasiIso_of_isIso _)


theorem cellRelativeChainMap_neighborhood :
    cellRelativeChainMap R h ≫ neighborhoodRelativeChainMap R h =
      boundaryToPuncturedChainMap R ≫ puncturedCellRelativeChainMap R h := by
  unfold cellRelativeChainMap neighborhoodRelativeChainMap boundaryToPuncturedChainMap
    puncturedCellRelativeChainMap
  erw [← DifferentialGeometry.Homology.relativeChainMap_comp, ← DifferentialGeometry.Homology.relativeChainMap_comp]
  exact DifferentialGeometry.Homology.relativeChainMap_congr R _ _ (by simp)

theorem quasiIso_cellRelativeChainMap : QuasiIso (cellRelativeChainMap R h) := by
  have : QuasiIso (neighborhoodRelativeChainMap R h) := quasiIso_neighborhoodRelativeChainMap R h
  have : QuasiIso (cellRelativeChainMap R h ≫ neighborhoodRelativeChainMap R h) := by
    rw [cellRelativeChainMap_neighborhood]
    have : QuasiIso (boundaryToPuncturedChainMap (I := I) R) :=
      quasiIso_boundaryToPuncturedChainMap R
    have : QuasiIso (puncturedCellRelativeChainMap R h) := quasiIso_puncturedCellRelativeChainMap R h
    infer_instance
  exact quasiIso_of_comp_right (cellRelativeChainMap R h) (neighborhoodRelativeChainMap R h)

omit [Nonempty I] in
@[reassoc (attr := simp)]
theorem relativeProjection_cellRelativeChainMap :
    DifferentialGeometry.Homology.relativeProjection (TopCat.of (coordinateSet ℝ I)) (boundary I) R ≫
        cellRelativeChainMap R h =
      ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map r ≫
        DifferentialGeometry.Homology.relativeProjection P (Set.range b) R :=
  DifferentialGeometry.Homology.relativeProjection_chainMap R r (mapsTo_boundary_range_inr h)

def cellRelativeHomologyIso (n : ℕ) :
    DifferentialGeometry.Homology.relativeHomology (TopCat.of (coordinateSet ℝ I)) (boundary I) R n ≅
      DifferentialGeometry.Homology.relativeHomology P (Set.range b) R n := by
  have : QuasiIso (cellRelativeChainMap R h) := quasiIso_cellRelativeChainMap R h
  exact isoOfQuasiIsoAt (cellRelativeChainMap R h) n


@[simp]
theorem cellRelativeHomologyIso_hom (n : ℕ) :
    (cellRelativeHomologyIso R h n).hom =
      _root_.HomologicalComplex.homologyMap (cellRelativeChainMap R h) n := rfl

end DifferentialGeometry.Simplex.Attachment
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/AttachmentRelativeHomology.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/ULift.lean ======
section


set_option autoImplicit false

noncomputable section

universe u v

open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

variable (I : Type v) [Fintype I]

def uliftHomeomorph : ULift.{u} (coordinateSet ℝ I) ≃ₜ coordinateSet ℝ (ULift.{u} I) where
  toFun p := ⟨fun i ↦ p.down.val i.down, ⟨fun i ↦ p.down.property.1 i.down, by
    exact (Equiv.ulift.sum_comp p.down.val).trans p.down.property.2⟩⟩
  invFun q := ULift.up ⟨fun i ↦ q.val (ULift.up i), ⟨fun i ↦ q.property.1 (ULift.up i), by
    exact (Equiv.ulift.symm.sum_comp q.val).trans q.property.2⟩⟩
  left_inv p := rfl
  right_inv q := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_apply i.down).comp (continuous_subtype_val.comp continuous_uliftDown)
  continuous_invFun := by
    apply continuous_uliftUp.comp
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_apply (ULift.up i)).comp continuous_subtype_val


@[simp]
theorem uliftHomeomorph_apply (p : ULift.{u} (coordinateSet ℝ I)) (i : ULift.{u} I) :
    (uliftHomeomorph I p).val i = p.down.val i.down := rfl


@[simp]
theorem uliftHomeomorph_symm_apply (q : coordinateSet ℝ (ULift.{u} I)) (i : I) :
    ((uliftHomeomorph I).symm q).down.val i = q.val (ULift.up i) := rfl


theorem uliftHomeomorph_mem_boundary (p : ULift.{u} (coordinateSet ℝ I)) :
    p.down ∈ boundary I ↔ uliftHomeomorph I p ∈ boundary (ULift.{u} I) := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨ULift.up i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i.down, hi⟩


def boundaryUliftHomeomorph :
    {p : ULift.{u} (coordinateSet ℝ I) // p.down ∈ boundary I} ≃ₜ boundary (ULift.{u} I) :=
  (uliftHomeomorph I).subtype (uliftHomeomorph_mem_boundary I)


@[simp]
theorem boundaryUliftHomeomorph_val
    (p : {p : ULift.{u} (coordinateSet ℝ I) // p.down ∈ boundary I}) :
    (boundaryUliftHomeomorph I p).val = uliftHomeomorph I p.val := rfl

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/ULift.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialSet/CellAttachment.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial Topology
open Convexity.StdSimplex (coordinateSet coordinateHomeomorph)

universe u

namespace DifferentialGeometry.SSet

private def simplexCoordinateULiftHomeomorph (n : ℕ) :
    SimplexCategory.toTop.{u}.obj ⦋n⦌ ≃ₜ ULift.{u} (coordinateSet ℝ (Fin (n + 1))) :=
  Homeomorph.ulift.trans ((coordinateHomeomorph ℝ _).trans Homeomorph.ulift.symm)

private def boundaryCoordinateULiftHomeomorph (n : ℕ) :
    simplexBoundarySet.{u} n ≃ₜ
      {p : ULift.{u} (coordinateSet ℝ (Fin (n + 1))) //
        p.down ∈ DifferentialGeometry.Simplex.boundary (Fin (n + 1))} :=
  (simplexCoordinateULiftHomeomorph n).subtype (fun _ => Iff.rfl)

def nativeSimplexHomeomorph (n : ℕ) :
    _root_.SSet.toTop.obj (Δ[n] : _root_.SSet.{u}) ≃ₜ
      coordinateSet ℝ (ULift.{u} (Fin (n + 1))) :=
  (TopCat.homeoOfIso (_root_.SSet.toTopSimplex.app ⦋n⦌)).trans
    ((simplexCoordinateULiftHomeomorph n).trans
      (DifferentialGeometry.Simplex.uliftHomeomorph (Fin (n + 1))))

def nativeBoundaryHomeomorph (n : ℕ) :
    _root_.SSet.toTop.obj (_root_.SSet.boundary n : _root_.SSet.{u}) ≃ₜ
      DifferentialGeometry.Simplex.boundary (ULift.{u} (Fin (n + 1))) :=
  (boundaryRealizationHomeomorph n).trans
    ((boundaryCoordinateULiftHomeomorph n).trans
      (DifferentialGeometry.Simplex.boundaryUliftHomeomorph (Fin (n + 1))))

@[reassoc]
theorem nativeBoundaryHomeomorph_inclusion (n : ℕ) :
    _root_.SSet.toTop.map (_root_.SSet.boundary n).ι ≫
        (TopCat.isoOfHomeo (nativeSimplexHomeomorph.{u} n)).hom =
      (TopCat.isoOfHomeo (nativeBoundaryHomeomorph n)).hom ≫
        DifferentialGeometry.Simplex.Attachment.boundaryι := by
  apply ConcreteCategory.hom_ext
  intro x
  change DifferentialGeometry.Simplex.uliftHomeomorph (Fin (n + 1))
      (simplexCoordinateULiftHomeomorph n
        ((_root_.SSet.toTopSimplex.hom.app ⦋n⦌)
          ((_root_.SSet.toTop.map (_root_.SSet.boundary n).ι) x))) =
    DifferentialGeometry.Simplex.uliftHomeomorph (Fin (n + 1))
      (simplexCoordinateULiftHomeomorph n (boundaryRealizationHomeomorph n x).val)
  exact congrArg (fun p => DifferentialGeometry.Simplex.uliftHomeomorph (Fin (n + 1))
    (simplexCoordinateULiftHomeomorph n p)) (boundaryRealizationHomeomorph_ambient n x).symm


theorem nativeSimplexHomeomorph_mem_boundary (n : ℕ)
    (x : _root_.SSet.toTop.obj (Δ[n] : _root_.SSet.{u})) :
    x ∈ Set.range (_root_.SSet.toTop.map (_root_.SSet.boundary n).ι) ↔
      nativeSimplexHomeomorph n x ∈ DifferentialGeometry.Simplex.boundary (ULift.{u} (Fin (n + 1))) := by
  have he (a : _root_.SSet.toTop.obj (_root_.SSet.boundary n : _root_.SSet.{u})) :
      nativeSimplexHomeomorph n ((_root_.SSet.toTop.map (_root_.SSet.boundary n).ι) a) =
        (nativeBoundaryHomeomorph n a).val :=
    ConcreteCategory.congr_hom (nativeBoundaryHomeomorph_inclusion n) a
  constructor
  · rintro ⟨a, rfl⟩
    rw [he]
    exact (nativeBoundaryHomeomorph n a).property
  · intro hx
    refine ⟨(nativeBoundaryHomeomorph n).symm ⟨nativeSimplexHomeomorph n x, hx⟩, ?_⟩
    apply (nativeSimplexHomeomorph n).injective
    rw [he, Homeomorph.apply_symm_apply]


theorem isClosedEmbedding_toTop_boundaryι (n : ℕ) :
    IsClosedEmbedding (_root_.SSet.toTop.map (_root_.SSet.boundary n :
      (Δ[n] : _root_.SSet.{u}).Subcomplex).ι) := by
  have heq : (fun a ↦ (nativeSimplexHomeomorph n).symm (nativeBoundaryHomeomorph n a).val) =
      (_root_.SSet.toTop.map (_root_.SSet.boundary n : (Δ[n] : _root_.SSet.{u}).Subcomplex).ι) := by
    funext a
    apply (nativeSimplexHomeomorph n).injective
    rw [Homeomorph.apply_symm_apply]
    exact (ConcreteCategory.congr_hom (nativeBoundaryHomeomorph_inclusion n) a).symm
  rw [← heq]
  exact (nativeSimplexHomeomorph n).symm.isClosedEmbedding.comp
    (DifferentialGeometry.Simplex.isClosed_boundary.isClosedEmbedding_subtypeVal.comp
      (nativeBoundaryHomeomorph n).isClosedEmbedding)

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)

def nativeSimplexRelativeChainIso (n : ℕ) :
    DifferentialGeometry.Homology.relativeChainComplex (_root_.SSet.toTop.obj (Δ[n] : _root_.SSet.{u}))
        (Set.range (_root_.SSet.toTop.map (_root_.SSet.boundary n).ι)) R ≅
      DifferentialGeometry.Homology.relativeChainComplex
        (TopCat.of (coordinateSet ℝ (ULift.{u} (Fin (n + 1)))))
        (DifferentialGeometry.Simplex.boundary (ULift.{u} (Fin (n + 1)))) R :=
  DifferentialGeometry.Homology.relativeChainIso R (nativeSimplexHomeomorph n)
    (nativeSimplexHomeomorph_mem_boundary n)

variable {n : ℕ} {X Y : _root_.SSet.{u}}
  (g : (_root_.SSet.boundary n : _root_.SSet.{u}) ⟶ X) (r : Δ[n] ⟶ Y)


def nativeAttachingMap :
    TopCat.of (DifferentialGeometry.Simplex.boundary (ULift.{u} (Fin (n + 1)))) ⟶ _root_.SSet.toTop.obj X :=
  (TopCat.isoOfHomeo (nativeBoundaryHomeomorph n)).inv ≫ _root_.SSet.toTop.map g


def nativeCellMap :
    TopCat.of (coordinateSet ℝ (ULift.{u} (Fin (n + 1)))) ⟶ _root_.SSet.toTop.obj Y :=
  (TopCat.isoOfHomeo (nativeSimplexHomeomorph n)).inv ≫ _root_.SSet.toTop.map r

@[reassoc]
theorem nativeSimplexHomeomorph_nativeCellMap :
    (TopCat.isoOfHomeo (nativeSimplexHomeomorph n)).hom ≫ nativeCellMap r =
      _root_.SSet.toTop.map r := by
  apply ConcreteCategory.hom_ext
  intro x
  change (_root_.SSet.toTop.map r)
    ((nativeSimplexHomeomorph n).symm (nativeSimplexHomeomorph n x)) = _
  rw [Homeomorph.symm_apply_apply]

variable {g r} {b : X ⟶ Y} (h : IsPushout (_root_.SSet.boundary n).ι g r b)

include h

theorem nativeAttachment_isPushout :
    IsPushout DifferentialGeometry.Simplex.Attachment.boundaryι (nativeAttachingMap g)
      (nativeCellMap r) (_root_.SSet.toTop.map b) := by
  apply (h.map _root_.SSet.toTop).of_iso
    (TopCat.isoOfHomeo (nativeBoundaryHomeomorph n))
    (TopCat.isoOfHomeo (nativeSimplexHomeomorph n)) (Iso.refl _) (Iso.refl _)
  · exact nativeBoundaryHomeomorph_inclusion n
  · apply ConcreteCategory.hom_ext
    intro x
    change (_root_.SSet.toTop.map g) x = (_root_.SSet.toTop.map g)
      ((nativeBoundaryHomeomorph n).symm (nativeBoundaryHomeomorph n x))
    rw [Homeomorph.symm_apply_apply]
  · simpa only [Iso.refl_hom, Category.comp_id] using
      (nativeSimplexHomeomorph_nativeCellMap r).symm
  · simp

theorem isClosedEmbedding_toTop_attachment : IsClosedEmbedding (_root_.SSet.toTop.map b) :=
  DifferentialGeometry.TopCat.Pushout.isClosedEmbedding_inr (nativeAttachment_isPushout h)
    DifferentialGeometry.Simplex.Attachment.isClosedEmbedding_boundaryι


theorem realizedCell_mapsTo_range :
    Set.MapsTo (_root_.SSet.toTop.map r)
      (Set.range (_root_.SSet.toTop.map (_root_.SSet.boundary n).ι))
      (Set.range (_root_.SSet.toTop.map b)) := by
  rintro x ⟨a, rfl⟩
  exact ⟨(_root_.SSet.toTop.map g) a,
    (ConcreteCategory.congr_hom (h.map _root_.SSet.toTop).w a).symm⟩


def realizedCellRelativeChainMap :
    DifferentialGeometry.Homology.relativeChainComplex (_root_.SSet.toTop.obj (Δ[n] : _root_.SSet.{u}))
        (Set.range (_root_.SSet.toTop.map (_root_.SSet.boundary n).ι)) R ⟶
      DifferentialGeometry.Homology.relativeChainComplex (_root_.SSet.toTop.obj Y)
        (Set.range (_root_.SSet.toTop.map b)) R :=
  DifferentialGeometry.Homology.relativeChainMap R (_root_.SSet.toTop.map r) (realizedCell_mapsTo_range h)

theorem nativeSimplexRelativeChainIso_cellMap :
    (nativeSimplexRelativeChainIso R n).hom ≫
        DifferentialGeometry.Simplex.Attachment.cellRelativeChainMap R (nativeAttachment_isPushout h) =
      realizedCellRelativeChainMap R h := by
  change DifferentialGeometry.Homology.relativeChainMap R
      (TopCat.isoOfHomeo (nativeSimplexHomeomorph n)).hom
      (fun x hx ↦ (nativeSimplexHomeomorph_mem_boundary n x).mp hx) ≫
        DifferentialGeometry.Homology.relativeChainMap R (nativeCellMap r)
          (DifferentialGeometry.Simplex.Attachment.mapsTo_boundary_range_inr (nativeAttachment_isPushout h)) =
    DifferentialGeometry.Homology.relativeChainMap R (_root_.SSet.toTop.map r) (realizedCell_mapsTo_range h)
  erw [← DifferentialGeometry.Homology.relativeChainMap_comp]
  exact DifferentialGeometry.Homology.relativeChainMap_congr R _ _ (nativeSimplexHomeomorph_nativeCellMap r)

theorem quasiIso_realizedCellRelativeChainMap : QuasiIso (realizedCellRelativeChainMap R h) := by
  rw [← nativeSimplexRelativeChainIso_cellMap]
  have : QuasiIso (DifferentialGeometry.Simplex.Attachment.cellRelativeChainMap R
      (nativeAttachment_isPushout h)) :=
    DifferentialGeometry.Simplex.Attachment.quasiIso_cellRelativeChainMap R (nativeAttachment_isPushout h)
  exact quasiIso_comp _ _

@[reassoc (attr := simp)]
theorem relativeProjection_realizedCellRelativeChainMap :
    DifferentialGeometry.Homology.relativeProjection (_root_.SSet.toTop.obj (Δ[n] : _root_.SSet.{u}))
        (Set.range (_root_.SSet.toTop.map (_root_.SSet.boundary n).ι)) R ≫
          realizedCellRelativeChainMap R h =
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map
          (_root_.SSet.toTop.map r) ≫
        DifferentialGeometry.Homology.relativeProjection (_root_.SSet.toTop.obj Y)
          (Set.range (_root_.SSet.toTop.map b)) R :=
  DifferentialGeometry.Homology.relativeProjection_chainMap R _ _

end DifferentialGeometry.SSet
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialSet/CellAttachment.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialSet/RealizationCellInduction.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial

universe u

namespace DifferentialGeometry.SSet

theorem isIso_realizationChainMap_of_isEmpty {k : Type u} [Ring k]
    (R : ModuleCat.{u} k) (X : _root_.SSet.{u}) [IsEmpty (_root_.SSet.toTop.obj X)] :
    IsIso (realizationChainMap X R) := by
  have he (m : ℕ) (x : (TopCat.toSSet.obj (_root_.SSet.toTop.obj X)) _⦋m⦌) : False :=
    isEmptyElim ((show SimplexCategory.toTop.obj ⦋m⦌ ⟶ _root_.SSet.toTop.obj X from x.down)
      (Classical.ofNonempty : SimplexCategory.toTop.obj ⦋m⦌))
  have hs (m : ℕ) : IsZero ((X.chainComplex R).X m) := by
    rw [IsZero.iff_id_eq_zero]
    apply _root_.SSet.chainComplex_hom_ext
    intro x
    exact (he m ((sSetTopAdj.unit.app X).app _ x)).elim
  have ht (m : ℕ) :
      IsZero (((TopCat.toSSet.obj (_root_.SSet.toTop.obj X)).chainComplex R).X m) := by
    rw [IsZero.iff_id_eq_zero]
    apply _root_.SSet.chainComplex_hom_ext
    intro x
    exact (he m x).elim
  have (m : ℕ) : IsIso ((realizationChainMap X R).f m) := (hs m).isIso (ht m) _
  exact _root_.HomologicalComplex.Hom.isIso_of_components _

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)
  {n : ℕ} {X Y : _root_.SSet.{u}}
  {g : (_root_.SSet.boundary n : _root_.SSet) ⟶ X}
  {r : (Δ[n] : _root_.SSet) ⟶ Y} {b : X ⟶ Y}
  (h : IsPushout (_root_.SSet.boundary n).ι g r b)

include h

theorem isIso_relativeSimplicialChainMap_of_isPushout :
    IsIso (relativeSimplicialChainMap R h.w) := by
  exact isIso_cokernel_map_of_isPushout
    (h.map ((_root_.SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R))

theorem relativeRealizationChainMap_cell :
    relativeSimplicialChainMap R h.w ≫ relativeRealizationChainMap R b =
      relativeRealizationChainMap R (_root_.SSet.boundary n).ι ≫
        realizedCellRelativeChainMap R h :=
  relativeRealizationChainMap_naturality R h.w

theorem quasiIso_relativeRealizationChainMap_of_cell
    (hBoundary : QuasiIso (realizationChainMap (_root_.SSet.boundary n : _root_.SSet) R)) :
    QuasiIso (relativeRealizationChainMap R b) := by
  have : IsIso (relativeSimplicialChainMap R h.w) :=
    isIso_relativeSimplicialChainMap_of_isPushout R h
  have : QuasiIso (relativeRealizationChainMap R (_root_.SSet.boundary n).ι) :=
    quasiIso_relativeRealizationChainMap R _ (isClosedEmbedding_toTop_boundaryι n).isEmbedding
      hBoundary (quasiIso_realizationChainMap_stdSimplex n R)
  have : QuasiIso (realizedCellRelativeChainMap R h) :=
    quasiIso_realizedCellRelativeChainMap R h
  have : QuasiIso (relativeSimplicialChainMap R h.w ≫ relativeRealizationChainMap R b) := by
    rw [relativeRealizationChainMap_cell R h]
    exact quasiIso_comp _ _
  exact quasiIso_of_comp_left (relativeSimplicialChainMap R h.w) _

theorem quasiIso_realizationChainMap_of_cell
    (hBoundary : QuasiIso (realizationChainMap (_root_.SSet.boundary n : _root_.SSet) R))
    (hX : QuasiIso (realizationChainMap X R)) :
    QuasiIso (realizationChainMap Y R) := by
  have : Mono b := Adhesive.mono_of_isPushout_of_mono_left h
  have : Mono (_root_.SSet.chainComplexMap b R) := by
    unfold _root_.SSet.chainComplexMap
    infer_instance
  have : IsIso (realizationToRange b) :=
    isIso_realizationToRange b (isClosedEmbedding_toTop_attachment h).isEmbedding
  have : QuasiIso (realizationChainMap X R) := hX
  exact DifferentialGeometry.HomologicalComplex.quasiIso_middle (relativeRealizationShortComplexMap R b)
    (DifferentialGeometry.HomologicalComplex.cokernelSequence_shortExact _)
    (DifferentialGeometry.Homology.relativeShortExact _ _ R)
    (quasiIso_comp (realizationChainMap X R)
      (((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map (realizationToRange b)))
    (quasiIso_relativeRealizationChainMap_of_cell R h hBoundary)

end DifferentialGeometry.SSet
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialSet/RealizationCellInduction.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialSet/FiniteRealizationHomology.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

universe u

namespace DifferentialGeometry.SSet

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)

theorem quasiIso_realizationChainMap_of_finite (X : _root_.SSet.{u}) [X.Finite] :
    QuasiIso (realizationChainMap X R) := by
  apply finite_cell_induction (fun Y ↦ QuasiIso (realizationChainMap Y R)) ?_ ?_ X
  · intro Y hY
    let e : _root_.SSet.toTop.obj Y ≅ TopCat.of PEmpty.{u + 1} :=
      (hY.isInitialObj _root_.SSet.toTop Y).uniqueUpToIso TopCat.isInitialPEmpty
    have : IsEmpty (_root_.SSet.toTop.obj Y) := ⟨fun y ↦ isEmptyElim (e.hom y)⟩
    have : IsIso (realizationChainMap Y R) := isIso_realizationChainMap_of_isEmpty R Y
    infer_instance
  · intro n A B g r b h hBoundary hA
    exact quasiIso_realizationChainMap_of_cell R h hBoundary hA


def realizationHomologyIso (X : _root_.SSet.{u}) [X.Finite] (n : ℕ) :
    X.homology R n ≅
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).obj (_root_.SSet.toTop.obj X) := by
  have : QuasiIso (realizationChainMap X R) := quasiIso_realizationChainMap_of_finite R X
  exact isoOfQuasiIsoAt (realizationChainMap X R) n


@[simp]
theorem realizationHomologyIso_hom (X : _root_.SSet.{u}) [X.Finite] (n : ℕ) :
    (realizationHomologyIso R X n).hom =
      _root_.HomologicalComplex.homologyMap (realizationChainMap X R) n := rfl

@[reassoc]
theorem realizationHomologyIso_naturality {X Y : _root_.SSet.{u}} [X.Finite] [Y.Finite]
    (f : X ⟶ Y) (n : ℕ) :
    _root_.SSet.homologyMap f R n ≫ (realizationHomologyIso R Y n).hom =
      (realizationHomologyIso R X n).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).map (_root_.SSet.toTop.map f) := by
  simp only [realizationHomologyIso_hom]
  change _root_.HomologicalComplex.homologyMap (_root_.SSet.chainComplexMap f R) n ≫
    _root_.HomologicalComplex.homologyMap (realizationChainMap Y R) n =
      _root_.HomologicalComplex.homologyMap (realizationChainMap X R) n ≫
        _root_.HomologicalComplex.homologyMap
          (((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map (_root_.SSet.toTop.map f)) n
  simpa only [_root_.HomologicalComplex.homologyMap_comp] using
    congrArg (fun v ↦ _root_.HomologicalComplex.homologyMap v n)
      (realizationChainMap_naturality f R)

end DifferentialGeometry.SSet
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialSet/FiniteRealizationHomology.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialSet/RealizationEulerCharacteristic.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

universe u

namespace DifferentialGeometry.SSet

variable (k : Type u) [Field k] (X : _root_.SSet.{u}) [X.Finite]

theorem finiteHomologyType_realization :
    DifferentialGeometry.Homology.finiteHomologyType k (_root_.SSet.toTop.obj X) := by
  constructor
  · intro n
    have := finiteDimensional_homology X (ModuleCat.of k k) n
    exact (realizationHomologyIso (ModuleCat.of k k) X n).toLinearEquiv.finiteDimensional
  · obtain ⟨d, hd⟩ := X.hasDimensionLT_of_finite
    exact ⟨d, fun n hn ↦
      (X.isZero_homology_of_hasDimensionLT (ModuleCat.of k k) n d hn.le).of_iso
        (realizationHomologyIso (ModuleCat.of k k) X n).symm⟩

theorem eulerChar_realization_eq_homologyEulerChar :
    DifferentialGeometry.Homology.eulerChar k (_root_.SSet.toTop.obj X) =
      (X.chainComplex (ModuleCat.of k k)).homologyEulerChar := by
  apply finsum_congr
  intro n
  rw [(realizationHomologyIso (ModuleCat.of k k) X n).toLinearEquiv.finrank_eq]

theorem eulerChar_realization_eq_sum_card_nonDegenerate (d : ℕ) [X.HasDimensionLT d] :
    DifferentialGeometry.Homology.eulerChar k (_root_.SSet.toTop.obj X) =
      ∑ n ∈ Finset.range d, (-1 : ℤ) ^ n * Nat.card (X.nonDegenerate n) := by
  rw [eulerChar_realization_eq_homologyEulerChar,
    homologyEulerChar_eq_sum_card_nonDegenerate (X := X) (k := k) d]

theorem eulerChar_realization_eq_finsum_card_nonDegenerate :
    DifferentialGeometry.Homology.eulerChar k (_root_.SSet.toTop.obj X) =
      ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * Nat.card (X.nonDegenerate n) := by
  rw [eulerChar_realization_eq_homologyEulerChar,
    homologyEulerChar_eq_finsum_card_nonDegenerate]

theorem eulerChar_realization_eq_of_coefficients (K : Type u) [Field K] :
    DifferentialGeometry.Homology.eulerChar k (_root_.SSet.toTop.obj X) =
      DifferentialGeometry.Homology.eulerChar K (_root_.SSet.toTop.obj X) := by
  rw [eulerChar_realization_eq_finsum_card_nonDegenerate,
    eulerChar_realization_eq_finsum_card_nonDegenerate]

end DifferentialGeometry.SSet
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialSet/RealizationEulerCharacteristic.lean ======
