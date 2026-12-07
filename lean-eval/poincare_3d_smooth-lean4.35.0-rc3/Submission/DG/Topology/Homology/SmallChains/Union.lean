-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/SimplicialSet/ChainColimits.lean, DifferentialGeometry/Topology/SimplicialSet/UnionChains.lean, DifferentialGeometry/Topology/Homology/SmallChains/Union.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Limits.MonoCoprod
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Submission.DG.Topology.Homology.Algebra.PushoutExact
import Submission.DG.Topology.Homology.SmallChains.Subspace

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/SimplicialSet/ChainColimits.lean ======
section


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
noncomputable section
universe u
namespace DifferentialGeometry.SSet
variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)


instance chainComplexFunctor_preservesColimits :
    PreservesColimitsOfSize.{u, u} ((_root_.SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R) where
  preservesColimitsOfShape {J _} := by
    apply HomologicalComplex.preservesColimitsOfShape_of_eval
    intro n
    change PreservesColimitsOfShape J
      ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌) ⋙ sigmaConst.obj R)
    infer_instance


instance chainComplexFunctor_preservesMonomorphisms :
    ((_root_.SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).PreservesMonomorphisms where
  preserves f _ := by
    dsimp [_root_.SSet.chainComplexFunctor]
    apply +allowSynthFailures Functor.map_mono

end DifferentialGeometry.SSet
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialSet/ChainColimits.lean ======

-- ====== begin DifferentialGeometry/Topology/SimplicialSet/UnionChains.lean ======
section


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u
namespace DifferentialGeometry.SSet
variable {X : _root_.SSet.{u}} (A B : X.Subcomplex)
  {k : Type u} [Ring k] (R : ModuleCat.{u} k)


theorem unionChainSquare :
    IsPushout
      (_root_.SSet.chainComplexMap (_root_.SSet.Subcomplex.homOfLE (show A ⊓ B ≤ A from inf_le_left)) R)
      (_root_.SSet.chainComplexMap (_root_.SSet.Subcomplex.homOfLE (show A ⊓ B ≤ B from inf_le_right)) R)
      (_root_.SSet.chainComplexMap (_root_.SSet.Subcomplex.homOfLE (show A ≤ A ⊔ B from le_sup_left)) R)
      (_root_.SSet.chainComplexMap (_root_.SSet.Subcomplex.homOfLE (show B ≤ A ⊔ B from le_sup_right)) R) := by
  have sq : _root_.SSet.Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) := ⟨rfl, rfl⟩
  exact ((_root_.SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).map_isPushout sq.isPushout


abbrev unionChainShortComplex : ShortComplex (ChainComplex (ModuleCat.{u} k) ℕ) :=
  DifferentialGeometry.ShortComplex.pushoutShortComplex (unionChainSquare A B R)


theorem unionChainShortExact : (unionChainShortComplex A B R).ShortExact := by
  have : Mono (_root_.SSet.chainComplexMap
      (_root_.SSet.Subcomplex.homOfLE (show A ⊓ B ≤ A from inf_le_left)) R) := by
    unfold _root_.SSet.chainComplexMap
    infer_instance
  exact DifferentialGeometry.ShortComplex.pushoutShortExact (unionChainSquare A B R)

def unionRelativeChainIso :
    cokernel (_root_.SSet.chainComplexMap
      (_root_.SSet.Subcomplex.homOfLE (show A ⊓ B ≤ A from inf_le_left)) R) ≅
    cokernel (_root_.SSet.chainComplexMap
      (_root_.SSet.Subcomplex.homOfLE (show B ≤ A ⊔ B from le_sup_right)) R) := by
  let sq := unionChainSquare A B R
  have := isIso_cokernel_map_of_isPushout sq
  exact asIso (cokernel.map _ _ _ _ sq.w)


@[reassoc (attr := simp)]
theorem unionRelativeChainIso_projection :
    cokernel.π (_root_.SSet.chainComplexMap
      (_root_.SSet.Subcomplex.homOfLE (show A ⊓ B ≤ A from inf_le_left)) R) ≫
        (unionRelativeChainIso A B R).hom =
      _root_.SSet.chainComplexMap
        (_root_.SSet.Subcomplex.homOfLE (show A ≤ A ⊔ B from le_sup_left)) R ≫
      cokernel.π (_root_.SSet.chainComplexMap
        (_root_.SSet.Subcomplex.homOfLE (show B ≤ A ⊔ B from le_sup_right)) R) :=
  cokernel.π_desc _ _ _

end DifferentialGeometry.SSet
end
end
-- ====== end DifferentialGeometry/Topology/SimplicialSet/UnionChains.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/SmallChains/Union.lean ======
section


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite Simplicial AlgebraicTopology
noncomputable section
universe u
namespace DifferentialGeometry.Homology
variable (X : TopCat.{u}) (s t : Set X)


def twoSetFamily : Bool → Set X := fun b => if b then s else t


theorem smallSingularSimplices_inter :
    smallSingularSimplices X (fun _ : Unit => s ∩ t) =
      smallSingularSimplices X (fun _ : Unit => s) ⊓
        smallSingularSimplices X (fun _ : Unit => t) := by
  ext n σ
  change (∃ _ : Unit, Set.range (X.toSSetObjEquiv n σ) ⊆ s ∩ t) ↔
    ((∃ _ : Unit, Set.range (X.toSSetObjEquiv n σ) ⊆ s) ∧
      (∃ _ : Unit, Set.range (X.toSSetObjEquiv n σ) ⊆ t))
  simp only [exists_const, Set.subset_inter_iff]


theorem smallSingularSimplices_twoSet :
    smallSingularSimplices X (twoSetFamily X s t) =
      smallSingularSimplices X (fun _ : Unit => s) ⊔
        smallSingularSimplices X (fun _ : Unit => t) := by
  ext n σ
  change (∃ b : Bool, Set.range (X.toSSetObjEquiv n σ) ⊆ twoSetFamily X s t b) ↔
    ((∃ _ : Unit, Set.range (X.toSSetObjEquiv n σ) ⊆ s) ∨
      (∃ _ : Unit, Set.range (X.toSSetObjEquiv n σ) ⊆ t))
  simp only [exists_const, Bool.exists_bool, twoSetFamily, Bool.false_eq_true,
    ite_false, ite_true, or_comm]


def subspaceInclusion {s t : Set X} (h : s ⊆ t) : TopCat.of s ⟶ TopCat.of t :=
  TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩


def firstSubspaceToSmall : TopCat.toSSet.obj (TopCat.of s) ⟶
    (smallSingularSimplices X (twoSetFamily X s t) : SSet) :=
  (singularSubspaceIso X s).hom ≫ SSet.Subcomplex.homOfLE
    (smallSingularSimplices_le X (fun _ : Unit => s) (twoSetFamily X s t)
      (fun _ => ⟨true, Set.Subset.rfl⟩))


def secondSubspaceToSmall : TopCat.toSSet.obj (TopCat.of t) ⟶
    (smallSingularSimplices X (twoSetFamily X s t) : SSet) :=
  (singularSubspaceIso X t).hom ≫ SSet.Subcomplex.homOfLE
    (smallSingularSimplices_le X (fun _ : Unit => t) (twoSetFamily X s t)
      (fun _ => ⟨false, Set.Subset.rfl⟩))


@[reassoc (attr := simp)]
theorem firstSubspaceToSmall_ι :
    firstSubspaceToSmall X s t ≫ (smallSingularSimplices X (twoSetFamily X s t)).ι =
      TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X))) := rfl


@[reassoc (attr := simp)]
theorem secondSubspaceToSmall_ι :
    secondSubspaceToSmall X s t ≫ (smallSingularSimplices X (twoSetFamily X s t)).ι =
      TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(t, X))) := rfl


theorem subspaceSmallSquare :
    IsPushout (TopCat.toSSet.map (subspaceInclusion X (show s ∩ t ⊆ s from Set.inter_subset_left)))
      (TopCat.toSSet.map (subspaceInclusion X (show s ∩ t ⊆ t from Set.inter_subset_right)))
      (firstSubspaceToSmall X s t) (secondSubspaceToSmall X s t) := by
  let A := smallSingularSimplices X (fun _ : Unit => s)
  let B := smallSingularSimplices X (fun _ : Unit => t)
  have sq : SSet.Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) := ⟨rfl, rfl⟩
  apply sq.isPushout.of_iso'
    (singularSubspaceIso X (s ∩ t) ≪≫ SSet.Subcomplex.eqToIso (smallSingularSimplices_inter X s t))
    (singularSubspaceIso X s) (singularSubspaceIso X t)
    (SSet.Subcomplex.eqToIso (smallSingularSimplices_twoSet X s t))
  all_goals
    ext n σ
    apply Subtype.ext
    rfl

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)


theorem subspaceSmallChainSquare :
    IsPushout
      (SSet.chainComplexMap (TopCat.toSSet.map
        (subspaceInclusion X (show s ∩ t ⊆ s from Set.inter_subset_left))) R)
      (SSet.chainComplexMap (TopCat.toSSet.map
        (subspaceInclusion X (show s ∩ t ⊆ t from Set.inter_subset_right))) R)
      (SSet.chainComplexMap (firstSubspaceToSmall X s t) R)
      (SSet.chainComplexMap (secondSubspaceToSmall X s t) R) :=
  ((SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).map_isPushout (subspaceSmallSquare X s t)


abbrev subspaceSmallShortComplex : ShortComplex (ChainComplex (ModuleCat.{u} k) ℕ) :=
  DifferentialGeometry.ShortComplex.pushoutShortComplex (subspaceSmallChainSquare X s t R)


theorem subspaceSmallShortExact : (subspaceSmallShortComplex X s t R).ShortExact := by
  have : Mono (subspaceInclusion X (show s ∩ t ⊆ s from Set.inter_subset_left)) :=
    (TopCat.mono_iff_injective _).mpr (Set.inclusion_injective (show s ∩ t ⊆ s from Set.inter_subset_left))
  have : Mono (SSet.chainComplexMap (TopCat.toSSet.map
      (subspaceInclusion X (show s ∩ t ⊆ s from Set.inter_subset_left))) R) := by
    unfold SSet.chainComplexMap
    infer_instance
  exact DifferentialGeometry.ShortComplex.pushoutShortExact (subspaceSmallChainSquare X s t R)

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/SmallChains/Union.lean ======
