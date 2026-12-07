-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/Algebra/PushoutHomology.lean, DifferentialGeometry/Topology/Homology/SmallChains/Exactness.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Submission.DG.Topology.Homology.Algebra.PushoutExact
import Submission.DG.Topology.Homology.SmallChains.QuasiIso
import Submission.DG.Topology.Homology.SmallChains.Union

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/Algebra/PushoutHomology.lean ======
section


open CategoryTheory CategoryTheory.Limits

namespace DifferentialGeometry.HomologicalComplex

variable {k : Type*} [Ring k] {ι : Type*} {c : ComplexShape ι}
  {W X Y Z : HomologicalComplex (ModuleCat k) c}
  {f : W ⟶ X} {g : W ⟶ Y} {r : X ⟶ Z} {s : Y ⟶ Z}

theorem exists_homology_preimage_of_pushout (sq : IsPushout f g r s) [Mono f]
    (n : ι) (z : X.homology n) (hz : _root_.HomologicalComplex.homologyMap r n z = 0) :
    ∃ y : W.homology n, _root_.HomologicalComplex.homologyMap f n y = z ∧
      _root_.HomologicalComplex.homologyMap g n y = 0 := by
  let S := DifferentialGeometry.ShortComplex.pushoutShortComplex sq
  let w := _root_.HomologicalComplex.homologyMap (biprod.inl : X ⟶ X ⊞ Y) n z
  have hw : _root_.HomologicalComplex.homologyMap S.g n w = 0 := by
    change (_root_.HomologicalComplex.homologyMap (biprod.inl : X ⟶ X ⊞ Y) n ≫
      _root_.HomologicalComplex.homologyMap S.g n) z = 0
    rw [← _root_.HomologicalComplex.homologyMap_comp]
    simpa only [S, DifferentialGeometry.ShortComplex.pushoutShortComplex, biprod.inl_desc] using hz
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    ((DifferentialGeometry.ShortComplex.pushoutShortExact sq).homology_exact₂ n) w hw
  refine ⟨y, ?_, ?_⟩
  · have h := congrArg (_root_.HomologicalComplex.homologyMap (biprod.fst : X ⊞ Y ⟶ X) n) hy
    change (_root_.HomologicalComplex.homologyMap S.f n ≫
      _root_.HomologicalComplex.homologyMap (biprod.fst : X ⊞ Y ⟶ X) n) y =
      (_root_.HomologicalComplex.homologyMap (biprod.inl : X ⟶ X ⊞ Y) n ≫
        _root_.HomologicalComplex.homologyMap (biprod.fst : X ⊞ Y ⟶ X) n) z at h
    simpa only [← _root_.HomologicalComplex.homologyMap_comp, S,
      DifferentialGeometry.ShortComplex.pushoutShortComplex, biprod.lift_fst, biprod.inl_fst,
      _root_.HomologicalComplex.homologyMap_id, ModuleCat.id_apply] using h
  · have h := congrArg (_root_.HomologicalComplex.homologyMap (biprod.snd : X ⊞ Y ⟶ Y) n) hy
    change (_root_.HomologicalComplex.homologyMap S.f n ≫
      _root_.HomologicalComplex.homologyMap (biprod.snd : X ⊞ Y ⟶ Y) n) y =
      (_root_.HomologicalComplex.homologyMap (biprod.inl : X ⟶ X ⊞ Y) n ≫
        _root_.HomologicalComplex.homologyMap (biprod.snd : X ⊞ Y ⟶ Y) n) z at h
    simp only [← _root_.HomologicalComplex.homologyMap_comp, S,
      DifferentialGeometry.ShortComplex.pushoutShortComplex, biprod.lift_snd, biprod.inl_snd,
      _root_.HomologicalComplex.homologyMap_zero, _root_.HomologicalComplex.homologyMap_neg] at h
    change -(_root_.HomologicalComplex.homologyMap g n y) = 0 at h
    exact neg_eq_zero.mp h

end DifferentialGeometry.HomologicalComplex
end
-- ====== end DifferentialGeometry/Topology/Homology/Algebra/PushoutHomology.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/SmallChains/Exactness.lean ======
section


open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace DifferentialGeometry.Homology

universe u

variable (X : TopCat.{u}) (s t : Set X) {k : Type u} [Ring k] (R : ModuleCat.{u} k)

theorem exists_intersection_preimage_of_small_map_eq_zero (n : ℕ)
    (z : ((TopCat.toSSet.obj (TopCat.of s)).chainComplex R).homology n)
    (hz : _root_.HomologicalComplex.homologyMap
      (SSet.chainComplexMap (firstSubspaceToSmall X s t) R) n z = 0) :
    ∃ y : ((TopCat.toSSet.obj (TopCat.of (s ∩ t : Set X))).chainComplex R).homology n,
      _root_.HomologicalComplex.homologyMap (SSet.chainComplexMap
        (TopCat.toSSet.map (subspaceInclusion X (show s ∩ t ⊆ s from Set.inter_subset_left))) R) n y
            = z ∧
      _root_.HomologicalComplex.homologyMap (SSet.chainComplexMap
        (TopCat.toSSet.map (subspaceInclusion X (show s ∩ t ⊆ t from Set.inter_subset_right))) R) n
            y = 0 := by
  let _ : Mono (subspaceInclusion X (show s ∩ t ⊆ s from Set.inter_subset_left)) :=
    (TopCat.mono_iff_injective _).mpr (Set.inclusion_injective Set.inter_subset_left)
  let _ : Mono (SSet.chainComplexMap (TopCat.toSSet.map
      (subspaceInclusion X (show s ∩ t ⊆ s from Set.inter_subset_left))) R) := by
    unfold SSet.chainComplexMap
    infer_instance
  exact DifferentialGeometry.HomologicalComplex.exists_homology_preimage_of_pushout
    (subspaceSmallChainSquare X s t R) n z hz

theorem exists_intersection_preimage_of_inclusion_map_eq_zero
    (hs : IsOpen s) (ht : IsOpen t) (hcover : s ∪ t = Set.univ) (n : ℕ)
    (z : (((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).obj (TopCat.of s)))
    (hz : (((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).map
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)))) z = 0) :
    ∃ y : (((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).obj (TopCat.of (s ∩ t : Set X))),
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).map
        (subspaceInclusion X (show s ∩ t ⊆ s from Set.inter_subset_left))) y = z ∧
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).map
        (subspaceInclusion X (show s ∩ t ⊆ t from Set.inter_subset_right))) y = 0 := by
  have hopen : ∀ b, IsOpen (twoSetFamily X s t b) := by
    intro b
    cases b
    · exact ht
    · exact hs
  have hcov : ∀ x : X, ∃ b, x ∈ twoSetFamily X s t b := by
    intro x
    have hx : x ∈ s ∪ t := hcover.symm ▸ Set.mem_univ x
    rcases hx with hx | hx
    · exact ⟨true, hx⟩
    · exact ⟨false, hx⟩
  let e := smallChainHomologyIso X (twoSetFamily X s t) R hopen hcov n
  apply exists_intersection_preimage_of_small_map_eq_zero X s t R n z
  apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  rw [map_zero]
  change (_root_.HomologicalComplex.homologyMap
    (SSet.chainComplexMap (firstSubspaceToSmall X s t) R) n ≫
      _root_.HomologicalComplex.homologyMap (smallChainMap X (twoSetFamily X s t) R) n) z = 0
  rw [← _root_.HomologicalComplex.homologyMap_comp]
  have hcomp : SSet.chainComplexMap (firstSubspaceToSmall X s t) R ≫
      smallChainMap X (twoSetFamily X s t) R =
      SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)))) R := by
    exact (((SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).map_comp
      (firstSubspaceToSmall X s t) (smallSingularSimplices X (twoSetFamily X s t)).ι).symm
  rw [hcomp]
  exact hz

end DifferentialGeometry.Homology
end
-- ====== end DifferentialGeometry/Topology/Homology/SmallChains/Exactness.lean ======
