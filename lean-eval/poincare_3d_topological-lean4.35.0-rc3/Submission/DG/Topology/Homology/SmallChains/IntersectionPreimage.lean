-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/Algebra/PushoutHomologyDifference.lean, DifferentialGeometry/Topology/Homology/SmallChains/IntersectionPreimage.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Homology.SmallChains.Exactness

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/Algebra/PushoutHomologyDifference.lean ======
section


open CategoryTheory CategoryTheory.Limits

namespace DifferentialGeometry.HomologicalComplex

variable {k : Type*} [Ring k] {ι : Type*} {c : ComplexShape ι}
  {W X Y Z : HomologicalComplex (ModuleCat k) c}
  {f : W ⟶ X} {g : W ⟶ Y} {r : X ⟶ Z} {s : Y ⟶ Z}

theorem exists_homology_preimage_of_pushout_eq (sq : IsPushout f g r s) [Mono f]
    (n : ι) (x : X.homology n) (y : Y.homology n)
    (hxy : _root_.HomologicalComplex.homologyMap r n x =
      _root_.HomologicalComplex.homologyMap s n y) :
    ∃ a : W.homology n, _root_.HomologicalComplex.homologyMap f n a = x ∧
      _root_.HomologicalComplex.homologyMap g n a = y := by
  let S := DifferentialGeometry.ShortComplex.pushoutShortComplex sq
  let w := _root_.HomologicalComplex.homologyMap (biprod.inl : X ⟶ X ⊞ Y) n x -
    _root_.HomologicalComplex.homologyMap (biprod.inr : Y ⟶ X ⊞ Y) n y
  have hw : _root_.HomologicalComplex.homologyMap S.g n w = 0 := by
    simp only [w, map_sub]
    change (_root_.HomologicalComplex.homologyMap (biprod.inl : X ⟶ X ⊞ Y) n ≫
      _root_.HomologicalComplex.homologyMap S.g n) x -
      (_root_.HomologicalComplex.homologyMap (biprod.inr : Y ⟶ X ⊞ Y) n ≫
        _root_.HomologicalComplex.homologyMap S.g n) y = 0
    simpa only [← _root_.HomologicalComplex.homologyMap_comp, S,
      DifferentialGeometry.ShortComplex.pushoutShortComplex, biprod.inl_desc,
      biprod.inr_desc, sub_eq_zero] using hxy
  obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    ((DifferentialGeometry.ShortComplex.pushoutShortExact sq).homology_exact₂ n) w hw
  refine ⟨a, ?_, ?_⟩
  · have h := congrArg (_root_.HomologicalComplex.homologyMap
      (biprod.fst : X ⊞ Y ⟶ X) n) ha
    simp only [w, map_sub] at h
    change (_root_.HomologicalComplex.homologyMap S.f n ≫
      _root_.HomologicalComplex.homologyMap (biprod.fst : X ⊞ Y ⟶ X) n) a =
      (_root_.HomologicalComplex.homologyMap (biprod.inl : X ⟶ X ⊞ Y) n ≫
        _root_.HomologicalComplex.homologyMap (biprod.fst : X ⊞ Y ⟶ X) n) x -
      (_root_.HomologicalComplex.homologyMap (biprod.inr : Y ⟶ X ⊞ Y) n ≫
        _root_.HomologicalComplex.homologyMap (biprod.fst : X ⊞ Y ⟶ X) n) y at h
    simp only [← _root_.HomologicalComplex.homologyMap_comp, S,
      DifferentialGeometry.ShortComplex.pushoutShortComplex, biprod.lift_fst,
      biprod.inl_fst, biprod.inr_fst, _root_.HomologicalComplex.homologyMap_id,
      _root_.HomologicalComplex.homologyMap_zero, ModuleCat.id_apply] at h
    change _root_.HomologicalComplex.homologyMap f n a = x - 0 at h
    simpa only [sub_zero] using h
  · have h := congrArg (_root_.HomologicalComplex.homologyMap
      (biprod.snd : X ⊞ Y ⟶ Y) n) ha
    simp only [w, map_sub] at h
    change (_root_.HomologicalComplex.homologyMap S.f n ≫
      _root_.HomologicalComplex.homologyMap (biprod.snd : X ⊞ Y ⟶ Y) n) a =
      (_root_.HomologicalComplex.homologyMap (biprod.inl : X ⟶ X ⊞ Y) n ≫
        _root_.HomologicalComplex.homologyMap (biprod.snd : X ⊞ Y ⟶ Y) n) x -
      (_root_.HomologicalComplex.homologyMap (biprod.inr : Y ⟶ X ⊞ Y) n ≫
        _root_.HomologicalComplex.homologyMap (biprod.snd : X ⊞ Y ⟶ Y) n) y at h
    simp only [← _root_.HomologicalComplex.homologyMap_comp, S,
      DifferentialGeometry.ShortComplex.pushoutShortComplex, biprod.lift_snd,
      biprod.inl_snd, biprod.inr_snd, _root_.HomologicalComplex.homologyMap_id,
      _root_.HomologicalComplex.homologyMap_zero, _root_.HomologicalComplex.homologyMap_neg,
      ModuleCat.id_apply] at h
    change -(_root_.HomologicalComplex.homologyMap g n a) = 0 - y at h
    exact neg_injective (h.trans (zero_sub y))

end DifferentialGeometry.HomologicalComplex
end
-- ====== end DifferentialGeometry/Topology/Homology/Algebra/PushoutHomologyDifference.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/SmallChains/IntersectionPreimage.lean ======
section


open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace DifferentialGeometry.Homology

universe u

variable (X : TopCat.{u}) (s t : Set X) {k : Type u} [Ring k] (R : ModuleCat.{u} k)

theorem exists_intersection_preimage_of_small_maps_eq (n : ℕ)
    (z : ((TopCat.toSSet.obj (TopCat.of s)).chainComplex R).homology n)
    (w : ((TopCat.toSSet.obj (TopCat.of t)).chainComplex R).homology n)
    (hzw : _root_.HomologicalComplex.homologyMap
      (SSet.chainComplexMap (firstSubspaceToSmall X s t) R) n z =
        _root_.HomologicalComplex.homologyMap
          (SSet.chainComplexMap (secondSubspaceToSmall X s t) R) n w) :
    ∃ y : ((TopCat.toSSet.obj (TopCat.of (s ∩ t : Set X))).chainComplex R).homology n,
      _root_.HomologicalComplex.homologyMap (SSet.chainComplexMap
        (TopCat.toSSet.map (subspaceInclusion X
          (show s ∩ t ⊆ s from Set.inter_subset_left))) R) n y = z ∧
      _root_.HomologicalComplex.homologyMap (SSet.chainComplexMap
        (TopCat.toSSet.map (subspaceInclusion X
          (show s ∩ t ⊆ t from Set.inter_subset_right))) R) n y = w := by
  let _ : Mono (subspaceInclusion X (show s ∩ t ⊆ s from Set.inter_subset_left)) :=
    (TopCat.mono_iff_injective _).mpr (Set.inclusion_injective Set.inter_subset_left)
  let _ : Mono (SSet.chainComplexMap (TopCat.toSSet.map
      (subspaceInclusion X (show s ∩ t ⊆ s from Set.inter_subset_left))) R) := by
    unfold SSet.chainComplexMap
    infer_instance
  exact DifferentialGeometry.HomologicalComplex.exists_homology_preimage_of_pushout_eq
    (subspaceSmallChainSquare X s t R) n z w hzw

theorem exists_intersection_preimage_of_inclusion_maps_eq
    (hs : IsOpen s) (ht : IsOpen t) (hcover : s ∪ t = Set.univ) (n : ℕ)
    (z : (((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).obj (TopCat.of s)))
    (w : (((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).obj (TopCat.of t)))
    (hzw : (((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).map
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)))) z =
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(t, X)))) w) :
    ∃ y : (((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).obj
        (TopCat.of (s ∩ t : Set X))),
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).map
        (subspaceInclusion X (show s ∩ t ⊆ s from Set.inter_subset_left))) y = z ∧
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).map
        (subspaceInclusion X (show s ∩ t ⊆ t from Set.inter_subset_right))) y = w := by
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
  apply exists_intersection_preimage_of_small_maps_eq X s t R n z w
  apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  change (_root_.HomologicalComplex.homologyMap
    (SSet.chainComplexMap (firstSubspaceToSmall X s t) R) n ≫
      _root_.HomologicalComplex.homologyMap (smallChainMap X (twoSetFamily X s t) R) n) z =
    (_root_.HomologicalComplex.homologyMap
      (SSet.chainComplexMap (secondSubspaceToSmall X s t) R) n ≫
        _root_.HomologicalComplex.homologyMap (smallChainMap X (twoSetFamily X s t) R) n) w
  rw [← _root_.HomologicalComplex.homologyMap_comp,
    ← _root_.HomologicalComplex.homologyMap_comp]
  have hfirst : SSet.chainComplexMap (firstSubspaceToSmall X s t) R ≫
      smallChainMap X (twoSetFamily X s t) R =
      SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)))) R :=
    (((SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).map_comp
      (firstSubspaceToSmall X s t) (smallSingularSimplices X (twoSetFamily X s t)).ι).symm
  have hsecond : SSet.chainComplexMap (secondSubspaceToSmall X s t) R ≫
      smallChainMap X (twoSetFamily X s t) R =
      SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(t, X)))) R :=
    (((SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).map_comp
      (secondSubspaceToSmall X s t) (smallSingularSimplices X (twoSetFamily X s t)).ι).symm
  rw [hfirst, hsecond]
  exact hzw

end DifferentialGeometry.Homology
end
-- ====== end DifferentialGeometry/Topology/Homology/SmallChains/IntersectionPreimage.lean ======
