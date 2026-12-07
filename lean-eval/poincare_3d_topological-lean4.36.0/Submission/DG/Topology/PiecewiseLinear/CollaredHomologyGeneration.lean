-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/Algebra/PushoutHomologyGeneration.lean, DifferentialGeometry/Topology/Homology/MayerVietorisGeneration.lean, DifferentialGeometry/Topology/PiecewiseLinear/DeletedBoundaryCollar.lean, DifferentialGeometry/Topology/PiecewiseLinear/CollaredHomologyGeneration.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Homology.SmallChains.Exactness
import Submission.DG.Topology.Homology.Reduced
import Submission.DG.External.CanonicalTopology.Topology.Homology.Integral
import Submission.DG.Topology.Connected.CollaredCover
import Submission.DG.External.CanonicalTopology.Topology.Homology.Homotopy
import Submission.DG.Topology.PiecewiseLinear.BoundaryCollarHomotopy

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/Algebra/PushoutHomologyGeneration.lean ======
section


open CategoryTheory CategoryTheory.Limits

namespace DifferentialGeometry.HomologicalComplex

variable {k : Type*} [Ring k] {ι : Type*} {c : ComplexShape ι}
  {W X Y Z : HomologicalComplex (ModuleCat k) c}
  {f : W ⟶ X} {g : W ⟶ Y} {r : X ⟶ Z} {s : Y ⟶ Z}

theorem exists_homology_sum_of_pushout (sq : IsPushout f g r s) [Mono f]
    (i j : ι) (hij : c.Rel i j)
    (hinj : Function.Injective (_root_.HomologicalComplex.homologyMap f j))
    (a : Z.homology i) :
    ∃ x : X.homology i, ∃ y : Y.homology i,
      _root_.HomologicalComplex.homologyMap r i x +
        _root_.HomologicalComplex.homologyMap s i y = a := by
  let S := DifferentialGeometry.ShortComplex.pushoutShortComplex sq
  have hS := DifferentialGeometry.ShortComplex.pushoutShortExact sq
  have hmono : Mono (_root_.HomologicalComplex.homologyMap S.f j) := by
    apply (ModuleCat.mono_iff_injective _).mpr
    intro a b hab
    apply hinj
    have h := congrArg (_root_.HomologicalComplex.homologyMap
      (biprod.fst : X ⊞ Y ⟶ X) j) hab
    change (_root_.HomologicalComplex.homologyMap S.f j ≫
      _root_.HomologicalComplex.homologyMap (biprod.fst : X ⊞ Y ⟶ X) j) a =
        (_root_.HomologicalComplex.homologyMap S.f j ≫
          _root_.HomologicalComplex.homologyMap (biprod.fst : X ⊞ Y ⟶ X) j) b at h
    simpa only [← _root_.HomologicalComplex.homologyMap_comp, S,
      DifferentialGeometry.ShortComplex.pushoutShortComplex, biprod.lift_fst] using h
  have hδ : hS.δ i j hij = 0 := (hS.homology_exact₁ i j hij).mono_g_iff.mp hmono
  have hepi : Epi (_root_.HomologicalComplex.homologyMap S.g i) :=
    (hS.homology_exact₃ i j hij).epi_f hδ
  obtain ⟨b, hb⟩ := (ModuleCat.epi_iff_surjective _).mp hepi a
  refine ⟨_root_.HomologicalComplex.homologyMap (biprod.fst : X ⊞ Y ⟶ X) i b,
    _root_.HomologicalComplex.homologyMap (biprod.snd : X ⊞ Y ⟶ Y) i b, ?_⟩
  change (_root_.HomologicalComplex.homologyMap (biprod.fst : X ⊞ Y ⟶ X) i ≫
      _root_.HomologicalComplex.homologyMap r i) b +
    (_root_.HomologicalComplex.homologyMap (biprod.snd : X ⊞ Y ⟶ Y) i ≫
      _root_.HomologicalComplex.homologyMap s i) b = a
  rw [← _root_.HomologicalComplex.homologyMap_comp,
    ← _root_.HomologicalComplex.homologyMap_comp]
  change (_root_.HomologicalComplex.homologyMap (biprod.fst ≫ r) i +
    _root_.HomologicalComplex.homologyMap (biprod.snd ≫ s) i :
      (X ⊞ Y).homology i ⟶ Z.homology i) b = a
  rw [← _root_.HomologicalComplex.homologyMap_add, ← biprod.desc_eq]
  exact hb

end DifferentialGeometry.HomologicalComplex
end
-- ====== end DifferentialGeometry/Topology/Homology/Algebra/PushoutHomologyGeneration.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/MayerVietorisGeneration.lean ======
section


open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace DifferentialGeometry.Topology

theorem exists_integralFirstHomology_sum_of_open_cover
    {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    [PathConnectedSpace (U ∩ V : Set X)] (a : integralSingularHomology 1 X) :
    ∃ u : integralSingularHomology 1 U, ∃ v : integralSingularHomology 1 V,
      integralSingularHomologyMap 1 (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) u +
        integralSingularHomologyMap 1 (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)) v = a := by
  let T := TopCat.of X
  let R := integralSingularCoefficients
  let F := Homology.twoSetFamily T U V
  have hopen : ∀ i, IsOpen (F i) := by
    intro i
    cases i
    · exact hV
    · exact hU
  have hcov : ∀ x : T, ∃ i, x ∈ F i := by
    intro x
    have hx : x ∈ U ∪ V := hcover.symm ▸ mem_univ x
    rcases hx with hx | hx
    · exact ⟨true, hx⟩
    · exact ⟨false, hx⟩
  let f := Homology.subspaceInclusion T (show U ∩ V ⊆ U from inter_subset_left)
  let _ : Mono f := (TopCat.mono_iff_injective _).mpr (inclusion_injective inter_subset_left)
  let _ : Mono (SSet.chainComplexMap (TopCat.toSSet.map f) R) := by
    unfold SSet.chainComplexMap
    infer_instance
  have hmono : Mono (SSet.homologyMap (TopCat.toSSet.map f) R 0) :=
    mono_of_mono_fac (Homology.singularHomologyZeroAugmentation_naturality R f)
  let e := Homology.smallChainHomologyIso T F R hopen hcov 1
  obtain ⟨u, v, huv⟩ :=
    DifferentialGeometry.HomologicalComplex.exists_homology_sum_of_pushout
      (Homology.subspaceSmallChainSquare T U V R) 1 0 rfl
      ((ModuleCat.mono_iff_injective _).mp hmono) (e.inv a)
  refine ⟨u, v, ?_⟩
  have h := congrArg e.hom huv
  have hea : e.hom (e.inv a) = a := e.toLinearEquiv.apply_symm_apply a
  rw [map_add, hea] at h
  change (_root_.HomologicalComplex.homologyMap
    (SSet.chainComplexMap (Homology.firstSubspaceToSmall T U V) R) 1 ≫
      _root_.HomologicalComplex.homologyMap (Homology.smallChainMap T F R) 1) u +
    (_root_.HomologicalComplex.homologyMap
      (SSet.chainComplexMap (Homology.secondSubspaceToSmall T U V) R) 1 ≫
        _root_.HomologicalComplex.homologyMap (Homology.smallChainMap T F R) 1) v = a at h
  rw [← _root_.HomologicalComplex.homologyMap_comp,
    ← _root_.HomologicalComplex.homologyMap_comp] at h
  have hfirst : SSet.chainComplexMap (Homology.firstSubspaceToSmall T U V) R ≫
      Homology.smallChainMap T F R =
      SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)))) R :=
    (((SSet.chainComplexFunctor (ModuleCat ℤ)).obj R).map_comp
      (Homology.firstSubspaceToSmall T U V) (Homology.smallSingularSimplices T F).ι).symm
  have hsecond : SSet.chainComplexMap (Homology.secondSubspaceToSmall T U V) R ≫
      Homology.smallChainMap T F R =
      SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)))) R :=
    (((SSet.chainComplexFunctor (ModuleCat ℤ)).obj R).map_comp
      (Homology.secondSubspaceToSmall T U V) (Homology.smallSingularSimplices T F).ι).symm
  rw [hfirst, hsecond] at h
  exact h

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Homology/MayerVietorisGeneration.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DeletedBoundaryCollar.lean ======
section


open Set

namespace DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  {e : B → X} (c : TwoSidedCollar e)

private theorem toFun_notMem_of_base_notMem {G : Set X} (hG : G ⊆ Set.range e)
    (p : (e ⁻¹' Gᶜ) × ℝ) : c.toFun (p.1.val, p.2) ∉ G := by
  intro hp
  obtain ⟨b, hb⟩ := hG hp
  have h := c.isOpenEmbedding_toFun.injective ((c.zero_eq b).trans hb)
  have he : b = p.1.val := congrArg Prod.fst h
  apply p.1.property
  rw [← he]
  exact hb.symm ▸ hp

def complementRestriction {G : Set X} (hGc : IsClosed G) (hG : G ⊆ Set.range e) :
    TwoSidedCollar (fun b : e ⁻¹' Gᶜ => (⟨e b.val, b.property⟩ : (Gᶜ : Set X))) where
  toFun p := ⟨c.toFun (p.1.val, p.2), c.toFun_notMem_of_base_notMem hG p⟩
  isOpenEmbedding_toFun := by
    have hbase := (hGc.isOpen_compl.preimage c.continuous_e).isOpenEmbedding_subtypeVal
    have hp := c.isOpenEmbedding_toFun.comp (hbase.prodMap .id)
    exact .of_isEmbedding_isOpenMap
      (hp.isEmbedding.codRestrict Gᶜ (c.toFun_notMem_of_base_notMem hG))
      (hp.isOpenMap.codRestrict (c.toFun_notMem_of_base_notMem hG))
  zero_eq b := Subtype.ext (c.zero_eq b.val)

theorem complementRestriction_toFun {G : Set X} (hGc : IsClosed G)
    (hG : G ⊆ Set.range e) (p : (e ⁻¹' Gᶜ) × ℝ) :
    ((c.complementRestriction hGc hG).toFun p : X) = c.toFun (p.1.val, p.2) := rfl

include c in
theorem exists_open_cover_of_deleted_closed_cover {P Q G : Set X}
    (hGc : IsClosed G) (hG : G ⊆ Set.range e) [ConnectedSpace (e ⁻¹' Gᶜ)]
    (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = Set.range e)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q) :
    ∃ d : TwoSidedCollar (fun b : e ⁻¹' Gᶜ =>
      (⟨e b.val, b.property⟩ : (Gᶜ : Set X))),
      (∀ p, d.toFun p ∈ Subtype.val ⁻¹' P ↔ p.2 ≤ 0) ∧
      (∀ p, d.reverse.toFun p ∈ Subtype.val ⁻¹' Q ↔ p.2 ≤ 0) ∧
      d.domainNeighborhood (Subtype.val ⁻¹' P) ∪
        d.reverse.domainNeighborhood (Subtype.val ⁻¹' Q) = univ ∧
      d.domainNeighborhood (Subtype.val ⁻¹' P) ∩
        d.reverse.domainNeighborhood (Subtype.val ⁻¹' Q) = d.range := by
  have hco := hGc.isOpen_compl.isOpenEmbedding_subtypeVal
  have hcover' : ((↑) : (Gᶜ : Set X) → X) ⁻¹' P ∪ Subtype.val ⁻¹' Q = univ := by
    rw [← preimage_union, hcover, preimage_univ]
  have hmeet' : ((↑) : (Gᶜ : Set X) → X) ⁻¹' P ∩ Subtype.val ⁻¹' Q =
      Set.range (fun b : e ⁻¹' Gᶜ => (⟨e b.val, b.property⟩ : (Gᶜ : Set X))) := by
    rw [← preimage_inter, hmeet]
    ext x
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨⟨b, show e b ∈ Gᶜ from hb.symm ▸ x.property⟩, Subtype.ext hb⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b.val, rfl⟩
  have hPcl' : closure (((↑) : (Gᶜ : Set X) → X) ⁻¹' P \ Subtype.val ⁻¹' Q) =
      Subtype.val ⁻¹' P := by
    rw [← preimage_sdiff, ← hco.isOpenMap.preimage_closure_eq_closure_preimage
      continuous_subtype_val, hPcl]
  have hQcl' : closure (((↑) : (Gᶜ : Set X) → X) ⁻¹' Q \ Subtype.val ⁻¹' P) =
      Subtype.val ⁻¹' Q := by
    rw [← preimage_sdiff, ← hco.isOpenMap.preimage_closure_eq_closure_preimage
      continuous_subtype_val, hQcl]
  obtain ⟨d, _, hdP, hdQ, hU, hI⟩ :=
    (c.complementRestriction hGc hG).exists_open_cover_of_closed_cover
      hcover' hmeet' hPcl' hQcl'
  exact ⟨d, hdP, hdQ, hU, hI⟩

end DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DeletedBoundaryCollar.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CollaredHomologyGeneration.lean ======
section


open Set

namespace DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X]
  {e : B → X} (c : TwoSidedCollar e)

include c in
theorem exists_integralFirstHomology_sum_of_collared_closed_cover [PathConnectedSpace B]
    {P Q : Set X} (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = Set.range e)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q)
    (a : integralSingularHomology 1 X) :
    ∃ p : integralSingularHomology 1 P, ∃ q : integralSingularHomology 1 Q,
      integralSingularHomologyMap 1 (⟨Subtype.val, continuous_subtype_val⟩ : C(P, X)) p +
        integralSingularHomologyMap 1 (⟨Subtype.val, continuous_subtype_val⟩ : C(Q, X)) q = a := by
  have hP : IsClosed P := hPcl ▸ isClosed_closure
  have hQ : IsClosed Q := hQcl ▸ isClosed_closure
  have hPf : frontier P = Set.range e :=
    (frontier_eq_inter_of_closure_sdiff_eq hcover hPcl hQcl).trans hmeet
  have hQf : frontier Q = Set.range e :=
    (frontier_eq_inter_of_closure_sdiff_eq ((union_comm Q P).trans hcover) hQcl hPcl).trans
      ((inter_comm Q P).trans hmeet)
  obtain ⟨d, _, hdP, hdQ, hU, hI⟩ :=
    c.exists_open_cover_of_closed_cover hcover hmeet hPcl hQcl
  let U := d.domainNeighborhood P
  let V := d.reverse.domainNeighborhood Q
  let h := d.homeomorphRange.trans (Homeomorph.setCongr hI.symm)
  let _ : PathConnectedSpace (U ∩ V : Set X) :=
    h.surjective.pathConnectedSpace h.continuous
  obtain ⟨u, v, huv⟩ := exists_integralFirstHomology_sum_of_open_cover
    (d.isOpen_domainNeighborhood P) (d.reverse.isOpen_domainNeighborhood Q) hU a
  obtain ⟨p, hp⟩ :=
    (integralSingularHomologyHomotopyEquiv 1 (d.domainHomotopyEquiv hP hPf.subset hdP)).surjective u
  obtain ⟨q, hq⟩ :=
    (integralSingularHomologyHomotopyEquiv 1
      (d.reverse.domainHomotopyEquiv hQ hQf.subset hdQ)).surjective v
  refine ⟨p, q, ?_⟩
  have hp' : integralSingularHomologyMap 1 (d.domainInclusion hP hPf.subset) p = u := hp
  have hq' : integralSingularHomologyMap 1 (d.reverse.domainInclusion hQ hQf.subset) q = v := hq
  rw [← hp', ← hq'] at huv
  have hPmap : (⟨Subtype.val, continuous_subtype_val⟩ : C(P, X)) =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp
        (d.domainInclusion hP hPf.subset) := rfl
  have hQmap : (⟨Subtype.val, continuous_subtype_val⟩ : C(Q, X)) =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)).comp
        (d.reverse.domainInclusion hQ hQf.subset) := rfl
  simpa only [hPmap, hQmap, integralSingularHomologyMap_comp, LinearMap.comp_apply] using huv

include c in
theorem exists_integralFirstHomology_sum_of_deleted_collared_cover {P Q G : Set X}
    (hGc : IsClosed G) (hG : G ⊆ Set.range e) [PathConnectedSpace (e ⁻¹' Gᶜ)]
    (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = Set.range e)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q)
    (a : integralSingularHomology 1 (Gᶜ : Set X)) :
    ∃ p : integralSingularHomology 1 (((↑) : (Gᶜ : Set X) → X) ⁻¹' P),
      ∃ q : integralSingularHomology 1 (((↑) : (Gᶜ : Set X) → X) ⁻¹' Q),
        integralSingularHomologyMap 1 (⟨Subtype.val, continuous_subtype_val⟩ :
          C(((↑) : (Gᶜ : Set X) → X) ⁻¹' P, (Gᶜ : Set X))) p +
        integralSingularHomologyMap 1 (⟨Subtype.val, continuous_subtype_val⟩ :
          C(((↑) : (Gᶜ : Set X) → X) ⁻¹' Q, (Gᶜ : Set X))) q = a := by
  have hco := hGc.isOpen_compl.isOpenEmbedding_subtypeVal
  have hcover' : ((↑) : (Gᶜ : Set X) → X) ⁻¹' P ∪ Subtype.val ⁻¹' Q = univ := by
    rw [← preimage_union, hcover, preimage_univ]
  have hmeet' : ((↑) : (Gᶜ : Set X) → X) ⁻¹' P ∩ Subtype.val ⁻¹' Q =
      Set.range (fun b : e ⁻¹' Gᶜ => (⟨e b.val, b.property⟩ : (Gᶜ : Set X))) := by
    rw [← preimage_inter, hmeet]
    ext x
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨⟨b, show e b ∈ Gᶜ from hb.symm ▸ x.property⟩, Subtype.ext hb⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b.val, rfl⟩
  have hPcl' : closure (((↑) : (Gᶜ : Set X) → X) ⁻¹' P \ Subtype.val ⁻¹' Q) =
      Subtype.val ⁻¹' P := by
    rw [← preimage_sdiff, ← hco.isOpenMap.preimage_closure_eq_closure_preimage
      continuous_subtype_val, hPcl]
  have hQcl' : closure (((↑) : (Gᶜ : Set X) → X) ⁻¹' Q \ Subtype.val ⁻¹' P) =
      Subtype.val ⁻¹' Q := by
    rw [← preimage_sdiff, ← hco.isOpenMap.preimage_closure_eq_closure_preimage
      continuous_subtype_val, hQcl]
  exact (c.complementRestriction hGc hG).exists_integralFirstHomology_sum_of_collared_closed_cover
    hcover' hmeet' hPcl' hQcl' a

end DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CollaredHomologyGeneration.lean ======
