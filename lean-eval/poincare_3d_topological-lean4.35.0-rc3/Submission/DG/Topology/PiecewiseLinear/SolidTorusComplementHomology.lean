-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/Algebra/PushoutHomologyProduct.lean, DifferentialGeometry/Topology/Homology/MayerVietorisProduct.lean, DifferentialGeometry/Topology/Homology/CollaredCoverProduct.lean, DifferentialGeometry/Topology/PiecewiseLinear/TorusBicollar.lean, DifferentialGeometry/Topology/PiecewiseLinear/SolidTorusComplementHomology.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Homology.SmallChains.IntersectionPreimage
import Submission.DG.External.CanonicalTopology.Topology.Homology.Integral
import Submission.DG.Topology.Connected.CollaredCover
import Submission.DG.External.CanonicalTopology.Topology.Homology.Homotopy
import Submission.DG.Topology.PiecewiseLinear.BoundaryCollarHomotopy
import Submission.DG.Topology.PiecewiseLinear.BicollarEmbedding
import Submission.DG.Topology.PiecewiseLinear.ExistsCombinatorialTriangulation
import Mathlib.Analysis.Normed.Module.Connected
import Submission.DG.Topology.PiecewiseLinear.ExistsGeneralPositionSolidTorusRelative

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/Algebra/PushoutHomologyProduct.lean ======
section


open CategoryTheory CategoryTheory.Limits

namespace DifferentialGeometry.HomologicalComplex

variable {k : Type*} [Ring k] {ι : Type*} {c : ComplexShape ι}
  {W X Y Z : HomologicalComplex (ModuleCat k) c}
  {f : W ⟶ X} {g : W ⟶ Y} {r : X ⟶ Z} {s : Y ⟶ Z}

theorem bijective_homologyMap_pair_of_pushout (sq : IsPushout f g r s) [Mono f]
    (i j : ι) (hij : c.Rel i j) (hi : Subsingleton (Z.homology i))
    (hj : Subsingleton (Z.homology j)) :
    Function.Bijective (fun a : W.homology j =>
      (_root_.HomologicalComplex.homologyMap f j a,
        _root_.HomologicalComplex.homologyMap g j a)) := by
  let S := DifferentialGeometry.ShortComplex.pushoutShortComplex sq
  have hS := DifferentialGeometry.ShortComplex.pushoutShortExact sq
  have hδ : hS.δ i j hij = 0 := by
    let _ := hi
    exact (ModuleCat.isZero_of_subsingleton (Z.homology i)).eq_of_src _ _
  have hmono : Mono (_root_.HomologicalComplex.homologyMap S.f j) :=
    (hS.homology_exact₁ i j hij).mono_g hδ
  constructor
  · intro a b hab
    apply (ModuleCat.mono_iff_injective _).mp hmono
    have hfst := congrArg Prod.fst hab
    have hsnd := congrArg Prod.snd hab
    dsimp only at hfst hsnd
    change _root_.HomologicalComplex.homologyMap (biprod.lift f (-g)) j a =
      _root_.HomologicalComplex.homologyMap (biprod.lift f (-g)) j b
    simp only [biprod.lift_eq, _root_.HomologicalComplex.homologyMap_add,
      _root_.HomologicalComplex.homologyMap_comp,
      _root_.HomologicalComplex.homologyMap_neg]
    change _root_.HomologicalComplex.homologyMap (biprod.inl : X ⟶ X ⊞ Y) j
        (_root_.HomologicalComplex.homologyMap f j a) +
      _root_.HomologicalComplex.homologyMap (biprod.inr : Y ⟶ X ⊞ Y) j
        (-(_root_.HomologicalComplex.homologyMap g j a)) =
      _root_.HomologicalComplex.homologyMap (biprod.inl : X ⟶ X ⊞ Y) j
        (_root_.HomologicalComplex.homologyMap f j b) +
      _root_.HomologicalComplex.homologyMap (biprod.inr : Y ⟶ X ⊞ Y) j
        (-(_root_.HomologicalComplex.homologyMap g j b))
    rw [hfst, hsnd]
  · rintro ⟨x, y⟩
    obtain ⟨a, ha, hb⟩ := exists_homology_preimage_of_pushout_eq sq j x y (hj.elim _ _)
    exact ⟨a, Prod.ext ha hb⟩

end DifferentialGeometry.HomologicalComplex
end
-- ====== end DifferentialGeometry/Topology/Homology/Algebra/PushoutHomologyProduct.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/MayerVietorisProduct.lean ======
section


open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace DifferentialGeometry.Topology

theorem bijective_integralSingularHomologyMap_intersection
    {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ) (n : ℕ)
    (hn : Subsingleton (integralSingularHomology n X))
    (hn' : Subsingleton (integralSingularHomology (n + 1) X)) :
    Function.Bijective (fun a : integralSingularHomology n (U ∩ V : Set X) =>
      (integralSingularHomologyMap n
        (⟨inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩ :
          C((U ∩ V : Set X), U)) a,
      integralSingularHomologyMap n
        (⟨inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ :
          C((U ∩ V : Set X), V)) a)) := by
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
  have hsmall (k : ℕ) (hk : Subsingleton (integralSingularHomology k X)) :
      Subsingleton (((Homology.smallSingularSimplices T F : SSet).chainComplex R).homology k) := by
    let e := Homology.smallChainHomologyIso T F R hopen hcov k
    refine ⟨fun a b => (ModuleCat.mono_iff_injective e.hom).mp inferInstance ?_⟩
    exact hk.elim _ _
  let _ : Mono (Homology.subspaceInclusion T
      (show U ∩ V ⊆ U from inter_subset_left)) :=
    (TopCat.mono_iff_injective _).mpr (inclusion_injective inter_subset_left)
  let _ : Mono (SSet.chainComplexMap (TopCat.toSSet.map
      (Homology.subspaceInclusion T (show U ∩ V ⊆ U from inter_subset_left))) R) := by
    unfold SSet.chainComplexMap
    infer_instance
  exact DifferentialGeometry.HomologicalComplex.bijective_homologyMap_pair_of_pushout
    (Homology.subspaceSmallChainSquare T U V R) (n + 1) n rfl (hsmall (n + 1) hn') (hsmall n hn)

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Homology/MayerVietorisProduct.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/CollaredCoverProduct.lean ======
section


open Set
open scoped ContinuousMap

namespace DifferentialGeometry.Topology

private noncomputable def collarZeroHomotopyEquiv
    {C X : Type} [TopologicalSpace C] [TopologicalSpace X] {e : C → X}
    (c : ThreeManifold.TwoSidedCollar e) : C ≃ₕ c.range := by
  let q : (C × ℝ) ≃ₕ C :=
    { toFun := ⟨Prod.fst, continuous_fst⟩
      invFun := ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩
      left_inv := ⟨{
        toFun := fun p => (p.2.1, p.1.val * p.2.2)
        continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_snd.comp continuous_snd))
        map_zero_left := by intro x; simp
        map_one_left := by intro x; simp }⟩
      right_inv := ContinuousMap.Homotopic.refl _ }
  exact q.symm.trans c.homeomorphRange.toHomotopyEquiv

theorem bijective_integralSingularHomologyMap_pair_of_collared_closed_cover
    {X : Type} [TopologicalSpace X] {P Q C : Set X} [ConnectedSpace C]
    (c : ThreeManifold.TwoSidedCollar (Subtype.val : C → X))
    (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = C)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q) (n : ℕ)
    (hn : Subsingleton (integralSingularHomology n X))
    (hn' : Subsingleton (integralSingularHomology (n + 1) X)) :
    Function.Bijective (fun a : integralSingularHomology n C =>
      (integralSingularHomologyMap n
        (⟨inclusion (hmeet.symm.subset.trans inter_subset_left), continuous_inclusion _⟩ :
          C(C, P)) a,
      integralSingularHomologyMap n
        (⟨inclusion (hmeet.symm.subset.trans inter_subset_right), continuous_inclusion _⟩ :
          C(C, Q)) a)) := by
  have hmeet' : P ∩ Q = Set.range (Subtype.val : C → X) := by
    rw [Subtype.range_coe]
    exact hmeet
  have hP : IsClosed P := hPcl ▸ isClosed_closure
  have hQ : IsClosed Q := hQcl ▸ isClosed_closure
  have hPf : frontier P = Set.range (Subtype.val : C → X) :=
    (frontier_eq_inter_of_closure_sdiff_eq hcover hPcl hQcl).trans hmeet'
  have hQf : frontier Q = Set.range (Subtype.val : C → X) :=
    (frontier_eq_inter_of_closure_sdiff_eq ((union_comm _ _).trans hcover) hQcl hPcl).trans
      ((inter_comm _ _).trans hmeet')
  obtain ⟨d, -, hdP, hdQ, hUV, hI⟩ :=
    c.exists_open_cover_of_closed_cover hcover hmeet' hPcl hQcl
  let U := d.domainNeighborhood P
  let V := d.reverse.domainNeighborhood Q
  let f : C(C, P) := ⟨inclusion (hmeet.symm.subset.trans inter_subset_left),
    continuous_inclusion _⟩
  let g : C(C, Q) := ⟨inclusion (hmeet.symm.subset.trans inter_subset_right),
    continuous_inclusion _⟩
  let i : C((U ∩ V : Set X), U) := ⟨inclusion inter_subset_left, continuous_inclusion _⟩
  let j : C((U ∩ V : Set X), V) := ⟨inclusion inter_subset_right, continuous_inclusion _⟩
  let eP := integralSingularHomologyHomotopyEquiv n
    (d.domainHomotopyEquiv hP hPf.subset hdP)
  let eQ := integralSingularHomologyHomotopyEquiv n
    (d.reverse.domainHomotopyEquiv hQ hQf.subset hdQ)
  let q : C ≃ₕ (U ∩ V : Set X) :=
    (collarZeroHomotopyEquiv d).trans (Homeomorph.setCongr hI.symm).toHomotopyEquiv
  let eC := integralSingularHomologyHomotopyEquiv n q
  have hif : i.comp q.toFun = (d.domainInclusion hP hPf.subset).comp f := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    exact d.zero_eq x
  have hjg : j.comp q.toFun = (d.reverse.domainInclusion hQ hQf.subset).comp g := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    exact d.zero_eq x
  have hf (a : integralSingularHomology n C) :
      integralSingularHomologyMap n i (eC a) = eP (integralSingularHomologyMap n f a) := by
    change (integralSingularHomologyMap n i).comp
        (integralSingularHomologyMap n q.toFun) a =
      (integralSingularHomologyMap n (d.domainInclusion hP hPf.subset)).comp
        (integralSingularHomologyMap n f) a
    rw [← integralSingularHomologyMap_comp, ← integralSingularHomologyMap_comp, hif]
  have hg (a : integralSingularHomology n C) :
      integralSingularHomologyMap n j (eC a) = eQ (integralSingularHomologyMap n g a) := by
    change (integralSingularHomologyMap n j).comp
        (integralSingularHomologyMap n q.toFun) a =
      (integralSingularHomologyMap n (d.reverse.domainInclusion hQ hQf.subset)).comp
        (integralSingularHomologyMap n g) a
    rw [← integralSingularHomologyMap_comp, ← integralSingularHomologyMap_comp, hjg]
  have hbij := bijective_integralSingularHomologyMap_intersection
    (d.isOpen_domainNeighborhood P) (d.reverse.isOpen_domainNeighborhood Q) hUV n hn hn'
  constructor
  · intro a b hab
    apply eC.injective
    apply hbij.1
    apply Prod.ext
    · change integralSingularHomologyMap n i (eC a) =
        integralSingularHomologyMap n i (eC b)
      exact (hf a).trans ((congrArg eP (congrArg Prod.fst hab)).trans (hf b).symm)
    · change integralSingularHomologyMap n j (eC a) =
        integralSingularHomologyMap n j (eC b)
      exact (hg a).trans ((congrArg eQ (congrArg Prod.snd hab)).trans (hg b).symm)
  · rintro ⟨a, b⟩
    obtain ⟨z, hz⟩ := hbij.2 (eP a, eQ b)
    obtain ⟨w, rfl⟩ := eC.surjective z
    refine ⟨w, Prod.ext (eP.injective ?_) (eQ.injective ?_)⟩
    · exact (hf w).symm.trans (congrArg Prod.fst hz)
    · exact (hg w).symm.trans (congrArg Prod.snd hz)

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Homology/CollaredCoverProduct.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TorusBicollar.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLTorus.isBicollared {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : IsPLTorus T) : IsBicollared T := by
  obtain ⟨L, hLfin, hLcomb, hLc, hLspace⟩ := hT.exists_combinatorial_triangulation
  let _ : Finite L.faces := hLfin.to_subtype
  have hpoly : IsPolyhedralManifold (n := 3) 2 T := by
    have hLt : L.space ⊆
        (chartAt (EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 3))).target := by
      rw [chartAt_self_eq]
      exact subset_univ _
    have h : IsPolyhedralManifold (n := 3) 2
        ((chartAt (EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 3))).symm ''
          L.space) :=
      ⟨⟨3, chartPieceOfComplex _ (chart_mem_atlas _ _) L hLt⟩, hLcomb⟩
    rw [← hLspace]
    simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, image_id] using h
  exact hpoly.isBicollared (hpoly.isTwoSided (hLspace ▸ hLc))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TorusBicollar.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SolidTorusComplementHomology.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem closure_interior_of_combinatorial_solid_torus {S : Set E3}
    (hS : IsCombinatorialSolidTorus S) : closure (interior S) = S := by
  apply Subset.antisymm (closure_minimal interior_subset hS.isPolyhedron.isClosed)
  obtain ⟨-, n, -, C, -, hCS, hC, -⟩ := hS
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hCS.symm ▸ hx)
  have hCi : (C i).space ⊆ S := (subset_iUnion _ i).trans hCS.subset
  exact closure_mono (interior_mono hCi) ((hC i).closure_interior.symm ▸ hi)

theorem IsCombinatorialSolidTorus.exists_collared_exterior_cover
    {S : Set E3} (hS : IsCombinatorialSolidTorus S) :
    ∃ c : ThreeManifold.TwoSidedCollar (Subtype.val : frontier S → E3),
      S ∪ (interior S)ᶜ = univ ∧ S ∩ (interior S)ᶜ = frontier S ∧
      closure (S \ (interior S)ᶜ) = S ∧
      closure ((interior S)ᶜ \ S) = (interior S)ᶜ ∧
      (∀ p : frontier S × ℝ, c.toFun p ∈ S ↔ p.2 ≤ 0) ∧
      (∀ p : frontier S × ℝ, c.reverse.toFun p ∈ (interior S)ᶜ ↔ p.2 ≤ 0) := by
  have hT := hS.isPLTorus_frontier
  obtain ⟨L, -, -, hLc, hLT⟩ := hT.exists_combinatorial_triangulation
  let _ : ConnectedSpace (frontier S) :=
    isConnected_iff_connectedSpace.mp (hLT ▸ hLc)
  obtain ⟨c⟩ := hT.isBicollared
  have hcover : S ∪ (interior S)ᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ interior S
    · exact Or.inl (interior_subset hx)
    · exact Or.inr hx
  have hmeet : S ∩ (interior S)ᶜ = frontier S :=
    hS.isPolyhedron.isClosed.frontier_eq.symm
  have hScl : closure (S \ (interior S)ᶜ) = S := by
    rw [Set.sdiff_compl, inter_eq_right.mpr interior_subset]
    exact closure_interior_of_combinatorial_solid_torus hS
  have hEcl : closure ((interior S)ᶜ \ S) = (interior S)ᶜ := by
    have heq : (interior S)ᶜ \ S = Sᶜ := by
      ext x
      exact ⟨fun hx => hx.2, fun hx => ⟨fun hi => hx (interior_subset hi), hx⟩⟩
    rw [heq, closure_compl]
  have hmeet' : S ∩ (interior S)ᶜ = Set.range (Subtype.val : frontier S → E3) := by
    rw [Subtype.range_coe]
    exact hmeet
  obtain ⟨d, -, hdS, hdE, -, -⟩ :=
    c.exists_open_cover_of_closed_cover hcover hmeet' hScl hEcl
  exact ⟨d, hcover, hmeet, hScl, hEcl, hdS, hdE⟩

theorem IsCombinatorialSolidTorus.bijective_integralSingularHomologyMap_frontier_pair
    {S : Set E3} (hS : IsCombinatorialSolidTorus S) :
    Function.Bijective (fun a : integralSingularHomology 1 (frontier S) =>
      (integralSingularHomologyMap 1
        (⟨inclusion hS.isPolyhedron.isClosed.frontier_subset, continuous_inclusion _⟩ :
          C(frontier S, S)) a,
      integralSingularHomologyMap 1
        (⟨inclusion (show frontier S ⊆ (interior S)ᶜ from fun _ hx => hx.2),
          continuous_inclusion _⟩ : C(frontier S, ((interior S)ᶜ : Set E3))) a)) := by
  obtain ⟨L, -, -, hLc, hLT⟩ := hS.isPLTorus_frontier.exists_combinatorial_triangulation
  let _ : ConnectedSpace (frontier S) :=
    isConnected_iff_connectedSpace.mp (hLT ▸ hLc)
  obtain ⟨c, hcover, hmeet, hScl, hEcl, -, -⟩ := hS.exists_collared_exterior_cover
  exact bijective_integralSingularHomologyMap_pair_of_collared_closed_cover
    c hcover hmeet hScl hEcl 1
    (integralSingularHomology_subsingleton_of_contractible 1 one_ne_zero E3)
    (integralSingularHomology_subsingleton_of_contractible 2 (by omega) E3)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SolidTorusComplementHomology.lean ======
