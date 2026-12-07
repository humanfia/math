-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/BallInteriorContractible.lean, DifferentialGeometry/Topology/PiecewiseLinear/TubePairSimplyConnected.lean, DifferentialGeometry/Topology/PiecewiseLinear/TowerSurfaceComponentDeletion.lean, DifferentialGeometry/Topology/PiecewiseLinear/ManifoldComponentComplement.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerSurfaceClosed.lean, DifferentialGeometry/Topology/PiecewiseLinear/SurfaceRelativeExterior.lean, DifferentialGeometry/Topology/PiecewiseLinear/EmptyBoundaryManifold.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceClosedNonseparation.lean, DifferentialGeometry/Topology/PiecewiseLinear/CollaredTraceRemoval.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceComponentComplement.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceClosedDeletion.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Convex.Contractible
import Submission.DG.Topology.PiecewiseLinear.BallRegularClosed
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Submission.DG.Topology.PiecewiseLinear.TubePairInterior
import Submission.DG.Topology.PiecewiseLinear.CanonicalSurfaceState
import Submission.DG.Topology.PiecewiseLinear.ComponentComplement
import Submission.DG.Topology.PiecewiseLinear.BoundaryInvariance
import Submission.DG.Topology.PiecewiseLinear.MobiusEmbedding
import Submission.DG.Topology.PiecewiseLinear.SurfaceBicollarSubspace
import Submission.DG.Topology.PiecewiseLinear.SurfaceRegionInSolidTorus
import Submission.DG.Topology.PiecewiseLinear.ManifoldSubdivision
import Submission.DG.Topology.PiecewiseLinear.CanonicalTowerCarrierTorus
import Submission.DG.Topology.PiecewiseLinear.CollaredTraceLocality
import Submission.DG.Topology.PiecewiseLinear.CanonicalSurfaceClosedTraces
import Submission.DG.Topology.Connected.SeparatingComponent

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BallInteriorContractible.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLBall.contractibleSpace_interior_of_finrank {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) {P : Set E} (hP : IsPLBall (n + 1) P) :
    ContractibleSpace (interior P) := by
  classical
  obtain ⟨f, hf⟩ := hP
  have hP : IsPLBall (n + 1) P := ⟨f, hf⟩
  obtain ⟨K, hKfin, hKP⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hfK : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) K.space := hKP.symm ▸ hf
  have hK : IsPLBall (n + 1) K.space := ⟨f, hfK⟩
  have hboundary : f '' stdSimplexBoundary (n + 1) = frontier P := by
    rw [← hKP, frontier_space_eq_boundaryComplex_space_of_finrank hdim K
      hK.isCombinatorialManifoldWithBoundary,
      boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex K hfK,
      simplexBoundary_stdVertices_space]
  have himage : f '' openSimplex (stdVertices n) = interior P := by
    rw [hf.image_openSimplex_stdVertices, hboundary, hP.isPolyhedron.isClosed.frontier_eq,
      sdiff_sdiff_cancel_left interior_subset]
  have hfull : IsEmbedding ((Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))).domRestrict f) :=
    Topology.IsEmbedding.subtypeVal.comp hf.homeomorph.isEmbedding
  have hopen : IsEmbedding ((openSimplex (stdVertices n)).domRestrict f) :=
    hfull.comp (Topology.IsEmbedding.inclusion openSimplex_stdVertices_subset_stdSimplex)
  let e : openSimplex (stdVertices n) ≃ₜ interior P := hopen.toHomeomorph.trans
    (Homeomorph.setCongr ((Set.range_domRestrict f _).trans himage))
  let _ : ContractibleSpace (openSimplex (stdVertices n)) :=
    (convex_openSimplex (stdVertices n)).contractibleSpace
      ⟨stdCenter n, stdCenter_mem_openSimplex n⟩
  exact e.symm.contractibleSpace

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BallInteriorContractible.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TubePairSimplyConnected.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
  {D Dbd : Finset E3 → Set E3} {h : E3 → E3} {u v : E3}

open Classical in
theorem IsTube.contractibleSpace_interior_image_pair (ht : IsTube K N C D Dbd h N')
    (hu : u ∈ K.vertices) (hv : v ∈ K.vertices) (huv : u ≠ v)
    (he : ({u, v} : Finset E3) ∈ K.faces) :
    ContractibleSpace (interior (h '' C u ∪ h '' C v)) := by
  have hball := ht.isPLBall_dualCell_pair hu hv huv he
  have hsub : C u ∪ C v ⊆ N := union_subset (ht.dualCell_subset hu) (ht.dualCell_subset hv)
  let _ : CompactSpace ↥(C u ∪ C v) := isCompact_iff_compactSpace.mp hball.isPolyhedron.isCompact
  let _ : ContractibleSpace (interior (C u ∪ C v)) :=
    hball.contractibleSpace_interior_of_finrank (by simp)
  have hc : Continuous ((C u ∪ C v).domRestrict h) := (ht.continuousOn.mono hsub).domRestrict
  have hi : Function.Injective ((C u ∪ C v).domRestrict h) := fun x y hxy =>
    Subtype.ext (ht.injOn (hsub x.property) (hsub y.property) hxy)
  have hfull : IsEmbedding ((C u ∪ C v).domRestrict h) := (hc.isClosedEmbedding hi).isEmbedding
  have hopen : IsEmbedding ((interior (C u ∪ C v)).domRestrict h) :=
    hfull.comp (Topology.IsEmbedding.inclusion interior_subset)
  have himage : h '' interior (C u ∪ C v) = interior (h '' C u ∪ h '' C v) := by
    rw [← image_union, interior_image_eq_image_interior_of_isCompact hball.isPolyhedron.isCompact
      (ht.continuousOn.mono hsub) (ht.injOn.mono hsub)]
  let e : interior (C u ∪ C v) ≃ₜ interior (h '' C u ∪ h '' C v) :=
    hopen.toHomeomorph.trans (Homeomorph.setCongr ((Set.range_domRestrict h _).trans himage))
  exact e.symm.contractibleSpace

open Classical in
theorem IsTube.simplyConnectedSpace_interior_image_pair (ht : IsTube K N C D Dbd h N')
    (hu : u ∈ K.vertices) (hv : v ∈ K.vertices) (huv : u ≠ v)
    (he : ({u, v} : Finset E3) ∈ K.faces) :
    SimplyConnectedSpace (interior (h '' C u ∪ h '' C v)) := by
  let _ := ht.contractibleSpace_interior_image_pair hu hv huv he
  infer_instance

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TubePairSimplyConnected.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TowerSurfaceComponentDeletion.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def IsTypeOneDeletion (I H K C R X X' F : Set E3) : Prop :=
  X = C ∪ R ∧ Disjoint C R ∧ IsClosed (((↑) : I → E3) ⁻¹' C) ∧
    IsClosed (((↑) : I → E3) ⁻¹' R) ∧
    ¬ Separates (((↑) : I → E3) ⁻¹' C) (((↑) : I → E3) ⁻¹' H)
      (((↑) : I → E3) ⁻¹' K) ∧
    X' = R ∧ IsSeparatorIn I X' H K ∧ X' ∩ F = X ∩ F

theorem towerSurface_update_eq_sdiff (T L : ℤ → Set E3) (P' : E3) (i : ℤ) (C : Set E3)
    (hCT : ∀ j, Disjoint C (T (2 * j)))
    (hCL : ∀ j, j ≠ i → Disjoint C (L j)) (hP : P' ∉ C) :
    towerSurface T (Function.update L i (L i \ C)) P' = towerSurface T L P' \ C := by
  classical
  ext x
  constructor
  · rintro (hx | hxP)
    · obtain ⟨j, hxT | hxL⟩ := mem_iUnion.mp hx
      · exact ⟨Or.inl (mem_iUnion.mpr ⟨j, Or.inl hxT⟩), disjoint_left.mp (hCT j).symm hxT⟩
      · by_cases hji : j = i
        · subst j
          rw [Function.update_self] at hxL
          exact ⟨Or.inl (mem_iUnion.mpr ⟨i, Or.inr hxL.1⟩), hxL.2⟩
        · rw [Function.update_of_ne hji] at hxL
          exact ⟨Or.inl (mem_iUnion.mpr ⟨j, Or.inr hxL⟩),
            disjoint_left.mp (hCL j hji).symm hxL⟩
    · exact ⟨Or.inr hxP, fun hxC => hP (hxP ▸ hxC)⟩
  · rintro ⟨hx | hxP, hxC⟩
    · obtain ⟨j, hxT | hxL⟩ := mem_iUnion.mp hx
      · exact Or.inl (mem_iUnion.mpr ⟨j, Or.inl hxT⟩)
      · apply Or.inl
        refine mem_iUnion.mpr ⟨j, Or.inr ?_⟩
        by_cases hji : j = i
        · subst j
          rw [Function.update_self]
          exact ⟨hxL, hxC⟩
        · rwa [Function.update_of_ne hji]
    · exact Or.inr hxP

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TowerSurfaceComponentDeletion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ManifoldComponentComplement.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCombinatorialManifoldWithBoundary.exists_component_complement [d : DecidableEq E]
    {n : ℕ} (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) (hKo : IsOrientable (n + 1) K)
    (c₀ : ConnectedComponents K.space) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (hRfin : R.faces.Finite),
      letI := hRfin.to_subtype
      IsCombinatorialManifoldWithBoundary (n + 1) R ∧ IsOrientable (n + 1) R ∧
      R.space = K.space \ (PiecewiseLinear.connectedComponentComplex K c₀).space ∧
      (boundaryComplex (n + 1) R).space =
        (boundaryComplex (n + 1) K).space \ (PiecewiseLinear.connectedComponentComplex K c₀).space ∧
      (∃ e : {c : ConnectedComponents K.space // c ≠ c₀} ≃ ConnectedComponents R.space,
        ∀ c, (PiecewiseLinear.connectedComponentComplex R (e c)).space =
          (PiecewiseLinear.connectedComponentComplex K c).space) ∧
      Nat.card (ConnectedComponents R.space) + 1 = Nat.card (ConnectedComponents K.space) := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  obtain ⟨R, hRfin, hRspace, ⟨e, he⟩, hcard⟩ := exists_polyhedral_component_complement K c₀
  let _ : Finite R.faces := hRfin.to_subtype
  let _ (c : ConnectedComponents K.space) :
      Finite (PiecewiseLinear.connectedComponentComplex K c).faces :=
    (connectedComponentComplex_faces_finite K c).to_subtype
  let _ (c : ConnectedComponents R.space) :
      Finite (PiecewiseLinear.connectedComponentComplex R c).faces :=
    (connectedComponentComplex_faces_finite R c).to_subtype
  have hf (c : {c : ConnectedComponents K.space // c ≠ c₀}) :
      IsPLHomeomorphOn (id : E → E) (PiecewiseLinear.connectedComponentComplex K c).space
        (PiecewiseLinear.connectedComponentComplex R (e c)).space := by
    rw [he c]
    exact (isPolyhedron_space (PiecewiseLinear.connectedComponentComplex K c)).isPLHomeomorphOn_id
  have hcc (c : {c : ConnectedComponents K.space // c ≠ c₀}) :
      IsCombinatorialManifoldWithBoundary (n + 1)
        (PiecewiseLinear.connectedComponentComplex R (e c)) :=
    (hK.connectedComponentComplex c).of_isPLHomeomorphOn (hf c)
  have hR : IsCombinatorialManifoldWithBoundary (n + 1) R := by
    intro v hv
    have hvR : v ∈ R.space := R.subset_space hv (Finset.mem_singleton_self v)
    let p : R.space := ⟨v, hvR⟩
    have hc : IsCombinatorialManifoldWithBoundary (n + 1)
        (PiecewiseLinear.connectedComponentComplex R (ConnectedComponents.mk p)) := by
      simpa only [e.apply_symm_apply] using hcc (e.symm (ConnectedComponents.mk p))
    rw [connectedComponentComplex_mk] at hc
    have hvc : v ∈ connectedComponentIn R.space v := mem_connectedComponentIn hvR
    have hvC : {v} ∈ (restrict R (connectedComponentIn R.space v)).faces := by
      refine ⟨hv, ?_⟩
      simpa only [Finset.coe_singleton, convexHull_singleton, singleton_subset_iff] using hvc
    have hlink := hc v hvC
    rwa [geometricLink_restrict_connectedComponentIn R hvc] at hlink
  have hboundary (x : E) (hxR : x ∈ R.space) :
      x ∈ (boundaryComplex (n + 1) R).space ↔ x ∈ (boundaryComplex (n + 1) K).space := by
    let p : R.space := ⟨x, hxR⟩
    let c := e.symm (ConnectedComponents.mk p)
    have hxC : x ∈ (PiecewiseLinear.connectedComponentComplex R (e c)).space := by
      dsimp only [c]
      rw [e.apply_symm_apply, connectedComponentComplex_mk, restrict_connectedComponentIn_space]
      exact mem_connectedComponentIn hxR
    have hxKc : x ∈ (PiecewiseLinear.connectedComponentComplex K c).space := (he c).subset hxC
    have hB : (boundaryComplex (n + 1) (PiecewiseLinear.connectedComponentComplex R (e c))).space =
        (boundaryComplex (n + 1) (PiecewiseLinear.connectedComponentComplex K c)).space := by
      simpa only [image_id] using boundaryComplex_space_of_isPLHomeomorphOn
        (PiecewiseLinear.connectedComponentComplex K c)
        (PiecewiseLinear.connectedComponentComplex R (e c))
        (hK.connectedComponentComplex c) (hf c)
    rw [boundaryComplex_space_connectedComponentComplex,
      boundaryComplex_space_connectedComponentComplex] at hB
    exact ⟨fun hx => (hB.subset ⟨hx, hxC⟩).1, fun hx => (hB.symm.subset ⟨hx, hxKc⟩).1⟩
  refine ⟨R, hRfin, hR, hKo.of_space_subset K R (hRspace.subset.trans sdiff_subset) hK hR,
    hRspace, ?_, ⟨e, he⟩, hcard⟩
  ext x
  constructor
  · intro hx
    have hxR := boundaryComplex_space_subset (n + 1) R hx
    exact ⟨(hboundary x hxR).mp hx, (hRspace.subset hxR).2⟩
  · rintro ⟨hx, hxc⟩
    have hxR := hRspace.symm.subset ⟨boundaryComplex_space_subset (n + 1) K hx, hxc⟩
    exact (hboundary x hxR).mpr hx

theorem IsCombinatorialManifoldWithBoundary.exists_closed_component_complement [DecidableEq E]
    {n : ℕ} (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) (hKo : IsOrientable (n + 1) K)
    (c₀ : ConnectedComponents K.space)
    (hclosed :
      (boundaryComplex (n + 1) (PiecewiseLinear.connectedComponentComplex K c₀)).space = ∅) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (hRfin : R.faces.Finite),
      letI := hRfin.to_subtype
      IsCombinatorialManifoldWithBoundary (n + 1) R ∧ IsOrientable (n + 1) R ∧
      R.space = K.space \ (PiecewiseLinear.connectedComponentComplex K c₀).space ∧
      (boundaryComplex (n + 1) R).space = (boundaryComplex (n + 1) K).space ∧
      (∃ e : {c : ConnectedComponents K.space // c ≠ c₀} ≃ ConnectedComponents R.space,
        ∀ c, (PiecewiseLinear.connectedComponentComplex R (e c)).space =
          (PiecewiseLinear.connectedComponentComplex K c).space) ∧
      Nat.card (ConnectedComponents R.space) + 1 = Nat.card (ConnectedComponents K.space) := by
  obtain ⟨R, hRfin, hR, hRo, hRspace, hRb, he, hcard⟩ :=
    hK.exists_component_complement K hKo c₀
  let _ : Finite R.faces := hRfin.to_subtype
  have hdis : Disjoint (boundaryComplex (n + 1) K).space
      (PiecewiseLinear.connectedComponentComplex K c₀).space :=
    disjoint_iff_inter_eq_empty.mpr
      ((boundaryComplex_space_connectedComponentComplex (n + 1) K c₀).symm.trans hclosed)
  exact ⟨R, hRfin, hR, hRo, hRspace, hRb.trans (sdiff_eq_left.mpr hdis), he, hcard⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ManifoldComponentComplement.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerSurfaceClosed.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' : E3}

theorem IsCanonicalTower.isClosed_towerSurface
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (L : ℤ → Set E3) (hL : ∀ i, IsClosed (L i))
    (hcarrier : ∀ i, L i ⊆ (φ '' S (2 * i) ∪ φ '' S (2 * i + 1)) ∪
      φ '' S (2 * (i + 1))) :
    IsClosed (((↑) : I → E3) ⁻¹' towerSurface T'' L P') := by
  have hfinite {U : Set E3} (hU : {k | (φ '' S k ∩ U).Nonempty}.Finite) :
      {i | ((T'' (2 * i) ∪ L i) ∩ U).Nonempty}.Finite := by
    have h₀ : {i : ℤ | (φ '' S (2 * i) ∩ U).Nonempty}.Finite :=
      hU.preimage (f := fun i : ℤ => 2 * i) (by
        intro a _ b _ hab
        change 2 * a = 2 * b at hab
        omega)
    have h₁ : {i : ℤ | (φ '' S (2 * i + 1) ∩ U).Nonempty}.Finite :=
      hU.preimage (f := fun i : ℤ => 2 * i + 1) (by
        intro a _ b _ hab
        change 2 * a + 1 = 2 * b + 1 at hab
        omega)
    have h₂ : {i : ℤ | (φ '' S (2 * (i + 1)) ∩ U).Nonempty}.Finite :=
      hU.preimage (f := fun i : ℤ => 2 * (i + 1)) (by
        intro a _ b _ hab
        change 2 * (a + 1) = 2 * (b + 1) at hab
        omega)
    apply ((h₀.union h₁).union h₂).subset
    rintro i ⟨x, hx, hxU⟩
    rcases hx with hxT | hxL
    · exact Or.inl (Or.inl ⟨x, htw.boundary_subset_outer _ hxT, hxU⟩)
    · rcases hcarrier i hxL with (hxLo | hxMid) | hxHi
      · exact Or.inl (Or.inl ⟨x, hxLo, hxU⟩)
      · exact Or.inl (Or.inr ⟨x, hxMid, hxU⟩)
      · exact Or.inr ⟨x, hxHi, hxU⟩
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hxP : (x : E3) ≠ P' := fun heq => hx (Or.inr heq)
  obtain ⟨U, hU, hfin⟩ := htw.locallyFinite x x.property hxP
  let F := ⋃ i ∈ {i | ((T'' (2 * i) ∪ L i) ∩ U).Nonempty}, T'' (2 * i) ∪ L i
  have hFc : IsClosed F := (hfinite hfin).isClosed_biUnion fun i _ =>
    (htw.boundary_isPolyhedron _).isClosed.union (hL i)
  have hxF : (x : E3) ∉ F := by
    intro hxF
    obtain ⟨i, -, hi⟩ := mem_iUnion₂.mp hxF
    exact hx (Or.inl (mem_iUnion.mpr ⟨i, hi⟩))
  have hnear : U ∩ Fᶜ ∩ ({P'} : Set E3)ᶜ ∈ 𝓝 (x : E3) :=
    Filter.inter_mem (Filter.inter_mem hU (hFc.isOpen_compl.mem_nhds hxF))
      (isClosed_singleton.isOpen_compl.mem_nhds hxP)
  have hpre : ((↑) : I → E3) ⁻¹' (U ∩ Fᶜ ∩ ({P'} : Set E3)ᶜ) ∈ 𝓝 x :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hnear
  apply Filter.mem_of_superset hpre
  intro y hy hyM
  rcases hyM with hyM | hyP
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hyM
    exact hy.1.2 (mem_iUnion₂.mpr ⟨i, ⟨(y : E3), hi, hy.1.1⟩, hi⟩)
  · exact hy.2 hyP

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerSurfaceClosed.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceRelativeExterior.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsCombinatorialManifold.isConnected_exterior_in_open
    (L R : Geometry.SimplicialComplex ℝ E3) [Finite L.faces] [Finite R.faces]
    (hL : IsCombinatorialManifold 2 L) (hconn : IsConnected L.space)
    {U : Set E3} (hU : IsOpen U) (hUc : IsConnected U) (hRU : R.space ⊆ U)
    (hfront : frontier R.space = L.space) (hint : (interior R.space).Nonempty)
    (hout : (U \ R.space).Nonempty) :
    IsConnected ((((↑) : U → E3) ⁻¹' R.space)ᶜ) := by
  let _ : ConnectedSpace U := isConnected_iff_connectedSpace.mp hUc
  let _ : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  let A : Set U := ((↑) : U → E3) ⁻¹' R.space
  have hAc : IsClosed A := (isPolyhedron_space R).isClosed.preimage continuous_subtype_val
  have hLU : L.space ⊆ U := hfront.symm.subset.trans
    ((isPolyhedron_space R).isClosed.frontier_subset.trans hRU)
  have hfr : frontier A = ((↑) : U → E3) ⁻¹' L.space := by
    dsimp only [A]
    rw [← hU.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
      continuous_subtype_val, hfront]
  let e : (((↑) : U → E3) ⁻¹' L.space) ≃ₜ L.space :=
    (Topology.IsEmbedding.subtypeVal : IsEmbedding ((↑) : U → E3)).homeomorphOfSubsetRange
      (by simpa only [Subtype.range_coe] using hLU)
  let _ : CompactSpace L.space := isCompact_iff_compactSpace.mp (isPolyhedron_space L).isCompact
  let _ : CompactSpace (((↑) : U → E3) ⁻¹' L.space) := e.symm.compactSpace
  have hcompact : IsCompact (((↑) : U → E3) ⁻¹' L.space) :=
    isCompact_iff_compactSpace.mpr inferInstance
  have hconnected : IsConnected (((↑) : U → E3) ⁻¹' L.space) :=
    isConnected_iff_connectedSpace.mpr
      (e.connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp hconn))
  have hAi : (interior A).Nonempty := by
    obtain ⟨x, hx⟩ := hint
    have hsub : ((↑) : U → E3) ⁻¹' interior R.space ⊆ interior A :=
      interior_maximal (preimage_mono interior_subset)
        (isOpen_interior.preimage continuous_subtype_val)
    exact ⟨⟨x, hRU (interior_subset hx)⟩, hsub hx⟩
  have hAe : Aᶜ.Nonempty := by
    obtain ⟨x, hxU, hxR⟩ := hout
    exact ⟨⟨x, hxU⟩, hxR⟩
  exact Topology.isConnected_compl_of_isBicollared_frontier hAc
    (hfr.symm ▸ hcompact) (hfr.symm ▸ hconnected) hAi hAe
    (hfr.symm ▸ hL.isBicollared_preimage_open L hconn hU hLU)

theorem IsCombinatorialManifold.not_separates_in_open_of_subset_solidTorus
    (L : Geometry.SimplicialComplex ℝ E3) [Finite L.faces]
    (hL : IsCombinatorialManifold 2 L) (hconn : IsConnected L.space)
    {U S : Set E3} (hU : IsOpen U) (hUc : IsConnected U)
    (hS : IsTopologicalSolidTorus S) (hSU : S ⊆ U) (hLS : L.space ⊆ interior S)
    {a b : E3} (haU : a ∈ U) (hbU : b ∈ U) (haS : a ∉ S) (hbS : b ∉ S) :
    ¬ Separates (((↑) : U → E3) ⁻¹' L.space) (((↑) : U → E3) ⁻¹' {a})
      (((↑) : U → E3) ⁻¹' {b}) := by
  classical
  obtain ⟨R, hRfin, -, -, hfront, -, hRi, -, hRS⟩ :=
    hL.exists_filling_interior_solidTorus L hconn hS hLS
  let _ : Finite R.faces := hRfin.to_subtype
  have hRU : R.space ⊆ U := hRS.trans (interior_subset.trans hSU)
  have haR : a ∉ R.space := fun hx => haS (interior_subset (hRS hx))
  have hbR : b ∉ R.space := fun hx => hbS (interior_subset (hRS hx))
  have hext := hL.isConnected_exterior_in_open L R hconn hU hUc hRU hfront hRi.nonempty
    ⟨a, haU, haR⟩
  have hLR : L.space ⊆ R.space := hfront.symm.subset.trans
    (isPolyhedron_space R).isClosed.frontier_subset
  let a' : U := ⟨a, haU⟩
  let b' : U := ⟨b, hbU⟩
  have ha' : a' ∈ (((↑) : U → E3) ⁻¹' R.space)ᶜ := haR
  have hb' : b' ∈ (((↑) : U → E3) ⁻¹' R.space)ᶜ := hbR
  have hsame : b' ∈ connectedComponentIn ((((↑) : U → E3) ⁻¹' L.space)ᶜ) a' :=
    hext.isPreconnected.subset_connectedComponentIn ha'
      (compl_subset_compl.mpr (preimage_mono hLR)) hb'
  intro hsep
  exact hsep.not_mem_connectedComponentIn (show a' ∈ ((↑) : U → E3) ⁻¹' {a} from rfl)
    (show b' ∈ ((↑) : U → E3) ⁻¹' {b} from rfl) hsame

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceRelativeExterior.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/EmptyBoundaryManifold.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsCombinatorialManifoldWithBoundary.isCombinatorialManifold_of_empty_boundary
    [d : DecidableEq E] {n : ℕ} {K : Geometry.SimplicialComplex ℝ E}
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hB : (boundaryComplex (n + 1) K).space = ∅) : IsCombinatorialManifold (n + 1) K := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  intro v hv
  rcases hK v hv with hS | hball
  · exact hS
  · have hvB : {v} ∈ (boundaryComplex (n + 1) K).faces := by
      refine ⟨hv, {v}, hv, Subset.rfl, by simp, ?_⟩
      simpa only [Finset.card_singleton, Nat.add_sub_cancel_right] using hball
    have hxB := (boundaryComplex (n + 1) K).subset_space hvB (Finset.mem_singleton_self v)
    exact (notMem_empty v (hB ▸ hxB)).elim

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/EmptyBoundaryManifold.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceClosedNonseparation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
  {D Dbd : Finset E3 → Set E3} {h : E3 → E3} {u v : E3} {W : Set E3} {P' : E3}
  {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}

open Classical in
theorem IsCanonicalSurface.closed_component_not_separates [d : DecidableEq E3]
    (ht : IsTube K N C D Dbd h N')
    (hu : u ∈ K.vertices) (hv : v ∈ K.vertices) (huv : u ≠ v)
    (he : ({u, v} : Finset E3) ∈ K.faces)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' (h '' D {u, v}) (h '' Dbd {u, v}) W
      (interior (h '' C u ∪ h '' C v)) P')
    (havoid : ∀ k : ℤ, Disjoint (φ '' S k) ({h u, h v} : Set E3))
    {X : ℤ → Geometry.SimplicialComplex ℝ E3}
    (hX : IsCanonicalSurface X (fun j => φ '' S j) T''
      (interior (h '' C u ∪ h '' C v)) P' (h u) (h v))
    (i : ℤ) (c : ConnectedComponents (X i).space)
    (hclosed : (boundaryComplex 2 (connectedComponentComplex (X i) c)).space = ∅) :
    ¬ Separates (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹'
        (connectedComponentComplex (X i) c).space)
      (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' {h u})
      (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' {h v}) := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  let _ : Finite (X i).faces := (hX.finiteFaces i).to_subtype
  let L := connectedComponentComplex (X i) c
  let _ : Finite L.faces := (connectedComponentComplex_faces_finite (X i) c).to_subtype
  have hL : IsCombinatorialManifold 2 L :=
    IsCombinatorialManifoldWithBoundary.isCombinatorialManifold_of_empty_boundary
      ((hX.manifold i).connectedComponentComplex c) hclosed
  have hLconn : IsConnected L.space := isConnected_connectedComponentComplex_space (X i) c
  have hLX : L.space ⊆ (X i).space :=
    (subset_iUnion (fun d => (connectedComponentComplex (X i) d).space) c).trans
      (iUnion_connectedComponentComplex_space (X i)).subset
  let V := (φ '' S (2 * i) ∪ φ '' S (2 * i + 1)) ∪ φ '' S (2 * (i + 1))
  have hV : IsTopologicalSolidTorus V := by
    simpa only [V, show 2 * (i + 1) = 2 * i + 2 by omega] using
      htw.outer_triple_isTopologicalSolidTorus (2 * i)
  have hVU : V ⊆ interior (h '' C u ∪ h '' C v) :=
    union_subset (union_subset (htw.subsetInterior _) (htw.subsetInterior _)) (htw.subsetInterior _)
  have hLV : L.space ⊆ interior V := hLX.trans (hX.interiorCarrier i)
  have hdis : Disjoint V ({h u, h v} : Set E3) :=
    ((havoid (2 * i)).union_left (havoid (2 * i + 1))).union_left (havoid (2 * (i + 1)))
  have huI : h u ∈ interior (h '' C u ∪ h '' C v) :=
    interior_mono subset_union_left (ht.mem_interior_image_dualCell hu)
  have hvI : h v ∈ interior (h '' C u ∪ h '' C v) :=
    interior_mono subset_union_right (ht.mem_interior_image_dualCell hv)
  exact hL.not_separates_in_open_of_subset_solidTorus L hLconn isOpen_interior
    (ht.isConnected_interior_image_pair hu hv huv (by
      exact (congrArg (fun d : DecidableEq E3 =>
        @insert E3 (Finset E3) (@Finset.instInsert E3 d) u {v} ∈ K.faces)
          (Subsingleton.elim _ _)).mp he)) hV hVU hLV huI hvI
    (fun hx => disjoint_left.mp hdis hx (Or.inl rfl))
    (fun hx => disjoint_left.mp hdis hx (Or.inr rfl))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceClosedNonseparation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CollaredTraceRemoval.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem HasFiniteCollaredTrace.sdiff_of_disjoint {L T C : Set E3}
    (h : HasFiniteCollaredTrace L T) (hC : IsClosed C) (hCT : Disjoint C T)
    (hrem : IsPolyhedron (L \ C)) : HasFiniteCollaredTrace (L \ C) T := by
  apply h.of_locally_eq hrem hC.isOpen_compl (fun x hx => disjoint_left.mp hCT.symm hx)
  ext x
  exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, hx.2⟩, hx.2⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CollaredTraceRemoval.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceComponentComplement.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' a b : E3}

theorem IsCanonicalSurface.of_closed_component_complement [DecidableEq E3]
    {X : ℤ → Geometry.SimplicialComplex ℝ E3}
    (hX : IsCanonicalSurface X (fun j => φ '' S j) T'' I P' a b)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (i : ℤ) (c : ConnectedComponents (X i).space)
    (hclosed : (boundaryComplex 2 (connectedComponentComplex (X i) c)).space = ∅)
    (R : Geometry.SimplicialComplex ℝ E3) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 2 R) (hRo : IsOrientable 2 R)
    (hRspace : R.space = (X i).space \ (connectedComponentComplex (X i) c).space)
    (hRb : (boundaryComplex 2 R).space = (boundaryComplex 2 (X i)).space)
    (hsep : IsSeparatorIn I (towerSurface T'' (fun j => (Function.update X i R j).space) P')
      {a} {b}) :
    IsCanonicalSurface (Function.update X i R) (fun j => φ '' S j) T'' I P' a b := by
  classical
  let _ : Finite (X i).faces := (hX.finiteFaces i).to_subtype
  let _ : Finite (connectedComponentComplex (X i) c).faces :=
    (connectedComponentComplex_faces_finite (X i) c).to_subtype
  let Y := Function.update X i R
  have hbasic : ∀ j, ∃ hf : (Y j).faces.Finite,
      IsCombinatorialManifoldWithBoundary 2 (Y j) ∧
        letI := hf.to_subtype; IsOrientable 2 (Y j) := by
    intro j
    by_cases hji : j = i
    · subst j
      simp only [Y, Function.update_self]
      exact ⟨Set.toFinite _, hR, hRo⟩
    · simp only [Y, Function.update_of_ne hji]
      exact ⟨hX.finiteFaces j, hX.manifold j, hX.orientable j⟩
  have hsub : ∀ j, (Y j).space ⊆ (X j).space := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [Y, Function.update_self] using hRspace.subset.trans sdiff_subset
    · simpa only [Y, Function.update_of_ne hji] using
        (Subset.rfl : (X j).space ⊆ (X j).space)
  have hCT := hX.closed_component_disjoint_even htw i c hclosed
  have hmeet (k : ℤ) : R.space ∩ T'' (2 * k) = (X i).space ∩ T'' (2 * k) := by
    rw [hRspace]
    ext x
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩,
      fun hx => ⟨⟨hx.1, disjoint_left.mp (hCT k).symm hx.2⟩, hx.2⟩⟩
  have htrace (k : ℤ) (hk : HasFiniteCollaredTrace (X i).space (T'' (2 * k))) :
      HasFiniteCollaredTrace R.space (T'' (2 * k)) := by
    rw [hRspace]
    exact hk.sdiff_of_disjoint (isPolyhedron_space (connectedComponentComplex (X i) c)).isClosed
      (hCT k) (hRspace ▸ isPolyhedron_space R)
  have hboundary : (boundaryComplex 2 R).space =
      R.space ∩ (T'' (2 * i) ∪ T'' (2 * (i + 1))) := by
    rw [hRb, hX.boundary i, inter_union_distrib_left, inter_union_distrib_left,
      hmeet i, hmeet (i + 1)]
  refine
    { finiteFaces := fun j => (hbasic j).choose
      manifold := fun j => (hbasic j).choose_spec.1
      orientable := fun j => (hbasic j).choose_spec.2
      interiorCarrier := fun j => (hsub j).trans (hX.interiorCarrier j)
      piecesDisjoint := fun j k hjk => (hX.piecesDisjoint hjk).mono (hsub j) (hsub k)
      boundary := ?_
      lowerTrace := ?_
      upperTrace := ?_
      lowerOrigin := ?_
      upperOrigin := ?_
      centerNotMem := fun j hx => hX.centerNotMem j (hsub j hx)
      subsetInterior := ?_
      separator := hsep }
  · intro j
    by_cases hji : j = i
    · subst j
      simpa only [Y, Function.update_self] using hboundary
    · simpa only [Y, Function.update_of_ne hji] using hX.boundary j
  · intro j
    by_cases hji : j = i
    · subst j
      simpa only [Y, Function.update_self] using htrace i (hX.lowerTrace i)
    · simpa only [Y, Function.update_of_ne hji] using hX.lowerTrace j
  · intro j
    by_cases hji : j = i
    · subst j
      simpa only [Y, Function.update_self] using htrace (i + 1) (hX.upperTrace i)
    · simpa only [Y, Function.update_of_ne hji] using hX.upperTrace j
  · intro j
    by_cases hji : j = i
    · subst j
      simpa only [Y, Function.update_self, traceCircles_eq_of_inter_eq (hmeet i)] using
        hX.lowerOrigin i
    · simpa only [Y, Function.update_of_ne hji] using hX.lowerOrigin j
  · intro j
    by_cases hji : j = i
    · subst j
      simpa only [Y, Function.update_self, traceCircles_eq_of_inter_eq (hmeet (i + 1))] using
        hX.upperOrigin i
    · simpa only [Y, Function.update_of_ne hji] using hX.upperOrigin j
  · intro x hx
    apply hX.subsetInterior
    rcases hx with hx | hxP
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact Or.inl (mem_iUnion.mpr ⟨j, hj.imp id (fun hy => hsub j hy)⟩)
    · exact Or.inr hxP

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceComponentComplement.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceClosedDeletion.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
  {D Dbd : Finset E3 → Set E3} {h : E3 → E3} {u v : E3} {W : Set E3} {P' : E3}
  {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}

open Classical in
theorem IsCanonicalSurface.exists_delete_closed_component [d : DecidableEq E3]
    (ht : IsTube K N C D Dbd h N')
    (hu : u ∈ K.vertices) (hv : v ∈ K.vertices) (huv : u ≠ v)
    (he : ({u, v} : Finset E3) ∈ K.faces)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' (h '' D {u, v}) (h '' Dbd {u, v}) W
      (interior (h '' C u ∪ h '' C v)) P')
    (havoid : ∀ k : ℤ, Disjoint (φ '' S k) ({h u, h v} : Set E3))
    {X : ℤ → Geometry.SimplicialComplex ℝ E3}
    (hX : IsCanonicalSurface X (fun j => φ '' S j) T''
      (interior (h '' C u ∪ h '' C v)) P' (h u) (h v))
    (i : ℤ) (c : ConnectedComponents (X i).space)
    (hclosed : (boundaryComplex 2 (connectedComponentComplex (X i) c)).space = ∅)
    {F : Set E3} (hF : Disjoint F (connectedComponentComplex (X i) c).space) :
    ∃ Y : ℤ → Geometry.SimplicialComplex ℝ E3,
      IsCanonicalSurface Y (fun j => φ '' S j) T''
        (interior (h '' C u ∪ h '' C v)) P' (h u) (h v) ∧
      (∀ j, j ≠ i → Y j = X j) ∧
      (Y i).space = (X i).space \ (connectedComponentComplex (X i) c).space ∧
      Nat.card (ConnectedComponents (Y i).space) + 1 = Nat.card (ConnectedComponents (X i).space) ∧
      IsTypeOneDeletion (interior (h '' C u ∪ h '' C v)) {h u} {h v}
        (connectedComponentComplex (X i) c).space (towerSurface T'' (fun j => (Y j).space) P')
        (towerSurface T'' (fun j => (X j).space) P')
        (towerSurface T'' (fun j => (Y j).space) P') F := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  let U := interior (h '' C u ∪ h '' C v)
  let _ : SimplyConnectedSpace U := ht.simplyConnectedSpace_interior_image_pair hu hv huv (by
    exact (congrArg (fun d : DecidableEq E3 =>
      @insert E3 (Finset E3) (@Finset.instInsert E3 d) u {v} ∈ K.faces)
        (Subsingleton.elim _ _)).mp he)
  let _ : LocallyPathConnectedSpace U := isOpen_interior.locallyPathConnectedSpace
  let _ : Finite (X i).faces := (hX.finiteFaces i).to_subtype
  let _ : Finite (connectedComponentComplex (X i) c).faces :=
    (connectedComponentComplex_faces_finite (X i) c).to_subtype
  let Z := (connectedComponentComplex (X i) c).space
  have hZsub : Z ⊆ (X i).space :=
    (subset_iUnion (fun d => (connectedComponentComplex (X i) d).space) c).trans
      (iUnion_connectedComponentComplex_space (X i)).subset
  have hCT : ∀ k, Disjoint Z (T'' (2 * k)) :=
    hX.closed_component_disjoint_even htw i c hclosed
  have hCL : ∀ j, j ≠ i → Disjoint Z (X j).space :=
    fun j hji => (hX.piecesDisjoint (Ne.symm hji)).mono_left hZsub
  have hPZ : P' ∉ Z := fun hx => hX.centerNotMem i (hZsub hx)
  obtain ⟨R, hRfin, hR, hRo, hRspace, hRb, -, hcount⟩ :=
    (hX.manifold i).exists_closed_component_complement (X i) (hX.orientable i) c hclosed
  let _ : Finite R.faces := hRfin.to_subtype
  let Y := Function.update X i R
  let M₀ := towerSurface T'' (fun j => (X j).space) P'
  let M₁ := towerSurface T'' (fun j => (Y j).space) P'
  have hYsub : ∀ j, (Y j).space ⊆ (X j).space := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [Y, Function.update_self] using hRspace.subset.trans sdiff_subset
    · simpa only [Y, Function.update_of_ne hji] using
        (Subset.rfl : (X j).space ⊆ (X j).space)
  have hYpoly : ∀ j, IsPolyhedron (Y j).space := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [Y, Function.update_self] using isPolyhedron_space R
    · simpa only [Y, Function.update_of_ne hji] using (hX.lowerTrace j).isPolyhedron
  have hMclosed : IsClosed (((↑) : U → E3) ⁻¹' M₁) :=
    htw.isClosed_towerSurface (fun j => (Y j).space) (fun j => (hYpoly j).isClosed)
      (fun j => (hYsub j).trans (hX.carrier j))
  have hrow : (fun j => (Y j).space) =
      Function.update (fun j => (X j).space) i ((X i).space \ Z) := by
    funext j
    by_cases hji : j = i
    · subst j
      simpa only [Y, Function.update_self] using hRspace
    · simp only [Y, Function.update_of_ne hji]
  have hdelete : M₁ = M₀ \ Z := by
    dsimp only [M₁, M₀]
    rw [hrow]
    exact towerSurface_update_eq_sdiff T'' (fun j => (X j).space) P' i Z hCT hCL hPZ
  have hZM : Z ⊆ M₀ := fun x hx => Or.inl (mem_iUnion.mpr ⟨i, Or.inr (hZsub hx)⟩)
  have hcover : M₀ = Z ∪ M₁ := by
    rw [hdelete]
    apply Subset.antisymm
    · intro x hx
      by_cases hxZ : x ∈ Z
      · exact Or.inl hxZ
      · exact Or.inr ⟨hx, hxZ⟩
    · rintro x (hx | hx)
      · exact hZM hx
      · exact hx.1
  have hdis : Disjoint Z M₁ := by
    rw [hdelete]
    exact disjoint_left.mpr fun _ hx hy => hy.2 hx
  have hZclosed : IsClosed (((↑) : U → E3) ⁻¹' Z) :=
    (isPolyhedron_space (connectedComponentComplex (X i) c)).isClosed.preimage
      continuous_subtype_val
  have hnon : ¬ Separates (((↑) : U → E3) ⁻¹' Z) (((↑) : U → E3) ⁻¹' {h u})
      (((↑) : U → E3) ⁻¹' {h v}) :=
    IsCanonicalSurface.closed_component_not_separates ht hu hv huv he htw havoid hX i c hclosed
  have hsing (z : E3) : IsPreconnected (((↑) : U → E3) ⁻¹' {z}) := by
    apply Set.Subsingleton.isPreconnected
    intro p hp q hq
    change (p : E3) = z at hp
    change (q : E3) = z at hq
    exact Subtype.ext (hp.trans hq.symm)
  have hsep : Separates (((↑) : U → E3) ⁻¹' M₁) (((↑) : U → E3) ⁻¹' {h u})
      (((↑) : U → E3) ⁻¹' {h v}) := by
    apply (Topology.phragmen_brouwer hZclosed hMclosed
      (disjoint_left.mpr fun x hx hy => disjoint_left.mp hdis hx hy)
      (hsing (h u)) (hsing (h v)) ?_).resolve_left hnon
    rw [← preimage_union, ← hcover]
    exact hX.separator.2
  have hfix : M₁ ∩ F = M₀ ∩ F := by
    rw [hdelete]
    ext x
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩,
      fun hx => ⟨⟨hx.1, disjoint_left.mp hF hx.2⟩, hx.2⟩⟩
  have hMY : IsSeparatorIn U M₁ {h u} {h v} := ⟨hMclosed, hsep⟩
  refine ⟨Y, hX.of_closed_component_complement htw i c hclosed R hR hRo hRspace hRb hMY,
    fun j hji => Function.update_of_ne hji R X, ?_, ?_, ?_⟩
  · simpa only [Y, Function.update_self] using hRspace
  · rw [show Y i = R from Function.update_self i R X]
    exact hcount
  · exact ⟨hcover, hdis, hZclosed, hMclosed, hnon, rfl, hMY, hfix⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceClosedDeletion.lean ======
