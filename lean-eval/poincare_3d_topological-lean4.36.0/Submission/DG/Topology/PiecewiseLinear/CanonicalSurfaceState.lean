-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerInnermostSeam.lean, DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCircleBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/TorusSeamDiskPair.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerCollaredTrace.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerOddSurface.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceState.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CanonicalTowerFiniteWindow
import Submission.DG.Topology.PiecewiseLinear.FiniteCollaredTrace
import Submission.DG.Topology.PiecewiseLinear.SurfaceCircleCollar
import Submission.DG.Topology.PiecewiseLinear.AnnulusBoundary
import Submission.DG.Topology.PiecewiseLinear.ManifoldNeighborhood
import Submission.DG.Topology.PiecewiseLinear.SurfaceSeamDiskPair
import Submission.DG.Topology.PiecewiseLinear.ExistsGeneralPositionSolidTorusRelative
import Submission.DG.Topology.PiecewiseLinear.BallRegularClosed
import Submission.DG.Topology.PiecewiseLinear.MobiusEmbedding
import Submission.DG.Topology.PiecewiseLinear.CollaredTraceUnion

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerInnermostSeam.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def evenTorusSeams (T'' : ℤ → Set E3) (i : ℤ) : Set (Set E3) :=
  traceCircles (T'' (2 * i - 1)) (T'' (2 * i)) ∪
    traceCircles (T'' (2 * i)) (T'' (2 * i + 1))

private theorem traceCircles_pairwiseDisjoint {L T : Set E3} :
    (traceCircles L T).PairwiseDisjoint id := by
  rintro C ⟨x, -, rfl, -⟩ D ⟨y, -, rfl, -⟩ hne
  refine disjoint_left.mpr fun z hzx hzy => ?_
  exact hne ((connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm)

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' : E3}

theorem IsCanonicalTower.finite_evenTorusSeams
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    (evenTorusSeams T'' i).Finite := by
  refine Set.Finite.union ?_ (htw.finite_traceCircles (2 * i))
  simpa only [sub_add_cancel] using htw.finite_traceCircles (2 * i - 1)

theorem evenTorusSeams_isPLSphere {T'' : ℤ → Set E3} {i : ℤ} {G : Set E3}
    (hG : G ∈ evenTorusSeams T'' i) : IsPLSphere 1 G := by
  rcases hG with hG | hG <;> exact traceCircles_isPLSphere hG

theorem evenTorusSeams_subset {T'' : ℤ → Set E3} {i : ℤ} {G : Set E3}
    (hG : G ∈ evenTorusSeams T'' i) : G ⊆ T'' (2 * i) := by
  rcases hG with hG | hG
  · exact (traceCircles_subset hG).trans inter_subset_right
  · exact (traceCircles_subset hG).trans inter_subset_left

theorem IsCanonicalTower.evenTorusSeams_pairwiseDisjoint
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    (evenTorusSeams T'' i).PairwiseDisjoint id := by
  intro C hC D hD hne
  have hcross : ∀ {G H : Set E3},
      G ∈ traceCircles (T'' (2 * i - 1)) (T'' (2 * i)) →
      H ∈ traceCircles (T'' (2 * i)) (T'' (2 * i + 1)) → Disjoint G H := by
    intro G H hG hH
    refine (htw.solid_disjoint (i := 2 * i - 1) (k := 2 * i + 1)
      (by rw [le_abs]; omega)).mono ?_ ?_
    · exact ((traceCircles_subset hG).trans inter_subset_left).trans
        (htw.boundary_subset_solid _)
    · exact ((traceCircles_subset hH).trans inter_subset_right).trans
        (htw.boundary_subset_solid _)
  rcases hC with hC | hC <;> rcases hD with hD | hD
  · exact traceCircles_pairwiseDisjoint hC hD hne
  · exact hcross hC hD
  · exact (hcross hD hC).symm
  · exact traceCircles_pairwiseDisjoint hC hD hne

theorem IsCanonicalTower.center_notMem_interior_outer
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    P' ∉ interior (φ '' S i) := by
  have hdis : Disjoint (interior (φ '' S i)) (⋃ k, ⋃ (_ : k ≤ i - 2), φ '' S k) := by
    refine disjoint_iUnion_right.mpr fun k => disjoint_iUnion_right.mpr fun hk => ?_
    exact (htw.apart i k (by rw [le_abs]; omega)).mono_left interior_subset
  have hP : P' ∈ closure (⋃ k, ⋃ (_ : k ≤ i - 2), φ '' S k) := by
    rw [htw.closureLower]
    exact Or.inr rfl
  exact fun hx => disjoint_left.mp (hdis.closure_right isOpen_interior) hx hP

theorem IsCanonicalTower.exists_innermost_seam_disk
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ)
    (hnull : ∃ G ∈ evenTorusSeams T'' i, boundsDiskIn G (T'' (2 * i))) :
    ∃ (G Δ : Set E3) (q : (Fin 3 → ℝ) → E3),
      G ∈ evenTorusSeams T'' i ∧ IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧
      Δ ⊆ T'' (2 * i) ∧ q '' stdSimplexBoundary 2 = G ∧
      ∀ H ∈ evenTorusSeams T'' i, H ≠ G → Disjoint Δ H := by
  classical
  let _ : Finite (evenTorusSeams T'' i) := (htw.finite_evenTorusSeams i).to_subtype
  have hS : IsCombinatorialSolidTorus (S'' (2 * i)) := by
    simpa using (htw.config (2 * i)).isPolyhedralSolidTorus 0
  have hT : IsPLTorus (T'' (2 * i)) := by
    rw [htw.boundary_eq]
    exact hS.isPLTorus_frontier
  have hseed : ∃ (G : evenTorusSeams T'' i) (Δ : Set E3) (q : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧ Δ ⊆ T'' (2 * i) ∧
        q '' stdSimplexBoundary 2 = (G : Set E3) := by
    obtain ⟨G, hG, Δ, q, hq, hΔT, hqG⟩ := hnull
    exact ⟨⟨G, hG⟩, Δ, q, hq, hΔT, hqG.symm⟩
  obtain ⟨G, Δ, q, hq, hΔT, hqG, hdis⟩ := hT.exists_innermost_disk
    (fun G : evenTorusSeams T'' i => evenTorusSeams_isPLSphere G.property)
    (fun G => evenTorusSeams_subset G.property)
    (fun G H hne => htw.evenTorusSeams_pairwiseDisjoint i G.property H.property
      (fun heq => hne (Subtype.ext heq))) hseed
  exact ⟨G, Δ, q, G.property, hq, hΔT, hqG,
    fun H hH hne => hdis ⟨H, hH⟩ (fun heq => hne (congrArg Subtype.val heq))⟩

theorem IsCanonicalTower.exists_innermost_seam_neighborhood
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (i : ℤ) {a b : E3} (havoid : Disjoint (φ '' S (2 * i)) ({a, b} : Set E3))
    (hnull : ∃ G ∈ evenTorusSeams T'' i, boundsDiskIn G (T'' (2 * i))) :
    ∃ (G Δ Ω : Set E3) (q : (Fin 3 → ℝ) → E3),
      G ∈ evenTorusSeams T'' i ∧ IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧
      Δ ⊆ T'' (2 * i) ∧ q '' stdSimplexBoundary 2 = G ∧ IsOpen Ω ∧ Δ ⊆ Ω ∧
      Ω ⊆ I ∧ Ω ⊆ φ '' S (2 * i) ∧ Disjoint Ω ({P', a, b} : Set E3) ∧
      ∀ H ∈ evenTorusSeams T'' i, H ≠ G → Disjoint Ω H := by
  classical
  obtain ⟨G, Δ, q, hG, hq, hΔT, hqG, hdis⟩ := htw.exists_innermost_seam_disk i hnull
  let F : Set E3 := ⋃ H ∈ evenTorusSeams T'' i \ {G}, H
  have hother : (evenTorusSeams T'' i \ {G}).Finite := (htw.finite_evenTorusSeams i).sdiff
  have hF : IsClosed F := hother.isClosed_biUnion
    fun H hH => (evenTorusSeams_isPLSphere hH.1).isPolyhedron.isClosed
  let Ω : Set E3 := interior (φ '' S (2 * i)) \ (F ∪ ({P', a, b} : Set E3))
  have hinner : T'' (2 * i) ⊆ interior (φ '' S (2 * i)) := by
    have hS : S'' (2 * i) ⊆ interior (φ '' S (2 * i)) := by
      simpa using (htw.config (2 * i)).innerSubset 0
    exact (htw.boundary_subset_solid _).trans hS
  have hΩ : IsOpen Ω := isOpen_interior.sdiff (hF.union (Set.toFinite _).isClosed)
  have hΔΩ : Δ ⊆ Ω := by
    intro x hx
    refine ⟨hinner (hΔT hx), ?_⟩
    rintro (hxF | hxV)
    · obtain ⟨H, hH, hxH⟩ := mem_iUnion₂.mp hxF
      exact disjoint_left.mp (hdis H hH.1 hH.2) hx hxH
    · rcases hxV with rfl | hxV
      · exact htw.center_notMem_interior_outer _ (hinner (hΔT hx))
      · exact disjoint_left.mp havoid (interior_subset (hinner (hΔT hx))) hxV
  refine ⟨G, Δ, Ω, q, hG, hq, hΔT, hqG, hΩ, hΔΩ,
    (sdiff_subset.trans interior_subset).trans (htw.subsetInterior _),
    sdiff_subset.trans interior_subset, ?_, ?_⟩
  · exact disjoint_left.mpr fun x hx hxV => hx.2 (Or.inr hxV)
  · intro H hH hne
    exact disjoint_left.mpr fun x hx hxH => hx.2 (Or.inl (mem_biUnion ⟨hH, hne⟩ hxH))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerInnermostSeam.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCircleBoundary.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifold.exists_surface_of_circle_collars
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) {P B : Set E}
    (hP : IsPolyhedron P) (hPK : P ⊆ K.space)
    (hnear : ∀ x ∈ P \ B, P ∈ 𝓝[K.space] x)
    (hcollar : ∀ x ∈ B, ∃ G : Set E, x ∈ G ∧ HasPLCircleCollar P G) :
    ∃ (Q : Geometry.SimplicialComplex ℝ E) (hQfin : Q.faces.Finite),
      letI := hQfin.to_subtype
      IsCombinatorialManifoldWithBoundary 2 Q ∧ Q.space = P ∧
      (boundaryComplex 2 Q).space = B := by
  let _ : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  obtain ⟨Q, hQfin, hQspace⟩ := hP.exists_simplicialComplex
  let _ : Finite Q.faces := hQfin.to_subtype
  have hmodel : ∀ x ∈ B, ∃ (A : Geometry.SimplicialComplex ℝ E) (hAfin : A.faces.Finite),
      letI := hAfin.to_subtype
      IsCombinatorialManifoldWithBoundary 2 A ∧ A.space ⊆ P ∧
        A.space ∈ 𝓝[P] x ∧ x ∈ (boundaryComplex 2 A).space := by
    intro x hx
    obtain ⟨G, hxG, hG⟩ := hcollar x hx
    obtain ⟨W, ρ, hρ, hρ0, hW, hWnear⟩ := hG.2 univ isOpen_univ (subset_univ _)
    obtain ⟨A, hAfin, hA, -, hAspace, hAb⟩ := hρ.exists_annulus_complex hG.1 zero_lt_one
    let _ : Finite A.faces := hAfin.to_subtype
    refine ⟨A, hAfin, hA, hAspace.subset.trans (hW.trans inter_subset_left), ?_, ?_⟩
    · obtain ⟨O, hO, hGO, hOW⟩ := mem_nhdsSetWithin.mp hWnear
      rw [hAspace]
      exact mem_nhdsWithin.mpr ⟨O, hO, hGO hxG, hOW⟩
    · rw [hAb]
      exact ⟨(x, 0), ⟨hxG, Or.inl rfl⟩, hρ0 x hxG⟩
  have hQ : IsCombinatorialManifoldWithBoundary 2 Q := by
    intro x hx
    have hxP : x ∈ P := hQspace ▸ Q.subset_space hx (Finset.mem_singleton_self x)
    by_cases hxB : x ∈ B
    · obtain ⟨A, hAfin, hA, hAP, hAnear, -⟩ := hmodel x hxB
      let _ : Finite A.faces := hAfin.to_subtype
      exact isPLSphere_or_isPLBall_geometricLink_of_manifold_neighborhood Q A hA
        (hAP.trans hQspace.symm.subset) hx (hQspace.symm ▸ hAnear)
    · obtain ⟨D, hD, hDKP, hDnear⟩ :=
        hK.isCombinatorialManifoldWithBoundary.exists_isPLBall_subset_of_mem_nhdsWithin
          (hPK hxP) (hnear x ⟨hxP, hxB⟩)
      obtain ⟨A, hAfin, hAspace⟩ := hD.isPolyhedron.exists_simplicialComplex
      let _ : Finite A.faces := hAfin.to_subtype
      have hA : IsPLBall 2 A.space := hAspace.symm ▸ hD
      have hAP := hAspace.subset.trans (hDKP.trans inter_subset_right)
      have hAnear : A.space ∈ 𝓝[P] x :=
        hAspace.symm ▸ (nhdsWithin_mono x hPK) hDnear
      exact isPLSphere_or_isPLBall_geometricLink_of_manifold_neighborhood Q A
        hA.isCombinatorialManifoldWithBoundary (hAP.trans hQspace.symm.subset) hx
        (hQspace.symm ▸ hAnear)
  have hKb : (boundaryComplex 2 K).space = ∅ := by
    rw [Geometry.SimplicialComplex.space, hK.boundaryComplex_faces_eq_empty K]
    simp
  refine ⟨Q, hQfin, hQ, hQspace, ?_⟩
  ext x
  constructor
  · intro hxB
    by_contra hxnot
    have hxQ := boundaryComplex_space_subset 2 Q hxB
    have hxP : x ∈ P := hQspace ▸ hxQ
    have hxK := (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin (n := 1) K Q
      hK.isCombinatorialManifoldWithBoundary hQ (hQspace.subset.trans hPK) hxQ
      (hQspace.symm ▸ hnear x ⟨hxP, hxnot⟩)).mp hxB
    rw [hKb] at hxK
    exact hxK
  · intro hxB
    obtain ⟨A, hAfin, hA, hAP, hAnear, hxA⟩ := hmodel x hxB
    let _ : Finite A.faces := hAfin.to_subtype
    exact (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin (n := 1) Q A hQ hA
      (hAP.trans hQspace.symm.subset) (boundaryComplex_space_subset 2 A hxA)
      (hQspace.symm ▸ hAnear)).mp hxA

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCircleBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TorusSeamDiskPair.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsCombinatorialSolidTorus.subset_closure_interior {X : Set E3}
    (hX : IsCombinatorialSolidTorus X) : X ⊆ closure (interior X) := by
  obtain ⟨-, n, -, C, -, hcover, hball, -⟩ := hX
  intro x hx
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover.symm ▸ hx)
  have hsub : (C i).space ⊆ X := (subset_iUnion (fun j => (C j).space) i).trans hcover.subset
  apply closure_mono (interior_mono hsub)
  rw [(hball i).closure_interior_of_finrank (by simp)]
  exact hxi

theorem exists_disk_pair_of_crossing_torus_seam {X T Δ U : Set E3}
    (hX : IsCombinatorialSolidTorus X) (hT : IsPLTorus T)
    {r : (Fin 3 → ℝ) → E3} (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ)
    (hΔX : Δ ⊆ frontier X) (hmeet : Δ ∩ T = r '' stdSimplexBoundary 2)
    (hU : IsOpen U) (hΔU : Δ ⊆ U)
    (htrace : U ∩ T ∩ frontier X ⊆ r '' stdSimplexBoundary 2)
    (hcross : ∀ x ∈ r '' stdSimplexBoundary 2, HasPLCrossingAt T (frontier X) x) :
    ∃ (D₁ D₂ : Set E3) (q₁ q₂ : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn q₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁ ∧
      IsPLHomeomorphOn q₂ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₂ ∧
      Δ ⊆ D₁ \ q₁ '' stdSimplexBoundary 2 ∧ Δ ⊆ D₂ \ q₂ '' stdSimplexBoundary 2 ∧
      D₁ ∩ D₂ = Δ ∧ D₁ ∩ frontier X = Δ ∧ D₂ ⊆ frontier X ∧
      D₁ \ Δ ⊆ T \ interior X ∧
      D₁ ∪ D₂ ⊆ (frontier X ∪ (T \ interior X)) ∩ U ∧
      D₁ ∪ D₂ ∈ 𝓝ˢ[frontier X ∪ (T \ interior X)] Δ := by
  let J := r '' stdSimplexBoundary 2
  let L := T \ interior X
  have hJ : IsPLSphere 1 J := hr.isPLSphere_image_stdSimplexBoundary
  have hJΔ : J ⊆ Δ := (image_mono (s := stdSimplexBoundary 2) (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (fun _ hx => hx.1)).trans hr.image_eq.subset
  have hJT : J ⊆ T := hmeet.symm.subset.trans inter_subset_right
  have hJfr : J ⊆ frontier X := hJΔ.trans hΔX
  obtain ⟨x, hxJ⟩ := hJ.nonempty
  have hcollar : HasPLCircleCollar L J := by
    refine ⟨hJ, ?_⟩
    intro V hV hJV
    obtain ⟨W, ρ, hρ, hρ0, hW, hnear, -⟩ := hT.exists_exterior_collar_of_crossing
      hJ hJT hJfr hX.isPolyhedron.isClosed (hU.inter hV)
      (fun y hy => ⟨hΔU (hJΔ hy), hJV hy⟩)
      (fun y hy => htrace ⟨⟨hy.1.1.1, hy.1.2⟩, hy.2⟩) hxJ (hcross x hxJ)
      (hX.subset_closure_interior (hX.isPolyhedron.isClosed.frontier_subset (hJfr hxJ)))
    exact ⟨W, ρ, hρ, hρ0, fun y hy => ⟨(hW hy).1, (hW hy).2.2⟩, hnear⟩
  have hΔL : Δ ∩ L = J := Subset.antisymm
    (fun y hy => hmeet.subset ⟨hy.1, hy.2.1⟩)
    (fun y hy => ⟨hJΔ hy, hJT hy, (hJfr hy).2⟩)
  exact exists_disk_pair_of_circle_collar hX.isPLTorus_frontier
    (hT.1.isClosed.sdiff isOpen_interior) hr hΔX hΔL hcollar hU hΔU
    (fun y hy => htrace ⟨⟨hy.1.1, hy.1.2.1⟩, hy.2⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TorusSeamDiskPair.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerCollaredTrace.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' : E3}

theorem IsCanonicalTower.boundary_isPLTorus
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    IsPLTorus (T'' i) := by
  have hX : IsCombinatorialSolidTorus (S'' i) := by
    simpa using (htw.config i).isPolyhedralSolidTorus 0
  rw [htw.boundary_eq]
  exact hX.isPLTorus_frontier

theorem IsCanonicalTower.hasFiniteCollaredTrace_oddPiece
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (i j : ℤ) (hj : j = i - 1 ∨ j = i) :
    HasFiniteCollaredTrace (canonicalOddPiece S'' T'' j) (T'' (2 * i)) := by
  have hfin : (traceCircles (canonicalOddPiece S'' T'' j) (T'' (2 * i))).Finite := by
    rcases hj with hj | hj
    · rw [hj]
      simpa only [sub_add_cancel] using htw.finite_oddPiece_traceCircles_upper (i - 1)
    · rw [hj]
      exact htw.finite_oddPiece_traceCircles_lower i
  have hcover : canonicalOddPiece S'' T'' j ∩ T'' (2 * i) =
      ⋃ G ∈ traceCircles (canonicalOddPiece S'' T'' j) (T'' (2 * i)), G := by
    simp only [traceCircles, htw.oddPiece_inter_even]
    rcases hj with hj | hj
    · rw [hj, show 2 * (i - 1) + 1 = 2 * i - 1 by omega]
      simpa only [traceCircles, sub_add_cancel] using htw.traceCircles_cover (2 * i - 1)
    · rw [hj]
      simpa only [traceCircles, inter_comm] using htw.traceCircles_cover (2 * i)
  refine ⟨htw.oddPiece_isPolyhedron j, hfin, hcover, ?_⟩
  intro G hG
  have hG' : G ∈ traceCircles (T'' (2 * j + 1)) (T'' (2 * i)) := by
    simpa only [traceCircles, htw.oddPiece_inter_even] using hG
  have hX : IsCombinatorialSolidTorus (S'' (2 * i)) := by
    simpa using (htw.config (2 * i)).isPolyhedralSolidTorus 0
  have hcross : ∀ x ∈ G,
      HasPLCrossingAt (T'' (2 * j + 1)) (frontier (S'' (2 * i))) x := by
    intro x hx
    obtain ⟨hxO, hxE⟩ := traceCircles_subset hG' hx
    rw [← htw.boundary_eq]
    rcases hj with hj | hj
    · have hi : 2 * j + 1 = 2 * i - 1 := by omega
      rw [hi] at hxO ⊢
      simpa using (htw.config (2 * i - 1)).crossing 0 x
        (by simpa using (show x ∈ T'' (2 * i - 1) ∩ T'' (2 * i) from ⟨hxO, hxE⟩))
    · subst j
      have h : HasPLCrossingAt (T'' (2 * i)) (T'' (2 * i + 1)) x := by
        simpa using (htw.config (2 * i)).crossing 0 x
          (by simpa using (show x ∈ T'' (2 * i) ∩ T'' (2 * i + 1) from ⟨hxE, hxO⟩))
      exact h.symm
  have hcollar := (htw.boundary_isPLTorus (2 * j + 1)).hasPLCircleCollar_sdiff_interior
    hX.isPolyhedron.isClosed hX.subset_closure_interior
    (by simpa only [traceCircles, htw.oddPiece_inter_even, ← htw.boundary_eq] using hfin)
    (by simpa only [traceCircles, htw.oddPiece_inter_even, ← htw.boundary_eq] using hcover)
    (by simpa only [← htw.boundary_eq] using hG') hcross
  let U := interior (φ '' S (2 * i))
  have hTU : T'' (2 * i) ⊆ U := by
    have hXU : S'' (2 * i) ⊆ U := by
      simpa [U] using (htw.config (2 * i)).innerSubset 0
    exact (htw.boundary_subset_solid _).trans hXU
  have heven : ∀ x ∈ U, ∀ k : ℤ, x ∈ S'' (2 * k) → k = i := by
    intro x hxU k hxk
    by_contra hki
    exact disjoint_left.mp (htw.apart (2 * i) (2 * k) (by rw [le_abs]; omega))
      (interior_subset hxU) (htw.solid_subset_outer _ hxk)
  apply hcollar.of_locally_eq isOpen_interior
    (fun x hx => hTU (traceCircles_subset hG' hx).2)
  rw [htw.oddPiece_eq_sdiff_iUnion]
  ext x
  constructor
  · rintro ⟨⟨hxT, hxAll⟩, hxU⟩
    exact ⟨⟨hxT, fun hxi => hxAll (mem_iUnion.mpr ⟨i, hxi⟩)⟩, hxU⟩
  · rintro ⟨⟨hxT, hxi⟩, hxU⟩
    refine ⟨⟨hxT, ?_⟩, hxU⟩
    intro hxAll
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hxAll
    exact hxi (heven x hxU k (interior_subset hxk) ▸ hxk)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerCollaredTrace.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerOddSurface.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' : E3}

open Classical in
theorem IsCanonicalTower.exists_oddPiece_surface [d : DecidableEq E3]
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (i : ℤ) :
    ∃ (Q : Geometry.SimplicialComplex ℝ E3) (hQfin : Q.faces.Finite),
      letI := hQfin.to_subtype
      IsCombinatorialManifoldWithBoundary 2 Q ∧ IsOrientable 2 Q ∧
      Q.space = canonicalOddPiece S'' T'' i ∧
      (boundaryComplex 2 Q).space =
        canonicalOddPiece S'' T'' i ∩ (T'' (2 * i) ∪ T'' (2 * i + 2)) := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  let P := canonicalOddPiece S'' T'' i
  let B := P ∩ (T'' (2 * i) ∪ T'' (2 * i + 2))
  have hlo := htw.hasFiniteCollaredTrace_oddPiece i i (Or.inr rfl)
  have hhi : HasFiniteCollaredTrace P (T'' (2 * i + 2)) := by
    simpa only [show 2 * (i + 1) = 2 * i + 2 by omega] using
      htw.hasFiniteCollaredTrace_oddPiece (i + 1) i (Or.inl (by omega))
  have hnear : ∀ x ∈ P \ B, P ∈ 𝓝[T'' (2 * i + 1)] x := by
    rintro x ⟨hxP, hxB⟩
    have hxlo : x ∉ S'' (2 * i) := by
      intro hxS
      have hxfr : x ∈ frontier (S'' (2 * i)) := by
        rw [(htw.solid_isPolyhedron _).isClosed.frontier_eq]
        exact ⟨hxS, fun hxI => hxP.2 (Or.inl hxI)⟩
      exact hxB ⟨hxP, Or.inl ((htw.boundary_eq _).symm ▸ hxfr)⟩
    have hxhi : x ∉ S'' (2 * i + 2) := by
      intro hxS
      have hxfr : x ∈ frontier (S'' (2 * i + 2)) := by
        rw [(htw.solid_isPolyhedron _).isClosed.frontier_eq]
        exact ⟨hxS, fun hxI => hxP.2 (Or.inr hxI)⟩
      exact hxB ⟨hxP, Or.inr ((htw.boundary_eq _).symm ▸ hxfr)⟩
    refine mem_nhdsWithin.mpr ⟨(S'' (2 * i) ∪ S'' (2 * i + 2))ᶜ,
      ((htw.solid_isPolyhedron _).isClosed.union
        (htw.solid_isPolyhedron _).isClosed).isOpen_compl,
      fun hx => hx.elim hxlo hxhi, ?_⟩
    rintro y ⟨hyS, hyT⟩
    refine ⟨hyT, ?_⟩
    rintro (hyI | hyI)
    · exact hyS (Or.inl (interior_subset hyI))
    · exact hyS (Or.inr (interior_subset hyI))
  have hcollar : ∀ x ∈ B, ∃ G : Set E3, x ∈ G ∧ HasPLCircleCollar P G := by
    rintro x ⟨hxP, hxT | hxT⟩
    · obtain ⟨G, hG, hxG⟩ := mem_iUnion₂.mp (hlo.traceCover.subset ⟨hxP, hxT⟩)
      exact ⟨G, hxG, hlo.circleCollar G hG⟩
    · obtain ⟨G, hG, hxG⟩ := mem_iUnion₂.mp (hhi.traceCover.subset ⟨hxP, hxT⟩)
      exact ⟨G, hxG, hhi.circleCollar G hG⟩
  obtain ⟨K, hKfin, hK, hKconn, hKspace⟩ :=
    (htw.boundary_isPLTorus (2 * i + 1)).exists_combinatorial_triangulation
  let _ : Finite K.faces := hKfin.to_subtype
  have hPK : P ⊆ K.space := fun x hx => hKspace.symm ▸ hx.1
  obtain ⟨Q, hQfin, hQ, hQspace, hQb⟩ := hK.exists_surface_of_circle_collars K
    (htw.oddPiece_isPolyhedron i) hPK (fun x hx => hKspace.symm ▸ hnear x hx) hcollar
  let _ : Finite Q.faces := hQfin.to_subtype
  have hQo := (hK.isOrientable_euclidean_three K hKconn).of_space_subset K Q
    (hQspace.subset.trans hPK) hK.isCombinatorialManifoldWithBoundary hQ
  exact ⟨Q, hQfin, hQ, hQo, hQspace, hQb⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerOddSurface.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceState.lean ======
section


open Set Topology
open scoped BigOperators

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def towerSurface (T L : ℤ → Set E3) (P' : E3) : Set E3 :=
  (⋃ i, T (2 * i) ∪ L i) ∪ {P'}

structure IsCanonicalSurface [DecidableEq E3]
    (X : ℤ → Geometry.SimplicialComplex ℝ E3) (S' T : ℤ → Set E3)
    (I : Set E3) (P' a b : E3) : Prop where
  finiteFaces : ∀ i, (X i).faces.Finite
  manifold : ∀ i, IsCombinatorialManifoldWithBoundary 2 (X i)
  orientable : ∀ i, letI := (finiteFaces i).to_subtype; IsOrientable 2 (X i)
  interiorCarrier : ∀ i, (X i).space ⊆
    interior ((S' (2 * i) ∪ S' (2 * i + 1)) ∪ S' (2 * (i + 1)))
  piecesDisjoint : Pairwise fun i j => Disjoint (X i).space (X j).space
  boundary : ∀ i, (boundaryComplex 2 (X i)).space =
    (X i).space ∩ (T (2 * i) ∪ T (2 * (i + 1)))
  lowerTrace : ∀ i, HasFiniteCollaredTrace (X i).space (T (2 * i))
  upperTrace : ∀ i, HasFiniteCollaredTrace (X i).space (T (2 * (i + 1)))
  lowerOrigin : ∀ i, traceCircles (X i).space (T (2 * i)) ⊆
    traceCircles (T (2 * i + 1)) (T (2 * i))
  upperOrigin : ∀ i, traceCircles (X i).space (T (2 * (i + 1))) ⊆
    traceCircles (T (2 * i + 1)) (T (2 * (i + 1)))
  centerNotMem : ∀ i, P' ∉ (X i).space
  subsetInterior : towerSurface T (fun i => (X i).space) P' ⊆ I
  separator : IsSeparatorIn I (towerSurface T (fun i => (X i).space) P') {a} {b}

theorem IsCanonicalSurface.carrier [DecidableEq E3]
    {X : ℤ → Geometry.SimplicialComplex ℝ E3} {S' T : ℤ → Set E3}
    {I : Set E3} {P' a b : E3} (h : IsCanonicalSurface X S' T I P' a b) (i : ℤ) :
    (X i).space ⊆ (S' (2 * i) ∪ S' (2 * i + 1)) ∪ S' (2 * (i + 1)) :=
  (h.interiorCarrier i).trans interior_subset

noncomputable def windowNullRank (X : ℤ → Geometry.SimplicialComplex ℝ E3)
    (T : ℤ → Set E3) (window : Finset ℤ) : ℕ :=
  ∑ i ∈ window, nullTraceCount ((X (i - 1)).space ∪ (X i).space) (T (2 * i))

theorem IsCanonicalSurface.adjacentTrace [DecidableEq E3]
    {X : ℤ → Geometry.SimplicialComplex ℝ E3} {S' T : ℤ → Set E3}
    {I : Set E3} {P' a b : E3} (h : IsCanonicalSurface X S' T I P' a b) (i : ℤ) :
    HasFiniteCollaredTrace ((X (i - 1)).space ∪ (X i).space) (T (2 * i)) := by
  have hleft : HasFiniteCollaredTrace (X (i - 1)).space (T (2 * i)) := by
    simpa only [sub_add_cancel] using h.upperTrace (i - 1)
  exact hleft.union_of_disjoint (h.lowerTrace i) (h.piecesDisjoint (by omega))

theorem IsCanonicalSurface.windowNullRank_eq_zero_iff [DecidableEq E3]
    {X : ℤ → Geometry.SimplicialComplex ℝ E3} {S' T : ℤ → Set E3}
    {I : Set E3} {P' a b : E3} (h : IsCanonicalSurface X S' T I P' a b) (window : Finset ℤ) :
    windowNullRank X T window = 0 ↔
      ∀ i ∈ window, ∀ G ∈ traceCircles ((X (i - 1)).space ∪ (X i).space) (T (2 * i)),
        ¬ boundsDiskIn G (T (2 * i)) := by
  rw [windowNullRank, Finset.sum_eq_zero_iff]
  constructor
  · intro hzero i hi
    exact (nullTraceCount_eq_zero_iff (h.adjacentTrace i).finiteTrace).mp (hzero i hi)
  · intro hzero i hi
    exact (nullTraceCount_eq_zero_iff (h.adjacentTrace i).finiteTrace).mpr (hzero i hi)

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' : E3}

theorem IsCanonicalTower.exists_initial_surface_state [d : DecidableEq E3]
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') (a b : E3)
    (hcl : IsClosed (((↑) : I → E3) ⁻¹' initialSurface S'' T'' P'))
    (hsep : Separates (((↑) : I → E3) ⁻¹' initialSurface S'' T'' P')
      (((↑) : I → E3) ⁻¹' {a}) (((↑) : I → E3) ⁻¹' {b})) :
    ∃ X : ℤ → Geometry.SimplicialComplex ℝ E3,
      IsCanonicalSurface X (fun i => φ '' S i) T'' I P' a b ∧
      ∀ i, (X i).space = canonicalOddPiece S'' T'' i := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  choose X hXfin hX hXo hXspace hXb using fun i : ℤ => htw.exists_oddPiece_surface i
  have hsurface : towerSurface T'' (fun i => (X i).space) P' = initialSurface S'' T'' P' := by
    rw [htw.initialSurface_eq_iUnion]
    simp only [towerSurface, hXspace]
  refine ⟨X, ?_, hXspace⟩
  refine
    { finiteFaces := hXfin
      manifold := hX
      orientable := hXo
      interiorCarrier := ?_
      piecesDisjoint := ?_
      boundary := ?_
      lowerTrace := ?_
      upperTrace := ?_
      lowerOrigin := ?_
      upperOrigin := ?_
      centerNotMem := ?_
      subsetInterior := ?_
      separator := ?_ }
  · intro i x hx
    rw [hXspace] at hx
    have hinner : S'' (2 * i + 1) ⊆ interior (φ '' S (2 * i + 1)) := by
      simpa using (htw.config (2 * i + 1)).innerSubset 0
    exact interior_mono (fun _ hx => Or.inl (Or.inr hx))
      (hinner (htw.boundary_subset_solid _ hx.1))
  · intro i j hij
    rw [hXspace, hXspace]
    exact (htw.apart (2 * i + 1) (2 * j + 1) (by rw [le_abs]; omega)).mono
      (fun x hx => htw.boundary_subset_outer _ hx.1)
      (fun x hx => htw.boundary_subset_outer _ hx.1)
  · intro i
    rw [hXspace, show 2 * (i + 1) = 2 * i + 2 by omega]
    exact hXb i
  · intro i
    rw [hXspace]
    exact htw.hasFiniteCollaredTrace_oddPiece i i (Or.inr rfl)
  · intro i
    rw [hXspace]
    exact htw.hasFiniteCollaredTrace_oddPiece (i + 1) i (Or.inl (by omega))
  · intro i G hG
    rw [hXspace] at hG
    simpa only [traceCircles, htw.oddPiece_inter_even] using hG
  · intro i G hG
    rw [hXspace] at hG
    simpa only [traceCircles, htw.oddPiece_inter_even] using hG
  · intro i hx
    rw [hXspace] at hx
    have hinner : S'' (2 * i + 1) ⊆ interior (φ '' S (2 * i + 1)) := by
      simpa using (htw.config (2 * i + 1)).innerSubset 0
    exact htw.center_notMem_interior_outer _ (hinner (htw.boundary_subset_solid _ hx.1))
  · rw [hsurface, htw.initialSurface_eq_iUnion]
    refine union_subset (iUnion_subset fun i => union_subset ?_ ?_)
      (singleton_subset_iff.mpr htw.centerMemInterior)
    · exact (htw.boundary_subset_outer _).trans (htw.subsetInterior _)
    · exact fun x hx => htw.subsetInterior _ (htw.boundary_subset_outer _ hx.1)
  · rw [hsurface]
    exact ⟨hcl, hsep⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceState.lean ======
