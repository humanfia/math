-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/SchoenfliesFoundations.lean, DifferentialGeometry/Topology/PiecewiseLinear/HeightFilling.lean, DifferentialGeometry/Topology/PiecewiseLinear/Schoenflies.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLSchoenflies.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.ConvexStraightening
import Submission.DG.Topology.PiecewiseLinear.PlanarDiskGluing
import Submission.DG.Topology.PiecewiseLinear.RelativeFreeDiskCell
import Submission.DG.Topology.PiecewiseLinear.SurfaceFilling
import Submission.DG.Topology.PiecewiseLinear.HeightRotation
import Submission.DG.Topology.PiecewiseLinear.HeightSectionDecomposition
import Submission.DG.Topology.PiecewiseLinear.SublevelEmbedding
import Submission.DG.Topology.PiecewiseLinear.SchoenfliesReduction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SchoenfliesFoundations.lean ======
section


namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem schoenflies_input : SchoenfliesInput where
  isSimplyEmbedded_frontier_of_convex _ hconv hball :=
    PiecewiseLinear.isSimplyEmbedded_frontier_of_convex hconv hball
  isSimplyEmbedded_frontier_coneComplex L _ hp hfinite hL := by
    let _ : Finite L.faces := hfinite.to_subtype
    exact PiecewiseLinear.isSimplyEmbedded_frontier_coneComplex L hp hL
  isSimplyEmbedded_union_sdiff_diskInterior _ _ _ _ ℓ _ hS₁ hS₂ hq hℓ hDr hD :=
    isSimplyEmbedded_union_sdiff_diskInterior_of_subset_fiber hS₁ hS₂ hq ℓ hℓ hDr hD
  exists_two_free_disk_cells _ _ h hmore := h.exists_two_free_disk_cells hmore

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SchoenfliesFoundations.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HeightFilling.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_continuousLinearMap_injOn_heightIndex_eq
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsPLSphere 2 L.space) (hdim : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ L.vertices)
    {A : Set E} (hA : A.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : E →L[ℝ] ℝ, dist f ℓ < ε ∧ f ≠ 0 ∧ InjOn f A ∧
      heightIndex L.space f = heightIndex L.space ℓ := by
  have hclose : ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, dist f ℓ < ε :=
    Metric.ball_mem_nhds ℓ hε
  have hne : ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, f ≠ 0 :=
    isOpen_compl_singleton.mem_nhds hℓ
  obtain ⟨δ, hδ, hδgood⟩ := Metric.mem_nhds_iff.mp
    (hclose.and (hne.and (eventually_heightIndex_eq L hL hdim ℓ hℓ hinj)))
  obtain ⟨f, hf, hfinj⟩ := exists_continuousLinearMap_injOn hA ℓ hδ
  obtain ⟨hfclose, hfne, hfindex⟩ := hδgood hf
  exact ⟨f, hfclose, hfne, hfinj, hfindex⟩

open Classical in
theorem exists_filling_injOn_vertices_of_heightIndex_eq_zero
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsPLSphere 2 L.space) (hdim : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ L.vertices)
    (hzero : heightIndex L.space ℓ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (f : E →L[ℝ] ℝ),
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧
      (boundaryComplex 3 R).space = L.space ∧ frontier R.space = L.space ∧
      closure (interior R.space) = R.space ∧ IsConnected (interior R.space) ∧
      IsConnected R.spaceᶜ ∧ dist f ℓ < ε ∧ f ≠ 0 ∧ InjOn f R.vertices ∧
      heightIndex L.space f = 0 ∧
      ∀ r : ℝ, (∃ x ∈ L.space, f x < r) → (∃ y ∈ L.space, r < f y) →
        ∃ g : (Fin 3 → ℝ) → E,
          IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (R.space ∩ {x | f x = r}) ∧
          g '' stdSimplexBoundary 2 = L.space ∩ {x | f x = r} := by
  obtain ⟨R, hRfin, hRman, hRboundary, hRfront, hRcl, hRconn, hRext⟩ :=
    hL.isCombinatorialManifold.exists_isCombinatorialManifoldWithBoundary_boundaryComplex
      L hdim hL.isConnected
  have hvertices : R.vertices.Finite :=
    hRfin.preimage Finset.singleton_injective.injOn
  obtain ⟨f, hfclose, hfne, hfinj, hfindex⟩ :=
    exists_continuousLinearMap_injOn_heightIndex_eq L hL hdim ℓ hℓ hinj hvertices hε
  refine ⟨R, f, hRfin, hRman, hRboundary, hRfront, hRcl, hRconn, hRext,
    hfclose, hfne, hfinj, hfindex.trans hzero, ?_⟩
  let _ : Finite R.faces := hRfin.to_subtype
  let B := boundaryComplex 3 R
  let _ : Finite B.faces := (boundaryComplex_faces_finite 3 R).to_subtype
  have hB : IsPLSphere 2 B.space := hRboundary.symm ▸ hL
  have hfB : InjOn f B.vertices := hfinj.mono (fun _ hv => boundaryComplex_faces_subset 3 R hv)
  intro r hbelow habove
  have hfrontB : frontier R.space = B.space := hRfront.trans hRboundary.symm
  have hzeroB : heightIndex B.space f = 0 := by rw [hRboundary, hfindex, hzero]
  obtain ⟨g, hg, hgB⟩ := exists_isPLHomeomorphOn_filling_fiber_of_heightIndex_eq_zero
    B R hB hdim hfrontB hRcl hRconn.isPreconnected f hfne hfB hzeroB r
      (by rwa [hRboundary]) (by rwa [hRboundary])
  exact ⟨g, hg, hRboundary ▸ hgB⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HeightFilling.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Schoenflies.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isSimplyEmbedded_frontier_of_heightIndex_eq_zero (I : SchoenfliesInput)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hS : IsPLSphere 2 (frontier K.space))
    (hreg : closure (interior K.space) = K.space) (hconn : IsPreconnected (interior K.space))
    (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex (frontier K.space) ℓ = 0) : IsSimplyEmbedded (frontier K.space) := by
  classical
  have hcompact := (isPolyhedron_space K).isCompact
  have hne : K.space.Nonempty := hS.nonempty.mono hcompact.isClosed.frontier_subset
  obtain ⟨v₀, -, p, hp, hbound, -, -⟩ := exists_extreme_height_fibers K hne ℓ.toLinearMap hinj
  obtain ⟨s, hs, hps, hcard⟩ := hK.exists_face_superset_card_eq hp
  have hpS : p ∈ s := hps (Finset.mem_singleton_self p)
  have herase : (s.erase p).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hpS, hcard]
    norm_num)
  obtain ⟨v, hv⟩ := herase
  have hvK : v ∈ K.vertices := K.down_closed hs
    (Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hv)) (Finset.singleton_nonempty v)
  obtain ⟨q, hq, hqmax⟩ := Set.exists_max_image (K.vertices \ {p}) ℓ
    (SimplicialComplex.finite_vertices K).sdiff ⟨v, hvK, Finset.ne_of_mem_erase hv⟩
  have hqp : ℓ q < ℓ p := lt_of_le_of_ne (hbound q (K.vertices_subset_space hq.1)).2
    (fun h => hq.2 (hinj hq.1 hp h))
  obtain ⟨r, hqr, hrp⟩ := exists_between hqp
  have hother : ∀ v ∈ K.vertices, v ≠ p → ℓ v < r :=
    fun v hv hvp => (hqmax v ⟨hv, hvp⟩).trans_lt hqr
  have hbelow : ∃ x ∈ frontier K.space, ℓ x < r :=
    (Topology.exists_mem_frontier_apply_lt_iff hcompact ℓ r).mpr
      ⟨q, K.vertices_subset_space hq.1, hqr⟩
  have habove : ∃ x ∈ frontier K.space, r < ℓ x :=
    (Topology.exists_mem_frontier_lt_apply_iff hcompact ℓ r).mpr
      ⟨p, K.vertices_subset_space hp, hrp⟩
  obtain ⟨-, -, -, -, g, hg, hgb⟩ := exists_isPLDiskDecomposition_fiber_of_heightIndex_eq_zero
    K hK hS (by simp) hreg hconn ℓ hℓ hinj hzero r hbelow habove
  have hleft := isSimplyEmbedded_frontier_sublevel_of_heightIndex_eq_zero I K hK hS hreg hconn
    ℓ hℓ hinj hzero r hbelow habove
  have hright := isSimplyEmbedded_frontier_superlevel_of_other_vertices_lt I K ℓ.toLinearMap hp
    hrp hother ⟨g, hg⟩
  exact isSimplyEmbedded_frontier_of_sublevel_superlevel I hcompact.isClosed ℓ hℓ r hleft hright hg
      hgb

theorem isSimplyEmbedded_of_heightIndex_eq_zero (I : SchoenfliesInput)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices) (hzero : heightIndex K.space ℓ = 0) :
    IsSimplyEmbedded K.space := by
  obtain ⟨R, f, hRfin, hRman, -, hRfront, hRcl, hRconn, -, -, hfne, hfinj, hfzero, -⟩ :=
    exists_filling_injOn_vertices_of_heightIndex_eq_zero K hK (by simp) ℓ hℓ hinj hzero
      (show (0 : ℝ) < 1 by norm_num)
  let _ : Finite R.faces := hRfin.to_subtype
  have hS : IsPLSphere 2 (frontier R.space) := hRfront.symm ▸ hK
  have hzeroR : heightIndex (frontier R.space) f = 0 := by rwa [hRfront]
  have h := isSimplyEmbedded_frontier_of_heightIndex_eq_zero I R hRman hS hRcl
    hRconn.isPreconnected f hfne hfinj hzeroR
  rwa [hRfront] at h

theorem isSimplyEmbedded_of_isPLSphere_two (I : SchoenfliesInput)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsPLSphere 2 S) : IsSimplyEmbedded S := by
  apply isSimplyEmbedded_of_heightIndex_zero_case I ?_ hS
  intro K hKfin hK ℓ hℓ hinj hzero
  let _ : Finite K.faces := hKfin
  exact isSimplyEmbedded_of_heightIndex_eq_zero I K hK ℓ hℓ hinj hzero

theorem exists_isPLBall_of_isPLSphere_two (I : SchoenfliesInput)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsPLSphere 2 S) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 3)), IsPLBall 3 B ∧ frontier B = S ∧ Bornology.IsBounded B :=
        by
  obtain ⟨B, hB, hfront, hbounded, -⟩ :=
    exists_hasPushProperty_of_isSimplyEmbedded (isSimplyEmbedded_of_isPLSphere_two I hS)
  exact ⟨B, hB, hfront, hbounded⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Schoenflies.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLSchoenflies.lean ======
section


namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLSphere.isSimplyEmbedded {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsPLSphere 2 S) : IsSimplyEmbedded S :=
  isSimplyEmbedded_of_isPLSphere_two schoenflies_input hS

theorem IsPLSphere.exists_isPLBall_frontier_eq {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsPLSphere 2 S) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
      IsPLBall 3 B ∧ frontier B = S ∧ Bornology.IsBounded B :=
  exists_isPLBall_of_isPLSphere_two schoenflies_input hS

theorem forall_isSimplyEmbedded_of_isPLSphere_two :
    ∀ S : Set (EuclideanSpace ℝ (Fin 3)), IsPLSphere 2 S → IsSimplyEmbedded S :=
  fun _ hS => hS.isSimplyEmbedded

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLSchoenflies.lean ======
