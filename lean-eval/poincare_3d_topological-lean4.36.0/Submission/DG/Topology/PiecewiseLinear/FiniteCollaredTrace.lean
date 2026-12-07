-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/SurfaceInnermostDisk.lean, DifferentialGeometry/Topology/PiecewiseLinear/FiniteCollaredTrace.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.PLDiskCircleComplement
import Submission.DG.Topology.PiecewiseLinear.ManifoldSubcomplexBoundary
import Submission.DG.Topology.PiecewiseLinear.ExistsCombinatorialTriangulation
import Submission.DG.Topology.PiecewiseLinear.SurfaceCircleCollar

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceInnermostDisk.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCombinatorialManifold.exists_innermost_disk
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) {ι : Type*} [Finite ι] {J : ι → Set E}
    (hJ : ∀ i, IsPLSphere 1 (J i)) (hJK : ∀ i, J i ⊆ K.space)
    (hdisj : Pairwise fun i j => Disjoint (J i) (J j))
    (hseed : ∃ (i : ι) (D : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ K.space ∧
        q '' stdSimplexBoundary 2 = J i) :
    ∃ (i : ι) (D : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ K.space ∧
        q '' stdSimplexBoundary 2 = J i ∧ ∀ j, j ≠ i → Disjoint D (J j) := by
  classical
  have hside : ∀ {D Y : Set E} {q : (Fin 3 → ℝ) → E} {i : ι},
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D → D ⊆ K.space →
      q '' stdSimplexBoundary 2 = J i → IsPreconnected Y → Y ⊆ K.space →
      Disjoint Y (J i) → Y ⊆ D ∨ Disjoint D Y := by
    intro D Y q i hq hDK hqJ hY hYK hYJ
    have hD : IsPLBall 2 D := ⟨q, hq⟩
    have hmeet : D ∩ closure (K.space \ D) = J i := by
      rw [hK.inter_closure_sdiff_eq_image_stdSimplexBoundary K hq hDK, hqJ]
    have hcover : Y ⊆ D ∪ closure (K.space \ D) := fun y hy => by
      by_cases hyD : y ∈ D
      · exact Or.inl hyD
      · exact Or.inr (subset_closure ⟨hYK hy, hyD⟩)
    have hdis : Y ∩ (D ∩ closure (K.space \ D)) = ∅ := by
      rw [hmeet]
      exact hYJ.inter_eq
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hY D (closure (K.space \ D))
      hD.isPolyhedron.isClosed isClosed_closure hcover hdis with h | h
    · exact Or.inl h
    · refine Or.inr (Set.disjoint_left.mpr fun y hyD hyY => ?_)
      have hy : y ∈ D ∩ closure (K.space \ D) := ⟨hyD, h hyY⟩
      rw [hmeet] at hy
      exact Set.disjoint_left.mp hYJ hyY hy
  have hex : ∃ n, ∃ (i : ι) (D : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ K.space ∧
        q '' stdSimplexBoundary 2 = J i ∧ {j | j ≠ i ∧ J j ⊆ D}.ncard = n := by
    obtain ⟨i, D, q, hq, hDK, hqJ⟩ := hseed
    exact ⟨_, i, D, q, hq, hDK, hqJ, rfl⟩
  obtain ⟨i, D, q, hq, hDK, hqJ, hn⟩ := Nat.find_spec hex
  have hnone : ∀ j, j ≠ i → ¬ J j ⊆ D := by
    intro j hji hjD
    have hjbd : Disjoint (J j) (q '' stdSimplexBoundary 2) := hqJ ▸ hdisj hji
    obtain ⟨R, Q, q', -, hq', hRQ, hmeet, hq'J, hbdR⟩ :=
      hq.exists_disk_complement_of_circle (hJ j) hjD hjbd
    have hQD : Q ⊆ D := subset_union_right.trans hRQ.subset
    have hQi : Disjoint (J i) Q := by
      refine Set.disjoint_left.mpr fun x hxi hxQ => ?_
      have hxR : x ∈ R := hbdR (hqJ.symm ▸ hxi)
      have hxj : x ∈ J j := hmeet.subset ⟨hxR, hxQ⟩
      exact Set.disjoint_left.mp (hdisj hji) hxj hxi
    have hlt : {k | k ≠ j ∧ J k ⊆ Q}.ncard < {k | k ≠ i ∧ J k ⊆ D}.ncard := by
      refine Set.ncard_lt_ncard (ssubset_of_subset_not_subset
        (fun k hk => ⟨fun hki => ?_, hk.2.trans hQD⟩) fun hsub => ?_)
      · obtain ⟨y, hy⟩ := (hJ k).nonempty
        subst k
        exact Set.disjoint_left.mp hQi hy (hk.2 hy)
      · exact (hsub ⟨hji, hjD⟩).1 rfl
    have hmin := Nat.find_min' hex ⟨j, Q, q', hq', hQD.trans hDK, hq'J, rfl⟩
    omega
  refine ⟨i, D, q, hq, hDK, hqJ, fun j hji => ?_⟩
  rcases hside hq hDK hqJ (hJ j).isConnected.isPreconnected (hJK j) (hdisj hji) with h | h
  · exact absurd h (hnone j hji)
  · exact h

theorem IsPLTorus.exists_innermost_disk {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : IsPLTorus T) {ι : Type*} [Finite ι]
    {J : ι → Set (EuclideanSpace ℝ (Fin 3))}
    (hJ : ∀ i, IsPLSphere 1 (J i)) (hJT : ∀ i, J i ⊆ T)
    (hdisj : Pairwise fun i j => Disjoint (J i) (J j))
    (hseed : ∃ (i : ι) (D : Set (EuclideanSpace ℝ (Fin 3)))
      (q : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ T ∧
        q '' stdSimplexBoundary 2 = J i) :
    ∃ (i : ι) (D : Set (EuclideanSpace ℝ (Fin 3)))
      (q : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ T ∧
        q '' stdSimplexBoundary 2 = J i ∧ ∀ j, j ≠ i → Disjoint D (J j) := by
  obtain ⟨K, hKfin, hK, -, hKT⟩ := hT.exists_combinatorial_triangulation
  let _ : Finite K.faces := hKfin.to_subtype
  rw [← hKT] at hJT hseed ⊢
  exact hK.exists_innermost_disk K hJ hJT hdisj hseed

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceInnermostDisk.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/FiniteCollaredTrace.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

structure HasFiniteCollaredTrace (L T : Set E3) : Prop where
  isPolyhedron : IsPolyhedron L
  finiteTrace : (traceCircles L T).Finite
  traceCover : L ∩ T = ⋃ G ∈ traceCircles L T, G
  circleCollar : ∀ G ∈ traceCircles L T, HasPLCircleCollar L G

theorem HasFiniteCollaredTrace.exists_innermost_disk_neighborhood {L T O : Set E3}
    (h : HasFiniteCollaredTrace L T) (hT : IsPLTorus T)
    (hO : IsOpen O) (hTO : T ⊆ O)
    (hnull : ∃ G ∈ traceCircles L T, boundsDiskIn G T) :
    ∃ (G Δ Ω : Set E3) (r : (Fin 3 → ℝ) → E3),
      G ∈ traceCircles L T ∧ IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧
      Δ ⊆ T ∧ r '' stdSimplexBoundary 2 = G ∧ IsOpen Ω ∧ Δ ⊆ Ω ∧ Ω ⊆ O ∧
      Δ ∩ L = G ∧ Ω ∩ L ∩ T ⊆ G ∧
      ∀ J ∈ traceCircles L T, J ≠ G → Disjoint Ω J := by
  classical
  let _ : Finite (traceCircles L T) := h.finiteTrace.to_subtype
  have hseed : ∃ (G : traceCircles L T) (Δ : Set E3) (r : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧ Δ ⊆ T ∧
        r '' stdSimplexBoundary 2 = (G : Set E3) := by
    obtain ⟨G, hG, Δ, r, hr, hΔT, hGr⟩ := hnull
    exact ⟨⟨G, hG⟩, Δ, r, hr, hΔT, hGr.symm⟩
  obtain ⟨G, Δ, r, hr, hΔT, hrG, hdis⟩ := hT.exists_innermost_disk
    (fun G : traceCircles L T => traceCircles_isPLSphere G.property)
    (fun G => (traceCircles_subset G.property).trans inter_subset_right)
    (fun G J hne => pairwiseDisjoint_traceCircles L T G.property J.property
      (fun heq => hne (Subtype.ext heq))) hseed
  have hGΔ : (G : Set E3) ⊆ Δ := hrG ▸
    (image_mono (s := stdSimplexBoundary 2) (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (fun _ hx => hx.1)).trans hr.image_eq.subset
  have hdis' : ∀ J ∈ traceCircles L T, J ≠ (G : Set E3) → Disjoint Δ J := by
    intro J hJ hJG
    exact hdis ⟨J, hJ⟩ (fun heq => hJG (congrArg Subtype.val heq))
  let F := ⋃ J ∈ traceCircles L T \ {(G : Set E3)}, J
  have hF : IsClosed F := (h.finiteTrace.sdiff).isClosed_biUnion fun J hJ =>
    (traceCircles_isPLSphere hJ.1).isPolyhedron.isClosed
  let Ω := O \ F
  have hΔΩ : Δ ⊆ Ω := by
    intro x hxΔ
    refine ⟨hTO (hΔT hxΔ), ?_⟩
    intro hxF
    obtain ⟨J, hJ, hxJ⟩ := mem_iUnion₂.mp hxF
    exact disjoint_left.mp (hdis' J hJ.1 hJ.2) hxΔ hxJ
  have hisolated : Ω ∩ L ∩ T ⊆ (G : Set E3) := by
    rintro x ⟨⟨hxΩ, hxL⟩, hxT⟩
    obtain ⟨J, hJ, hxJ⟩ := mem_iUnion₂.mp (h.traceCover.subset ⟨hxL, hxT⟩)
    by_cases hJG : J = (G : Set E3)
    · exact hJG ▸ hxJ
    · exact (hxΩ.2 (mem_iUnion₂.mpr ⟨J, ⟨hJ, hJG⟩, hxJ⟩)).elim
  refine ⟨G, Δ, Ω, r, G.property, hr, hΔT, hrG, hO.sdiff hF, hΔΩ,
    sdiff_subset, ?_, hisolated, ?_⟩
  · exact Subset.antisymm (fun x hx => hisolated ⟨⟨hΔΩ hx.1, hx.2⟩, hΔT hx.1⟩)
      (fun x hx => ⟨hGΔ hx, (traceCircles_subset G.property hx).1⟩)
  · intro J hJ hJG
    exact disjoint_left.mpr fun x hx hxJ =>
      hx.2 (mem_iUnion₂.mpr ⟨J, ⟨hJ, hJG⟩, hxJ⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/FiniteCollaredTrace.lean ======
