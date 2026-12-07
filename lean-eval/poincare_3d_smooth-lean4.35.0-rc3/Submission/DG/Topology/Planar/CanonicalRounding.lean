-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Planar/PolygonVertexArcs.lean, DifferentialGeometry/Topology/Planar/VertexRoundingFrontier.lean, DifferentialGeometry/Topology/Planar/RoundingIsotopy.lean, DifferentialGeometry/Topology/Planar/CanonicalRounding.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Convex.Segment
import Submission.DG.Topology.Planar.VertexRoundingProfile
import Submission.DG.Topology.Compactness.FiniteReplacement
import Mathlib.Data.Finset.Lattice.Fold
import Submission.DG.Topology.Planar.CornerRounding
import Submission.DG.Analysis.Calculus.RegularRegion
import Submission.DG.Topology.Planar.CurveRounding
import Submission.DG.Topology.Embedding.PeriodicCurveIsotopy

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Planar/PolygonVertexArcs.lean ======
section


open Set

namespace Schoenflies.PrePolygon

variable {m : ℕ}

noncomputable def vertexArc (P : PrePolygon m) (i : ZMod (m + 3)) : Set Plane :=
  segment ℝ (midpoint ℝ (P.vertex (i - 1)) (P.vertex i)) (P.vertex i) ∪
    segment ℝ (P.vertex i) (midpoint ℝ (P.vertex i) (P.vertex (i + 1)))

theorem isCompact_vertexArc (P : PrePolygon m) (i : ZMod (m + 3)) :
    IsCompact (P.vertexArc i) :=
  (isCompact_segment _ _).union (isCompact_segment _ _)

theorem vertex_mem_vertexArc (P : PrePolygon m) (i : ZMod (m + 3)) :
    P.vertex i ∈ P.vertexArc i := Or.inl (right_mem_segment ℝ _ _)

theorem vertexArc_subset_incident_edges (P : PrePolygon m) (i : ZMod (m + 3)) :
    P.vertexArc i ⊆ P.edge (i - 1) ∪ P.edge i := by
  apply union_subset_union
  · simpa only [edge, sub_add_cancel] using
      (convex_segment (P.vertex (i - 1)) (P.vertex i)).segment_subset
        (midpoint_mem_segment _ _) (right_mem_segment ℝ _ _)
  · exact (convex_segment (P.vertex i) (P.vertex (i + 1))).segment_subset
      (left_mem_segment ℝ _ _) (midpoint_mem_segment _ _)

theorem vertexArc_subset_carrier (P : PrePolygon m) (i : ZMod (m + 3)) :
    P.vertexArc i ⊆ P.carrier :=
  (P.vertexArc_subset_incident_edges i).trans
    (union_subset (P.edge_subset_carrier _) (P.edge_subset_carrier _))

theorem vertex_mem_vertexArc_iff (P : PrePolygon m) (i j : ZMod (m + 3)) :
    P.vertex j ∈ P.vertexArc i ↔ j = i := by
  refine ⟨?_, fun h => h ▸ P.vertex_mem_vertexArc i⟩
  intro hj
  rcases hj with hj | hj
  · have hseg : P.vertex j ∈ P.edge (i - 1) := by
      simpa only [edge, sub_add_cancel] using
        (convex_segment (P.vertex (i - 1)) (P.vertex i)).segment_subset
          (midpoint_mem_segment _ _) (right_mem_segment ℝ _ _) hj
    rcases vertex_mem_edge_elim hseg with he | he
    · have hne : P.vertex (i - 1) ≠ P.vertex i := by
        simpa only [sub_add_cancel] using P.vertex_ne_succ (i - 1)
      exact False.elim (left_notMem_right_half hne (midpoint_mem_openSegment _ _) (he ▸ hj))
    · exact P.vertex_inj (by simpa only [sub_add_cancel, mem_singleton_iff] using he)
  · have hseg : P.vertex j ∈ P.edge i :=
      (convex_segment (P.vertex i) (P.vertex (i + 1))).segment_subset
        (left_mem_segment ℝ _ _) (midpoint_mem_segment _ _) hj
    rcases vertex_mem_edge_elim hseg with he | he
    · exact P.vertex_inj he
    · exact False.elim (right_notMem_left_half (P.vertex_ne_succ i)
        (midpoint_mem_openSegment _ _) (he ▸ hj))

theorem iUnion_vertexArc (P : PrePolygon m) : (⋃ i, P.vertexArc i) = P.carrier := by
  apply Subset.antisymm
  · exact iUnion_subset (P.vertexArc_subset_carrier)
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    change p ∈ segment ℝ (P.vertex i) (P.vertex (i + 1)) at hi
    rw [segment_split (midpoint_mem_segment _ _)] at hi
    rcases hi with hi | hi
    · exact mem_iUnion.mpr ⟨i, Or.inr hi⟩
    · exact mem_iUnion.mpr ⟨i + 1, Or.inl (by simpa only [add_sub_cancel_right] using hi)⟩

theorem affine_image_vertexArc (P : PrePolygon m) (i : ZMod (m + 3))
    (e : Plane ≃ᵃ[ℝ] Plane) {r d : ℝ} (hr : 0 < r)
    (ha : e (P.vertex (i - 1)) = Plane.mk (-1) 0)
    (hp : e (P.vertex i) = 0)
    (hb : e (P.vertex (i + 1)) = Plane.mk r (d * r)) :
    e '' P.vertexArc i = {q : Plane | q 0 ∈ Icc (-(1 / 2 : ℝ)) (r / 2) ∧
      q 1 = d * max (q 0) 0} := by
  have heleft : e (midpoint ℝ (P.vertex (i - 1)) (P.vertex i)) =
      Plane.mk (-(1 / 2 : ℝ)) 0 := by
    rw [e.map_midpoint, ha, hp]
    ext j
    fin_cases j <;> norm_num [midpoint, AffineMap.lineMap_apply_module, Plane.mk, PiLp.add_apply]
  have heright : e (midpoint ℝ (P.vertex i) (P.vertex (i + 1))) =
      Plane.mk (r / 2) (d * (r / 2)) := by
    rw [e.map_midpoint, hp, hb]
    ext j
    fin_cases j <;> simp [midpoint, AffineMap.lineMap_apply_module, Plane.mk] <;> ring
  rw [vertexArc, image_union]
  change e.toAffineMap '' _ ∪ e.toAffineMap '' _ = _
  rw [image_segment ℝ e.toAffineMap, image_segment ℝ e.toAffineMap]
  change segment ℝ (e (midpoint ℝ (P.vertex (i - 1)) (P.vertex i))) (e (P.vertex i)) ∪
    segment ℝ (e (P.vertex i)) (e (midpoint ℝ (P.vertex i) (P.vertex (i + 1)))) = _
  rw [heleft, heright, hp]
  ext q
  have hzero : Plane.mk 0 0 = 0 := by ext j; fin_cases j <;> rfl
  simpa only [hzero, mem_ofPred_eq] using
    (mem_union_segments_iff_max (a := (1 / 2 : ℝ)) (r := r / 2) (d := d) (p := q)
      (by norm_num) (half_pos hr))

theorem exists_disjoint_open_vertexArc_neighborhoods (P : PrePolygon m)
    (O : ZMod (m + 3) → Set Plane) (hO : ∀ i, IsOpen (O i))
    (hiO : ∀ i, P.vertex i ∈ O i) :
    ∃ U : ZMod (m + 3) → Set Plane,
      (∀ i, IsOpen (U i) ∧ P.vertex i ∈ U i ∧ U i ⊆ O i) ∧
      (Pairwise fun i j => Disjoint (U i) (U j)) ∧
      ∀ i j, i ≠ j → Disjoint (U i) (P.vertexArc j) := by
  let C := fun i : ZMod (m + 3) => ⋃ j : {j : ZMod (m + 3) // j ≠ i}, P.vertexArc j
  have hC (i) : IsClosed (C i) := (isCompact_iUnion fun j : {j : ZMod (m + 3) // j ≠ i} =>
    P.isCompact_vertexArc j).isClosed
  have hiC (i) : P.vertex i ∉ C i := by
    intro hi
    obtain ⟨j, hj⟩ := mem_iUnion.mp hi
    exact j.property ((P.vertex_mem_vertexArc_iff j i).mp hj).symm
  obtain ⟨U, hU, hdisj⟩ := Set.exists_pairwise_disjoint_open_neighborhoods
    P.vertex P.vertex_inj (fun i => O i \ C i)
    (fun i => (hO i).sdiff (hC i)) (fun i => ⟨hiO i, hiC i⟩)
  refine ⟨U, fun i => ⟨(hU i).1, (hU i).2.1,
    fun p hp => ((hU i).2.2 hp).1⟩, hdisj, ?_⟩
  intro i j hij
  apply disjoint_left.mpr
  intro p hp hpj
  exact ((hU i).2.2 hp).2 (mem_iUnion.mpr ⟨⟨j, hij.symm⟩, hpj⟩)

end Schoenflies.PrePolygon
end
-- ====== end DifferentialGeometry/Topology/Planar/PolygonVertexArcs.lean ======

-- ====== begin DifferentialGeometry/Topology/Planar/VertexRoundingFrontier.lean ======
section


open Set Metric Filter
open scoped Topology

namespace Schoenflies

open DifferentialGeometry.Analysis (roundedPolygonalCurve)

theorem PrePolygon.frontier_finite_vertex_rounding
    {m : ℕ} (P : PrePolygon m)
    (e : ZMod (m + 3) → Plane ≃ᵃ[ℝ] Plane)
    (U : ZMod (m + 3) → Set Plane) (r d s R : ZMod (m + 3) → ℝ)
    (hnorm : ∀ i, e i (P.vertex (i - 1)) = Plane.mk (-1) 0 ∧
      e i (P.vertex i) = 0 ∧ e i (P.vertex (i + 1)) = Plane.mk (r i) (d i * r i))
    (hr : ∀ i, 0 < r i) (hd : ∀ i, d i = 0 ∨ d i = 1)
    (hunit : ∀ i, d i = 1 → r i = 1) (hs : ∀ i, s i ≠ 0)
    (hU : ∀ i, IsOpen (U i)) (hdisj : Pairwise fun i j => Disjoint (U i) (U j))
    (hArc : ∀ i j, i ≠ j → Disjoint (U i) (P.vertexArc j))
    (hstrip : ∀ i, ∀ p ∈ U i, (e i p) 0 ∈ Icc (-(1 / 2 : ℝ)) (r i / 2))
    (hside : ∀ i, ∀ p ∈ U i, p ∈ closure (inside P.carrier) ↔
      0 ≤ s i * ((e i p) 1 - d i * max ((e i p) 0) 0))
    {h σ : ℝ} (hh : 0 < h) (hσ : 0 < σ) (hσh : σ < h / 2)
    (hR : ∀ i, 3 * (σ / h) < R i)
    (hKU : ∀ i, e i ⁻¹' closedBall (0 : Plane) (R i) ⊆ U i) :
    let D := closure (inside P.carrier)
    let D' := (D \ ⋃ i, e i ⁻¹' ball (0 : Plane) (R i)) ∪
      ⋃ i, (e i ⁻¹' closedBall (0 : Plane) (R i)) ∩
        {p | 0 ≤ s i * ((e i p) 1 - d i * Real.smoothMax (σ / h) ((e i p) 0) 0)}
    IsCompact D' ∧ range (roundedPolygonalCurve h σ (fun k : ℤ => P.vertex k)) =
      frontier D' := by
  let D := closure (inside P.carrier)
  let N := fun i => e i ⁻¹' ball (0 : Plane) (R i)
  let K := fun i => e i ⁻¹' closedBall (0 : Plane) (R i)
  let H := fun i p => s i * ((e i p) 1 - d i * Real.smoothMax (σ / h) ((e i p) 0) 0)
  let A := fun i => e i ⁻¹' {q : Plane | q 0 ∈ Icc (-(1 / 2 : ℝ)) (r i / 2) ∧
    q 1 = d i * Real.smoothMax (σ / h) (q 0) 0}
  let D' := (D \ ⋃ i, N i) ∪ ⋃ i, K i ∩ {p | 0 ≤ H i p}
  have hε : 0 < σ / h := div_pos hσ hh
  have hN (i) : IsOpen (N i) := isOpen_ball.preimage (e i).toAffineMap.continuous_of_finiteDimensional
  have hK (i) : IsCompact (K i) := by
    rw [show K i = (e i).symm '' closedBall (0 : Plane) (R i) from
      ((e i).toEquiv.image_symm_eq_preimage _).symm]
    exact (isCompact_closedBall _ _).image (e i).symm.toAffineMap.continuous_of_finiteDimensional
  have hNK (i) : N i ⊆ K i := preimage_mono ball_subset_closedBall
  have hH (i) := affine_smooth_corner_regular (e i) (σ / h) (d i) (s i) (hs i)
  have heq (i) (p) (hp : p ∈ U i \ N i) : (0 ≤ H i p) ↔ p ∈ D := by
    have hnormp : R i ≤ ‖e i p‖ := by
      have hn : ¬ ‖e i p‖ < R i := by
        simpa only [N, mem_preimage, mem_ball_zero_iff] using hp.2
      exact le_of_not_gt hn
    exact (smooth_corner_signs_eq_outside_ball (σ := s i) hε (hd i)
      ((hR i).trans_le hnormp)).1.trans (hside i p hp.1).symm
  obtain ⟨hD', hlocal, hout⟩ := Set.isCompact_finite_disjoint_replacement
    P.isSeparating_carrier.isBounded_inside.isCompact_closure hN hK
    (fun i => isClosed_le continuous_const (hH i).1.continuous) hNK hKU hdisj heq
  have hfront (i) (p) (hp : p ∈ U i) : p ∈ frontier D' ↔
      (e i p) 1 = d i * Real.smoothMax (σ / h) ((e i p) 0) 0 := by
    have hf := (DifferentialGeometry.Analysis.interior_frontier_iff_of_local_regular_superlevel
      hD'.isClosed (hU i) (hH i).1.continuous (fun p _ _ => (hH i).2 p)
      (hlocal i) p hp).2
    change (p ∈ frontier D' ↔ H i p = 0) at hf
    rw [hf]
    simp only [H, mul_eq_zero, hs i, false_or, sub_eq_zero]
  have hAout (i) (p) (hp : p ∉ K i) : p ∈ A i ↔ p ∈ P.vertexArc i := by
    have hpR : R i < ‖e i p‖ := by
      simpa only [K, mem_preimage, mem_closedBall_zero_iff, not_le] using hp
    have hgraph := (smooth_corner_signs_eq_outside_ball (σ := s i) hε (hd i)
      ((hR i).trans hpR)).2.2
    rw [← (e i).injective.mem_set_image (s := P.vertexArc i), P.affine_image_vertexArc i (e i) (hr i)
      (hnorm i).1 (hnorm i).2.1 (hnorm i).2.2]
    change (_ ∧ _) ↔ (_ ∧ _)
    exact and_congr Iff.rfl hgraph
  have hAin (i) (p) (hp : p ∈ U i) : p ∈ ⋃ j, A j ↔
      (e i p) 1 = d i * Real.smoothMax (σ / h) ((e i p) 0) 0 := by
    constructor
    · intro hpA
      obtain ⟨j, hpj⟩ := mem_iUnion.mp hpA
      by_cases hji : j = i
      · exact (hji ▸ hpj).2
      · have hnotK : p ∉ K j := fun h =>
          disjoint_left.mp (hdisj hji) (hKU j h) hp
        exact False.elim (disjoint_left.mp (hArc i j (Ne.symm hji)) hp
          ((hAout j p hnotK).mp hpj))
    · intro hpH
      exact mem_iUnion.mpr ⟨i, hstrip i p hp, hpH⟩
  have hAoutside (p) (hp : p ∉ ⋃ i, U i) : p ∈ ⋃ i, A i ↔ p ∈ P.carrier := by
    rw [← P.iUnion_vertexArc]
    simp only [mem_iUnion]
    apply exists_congr
    intro i
    exact hAout i p (fun h => hp (mem_iUnion.mpr ⟨i, hKU i h⟩))
  have hfD : frontier D = P.carrier := by
    calc
      frontier D = closure (inside P.carrier) \ inside P.carrier := by
        change frontier (closure (inside P.carrier)) = _
        rw [frontier, closure_closure,
          interior_closure_inside_of_separating P.isSeparating_carrier]
      _ = frontier (inside P.carrier) := by
        rw [frontier, P.isSeparating_carrier.isOpen_inside.interior_eq]
      _ = P.carrier := P.isSeparating_carrier.frontier_inside
  have hFout (p) (hp : p ∉ ⋃ i, U i) : p ∈ frontier D' ↔ p ∈ P.carrier := by
    have hpK : p ∉ ⋃ i, K i := fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact hp (mem_iUnion.mpr ⟨i, hKU i hi⟩)
    have hsame : D' =ᶠ[𝓝 p] D := by
      filter_upwards [(isCompact_iUnion hK).isClosed.isOpen_compl.mem_nhds hpK] with q hq
      exact propext (hout q hq)
    rw [← hfD, hD'.isClosed.frontier_eq, isClosed_closure.frontier_eq]
    change (p ∈ D' ∧ p ∉ interior D') ↔ (p ∈ D ∧ p ∉ interior D)
    exact and_congr (hout p hpK) (not_congr hsame.mem_interior_iff)
  refine ⟨hD', ?_⟩
  rw [range_roundedPolygonalCurve_eq_iUnion_graphs P.vertex e r d hnorm hr hd hunit hh hσ hσh]
  ext p
  by_cases hp : p ∈ ⋃ i, U i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact (hAin i p hi).trans (hfront i p hi).symm
  · exact (hAoutside p hp).trans (hFout p hp).symm

open LeanEval.Topology.ClassificationOfSurfaces.Moise in
theorem PrePolygon.exists_finite_vertex_roundings_frontier
    {m : ℕ} (P : PrePolygon m) {h : ℝ} (hh : 0 < h) :
    ∃ (e : ZMod (m + 3) → Plane ≃ᵃ[ℝ] Plane)
      (U : ZMod (m + 3) → Set Plane) (r d s R : ZMod (m + 3) → ℝ) (δ : ℝ),
      (∀ i, 0 < r i ∧ e i (P.vertex (i - 1)) = Plane.mk (-1) 0 ∧
        e i (P.vertex (i + 1)) = Plane.mk (r i) (d i * r i) ∧ e i (P.vertex i) = 0) ∧
      (∀ i, IsOpen (U i) ∧ P.vertex i ∈ U i ∧ (d i = 0 ∨ d i = 1) ∧
        (s i = -1 ∨ s i = 1) ∧
        ∀ p ∈ U i, p ∈ closure (inside P.carrier) ↔
          0 ≤ s i * ((e i p) 1 - d i * max ((e i p) 0) 0)) ∧
      (Pairwise fun i j => Disjoint (U i) (U j)) ∧
      (∀ i, e i ⁻¹' closedBall (0 : Plane) (R i) ⊆ U i) ∧ 0 < δ ∧
      ∀ ε ∈ Ioo (0 : ℝ) δ,
        ε < 1 / 2 ∧ (∀ i, 3 * ε < R i) ∧
        let D := closure (inside P.carrier)
        let D' := (D \ ⋃ i, e i ⁻¹' ball (0 : Plane) (R i)) ∪
          ⋃ i, (e i ⁻¹' closedBall (0 : Plane) (R i)) ∩
            {p | 0 ≤ s i * ((e i p) 1 - d i * Real.smoothMax ε ((e i p) 0) 0)}
        IsCompact D' ∧
          range (roundedPolygonalCurve h (h * ε) (fun k : ℤ => P.vertex k)) = frontier D' := by
  classical
  choose e W r d s hW hcW hiW hr hd hs he0 hea heb hstraight hunit hside using
    P.exists_affine_vertex_graph_sides_normalized
  have hezero (i) : e i (P.vertex i) = 0 := by
    rw [he0 i]
    ext j
    fin_cases j <;> rfl
  let O := fun i => W i ∩ (e i) ⁻¹' {q : Plane | q 0 ∈ Ioo (-(1 / 2 : ℝ)) (r i / 2)}
  have hO (i) : IsOpen (O i) := by
    have hc : Continuous (fun p : Plane => (e i p) 0) :=
      (cartesianX.comp (e i).toAffineMap).continuous_of_finiteDimensional
    exact (hW i).inter (isOpen_Ioo.preimage hc)
  have hiO (i) : P.vertex i ∈ O i := by
    refine ⟨hiW i, ?_⟩
    change -(1 / 2 : ℝ) < (e i (P.vertex i)) 0 ∧ (e i (P.vertex i)) 0 < r i / 2
    rw [hezero i]
    exact ⟨by norm_num, half_pos (hr i)⟩
  obtain ⟨U, hU, hdisj, hArc⟩ := P.exists_disjoint_open_vertexArc_neighborhoods O hO hiO
  have hballs (i) : ∃ R > 0, e i ⁻¹' closedBall (0 : Plane) R ⊆ U i := by
    have hopen := (hU i).1.preimage (e i).symm.toAffineMap.continuous_of_finiteDimensional
    have hzero : (0 : Plane) ∈ (e i).symm ⁻¹' U i := by
      change (e i).symm 0 ∈ U i
      rw [← hezero i, (e i).symm_apply_apply]
      exact (hU i).2.1
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
    refine ⟨ρ / 2, half_pos hρ, ?_⟩
    intro p hp
    have hnormp : ‖e i p‖ ≤ ρ / 2 := by
      simpa only [mem_preimage, mem_closedBall_zero_iff] using hp
    have hpball : e i p ∈ ball (0 : Plane) ρ :=
      mem_ball_zero_iff.mpr (hnormp.trans_lt (half_lt_self hρ))
    have hpU : (e i).symm (e i p) ∈ U i := hball hpball
    simpa only [AffineEquiv.symm_apply_apply] using hpU
  choose R hR hKU using hballs
  let δ := min (1 / 4 : ℝ) (Finset.univ.inf' Finset.univ_nonempty (fun i => R i / 6))
  have hδ : 0 < δ := lt_min (by norm_num)
    ((Finset.lt_inf'_iff _).mpr (fun i _ => div_pos (hR i) (by norm_num)))
  have hδR (i) : δ ≤ R i / 6 := (min_le_right _ _).trans
    (Finset.inf'_le _ (Finset.mem_univ i))
  refine ⟨e, U, r, d, s, R, δ, fun i => ⟨hr i, hea i, heb i, hezero i⟩,
    fun i => ⟨(hU i).1, (hU i).2.1, hd i, hs i,
      fun p hp => (hside i p ((hU i).2.2 hp).1).1⟩, hdisj, hKU, hδ, ?_⟩
  intro ε hε
  have hεhalf : ε < 1 / 2 := lt_of_lt_of_le (hε.2.trans_le (min_le_left _ _)) (by norm_num)
  have hεR (i) : 3 * ε < R i := by
    have ht := hε.2.trans_le (hδR i)
    nlinarith [hR i]
  refine ⟨hεhalf, hεR, ?_⟩
  have hratio : h * ε / h = ε := mul_div_cancel_left₀ ε hh.ne'
  have hf := P.frontier_finite_vertex_rounding e U r d s R
    (fun i => ⟨hea i, hezero i, heb i⟩) hr hd hunit
    (fun i => by rcases hs i with hi | hi <;> rw [hi] <;> norm_num)
    (fun i => (hU i).1) hdisj hArc
    (fun i p hp => ⟨((hU i).2.2 hp).2.1.le, ((hU i).2.2 hp).2.2.le⟩)
    (fun i p hp => (hside i p ((hU i).2.2 hp).1).1)
    hh (mul_pos hh hε.1) (by nlinarith)
    (fun i => by simpa only [hratio] using hεR i) hKU
  simpa only [hratio] using hf

end Schoenflies
end
-- ====== end DifferentialGeometry/Topology/Planar/VertexRoundingFrontier.lean ======

-- ====== begin DifferentialGeometry/Topology/Planar/RoundingIsotopy.lean ======
section


open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Planar

theorem exists_inscribed_rounding_ambient_isotopy_forall_width
    {γ : ℝ → Schoenflies.Plane} (hγ : ContDiff ℝ ∞ γ)
    (hne : ∀ t, deriv γ t ≠ 0) (hperiod : Function.Periodic γ 1)
    (hinj : InjOn γ (Ico (0 : ℝ) 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (P : Schoenflies.PrePolygon m),
      1 / (m + 3 : ℝ) < ε ∧
      (∀ i, P.vertex i = γ ((i.val : ℝ) / (m + 3))) ∧
      ∀ σ ∈ Ioo (0 : ℝ) ((1 / (m + 3 : ℝ)) / 2),
      ∃ Φ : ℝ → (Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane),
      ContDiff ℝ ∞ (fun q : ℝ × Schoenflies.Plane => Φ q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × Schoenflies.Plane => (Φ q.1).symm q.2) ∧
      Φ 0 = Diffeomorph.refl 𝓘(ℝ, Schoenflies.Plane) Schoenflies.Plane ∞ ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
        let h := 1 / (m + 3 : ℝ)
        let g := DifferentialGeometry.Analysis.roundedPolygonalCurve h σ
          (fun k : ℤ => γ (k * h))
        Φ τ (γ t) = AffineMap.lineMap (γ t) (g t) τ ∧
          (Φ τ).symm (AffineMap.lineMap (γ t) (g t) τ) = γ t) ∧
      ∃ S : Set Schoenflies.Plane, IsCompact S ∧ ∀ τ : ℝ,
        EqOn (Φ τ) id Sᶜ ∧ EqOn (Φ τ).symm id Sᶜ := by
  obtain ⟨m, P, hmesh, hp, hround⟩ :=
    exists_inscribed_rounding_injOn_interpolation_forall_width hγ hne hperiod hinj hε
  refine ⟨m, P, hmesh, hp, ?_⟩
  intro σ hσ
  obtain ⟨hs, hper, hslice⟩ := hround σ hσ
  let h : ℝ := 1 / (m + 3 : ℝ)
  let g := DifferentialGeometry.Analysis.roundedPolygonalCurve h σ
    (fun k : ℤ => γ (k * h))
  let F := fun q : ℝ × ℝ => AffineMap.lineMap (γ q.2) (g q.2) q.1
  obtain ⟨Φ, hΦ, hΦi, hzero, hmatch, S, hS, _, hfix⟩ :=
    PeriodicCurve.exists_compactly_supported_ambient_isotopy
      (F := F) hs hper (fun τ hτ => (hslice τ hτ).1)
      (fun τ hτ => (hslice τ hτ).2) isOpen_univ (subset_univ _)
  refine ⟨Φ, hΦ, hΦi, hzero, ?_, S, hS, hfix⟩
  intro τ hτ t
  simpa only [F, AffineMap.lineMap_apply_zero] using hmatch τ hτ t

theorem exists_inscribed_rounding_ambient_isotopy
    {γ : ℝ → Schoenflies.Plane} (hγ : ContDiff ℝ ∞ γ)
    (hne : ∀ t, deriv γ t ≠ 0) (hperiod : Function.Periodic γ 1)
    (hinj : InjOn γ (Ico (0 : ℝ) 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (P : Schoenflies.PrePolygon m)
      (Φ : ℝ → (Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane)),
      1 / (m + 3 : ℝ) < ε ∧
      (∀ i, P.vertex i = γ ((i.val : ℝ) / (m + 3))) ∧
      ContDiff ℝ ∞ (fun q : ℝ × Schoenflies.Plane => Φ q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × Schoenflies.Plane => (Φ q.1).symm q.2) ∧
      Φ 0 = Diffeomorph.refl 𝓘(ℝ, Schoenflies.Plane) Schoenflies.Plane ∞ ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
        let h := 1 / (m + 3 : ℝ)
        let g := DifferentialGeometry.Analysis.roundedPolygonalCurve h (h / 4)
          (fun k : ℤ => γ (k * h))
        Φ τ (γ t) = AffineMap.lineMap (γ t) (g t) τ ∧
          (Φ τ).symm (AffineMap.lineMap (γ t) (g t) τ) = γ t) ∧
      ∃ S : Set Schoenflies.Plane, IsCompact S ∧ ∀ τ : ℝ,
        EqOn (Φ τ) id Sᶜ ∧ EqOn (Φ τ).symm id Sᶜ := by
  obtain ⟨m, P, hm, hp, hround⟩ :=
    exists_inscribed_rounding_ambient_isotopy_forall_width hγ hne hperiod hinj hε
  have hh : 0 < 1 / (m + 3 : ℝ) := by positivity
  obtain ⟨Φ, hΦ⟩ := hround ((1 / (m + 3 : ℝ)) / 4) ⟨by positivity, by linarith⟩
  exact ⟨m, P, Φ, hm, hp, hΦ⟩

theorem exists_inscribed_rounding_diffeomorph_forall_width
    {e : AddCircle (1 : ℝ) → Schoenflies.Plane}
    (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ e)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (P : Schoenflies.PrePolygon m),
      1 / (m + 3 : ℝ) < ε ∧
      (∀ i, P.vertex i = e (((i.val : ℝ) / (m + 3) : ℝ) : AddCircle (1 : ℝ))) ∧
      ∀ σ ∈ Ioo (0 : ℝ) ((1 / (m + 3 : ℝ)) / 2),
      ∃ φ : Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane,
      (∀ t : ℝ,
        let h := 1 / (m + 3 : ℝ)
        φ (e (t : AddCircle (1 : ℝ))) =
          DifferentialGeometry.Analysis.roundedPolygonalCurve h σ
            (fun k : ℤ => e ((k * h : ℝ) : AddCircle (1 : ℝ))) t) ∧
      ∃ S : Set Schoenflies.Plane, IsCompact S ∧
        EqOn φ id Sᶜ ∧ EqOn φ.symm id Sᶜ := by
  let γ : ℝ → Schoenflies.Plane := fun t => e (t : AddCircle (1 : ℝ))
  have hγ : ContDiff ℝ ∞ γ := (he.contMDiff.comp AddCircle.contMDiff_coe).contDiff
  have hperiod : Function.Periodic γ 1 := by
    intro t
    simp only [γ, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
  have hinj : InjOn γ (Ico (0 : ℝ) 1) := by
    intro x hx y hy hxy
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
      (p := (1 : ℝ)) (by simpa using hx) (by simpa using hy)).mp
    exact he.isEmbedding.injective hxy
  obtain ⟨m, P, hm, hp, hround⟩ :=
    exists_inscribed_rounding_ambient_isotopy_forall_width hγ
      (fun t => AddCircle.deriv_comp_coe_ne_zero he t) hperiod hinj hε
  refine ⟨m, P, hm, hp, ?_⟩
  intro σ hσ
  obtain ⟨Φ, _, _, _, hmatch, S, hS, hfix⟩ := hround σ hσ
  refine ⟨Φ 1, ?_, S, hS, (hfix 1).1, (hfix 1).2⟩
  intro t
  simpa only [AffineMap.lineMap_apply_one] using (hmatch 1 ⟨by norm_num, le_rfl⟩ t).1

theorem exists_inscribed_rounding_diffeomorph
    {e : AddCircle (1 : ℝ) → Schoenflies.Plane}
    (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ e)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (P : Schoenflies.PrePolygon m)
      (φ : Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane),
      1 / (m + 3 : ℝ) < ε ∧
      (∀ i, P.vertex i = e (((i.val : ℝ) / (m + 3) : ℝ) : AddCircle (1 : ℝ))) ∧
      (∀ t : ℝ,
        let h := 1 / (m + 3 : ℝ)
        φ (e (t : AddCircle (1 : ℝ))) =
          DifferentialGeometry.Analysis.roundedPolygonalCurve h (h / 4)
            (fun k : ℤ => e ((k * h : ℝ) : AddCircle (1 : ℝ))) t) ∧
      ∃ S : Set Schoenflies.Plane, IsCompact S ∧
        EqOn φ id Sᶜ ∧ EqOn φ.symm id Sᶜ := by
  obtain ⟨m, P, hm, hp, hround⟩ :=
    exists_inscribed_rounding_diffeomorph_forall_width he hε
  have hh : 0 < 1 / (m + 3 : ℝ) := by positivity
  obtain ⟨φ, hφ⟩ := hround ((1 / (m + 3 : ℝ)) / 4) ⟨by positivity, by linarith⟩
  exact ⟨m, P, φ, hm, hp, hφ⟩

end DifferentialGeometry.Topology.Planar
end
-- ====== end DifferentialGeometry/Topology/Planar/RoundingIsotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/Planar/CanonicalRounding.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Planar

private theorem periodic_sample_eq_zmod_val {E : Type*} {γ : ℝ → E}
    (hp : Function.Periodic γ 1) {n : ℕ} [NeZero n] (k : ℤ) :
    γ ((k : ℝ) / n) = γ (((k : ZMod n).val : ℝ) / n) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hval : (((k : ZMod n).val : ℕ) : ℝ) = (k % (n : ℤ) : ℤ) := by
    exact_mod_cast ZMod.val_intCast k
  have hcast := congrArg (fun z : ℤ => (z : ℝ)) (Int.emod_add_mul_ediv k (n : ℤ))
  push_cast at hcast
  have heq : (k : ℝ) / n = ((k : ZMod n).val : ℝ) / n + ((k / (n : ℤ) : ℤ) : ℝ) := by
    rw [hval]
    field_simp
    nlinarith [hcast]
  rw [heq]
  simpa only [mul_one] using hp.int_mul (k / (n : ℤ)) (((k : ZMod n).val : ℝ) / n)

theorem exists_diffeomorph_finite_vertex_rounding
    {f : AddCircle (1 : ℝ) → Schoenflies.Plane}
    (hf : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ f) :
    ∃ (m : ℕ) (P : Schoenflies.PrePolygon m)
      (e : ZMod (m + 3) → Schoenflies.Plane ≃ᵃ[ℝ] Schoenflies.Plane)
      (U : ZMod (m + 3) → Set Schoenflies.Plane)
      (r d s R : ZMod (m + 3) → ℝ) (ε : ℝ)
      (φ : Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane),
      (∀ i, P.vertex i = f (((i.val : ℝ) / (m + 3) : ℝ) : AddCircle (1 : ℝ))) ∧
      (∀ i, 0 < r i ∧ e i (P.vertex (i - 1)) = Schoenflies.Plane.mk (-1) 0 ∧
        e i (P.vertex (i + 1)) = Schoenflies.Plane.mk (r i) (d i * r i) ∧ e i (P.vertex i) = 0) ∧
      (∀ i, IsOpen (U i) ∧ P.vertex i ∈ U i ∧ (d i = 0 ∨ d i = 1) ∧
        (s i = -1 ∨ s i = 1) ∧
        ∀ p ∈ U i, p ∈ closure (Schoenflies.inside P.carrier) ↔
          0 ≤ s i * ((e i p) 1 - d i * max ((e i p) 0) 0)) ∧
      (Pairwise fun i j => Disjoint (U i) (U j)) ∧
      (∀ i, e i ⁻¹' closedBall (0 : Schoenflies.Plane) (R i) ⊆ U i) ∧
      0 < ε ∧ (∀ i, 3 * ε < R i) ∧
      let D := closure (Schoenflies.inside P.carrier)
      let D' := (D \ ⋃ i, e i ⁻¹' ball (0 : Schoenflies.Plane) (R i)) ∪
        ⋃ i, (e i ⁻¹' closedBall (0 : Schoenflies.Plane) (R i)) ∩
          {p | 0 ≤ s i * ((e i p) 1 - d i * Real.smoothMax ε ((e i p) 0) 0)}
      IsCompact D' ∧ φ '' range f = frontier D' ∧
      ∃ S : Set Schoenflies.Plane, IsCompact S ∧ EqOn φ id Sᶜ ∧ EqOn φ.symm id Sᶜ := by
  obtain ⟨m, P, _, hp, hround⟩ := exists_inscribed_rounding_diffeomorph_forall_width hf zero_lt_one
  let h : ℝ := 1 / (m + 3 : ℝ)
  have hh : 0 < h := by dsimp [h]; positivity
  obtain ⟨e, U, r, d, s, R, δ, hnorm, hU, hdisj, hKU, hδ, hfront⟩ :=
    P.exists_finite_vertex_roundings_frontier hh
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  obtain ⟨hεhalf, hεR, hD, hboundary⟩ := hfront ε ⟨hε, half_lt_self hδ⟩
  obtain ⟨φ, hφ, S, hS, hfix, hfixi⟩ := hround (h * ε) ⟨mul_pos hh hε, by nlinarith⟩
  let γ : ℝ → Schoenflies.Plane := fun t => f (t : AddCircle (1 : ℝ))
  have hper : Function.Periodic γ 1 := by
    intro t
    simp only [γ, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
  have hsample : (fun k : ℤ => f ((k * h : ℝ) : AddCircle (1 : ℝ))) =
      fun k : ℤ => P.vertex k := by
    funext k
    rw [hp]
    change γ ((k : ℝ) * (1 / (m + 3 : ℝ))) = γ _
    rw [mul_one_div]
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      periodic_sample_eq_zmod_val hper (n := m + 3) k
  have hmatch (t : ℝ) : φ (f (t : AddCircle (1 : ℝ))) =
      DifferentialGeometry.Analysis.roundedPolygonalCurve h (h * ε) (fun k : ℤ => P.vertex k) t := by
    have ht := hφ t
    change φ (f (t : AddCircle (1 : ℝ))) =
      DifferentialGeometry.Analysis.roundedPolygonalCurve h (h * ε)
        (fun k : ℤ => f ((k * h : ℝ) : AddCircle (1 : ℝ))) t at ht
    simpa only [hsample] using ht
  refine ⟨m, P, e, U, r, d, s, R, ε, φ, hp, hnorm, hU, hdisj, hKU, hε, hεR,
    hD, ?_, S, hS, hfix, hfixi⟩
  rw [← hboundary]
  ext p
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    let t : ℝ := AddCircle.equivIco 1 0 z
    have ht : (t : AddCircle (1 : ℝ)) = z := AddCircle.coe_equivIco
    refine ⟨t, ?_⟩
    rw [← hmatch, ht]
  · rintro ⟨t, rfl⟩
    exact ⟨f (t : AddCircle (1 : ℝ)), mem_range_self _, hmatch t⟩

end DifferentialGeometry.Topology.Planar
end
-- ====== end DifferentialGeometry/Topology/Planar/CanonicalRounding.lean ======
