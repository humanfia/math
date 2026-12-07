-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerSeamGenerators.lean, DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceEssentialSeams.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CanonicalSurfaceState
import Submission.DG.Topology.PiecewiseLinear.CanonicalTowerNullSeamDisks

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerSeamGenerators.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' : E3}

theorem IsCanonicalTower.traceCircles_generators_of_nullTraceCount_eq_zero
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (h314 : Moise314) (i : ℤ) {L : Set E3}
    (hfin : (traceCircles L (T'' (2 * i))).Finite)
    (hseams : traceCircles L (T'' (2 * i)) ⊆ evenTorusSeams T'' i)
    (hzero : nullTraceCount L (T'' (2 * i)) = 0) :
    ∀ G ∈ traceCircles L (T'' (2 * i)), ∀ hsub : G ⊆ S'' (2 * i), ∀ x : G,
      Function.Surjective (FundamentalGroup.map
        (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(G, S'' (2 * i))) x) := by
  have hnull := (nullTraceCount_eq_zero_iff hfin).mp hzero
  intro G hG hsub x
  rcases hseams hG with hleft | hright
  · rcases htw.seam_generator_or_bounds_disks h314 (2 * i - 1) (G := G)
        (by simpa only [sub_add_cancel] using hleft) with hgen | hdisks
    · exact hgen (2 * i) (by
        simp only [mem_insert_iff, mem_singleton_iff]
        right
        omega) hsub x
    · exact (hnull G hG (by simpa only [sub_add_cancel] using hdisks.2)).elim
  · rcases htw.seam_generator_or_bounds_disks h314 (2 * i) hright with hgen | hdisks
    · exact hgen (2 * i) (Or.inl rfl) hsub x
    · exact (hnull G hG hdisks.1).elim

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalTowerSeamGenerators.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceEssentialSeams.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E3] {X : ℤ → Geometry.SimplicialComplex ℝ E3}
  {S' T : ℤ → Set E3} {I : Set E3} {P' a b : E3}

theorem IsCanonicalSurface.traceCircles_adjacent_eq
    (h : IsCanonicalSurface X S' T I P' a b) (i : ℤ) :
    traceCircles ((X (i - 1)).space ∪ (X i).space) (T (2 * i)) =
      traceCircles (X (i - 1)).space (T (2 * i)) ∪ traceCircles (X i).space (T (2 * i)) := by
  have hleft : HasFiniteCollaredTrace (X (i - 1)).space (T (2 * i)) := by
    simpa only [sub_add_cancel] using h.upperTrace (i - 1)
  exact traceCircles_eq_union_of_disjoint hleft.finiteTrace (h.lowerTrace i).finiteTrace
    hleft.traceCover (h.lowerTrace i).traceCover (h.piecesDisjoint (by omega))

theorem IsCanonicalSurface.adjacent_trace_subset_evenTorusSeams
    (h : IsCanonicalSurface X S' T I P' a b) (i : ℤ) :
    traceCircles ((X (i - 1)).space ∪ (X i).space) (T (2 * i)) ⊆ evenTorusSeams T i := by
  rw [h.traceCircles_adjacent_eq i]
  intro G hG
  rcases hG with hleft | hright
  · left
    have hG' : G ∈ traceCircles (X (i - 1)).space (T (2 * ((i - 1) + 1))) := by
      simpa only [sub_add_cancel] using hleft
    simpa only [sub_add_cancel, show 2 * (i - 1) + 1 = 2 * i - 1 by omega] using
      h.upperOrigin (i - 1) hG'
  · right
    simpa only [traceCircles, inter_comm] using h.lowerOrigin i hright

variable {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T'' S'' : ℤ → Set E3}
  {Dimg Dbdimg W : Set E3}

theorem IsCanonicalSurface.seam_generators_of_nullTraceCount_eq_zero
    (h : IsCanonicalSurface X (fun j => φ '' S j) T'' I P' a b)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (h314 : Moise314) (i : ℤ)
    (hzero : nullTraceCount ((X (i - 1)).space ∪ (X i).space) (T'' (2 * i)) = 0) :
    ∀ G ∈ traceCircles ((X (i - 1)).space ∪ (X i).space) (T'' (2 * i)),
      ∀ hsub : G ⊆ S'' (2 * i), ∀ x : G,
        Function.Surjective (FundamentalGroup.map
          (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(G, S'' (2 * i))) x) :=
  htw.traceCircles_generators_of_nullTraceCount_eq_zero h314 i
    (h.adjacentTrace i).finiteTrace (h.adjacent_trace_subset_evenTorusSeams i) hzero

theorem IsCanonicalSurface.lower_seam_not_boundsDiskIn
    (h : IsCanonicalSurface X (fun j => φ '' S j) T'' I P' a b)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (h314 : Moise314) (i : ℤ)
    (hzero : nullTraceCount ((X (i - 1)).space ∪ (X i).space) (T'' (2 * i)) = 0)
    {G : Set E3} (hG : G ∈ traceCircles (X i).space (T'' (2 * i))) :
    ¬ boundsDiskIn G (T'' (2 * i + 1)) := by
  have hnot := (nullTraceCount_eq_zero_iff (h.adjacentTrace i).finiteTrace).mp hzero
  have hGwhole := (h.traceCircles_adjacent_eq i).symm.subset (Or.inr hG)
  have horig : G ∈ traceCircles (T'' (2 * i)) (T'' (2 * i + 1)) := by
    simpa only [traceCircles, inter_comm] using h.lowerOrigin i hG
  intro hbound
  exact hnot G hGwhole ((htw.boundsDiskIn_iff h314 (2 * i) horig).mpr hbound)

theorem IsCanonicalSurface.upper_seam_not_boundsDiskIn
    (h : IsCanonicalSurface X (fun j => φ '' S j) T'' I P' a b)
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (h314 : Moise314) (i : ℤ)
    (hzero : nullTraceCount ((X i).space ∪ (X (i + 1)).space) (T'' (2 * (i + 1))) = 0)
    {G : Set E3} (hG : G ∈ traceCircles (X i).space (T'' (2 * (i + 1)))) :
    ¬ boundsDiskIn G (T'' (2 * i + 1)) := by
  have hfin : (traceCircles ((X i).space ∪ (X (i + 1)).space)
      (T'' (2 * (i + 1)))).Finite := by
    simpa only [add_sub_cancel_right] using (h.adjacentTrace (i + 1)).finiteTrace
  have hnot := (nullTraceCount_eq_zero_iff hfin).mp hzero
  have hGwhole : G ∈ traceCircles ((X i).space ∪ (X (i + 1)).space)
      (T'' (2 * (i + 1))) := by
    have hleft : G ∈ traceCircles (X ((i + 1) - 1)).space (T'' (2 * (i + 1))) := by
      simpa only [add_sub_cancel_right] using hG
    simpa only [add_sub_cancel_right] using
      (h.traceCircles_adjacent_eq (i + 1)).symm.subset (Or.inl hleft)
  have horig : G ∈ traceCircles (T'' (2 * i + 1)) (T'' ((2 * i + 1) + 1)) := by
    simpa only [show (2 * i + 1) + 1 = 2 * (i + 1) by omega] using h.upperOrigin i hG
  intro hbound
  exact hnot G hGwhole (by
    simpa only [show (2 * i + 1) + 1 = 2 * (i + 1) by omega] using
      (htw.boundsDiskIn_iff h314 (2 * i + 1) horig).mp hbound)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CanonicalSurfaceEssentialSeams.lean ======
