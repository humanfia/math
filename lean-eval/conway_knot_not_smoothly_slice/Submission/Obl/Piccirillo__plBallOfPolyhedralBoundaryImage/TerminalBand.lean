-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/TerminalBand.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.VertexBands

/-! Enclose a vertex-free terminal surface strictly between two original event heights. -/

open Set Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Lib.PolyhedralPairs

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

theorem Marked.compact {b : AffineBasis (Fin 4) ℝ R3} {S : Set R3} (hm : Marked b S) :
    IsCompact S := by
  obtain ⟨e,_⟩ := hm
  let _ : CompactSpace (frontier (solid b)) := isCompact_iff_compactSpace.mp
    (((finite_range b).isCompact_convexHull ℝ).of_isClosed_subset isClosed_frontier
      ((finite_range b).isCompact_convexHull ℝ).isClosed.frontier_subset)
  exact isCompact_iff_compactSpace.mpr e.compactSpace

/-- A closed interval of regular levels can extend a positive distance beyond
both extrema of the terminal surface, including when those extrema coincide. -/
theorem clearance_interval {E T : Set ℝ} (he : E.Finite) (hc : IsCompact T) (ht : IsConnected T)
    (hd : Disjoint T E) : ∃ a b : ℝ, a < b ∧ T ⊆ Ioo a b ∧ Disjoint (Icc a b) E := by
  let l := sInf T
  let u := sSup T
  obtain ⟨hl,hmin⟩ := hc.isLeast_sInf ht.nonempty
  obtain ⟨hu,hmax⟩ := hc.isGreatest_sSup ht.nonempty
  have hle : l ≤ u := hmin hu
  have nb (t : ℝ) (h : t ∈ T) : Eᶜ ∈ 𝓝 t := he.isClosed.isOpen_compl.mem_nhds (disjoint_left.mp hd h)
  obtain ⟨v,hv,hB⟩ := Metric.mem_nhds_iff.mp (nb l hl)
  obtain ⟨w,hw,hC⟩ := Metric.mem_nhds_iff.mp (nb u hu)
  refine ⟨l-v/2,u+w/2,by linarith,fun x hx => ?_,disjoint_left.mpr (fun t ht' hte => ?_)⟩
  · have hlx : l ≤ x := hmin hx
    have hxu : x ≤ u := hmax hx
    constructor <;> linarith
  · obtain ⟨hlo,hhi⟩ := ht'
    rcases lt_or_ge t l with htl|hlt
    · apply hB _ hte
      rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr htl)]
      linarith
    rcases lt_or_ge u t with hut|htu
    · apply hC _ hte
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hut)]
      linarith
    exact disjoint_left.mp hd (ht.isPreconnected.ordConnected.out hl hu ⟨hlt,htu⟩) hte

theorem Marked.vertex_free_band {b : AffineBasis (Fin 4) ℝ R3} {S : Set R3}
    (hm : Marked b S) (B : Mesh) (hb : B.faces.Finite) (q : Frame)
    (hf : ∀ v ∈ B.vertices, height q v ∉ height q '' S) :
    ∃ a b : ℝ, a < b ∧ (∀ x ∈ S, height q x ∈ Ioo a b) ∧
      ∀ v ∈ B.vertices, height q v ∉ Icc a b := by
  have hV : B.vertices.Finite := B.vertices_eq ▸ hb.biUnion (fun s _ => s.finite_toSet)
  have hd : Disjoint (height q '' S) (height q '' B.vertices) := by
    apply disjoint_left.mpr
    rintro t ht ⟨v,hv,rfl⟩
    exact hf v hv ht
  obtain ⟨a,b,hab,hsub,hdis⟩ := clearance_interval (hV.image (height q))
    (hm.compact.image (height q).continuous_of_finiteDimensional)
    (hm.connected.image _ (height q).continuous_of_finiteDimensional.continuousOn) hd
  exact ⟨a,b,hab,fun x hx => hsub (mem_image_of_mem _ hx),
    fun v hv ht => disjoint_left.mp hdis ht (mem_image_of_mem _ hv)⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
