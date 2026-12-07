-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/CriticalModel.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CoreExterior
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TetrahedronCore
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.LevelDisks

open Set Filter Metric Geometry LeanEval.KnotTheory
open scoped Topology
open Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralRegions
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab (Space ProductOn)
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

noncomputable def criticalInterval (q : Frame) (v : R3) (r : ℝ) := Icc (height q v-r) (height q v+r)

/-- The core and exterior charts at one vertex for the same global choice of
height. Every clipping interval enclosing the vertex uses the same solid. -/
structure CriticalModel (P : Set R3) (B : Mesh) (q : Frame) (v : R3) (r : ℝ) where
  core : AffineBasis (Fin 4) ℝ R3
  inside : v ∈ interior (solid core)
  isolated : ∀ w ∈ B.vertices, height q w ∈ criticalInterval q v r → height q w = height q v
  clipped : ∀ l u : ℝ, l < height q v → height q v < u →
    Nonempty (Radial.HalfspaceBlock P (solid core ∩ (height q) ⁻¹' Icc l u))
  chart : Space ≃ₜ R3
  affine : AffineCharts chart
  leaves : ∀ z, height q (chart z) = z.2
  anchor : ∀ w, chart (w,height q v) = q.symm (w,height q v)
  core_product : ProductOn chart q (criticalInterval q v r) (height q v) (solid core)
  rim_product : ProductOn chart q (criticalInterval q v r) (height q v) (frontier (solid core))
  solid_product : ProductOn chart q (criticalInterval q v r) (height q v) (P \ interior (solid core))
  wall_product : ProductOn chart q (criticalInterval q v r) (height q v) (B.space \ interior (solid core))

/-- Compactness, the triangulated surface frontier and its surface atlas supply
the full critical model at every vertex in a single generic frame. The cores
may be required to lie in neighborhoods chosen before that frame. -/
theorem prepare_critical_models {P : Set R3} (hp : IsCompact P) (hr : closure (interior P) = P)
    (B : Mesh) (hb : B.faces.Finite) (hs : B.space = frontier P)
    (hat : Nonempty (ChartedSpace ModelPlane (frontier P)))
    (U : R3 → Set R3) (hU : ∀ v ∈ B.vertices, U v ∈ 𝓝 v) :
    ∃ q : Frame, InjOn (height q) B.vertices ∧ ∃ r : R3 → ℝ, (∀ v ∈ B.vertices, 0 < r v) ∧
      ∀ v ∈ B.vertices, ∃ m : CriticalModel P B q v (r v), solid m.core ⊆ U v := by
  classical
  let V := B.vertices
  have hV : B.vertices.Finite := B.vertices_eq ▸ hb.biUnion fun s _ => s.finite_toSet
  choose T hi hu clip using fun v : V => Radial.tetrahedral_core hr B hb hs hat v.val
    (hs ▸ B.vertices_subset_space v.2) (hU v v.2)
  obtain ⟨q,hq,chart⟩ := Slab.tetrahedron_exterior_bands hp (hs ▸ cuts_complex B hb) hV T hi
  have make (v : V) : ∃ r > 0, ∃ m : CriticalModel P B q v r, solid m.core ⊆ U v := by
    let c := height q v
    obtain ⟨R,hR,makeG⟩ := chart v
    obtain ⟨G,hG,hz,hf,hC,hF,hP,hB⟩ := makeG c ⟨by change c-R ≤ c; linarith, by change c ≤ c+R; linarith⟩
    let A := (height q '' V) \ {c}
    have hA : A.Finite := (hV.image _).subset sdiff_subset
    have hn : c ∉ A := fun hh => hh.2 rfl
    obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp (hA.isClosed.isOpen_compl.mem_nhds hn)
    let r := min R (d/2)
    have hr' : 0 < r := lt_min hR (half_pos hd)
    have small : r < d := (min_le_right ..).trans_lt (half_lt_self hd)
    have sub : criticalInterval q v r ⊆ Icc ((q v).2-R) ((q v).2+R) :=
      Icc_subset_Icc (sub_le_sub_left (min_le_left ..) _) (add_le_add_right (min_le_left ..) _)
    have iso (w : R3) (hw : w ∈ B.vertices) (hh : height q w ∈ criticalInterval q v r) :
        height q w = c := by
      by_contra he
      have hball : height q w ∈ ball c d := by
        rw [mem_ball,Real.dist_eq,abs_lt]
        change c-r ≤ height q w ∧ height q w ≤ c+r at hh
        constructor <;> linarith [hh.1,hh.2]
      exact (hD hball) ⟨mem_image_of_mem _ hw,he⟩
    exact ⟨r,hr',⟨T v,hi v,iso,clip v (height q),G,hG,hz,hf,
      fun w t ht => hC w t (sub ht),fun w t ht => hF w t (sub ht),
      fun w t ht => hP w t (sub ht),fun w t ht => by simpa only [hs] using hB w t (sub ht)⟩,hu v⟩
  choose r pos m hm using make
  let R (v : R3) := if h : v ∈ V then r ⟨v,h⟩ else 1
  have at_vertex (v : R3) (hv : v ∈ V) : R v = r ⟨v,hv⟩ := dite_eq_left hv
  refine ⟨q,hq,R,fun v hv => ?_,fun v hv => ?_⟩
  · rw [at_vertex v hv]
    exact pos ⟨v,hv⟩
  · rw [at_vertex v hv]
    exact ⟨m ⟨v,hv⟩,hm ⟨v,hv⟩⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
