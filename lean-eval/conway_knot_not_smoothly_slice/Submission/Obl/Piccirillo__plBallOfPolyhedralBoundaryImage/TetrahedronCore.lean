-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/TetrahedronCore.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.VertexBlock

open Set Filter Metric Geometry LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open scoped Topology
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Radial

/-- A simultaneous ambient chart of a block, the specified solid side, and
the surface cutting the block. -/
structure HalfspaceBlock (P C : Set R3) where
  basis : AffineBasis (Fin 4) ℝ R3
  center : (0:R3) ∈ interior (solid basis)
  chart : R3 ≃ₜ R3
  affine : AffineCharts chart
  block : ∀ x, chart x ∈ C ↔ x ∈ solid basis
  side : ∀ x ∈ solid basis, chart x ∈ P ↔ 0 ≤ x 2
  surface : ∀ x ∈ solid basis, chart x ∈ frontier P ↔ x 2 = 0

theorem HalfspaceBlock.connected_surface {P C : Set R3} (h : HalfspaceBlock P C) :
    IsConnected (frontier P ∩ C) := by
  let Z := {x : R3 | x 2 = 0}
  have hZ : Convex ℝ Z := (convex_singleton (0:ℝ)).linear_preimage
    (EuclideanSpace.proj (2 : Fin 3)).toLinearMap
  have hn : (solid h.basis ∩ Z).Nonempty := ⟨0,interior_subset h.center,rfl⟩
  have hc := ((convex_convexHull ℝ _).inter hZ).isConnected hn
  have he : h.chart '' (solid h.basis ∩ Z) = frontier P ∩ C := by
    ext y
    obtain ⟨x,rfl⟩ := h.chart.surjective y
    rw [h.chart.injective.mem_set_image]
    constructor
    · rintro ⟨hx,hz⟩
      exact ⟨(h.surface x hx).mpr hz,(h.block x).mpr hx⟩
    · rintro ⟨hz,hc⟩
      exact ⟨(h.block x).mp hc,(h.surface x ((h.block x).mp hc)).mp hz⟩
  exact he ▸ hc.image _ h.chart.continuous.continuousOn

/-- A single small tetrahedron around a vertex works for all subsequent
choices of height direction and strictly enclosing lower and upper cuts. -/
theorem tetrahedral_core {P : Set R3} (hr : closure (interior P) = P)
    (B : SimplicialComplex ℝ R3) (hB : B.faces.Finite) (hs : B.space = frontier P)
    (hat : Nonempty (ChartedSpace ModelPlane (frontier P))) (p : R3) (hp : p ∈ frontier P)
    {U : Set R3} (hU : U ∈ 𝓝 p) :
    ∃ T : AffineBasis (Fin 4) ℝ R3, p ∈ interior (solid T) ∧ solid T ⊆ U ∧
      ∀ (l : R3 →ᵃ[ℝ] ℝ) (a b : ℝ), a < l p → l p < b →
        Nonempty (HalfspaceBlock P (solid T ∩ l ⁻¹' Icc a b)) := by
  classical
  obtain ⟨r,hr',hblock⟩ := vertex_block hr B hB hs hat p hp
  obtain ⟨T₀,hpT,hinside⟩ := exists_mem_interior_convexHull_affineBasis (inter_mem (Metric.ball_mem_nhds p hr') hU)
  let e : Fin (Module.finrank ℝ R3 + 1) ≃ Fin 4 := finCongr (by simp [R3])
  let T := T₀.reindex e
  have hT : solid T = convexHull ℝ (range T₀) := by simp [T,solid,AffineBasis.coe_reindex,EquivLike.range_comp]
  have hin : p ∈ interior (solid T) := hT.symm ▸ hpT
  refine ⟨T,hin,(hT.subset.trans hinside).trans inter_subset_right,fun l a b ha hb => ?_⟩
  let C := solid T ∩ l ⁻¹' Icc a b
  let lo := l - AffineMap.const ℝ R3 a
  let hi := AffineMap.const ℝ R3 b - l
  let F := insert lo (insert hi (Finset.univ.image T.coord))
  have hC : ConvexPolytope.halfspaces F = C := by
    ext x
    change (∀ φ ∈ F, 0 ≤ φ x) ↔ x ∈ convexHull ℝ (range T) ∧ a ≤ l x ∧ l x ≤ b
    rw [T.convexHull_eq_nonneg_coord]
    simp only [F,lo,hi,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and,
      forall_eq_or_imp,forall_exists_index,forall_apply_eq_imp_iff,mem_ofPred_eq]
    change (0 ≤ l x-a ∧ 0 ≤ b-l x ∧ _) ↔ _
    rw [sub_nonneg,sub_nonneg]
    tauto
  have hpF (φ) (hφ : φ ∈ F) : 0 < φ p := by
    rcases Finset.mem_insert.mp hφ with rfl | h
    · exact sub_pos.mpr ha
    rcases Finset.mem_insert.mp h with rfl | h
    · exact sub_pos.mpr hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (T.interior_convexHull ▸ hin : p ∈ {y | ∀ j, 0 < T.coord j y}) i
  obtain ⟨W,hW⟩ := ConvexPolytope.centered_walls F p hpF
  have test (x : R3) : x ∈ C ↔ x-p ∈ ConvexPolytope.body W := hC ▸ hW x
  have trans : (fun x : R3 => x-p) '' C = ConvexPolytope.body W := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (test x).mp hx
    · intro hy
      exact ⟨y+p,(test _).mpr (by simpa only [add_sub_cancel_right] using hy),add_sub_cancel_right ..⟩
  have compact : IsCompact C := ((finite_range T).isCompact_convexHull ℝ).inter_right
    (isClosed_Icc.preimage l.continuous_of_finiteDimensional)
  have bounded : ConvexPolytope.body W ⊆ ball (0:R3) r := by
    rw [← trans]
    rintro _ ⟨x,hx,rfl⟩
    have hx' := (hinside (hT.subset hx.1)).1
    simpa only [Metric.mem_ball,dist_eq_norm,sub_zero] using hx'
  obtain ⟨u,G,hu,hG,hd,hpG⟩ := hblock W (trans ▸ compact.image (continuous_id.sub continuous_const)) bounded
  exact ⟨⟨u,hu,G,hG,fun x => (test _).trans (hd x),fun x hx => (hpG x hx).1,fun x hx => (hpG x hx).2⟩⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Radial
