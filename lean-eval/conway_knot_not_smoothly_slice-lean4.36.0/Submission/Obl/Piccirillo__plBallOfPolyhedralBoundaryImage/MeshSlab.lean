-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/MeshSlab.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.BandGraph
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.FrontierCylinder

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab

open Set Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open scoped unitInterval

/-- The ambient chart carries each marked graph segment to its prescribed
segment, including the individual endpoint trajectories. -/
theorem graph_edge_cylinder {ι : Type*} [Finite ι] (m : ι → MovingSegment) (hm : EndpointsMatch m) :
    ∃ F : Space ≃ₜ Space, AffineCharts F ∧ (∀ p, (F p).2 = p.2) ∧
      (∀ v, F (v,0) = (v,0)) ∧ ∀ (i : ι) (u t : unitInterval),
        F ((m i).point 0 u,t.val) = ((m i).point t ((m i).fraction 1 t u),t.val) := by
  obtain ⟨g,hg,hz,he⟩ := realize_segment_movie m hm
  let J := Pyramid.pack.toContinuousLinearEquiv.toHomeomorph
  let G := (J.trans g).trans J.symm
  have hJ : AffineCharts J := ⟨Formulas.affine Pyramid.pack.toLinearMap.toAffineMap,
    Formulas.affine Pyramid.pack.symm.toLinearMap.toAffineMap⟩
  have ht (p : Space) : (G p).2 = p.2 := hz (J p)
  have move (i : ι) (u t : unitInterval) : G ((m i).point 0 u,t.val) =
      ((m i).point t ((m i).fraction 1 t u),t.val) := by
    apply J.injective
    change J (J.symm (g (J _))) = J _
    rw [J.apply_symm_apply]
    have hv := he i u t
    rw [(m i).move_zero] at hv
    have hf := (m i).move_fraction 1 t u
    change (m i).move 1 (u.val,t.val) = Pyramid.pack ((m i).point (1*t.val) ((m i).fraction 1 t u),t.val) at hf
    rw [one_mul] at hf
    exact hv.trans hf
  have bottom (i : ι) (u : unitInterval) : G ((m i).point 0 u,0) = ((m i).point 0 u,0) := by
    apply J.injective
    change J (J.symm (g (J _))) = J _
    rw [J.apply_symm_apply]
    have hv := he i u 0
    change g ((m i).move 0 (u.val,0)) = (m i).move 1 (u.val,0) at hv
    rw [(m i).move_at_base 0 u,(m i).move_at_base 1 u] at hv
    exact hv
  obtain ⟨F,hF,hFt,hF0,hagree⟩ := fix_bottom_plane G ((hJ.trans hg).trans hJ.symm) ht 0
  exact ⟨F,hF,hFt,hF0,fun i u t => (hagree _ (bottom i u) t).trans (move i u t)⟩

/-- The graph trace of the ambient motion is a vertical cylinder in its
coordinates. The chart fixes the whole base plane pointwise. -/
theorem graph_subfamily_cylinder {ι : Type*} [Finite ι] (m : ι → MovingSegment) (hm : EndpointsMatch m) :
    ∃ F : Space ≃ₜ Space, AffineCharts F ∧ (∀ p, (F p).2 = p.2) ∧
      (∀ v, F (v,0) = (v,0)) ∧ ∀ (J : Set ι) (v : ModelPlane) (t : unitInterval),
        (∃ i ∈ J, ∃ w : unitInterval, (m i).point t w = (F (v,t.val)).1) ↔
          ∃ i ∈ J, ∃ u : unitInterval, (m i).point 0 u = v := by
  obtain ⟨F,hF,hFt,hF0,he⟩ := graph_edge_cylinder m hm
  refine ⟨F,hF,hFt,hF0,fun J v t => ?_⟩
  have hm' (i : ι) (u : unitInterval) := he i u t
  constructor
  · rintro ⟨i,hJ,w,hw⟩
    obtain ⟨u,hu,huv⟩ := (m i).fraction_onto 1 t w.2
    refine ⟨i,hJ,⟨u,hu⟩,?_⟩
    have hh : F ((m i).point 0 u,t.val) = F (v,t.val) := by
      rw [hm' i ⟨u,hu⟩]
      exact Prod.ext ((congrArg ((m i).point t) huv).trans hw) (hFt (v,t.val)).symm
    exact congrArg Prod.fst (F.injective hh)
  · rintro ⟨i,hJ,u,rfl⟩
    exact ⟨i,hJ,⟨_,(m i).fraction_interval 1 t u.2⟩,(congrArg Prod.fst (hm' i u)).symm⟩

/-- The graph trace of the ambient motion is a vertical cylinder in its
coordinates. The chart fixes the whole base plane pointwise. -/
theorem graph_cylinder {ι : Type*} [Finite ι] (m : ι → MovingSegment) (hm : EndpointsMatch m) :
    ∃ F : Space ≃ₜ Space, AffineCharts F ∧ (∀ p, (F p).2 = p.2) ∧
      (∀ v, F (v,0) = (v,0)) ∧ ∀ (v : ModelPlane) (t : unitInterval),
        (∃ (i : ι) (w : unitInterval), (m i).point t w = (F (v,t.val)).1) ↔
          ∃ (i : ι) (u : unitInterval), (m i).point 0 u = v := by
  obtain ⟨F,hF,hz,h0,he⟩ := graph_subfamily_cylinder m hm
  exact ⟨F,hF,hz,h0,fun v t => by simpa using he Set.univ v t⟩

/-- Between any two regular heights with no boundary vertex in the closed
slab, one ambient two-sided piecewise affine chart identifies the whole solid
with its section cylinder, preserves each individual height and fixes the
prescribed affine coordinates pointwise on the bottom plane. -/
theorem regular_mesh_slab {P : Set R3} (B : Mesh) (Q : R3 ≃ᵃ[ℝ] Space)
    (h : AvoidsVertices B (AffineMap.snd.comp Q.toAffineMap))
    (hr : closure (interior P) = P) (hB : B.faces.Finite) (hb : B.space = frontier P) :
    ∃ F : Space ≃ₜ R3, AffineCharts F ∧ (∀ p, (Q (F p)).2 = p.2) ∧
      (∀ v, F (v,0) = Q.symm (v,0)) ∧
      ∀ (v : ModelPlane) (t : ℝ), t ∈ Icc 0 1 →
        (F (v,t) ∈ P ↔ Q.symm (v,0) ∈ P) := by
  obtain ⟨n,m,hm,he⟩ := mesh_segment_graph Q h hr hB hb
  obtain ⟨F,hF,hz,h0,hgraph⟩ := graph_cylinder m hm
  let J := Q.toContinuousAffineEquiv.toHomeomorph
  let D := J.symm ⁻¹' P
  have hJ : AffineCharts J := ⟨Formulas.affine Q.toAffineMap,Formulas.affine Q.symm.toAffineMap⟩
  have hc : IsClosed D := (hr ▸ isClosed_closure).preimage J.symm.continuous
  have side (v : ModelPlane) (t : ℝ) (ht : t ∈ Icc 0 1) :
      F (v,t) ∈ frontier D ↔ (v,0) ∈ frontier D := by
    rw [← J.symm.preimage_frontier P]
    let w := F (v,t)
    have hw : ((w.1,t) : Space) = w := Prod.ext rfl (hz (v,t)).symm
    change Q.symm w ∈ frontier P ↔ Q.symm (v,0) ∈ frontier P
    calc Q.symm w ∈ frontier P ↔ Q.symm (w.1,t) ∈ frontier P := by rw [hw]
         _ ↔ ∃ (i : Fin n) (u : unitInterval), (m i).point t u = w.1 := he ⟨t,ht⟩ w.1
         _ ↔ ∃ (i : Fin n) (u : unitInterval), (m i).point 0 u = v := hgraph v ⟨t,ht⟩
         _ ↔ Q.symm (v,0) ∈ frontier P := (he 0 v).symm
  exact ⟨F.trans J.symm,hF.trans hJ.symm,fun p => (congrArg Prod.snd (Q.apply_symm_apply (F p))).trans (hz p),
    fun v => congrArg J.symm (h0 v),solid_of_frontier_cylinder hc F h0 zero_le_one side⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab
