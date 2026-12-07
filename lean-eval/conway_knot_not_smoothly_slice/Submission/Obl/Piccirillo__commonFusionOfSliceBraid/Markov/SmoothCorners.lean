import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.OrderedAmbient

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function Filter Metric LeanEval.KnotTheory
open Lib.OrientedPolygonMoves Lib.PolygonMotion
open scoped Topology unitInterval ContDiff
noncomputable section

private theorem ordered_edge (P : PLKnot) (F : R3 → R3) (D : R3 → R3 →L[ℝ] R3)
    (df : ∀ t, HasFDerivAt F (D (plCurve P.vertices t)) (plCurve P.vertices t)) (j : ℤ) (L : R3 →L[ℝ] ℝ) {u v : ℝ} (uv : u < v)
    (edge : Icc u v ⊆ Icc (j:ℝ) (j+1))
    (pos : ∀ z ∈ Icc u v, 0 < L (D (plCurve P.vertices z) (edgeVelocity P j))) :
    L (F (plCurve P.vertices u)) < L (F (plCurve P.vertices v)) := by
  let γ (z : ℝ) := vertex P j + (z-j) • edgeVelocity P j
  have dγ (z : ℝ) : HasDerivAt γ (edgeVelocity P j) z := by
    simpa [γ] using ((((hasDerivAt_id z).sub_const (j:ℝ)).smul_const (edgeVelocity P j)).const_add (vertex P j))
  have bound {z : ℝ} (hz : z ∈ Icc u v) : plCurve P.vertices z = γ z := pl_edge P j z (edge hz)
  have der (z : ℝ) (hz : z ∈ Icc u v) : HasDerivAt (fun t => L (F (γ t))) (L (D (γ z) (edgeVelocity P j))) z :=
    L.hasFDerivAt.comp_hasDerivAt z ((bound hz ▸ df z).comp_hasDerivAt z (dγ z))
  have inc : StrictMonoOn (fun t => L (F (γ t))) (Icc u v) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (fun z hz => (der z hz).continuousAt.continuousWithinAt)
    intro z hz
    have hj := interior_subset hz
    simpa only [(der z hj).deriv,←bound hj] using pos z hj
  have hu := left_mem_Icc.mpr uv.le
  have hv := right_mem_Icc.mpr uv.le
  rw [bound hu,bound hv]
  exact inc hu hv uv

/-- Spatial derivatives on the moving source polygon suffice to establish its
ordered projections. Both regularity and derivative continuity are tested there. -/
theorem locally_ordered_on_polygon {A : Type*} [TopologicalSpace A] (F : A → R3 → R3)
    (D : A × R3 → R3 →L[ℝ] R3) (P : PLKnot) (hs : P.IsSimple)
    (cont : Continuous (fun p : A × ℝ => D (p.1,plCurve P.vertices p.2)))
    (diff : ∀ a t, HasFDerivAt (F a) (D (a,plCurve P.vertices t)) (plCurve P.vertices t))
    (reg : ∀ a t, ∃ B : R3 →L[ℝ] R3, LeftInverse B (D (a,plCurve P.vertices t))) :
    LocallyOrdered (fun a t => F a (loop P t)) := by
  have ord : LocallyOrdered (fun a t => F a (plCurve P.vertices t)) := by
    intro a s
    obtain ⟨i,win⟩ := exists_corner s
    obtain ⟨K,m,mp,ml,mr⟩ := positive_corner P hs i
    obtain ⟨B,inv⟩ := reg a s
    let L := K.comp B
    have comp (j : ℤ) : Continuous (fun z : A × ℝ => L (D (z.1,plCurve P.vertices z.2) (edgeVelocity P j))) :=
      L.continuous.comp (cont.clm_apply continuous_const)
    have near (j : ℤ) (h : m < K (edgeVelocity P j)) :
        ∀ᶠ z : A × ℝ in 𝓝 (a,s), 0 < L (D (z.1,plCurve P.vertices z.2) (edgeVelocity P j)) := by
      apply (comp j).continuousAt.eventually_const_lt
      change 0 < K (B (D (a,plCurve P.vertices s) (edgeVelocity P j)))
      rw [inv (edgeVelocity P j)]
      exact mp.trans h
    have window : ∀ᶠ z : A × ℝ in 𝓝 (a,s), z.2 ∈ Ioo ((i:ℝ)-1) (i+1) :=
      (continuous_snd.tendsto (a,s)) (Ioo_mem_nhds win.1 win.2)
    obtain ⟨U,hU,W,hW,all⟩ := mem_nhds_prod_iff.mp ((near _ ml).and ((near _ mr).and window))
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hW
    refine ⟨U,hU,r,hr,L,fun b hb => ?_⟩
    have inball {u v z : ℝ} (hu : u ∈ ball s r) (hv : v ∈ ball s r) (hz : z ∈ Icc u v) : z ∈ ball s r := by
      rw [Real.ball_eq_Ioo] at hu hv ⊢
      exact ⟨hu.1.trans_le hz.1,hz.2.trans_lt hv.2⟩
    have all' (z : ℝ) (hz : z ∈ ball s r) := @all (b,z) ⟨hb,sub hz⟩
    have left {u v : ℝ} (hu : u ∈ ball s r) (hv : v ∈ ball s r) (uv : u<v) (cut : v ≤ i) :
        L (F b (plCurve P.vertices u)) < L (F b (plCurve P.vertices v)) := by
      apply ordered_edge P _ (fun x => D (b,x)) (diff b) (i-1) L uv
      · intro z hz
        have bounds := (all' z (inball hu hv hz)).2.2
        push_cast
        exact ⟨bounds.1.le,by linarith [hz.2]⟩
      · exact fun z hz => (all' z (inball hu hv hz)).1
    have right {u v : ℝ} (hu : u ∈ ball s r) (hv : v ∈ ball s r) (uv : u<v) (cut : (i:ℝ) ≤ u) :
        L (F b (plCurve P.vertices u)) < L (F b (plCurve P.vertices v)) := by
      apply ordered_edge P _ (fun x => D (b,x)) (diff b) i L uv
      · intro z hz
        exact ⟨cut.trans hz.1,(all' z (inball hu hv hz)).2.2.2.le⟩
      · exact fun z hz => (all' z (inball hu hv hz)).2.1
    intro u hu v hv uv
    rcases le_or_gt v (i:ℝ) with lo|hi
    · exact left hu hv uv lo
    rcases le_or_gt (i:ℝ) u with lo|lt
    · exact right hu hv uv lo
    have mid := inball hu hv (show (i:ℝ) ∈ Icc u v from ⟨lt.le,hi.le⟩)
    exact (left hu mid lt le_rfl).trans (right mid hv hi le_rfl)
  have np : 0 < (P.vertices.length:ℝ) := by exact_mod_cast (show 0 < P.vertices.length by have := P.three_le; omega)
  exact ord.reparam (fun _ t => t*(P.vertices.length:ℝ)) (continuous_snd.mul_const _) (fun _ => strictMono_mul_right_of_pos np)

/-- A spatially C¹ change of coordinates with a continuous derivative carries
a polygonal corner to an arc with a common increasing scalar projection. -/
theorem locally_ordered_of_derivative {A : Type*} [TopologicalSpace A] (F : A → R3 → R3)
    (D : A × R3 → R3 →L[ℝ] R3) (cont : Continuous D) (diff : ∀ a x, HasFDerivAt (F a) (D (a,x)) x)
    (reg : ∀ p, ∃ B : R3 →L[ℝ] R3, LeftInverse B (D p))
    (P : PLKnot) (hs : P.IsSimple) : LocallyOrdered (fun a t => F a (loop P t)) :=
  locally_ordered_on_polygon F D P hs (cont.comp (continuous_fst.prodMk ((continuous_pl P).comp continuous_snd)))
    (fun a t => diff a (plCurve P.vertices t)) (fun a t => reg (a,plCurve P.vertices t))

end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
