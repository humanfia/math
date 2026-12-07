-- Adapted from this LOT tree, o154/x0408 at 61b884a, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/ShellPolarGaps.lean.
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube.ShellContacts
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube.OrderedGapLabels

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube

open Set Geometry LeanEval.KnotTheory
open scoped Classical

namespace ShellCuts

variable {h : R3 ≃ₜ R3} {S : MeasurableShell h} {n : ℕ} (C : ShellCuts S n)

private theorem pole_index (b : Bool) (i : Fin n) : (C.cuts.pole b i).1 = i := by cases b <;> rfl

/-- The complete ordered gap data at either polar edge. Increasing true
radii may traverse the arbitrarily oriented coarse edge backwards. -/
theorem polar_gaps_with_edge (b : Bool) :
    ∃ G : C.cuts.PolarGaps b, G.edge = (C.side b).coarseEdge := by
  classical
  let D := C.cuts
  let W := C.side b
  let e := W.coarseEdge
  let pole := D.pole b
  have mark (i : Fin n) : D.hitEdge (pole i) = e :=
    (C.hit_iff_pole b _).mpr (congrArg pole (C.pole_index b i).symm)
  let on (i : Fin n) : D.OnEdge e := ⟨pole i,mark i⟩
  have bij : Function.Bijective on := by
    constructor
    · intro i j eq
      have eq' := congrArg (fun a : D.OnEdge e => a.val.1) eq
      exact (C.pole_index b i).symm.trans (eq'.trans (C.pole_index b j))
    · intro a
      exact ⟨a.val.1,Subtype.ext ((C.hit_iff_pole b a.val).mp a.property).symm⟩
  have card : (D.edgeCuts e).card = n :=
    (D.edgeCuts_card e).trans ((Nat.card_eq_of_bijective on bij).symm.trans (Nat.card_fin n))
  let γ (t : ℝ) := h (axialPoint (sign b * t))
  let g (t : ℝ) := e.coord (γ t)
  have gg : Continuous g := by
    have ca : Continuous axialPoint := by unfold axialPoint; fun_prop
    exact e.coord.continuous_of_finiteDimensional.comp (h.continuous.comp
      (ca.comp (continuous_const.mul continuous_id)))
  have seg {u : ℝ} (hu : u ∈ Icc C.l C.r) : γ u ∈ e.hull := by
    rw [show e.hull = segment ℝ W.first W.last from W.hull]
    exact openSegment_subset_segment ℝ _ _ (W.inside u hu)
  have gi : InjOn g (Icc C.l C.r) := by
    intro u hu v hv eq
    have point := (e.line_coord (seg hu)).symm.trans ((congrArg e.line eq).trans (e.line_coord (seg hv)))
    have ns : sign b ≠ 0 := by cases b <;> norm_num [sign]
    exact mul_left_cancel₀ ns (congrArg (fun x : R3 => x 1) (h.injective point))
  let x (i : Fin n) := g (C.m.level i)
  have coord (i : Fin n) : D.edgeParameter e (on i) = x i := congrArg e.coord (C.point_pole b i)
  have mem (i : Fin n) : x i ∈ D.edgeCuts e :=
    coord i ▸ Finset.mem_image_of_mem (D.edgeParameter e) (Finset.mem_univ (on i))
  have order : StrictMono x ∨ StrictAnti x :=
    (gg.continuousOn.strictMonoOn_of_injOn_Icc' C.ordered.le gi).imp
      (fun inc _ _ ij => inc (C.center _) (C.center _) (C.increasing ij))
      (fun dec _ _ ij => dec (C.center _) (C.center _) (C.increasing ij))
  obtain ⟨A⟩ := (D.edgeOrder e).gap_labels x card mem order
  obtain ⟨sub,⟨page⟩⟩ := Nat.card_eq_one_iff_unique.mp W.card_page
  refine ⟨⟨e,page,fun u => sub.allEq u page,A.gaps,mark,?_,?_,?_⟩,rfl⟩
  · intro i a ea
    apply A.neighbors _ _ _ (D.neighbors e a).adjacent
    have eq : a = on i := Subtype.ext ea
    exact (D.neighbors e a).mark.trans ((congrArg (D.edgeParameter e) eq).trans (coord i))
  · intro j hj
    rcases A.extreme j hj with lo | hi
    · refine ⟨e.first,e.ends.2 ▸ (by simp),?_⟩
      rw [lo]
      have idx : (0 : D.EdgeGap e).castSucc = 0 := rfl
      have h0 : (D.edgeOrder e).time (0 : D.EdgeGap e).castSucc = 0 := idx ▸ (D.edgeOrder e).first
      refine ⟨0,⟨h0.le,?_⟩,AffineMap.lineMap_apply_zero ..⟩
      exact ((D.edgeOrder e).in_interval _).1
    · refine ⟨e.last,e.ends.2 ▸ (by simp),?_⟩
      rw [hi]
      refine ⟨1,⟨((D.edgeOrder e).in_interval _).2,(D.edgeOrder e).last.ge⟩,AffineMap.lineMap_apply_one ..⟩
  · intro i j adj
    change e.line '' (D.edgeOrder e).closedGap (A.gaps i.succ) = _
    rw [A.interval i j adj,← segment_eq_uIcc,image_segment]
    have recover (k : Fin n) : e.line (x k) = D.point (pole k) :=
      (congrArg e.line (coord k).symm).trans (e.line_coord (D.on_hull e (on k)))
    rw [recover,recover]

theorem polar_gaps (b : Bool) : Nonempty (C.cuts.PolarGaps b) := by
  obtain ⟨G,_⟩ := C.polar_gaps_with_edge b
  exact ⟨G⟩

end ShellCuts
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube
