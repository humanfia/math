import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SlicedEdges
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.Tracks

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set AffineMap

namespace HeightRuler

variable {V : Type*} {M : CycleMovie V} (r : HeightRuler M)

abbrev rises (e : r.cycle.Node) : Prop := r.ordinal e < r.ordinal (r.cycle.perm e)


def lowNode (e : r.cycle.Node) : r.cycle.Node := if r.rises e then e else r.cycle.perm e

def highNode (e : r.cycle.Node) : r.cycle.Node := if r.rises e then r.cycle.perm e else e

theorem high_ordinal (e : r.cycle.Node) :
    r.ordinal (r.highNode e) = r.ordinal (r.lowNode e)+1 := by
  have h := r.cycle.slice_step e
  simp only [r.slice_eq_ordinal] at h
  by_cases up : r.rises e <;> simp only [highNode,lowNode,up,ite_true,ite_false] <;>
    unfold rises at up <;> omega

theorem screen_injective_on_slice (t : unitInterval) {v w : r.cycle.Node}
    (level : r.ordinal v = r.ordinal w) (eq : screen (r.sample t v) = screen (r.sample t w)) :
    v=w := r.sample_injective t (screen_height_ext M.transverse eq (by rw [r.height_sample,r.height_sample,level]))

/-- Follow each sampled segment from its lower to its upper endpoint. -/
noncomputable def tracks : Tracks r.cycle.Node unitInterval where
  band e := r.ordinal (r.lowNode e)
  lo e t := screen (r.sample t (r.lowNode e))
  hi e t := screen (r.sample t (r.highNode e))
  cont_lo e := screen.continuous.comp (r.continuous_sample (r.lowNode e))
  cont_hi e := screen.continuous.comp (r.continuous_sample (r.highNode e))

noncomputable def onTrack (e : r.cycle.Node) (t : unitInterval) (s : ℝ) : R3 :=
  lineMap (r.sample t (r.lowNode e)) (r.sample t (r.highNode e)) s

theorem track_screen (e : r.cycle.Node) (t s : unitInterval) :
    r.tracks.atHeight e t s = screen (r.onTrack e t s.val) := by
  simp only [tracks,Tracks.atHeight,slabDifference,onTrack,lineMap_apply_module,map_add,map_smul]

theorem track_height (e : r.cycle.Node) (t : unitInterval) (s : ℝ) :
    M.height (r.onTrack e t s) =
      (1-s)*r.height (r.ordinal (r.lowNode e)) + s*r.height (r.ordinal (r.lowNode e)+1) := by
  simp only [onTrack,lineMap_apply_module,map_add,map_smul,smul_eq_mul,r.height_sample,r.high_ordinal]

noncomputable def directedTime (e : r.cycle.Node) (s : ℝ) : ℝ :=
  if r.rises e then s else 1-s

theorem onTrack_subedge (e : r.cycle.Node) (t : unitInterval) (s : ℝ) :
    r.onTrack e t s = r.subedge t e (r.directedTime e s) := by
  by_cases h : r.rises e
  · simp [onTrack,lowNode,highNode,directedTime,subedge,h]
  · simp [onTrack,lowNode,highNode,directedTime,subedge,h,lineMap_apply_module,add_comm]

private theorem directedTime_mem (e : r.cycle.Node) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    r.directedTime e s ∈ Ico 0 1 := by
  by_cases h : r.rises e <;> simp only [directedTime,h,ite_true,ite_false]
  · exact ⟨hs.1.le,hs.2⟩
  · exact ⟨by linarith [hs.2],by linarith [hs.1]⟩

/-- Disjointness of the original oriented polygonal links gives regular
straight tracks in each slab, including slabs ending at extrema. -/
theorem tracks_regular : r.tracks.Regular := by
  intro e f ne band
  have low : r.ordinal (r.lowNode e) = r.ordinal (r.lowNode f) :=
    Nat.cast_inj (R := ℤ) |>.mp band
  have high : r.ordinal (r.highNode e) = r.ordinal (r.highNode f) := by
    rw [r.high_ordinal,r.high_ordinal,low]
  refine ⟨?_,?_,?_⟩
  · by_cases same : r.lowNode e = r.lowNode f
    · exact .inl (fun t => congrArg (fun n => screen (r.sample t n)) same)
    · exact .inr (fun t eq => same (r.screen_injective_on_slice t low eq))
  · by_cases same : r.highNode e = r.highNode f
    · exact .inl (fun t => congrArg (fun n => screen (r.sample t n)) same)
    · exact .inr (fun t eq => same (r.screen_injective_on_slice t high eq))
  · intro t s hs0 hs1 eq
    rw [r.track_screen,r.track_screen] at eq
    have spatial := screen_height_ext M.transverse eq
      (by rw [r.track_height,r.track_height,low])
    rw [r.onTrack_subedge,r.onTrack_subedge] at spatial
    let u : Ico (0:ℝ) 1 := ⟨r.directedTime e s.val,r.directedTime_mem e ⟨hs0,hs1⟩⟩
    let v : Ico (0:ℝ) 1 := ⟨r.directedTime f s.val,r.directedTime_mem f ⟨hs0,hs1⟩⟩
    have ends : (e,u) = (f,v) := r.subedge_injective t (a₁ := (e,u)) (a₂ := (f,v)) spatial
    exact ne (congrArg Prod.fst ends)

theorem tracks_clearance [Fintype V] : ∃ ε > 0, r.tracks.Clearance ε :=
  r.tracks.exists_clearance r.tracks_regular

end HeightRuler

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
