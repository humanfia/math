import Submission.Lib.LeeSaddles.LocalForm
import Submission.Obl.Piccirillo__leeRankCancelFront.LinkComplex

/-! When one chosen incident circle is separated, fixing its label gives
a diagonal block of a merge or split. -/
namespace Submission.Obl.Piccirillo__shearedDoubleZeroExact

open Submission.Lib.BraidLee Submission.Lib.LeeSaddles
open scoped Classical
noncomputable section
variable {b : KnotBraid}

def corner (j : Crossing b) (side : Bool) : Node b :=
  if side then sourceRight j else sourceLeft j

def label (a : Enhancement b) (p : Node b) := a.2 (circleOf a.1 p)

theorem edgeOfCoeff {a z : Enhancement b} (h : coefficient a z ≠ 0) :
    ∃ j, cubeEdge j a.1 z.1 ∧ saddleLabels j a z :=
  Submission.Obl.Piccirillo__leeRankCancelFront.edge_of_ne (d := ⟨b.strands,b.word⟩) h

theorem coeffOfEdge {j : Crossing b} {a z : Enhancement b} (he : cubeEdge j a.1 z.1)
    (hs : saddleLabels j a z) : coefficient a z ≠ 0 := by
  unfold coefficient
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left ⟨he,hs⟩]
    exact pow_ne_zero _ (by norm_num)
  · intro i _ hij
    apply ite_eq_right
    rintro ⟨hh,_⟩
    have eq := hh.2.2 j (Ne.symm hij)
    simp [he.1,he.2.1] at eq
  · simp

theorem saddleAt {a z : Enhancement b} {j : Crossing b}
    (ha : a.1 j = false) (hz : z.1 j = true) (hn : coefficient a z ≠ 0) :
    cubeEdge j a.1 z.1 ∧ saddleLabels j a z := by
  obtain ⟨k,he,hs⟩ := edgeOfCoeff hn
  by_cases h : j = k
  · exact h ▸ ⟨he,hs⟩
  · have := he.2.2 j h
    simp_all

theorem labels_off {a z : Enhancement b} {j : Crossing b} (hs : saddleLabels j a z)
    {p : Node b} (hp : ¬ Meets j a.1 (circleOf a.1 p)) : label a p = label z p :=
  hs.1 p (fun q hq eq => hp ⟨q,hq,eq.symm⟩)

theorem labels_ext {s : Resolution b} (j : Crossing b) {x y : Circle s → Bool}
    (hl : x (leftCircle j s) = y (leftCircle j s))
    (hr : x (rightCircle j s) = y (rightCircle j s))
    (ho : ∀ c : Unaffected j s, x c.val = y c.val) : x = y := by
  funext c
  by_cases h : Meets j s c
  · rcases (meets_iff_source j s c).mp h with rfl | rfl <;> assumption
  exact ho ⟨c,h⟩

/-- Assign both incident colors and the labels of all unaffected circles. -/
def assemble {s : Resolution b} (j : Crossing b) (l r : Bool) (rest : Unaffected j s → Bool)
    (c : Circle s) : Bool :=
  if hc : Meets j s c then (if c = leftCircle j s then l else r) else rest ⟨c,hc⟩

theorem assemble_left {s : Resolution b} (j : Crossing b) (l r) (f) :
    assemble j l r f (leftCircle j s) = l := by
  simp [assemble, (meets_iff_source j s _).mpr (Or.inl rfl)]

theorem assemble_right {s : Resolution b} (j : Crossing b) (l r) (f)
    (hn : leftCircle j s ≠ rightCircle j s) :
    assemble j l r f (rightCircle j s) = r := by
  simp [assemble, (meets_iff_source j s _).mpr (Or.inr rfl), Ne.symm hn]

theorem assemble_off {s : Resolution b} (j : Crossing b) (l r) (f) (c : Unaffected j s) :
    assemble j l r f c.val = f c := by simp [assemble, c.property]

attribute [local simp] assemble_left assemble_off

/-- The separated resolution is the one on which the two corner circles differ. -/
structure Opening {s t : Resolution b} (j : Crossing b) (side : Bool) where
  off : AgreeOff j s t
  sep : leftCircle j s ≠ rightCircle j s
  joint : leftCircle j t = rightCircle j t

namespace Opening
variable {s t : Resolution b} {j : Crossing b} {side : Bool}
variable (O : Opening (s := s) (t := t) j side)

def extend (v : Bool) (y : Circle t → Bool) : Circle s → Bool :=
  let u := y (leftCircle j t)
  assemble j (if side then u else v) (if side then v else u) (fun c => y (offEquiv O.off c).val)

def erase (x : Circle s → Bool) : Circle t → Bool :=
  let u := x (circleOf s (corner j (!side)))
  assemble j u u (fun c => x ((offEquiv O.off).symm c).val)

theorem pin (v : Bool) (y : Circle t → Bool) :
    O.extend v y (circleOf s (corner j side)) = v := by
  cases side <;> simp [extend,corner,assemble_right _ _ _ _ O.sep]

theorem erase_extend (v : Bool) (y : Circle t → Bool) : O.erase (O.extend v y) = y := by
  apply labels_ext j
  · cases side <;> simp [erase,extend,corner,leftCircle,assemble_right _ _ _ _ O.sep]
  · rw [← O.joint]
    cases side <;> simp [erase,extend,corner,leftCircle,assemble_right _ _ _ _ O.sep]
  · intro c
    simp [erase,extend]

theorem extend_erase {v : Bool} {x : Circle s → Bool}
    (hx : x (circleOf s (corner j side)) = v) : O.extend v (O.erase x) = x := by
  apply labels_ext j
  · cases side <;> simp_all [erase,extend,corner,leftCircle]
  · rw [extend, assemble_right _ _ _ _ O.sep]
    cases side <;> simp_all [erase,corner,leftCircle, rightCircle]
  · intro c
    simp [erase,extend]

theorem count_extend (v : Bool) (y : Circle t → Bool) :
    xCount ⟨s,O.extend v y⟩ = xCount ⟨t,y⟩ + v.toNat := by
  rw [xCount_local j s, xCount_local j t, ite_eq_right O.sep, ite_eq_left O.joint]
  have hout : countTrue (fun c : Unaffected j s => O.extend v y c.val) =
      countTrue (fun c : Unaffected j t => y c.val) := by
    rw [← countTrue_reindex (offEquiv O.off) (fun c => y c.val)]
    simp [extend]
  rw [hout,extend,assemble_left,assemble_right _ _ _ _ O.sep]
  cases side <;> simp <;> omega

private theorem outside (v : Bool) (y : Circle t → Bool) :
    AgreeOutside O.off (O.extend v y) y := by intro c; simp [extend]

private theorem outside_rev (v : Bool) (y : Circle t → Bool) (rev : AgreeOff j t s) :
    AgreeOutside rev y (O.extend v y) := by
  rw [agreeOutside_iff]
  have h := (agreeOutside_iff _ _ _).mp (O.outside v y)
  intro p hp
  apply Eq.symm
  apply h
  intro q hq eq
  have hm := (meets_iff O.off p).mp ⟨q,hq,eq.symm⟩
  obtain ⟨q,hq,eq⟩ := hm
  exact hp q hq eq.symm

theorem merge_iff (he : cubeEdge j s t) {x : Circle s → Bool} {y : Circle t → Bool}
    (hx : x (circleOf s (corner j side)) = false) :
    saddleLabels j ⟨s,x⟩ ⟨t,y⟩ ↔ x = O.extend false y := by
  rw [saddle_merge he O.sep]
  constructor
  · intro ⟨ho,h⟩
    apply labels_ext j
    · cases side <;> simp_all [extend,corner,leftCircle, rightCircle]
    · rw [extend,assemble_right _ _ _ _ O.sep]
      cases side <;> simp_all [corner,leftCircle, rightCircle]
    · intro c
      simpa [extend] using ho c
  · rintro rfl
    refine ⟨O.outside _ _, ?_⟩
    rw [extend,assemble_left,assemble_right _ _ _ _ O.sep]
    cases side <;> simp

theorem split_iff (he : cubeEdge j t s) {x : Circle s → Bool} {y : Circle t → Bool}
    (hx : x (circleOf s (corner j side)) = true) :
    saddleLabels j ⟨t,y⟩ ⟨s,x⟩ ↔ x = O.extend true y := by
  rw [saddle_split he O.joint]
  constructor
  · intro ⟨ho,h⟩
    apply labels_ext j
    · cases side <;> simp_all [extend,corner,leftCircle, rightCircle]
    · rw [extend,assemble_right _ _ _ _ O.sep]
      cases side <;> simp_all [corner,leftCircle, rightCircle]
    · intro c
      simp only [extend,assemble_off]
      have h' := (agreeOutside_iff _ _ _).mp ho c.val.out
      have hp : ¬Meets j s (circleOf s c.val.out) := by simpa only [circleOf, Quot.out_eq] using c.property
      have ht := (meets_iff O.off _).not.mp hp
      have hv := h' (fun q hq eq => ht ⟨q,hq,eq.symm⟩)
      have hn := offEquiv_node O.off c.val.out hp
      change (offEquiv O.off _).val = _ at hn
      simpa only [circleOf, Quot.out_eq] using (hv.symm.trans (congrArg y hn.symm))
  · rintro rfl
    refine ⟨O.outside_rev _ _ _, ?_⟩
    rw [extend,assemble_left,assemble_right _ _ _ _ O.sep]
    cases side <;> simp

end Opening
end
end Submission.Obl.Piccirillo__shearedDoubleZeroExact
