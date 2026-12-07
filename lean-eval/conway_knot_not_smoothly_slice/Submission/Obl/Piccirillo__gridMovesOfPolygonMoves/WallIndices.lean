import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.ThroughShift

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set AffineMap Submission.Lib.RectangularDiagrams

/-- A physical configuration together with a possibly repeated set of cutting
planes. Original edges remain transverse when two vertex heights coincide. -/
structure WallGeometry (V : Type*) where
  next : Equiv.Perm V
  long : ∀ v, next (next v)≠v
  pos : V → R3
  embedded : Function.Injective (fun z : V × Ico (0:ℝ) 1 => lineMap (pos z.1) (pos (next z.1)) z.2.val)
  normal : R3 →L[ℝ] ℝ
  transverse : normal depthAxis≠0
  height : ℤ → ℝ
  monotone : Monotone height
  sloped : ∀ v, normal (pos (next v))≠normal (pos v)

namespace WallGeometry

variable {V : Type*} (P : WallGeometry V)

abbrev altitude (v : V) := P.normal (P.pos v)

def localMax (v : V) : Prop := P.altitude (P.next.symm v)<P.altitude v ∧ P.altitude (P.next v)<P.altitude v
def localMin (v : V) : Prop := P.altitude v<P.altitude (P.next.symm v) ∧ P.altitude v<P.altitude (P.next v)

/-- Level assignments can choose different indices for the same physical
plane. The original spatial vertices and the physical ruler are fixed. -/
structure Indices where
  level : V → ℕ
  represents : ∀ v, P.height (level v)=P.altitude v

/-- All physical intersections of original supporting lines with ruler planes.
Including extrapolations makes this set independent of the level assignment. -/
noncomputable def candidate (e : V) (j : ℤ) : ℝ × ℝ :=
  screen (lineMap (P.pos e) (P.pos (P.next e))
    ((P.height j-P.altitude e)/(P.altitude (P.next e)-P.altitude e)))

def Generic : Prop := ∀ b, InjOn (axis b) (range (fun z : V × ℤ => P.candidate z.1 z.2))

namespace Indices

variable {P} (a : P.Indices)

theorem lt_iff {v w : V} (ne : P.altitude v≠P.altitude w) :
    a.level v<a.level w ↔ P.altitude v<P.altitude w := by
  constructor
  · intro h
    apply lt_of_le_of_ne _ ne
    rw [← a.represents v,← a.represents w]
    exact P.monotone (by exact_mod_cast h.le)
  · intro h
    by_contra! rev
    apply h.not_ge
    rw [← a.represents v,← a.represents w]
    exact P.monotone (by exact_mod_cast rev)

def cycle : SlicedCycle V where
  next := P.next
  long := P.long
  level := a.level
  sloped v eq := P.sloped v ((a.represents (P.next v)).symm.trans
    ((congrArg (fun j : ℕ => P.height j) eq).trans (a.represents v)))

def frame : WallFrame a.cycle := ⟨P.pos,P.embedded,P.normal,P.transverse,P.height,P.monotone,a.represents,P.sloped⟩

noncomputable def chart := a.frame.chart

theorem point (z : a.cycle.Node) : a.chart.point z=P.candidate z.1 (a.cycle.slice z) := rfl

theorem generic (gen : P.Generic) : a.chart.Generic := by
  intro b p q lev eq
  exact gen b (mem_range_self (f := fun z : V × ℤ => P.candidate z.1 z.2) (p.1,a.cycle.slice p))
    (mem_range_self (f := fun z : V × ℤ => P.candidate z.1 z.2) (q.1,a.cycle.slice q)) eq

theorem ext {a b : P.Indices} (h : ∀ v, a.level v=b.level v) : a=b := by
  cases a
  cases b
  congr
  exact funext h

def replace [DecidableEq V] (v : V) (j : ℕ) (hj : P.height (j:ℤ)=P.altitude v) : P.Indices where
  level := Function.update a.level v j
  represents w := by
    by_cases eq : w=v
    · subst w
      simpa using hj
    · simpa [Function.update_of_ne eq] using a.represents w

/-- The chosen plane is the lowest possible at a maximum and the highest
possible at a minimum. Through vertices need no condition. -/
def Tight : Prop := ∀ v j, P.height (j:ℕ)=P.altitude v →
  (P.localMax v → a.level v≤j) ∧ (P.localMin v → j≤a.level v)

private theorem min_bound (v : V) (low : P.localMin v) :
    ∀ j : ℕ, P.height (j:ℤ)=P.altitude v → j<a.level (P.next v) := by
  intro j hj
  by_contra! le
  have rev := P.monotone (show ((a.level (P.next v)):ℤ)≤j by exact_mod_cast le)
  rw [a.represents,hj] at rev
  exact low.2.not_ge rev

include a in
/-- Select extrema at the outermost occurrence of their physical height. -/
theorem exists_tight : ∃ k : P.Indices, k.Tight := by
  classical
  let S (v : V) := {j : ℕ | P.height (j:ℤ)=P.altitude v}
  have has (v : V) : ∃ j, j ∈ S v := ⟨a.level v,a.represents v⟩
  let maximum (v : V) := ((Finset.range (a.level (P.next v))).filter (fun j => j ∈ S v))
  have nonempty (v : V) (low : P.localMin v) : (maximum v).Nonempty :=
    ⟨a.level v,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (a.min_bound v low _ (a.represents v)),a.represents v⟩⟩
  let num (v : V) := if low : P.localMin v then (maximum v).max' (nonempty v low) else Nat.find (has v)
  have mem (v : V) : num v ∈ S v := by
    unfold num
    split
    · exact (Finset.mem_filter.mp (Finset.max'_mem ..)).2
    · exact Nat.find_spec _
  refine ⟨⟨num,mem⟩,fun v j hj => ?_⟩
  change (P.localMax v → num v≤j) ∧ (P.localMin v → j≤num v)
  constructor
  · intro high
    have nlow : ¬P.localMin v := fun low => high.2.asymm low.2
    simp only [num,dite_eq_right nlow]
    exact Nat.find_min' _ hj
  · intro low
    simp only [num,dite_eq_left low]
    apply Finset.le_max'
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (a.min_bound v low j hj),hj⟩

end Indices

end WallGeometry

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
