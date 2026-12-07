import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.HorizontalObstacles
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.LaneTable

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set AffineMap Classical

/-- An embedded polygon with one horizontal edge in a pair of coincident
cutting planes. Only the integer labels of its two ends can vary. -/
structure CriticalSlab (V : Type*) where
  geometry : CutGeometry V
  edge : V
  plane : ℕ → ℝ
  lower : ℕ
  monotone : Monotone plane
  equal : plane lower=plane (lower+1)
  flat : FlatEdge geometry edge (plane lower)

namespace CriticalSlab

variable {V : Type*} (S : CriticalSlab V)

abbrev before := S.geometry.next.symm S.edge
abbrev after := S.geometry.next S.edge

def interval (N : ℕ+) : Set ℤ := Icc ((S.lower*N.val:ℕ):ℤ) (((S.lower+1)*N.val:ℕ):ℤ)

theorem interpolated {N : ℕ+} {j : ℤ} (hj : j∈S.interval N) : interpolatePlanes S.plane N j=S.plane S.lower := by
  obtain ⟨lo,hi⟩ := hj
  have bot := interpolatePlanes_mono S.monotone N lo
  have top := interpolatePlanes_mono S.monotone N hi
  rw [Nat.cast_mul,interpolatePlanes_multiple] at bot top
  exact le_antisymm (top.trans_eq S.equal.symm) bot

noncomputable abbrev vertex (A : PlaneBasis) (v : V) := A.linear (screen (S.geometry.pos v))

variable (A : PlaneBasis) (N : ℕ+)

open Classical in
noncomputable def inside (e : V) : ℝ × ℝ :=
  if e=S.before then S.vertex A S.edge else
  if e=S.edge then lineMap (S.vertex A S.edge) (S.vertex A S.after) (1/2:ℝ) else
  if e=S.after then S.vertex A S.after else
  if S.geometry.crosses e (S.plane S.lower) then A.linear (S.geometry.candidate e (S.plane S.lower))
  else S.vertex A S.after+(1,1)

theorem inside_left : S.inside A S.before=S.vertex A S.edge := by simp [inside]

theorem inside_mid : S.inside A S.edge=lineMap (S.vertex A S.edge) (S.vertex A S.after) (1/2:ℝ) := by
  simp [inside,S.flat.prev_ne.symm]

theorem inside_right : S.inside A S.after=S.vertex A S.after := by
  simp [inside,S.flat.far_ne.symm,S.flat.next_ne]

theorem inside_remote {e : V} (outside : FlatEdge.remote (G := S.geometry) (a := S.edge) e) :
    S.inside A e=if S.geometry.crosses e (S.plane S.lower) then A.linear (S.geometry.candidate e (S.plane S.lower))
      else S.vertex A S.after+(1,1) := by
  simp only [inside,ite_eq_right outside.1,ite_eq_right outside.2.1,ite_eq_right outside.2.2]

noncomputable def point (e : V) (j : ℤ) : ℝ × ℝ :=
  if j∈S.interval N then S.inside A e else A.linear (S.geometry.candidate e (interpolatePlanes S.plane N j))

theorem on_plane {e : V} {j : ℤ} (inBand : j∈S.interval N) : S.point A N e j=S.inside A e := ite_eq_left inBand

theorem off_plane {e : V} {j : ℤ} (away : j∉S.interval N) :
    S.point A N e j=A.linear (S.geometry.candidate e (interpolatePlanes S.plane N j)) := ite_eq_right away

theorem axis_line (b : Bool) (x y : ℝ × ℝ) (s : ℝ) : axis b (lineMap x y s)=(1-s)*axis b x+s*axis b y := by
  rw [lineMap_apply_module]
  cases b <;> rfl

theorem axis_far (b : Bool) (x : ℝ × ℝ) : axis b x<axis b (x+(1,1)) := by
  cases b <;> simp [axis]

noncomputable def lanes (iso : FlatEdge.Isolated S.geometry S.edge (S.plane S.lower) A) : FlatLanes V where
  left := S.before
  mid := S.edge
  right := S.after
  lm := S.flat.prev_ne
  mr := S.flat.next_ne.symm
  lr := S.flat.far_ne
  band := S.interval N
  point := S.point A N
  ordered b j band := by
    rw [S.on_plane A N band,S.on_plane A N band,S.on_plane A N band,S.inside_left,S.inside_mid,S.inside_right,axis_line]
    have lt : axis b (S.vertex A S.edge)<axis b (S.vertex A S.after) := iso.increasing b
    constructor <;> linarith
  outside b j band v vl vm vr := by
    have rem : FlatEdge.remote (G := S.geometry) (a := S.edge) v := ⟨vl,vm,vr⟩
    rw [S.on_plane A N band,S.on_plane A N band,S.on_plane A N band,S.inside_left,S.inside_right,S.inside_remote A rem]
    split_ifs with h
    · exact iso.outside b v rem h
    · exact .inr (axis_far b _)

end CriticalSlab
end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
