import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GridAxes

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GridAxes

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure Set AffineMap
open Submission.Lib.RectangularDiagrams

/-- The fraction traversed in one of the three consecutive parts of a mark
arc, measured from the row end toward the column end. -/
private def phase (i : ℕ) (s : ℝ) : ℝ := min 1 (max 0 (3*s-i))

private theorem phase_nonneg (i : ℕ) (s : ℝ) : 0 ≤ phase i s :=
  le_min zero_le_one (le_max_left ..)

private theorem phase_le_one (i : ℕ) (s : ℝ) : phase i s ≤ 1 := min_le_left ..

private theorem phase_mono (i : ℕ) : Monotone (phase i) := by
  intro s u h
  exact min_le_min_left _ (max_le_max_left _ (by linarith : 3*s-i ≤ 3*u-i))

private def depth (t s : ℝ) := (1-t)*phase 1 s + t*s

private theorem depth_strict {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : StrictMono (depth t) := by
  intro s u h
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (phase_mono 1 h.le) (sub_nonneg.mpr ht.2))
    (mul_lt_mul_of_pos_left h ht.1)

variable (G : Grid)

noncomputable def rowMid (r : G.Slot) : ℝ := ((G.xRow.symm r).val + ((G.oRow.symm r).val:ℝ))/2
noncomputable def colMid (c : G.Slot) : ℝ := ((G.xRow c).val + ((G.oRow c).val:ℝ))/2

/-- At time zero the arc travels from its row midpoint to the mark, down
the connector, and from the mark to its column midpoint. At time one it
follows the straight segment between the two skew lines. -/
noncomputable def arc (t : ℝ) (r c : G.Slot) (s : ℝ) : R3 :=
  mkR3 (((1-t)*(1-phase 2 s) + t*(1-s))*r.val + (1-t)*phase 2 s*colMid G c)
    (-(depth t s)) (-(((1-t)*phase 0 s+t*s)*c.val + (1-t)*(1-phase 0 s)*rowMid G r))

private theorem arc_one (r c : G.Slot) (s : ℝ) :
    arc G 1 r c s = mkR3 ((1-s)*r.val) (-s) (-(s*c.val)) := by
  simp [arc,depth]

theorem arc_first (r c : G.Slot) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    arc G 0 r c (u/3) = mkR3 r.val 0 (-(u*c.val+(1-u)*rowMid G r)) := by
  have h : 3*(u/3)=u := by ring
  simp [arc,depth,phase,h,min_eq_right hu.2,max_eq_right hu.1,
    max_eq_left (show u-1≤0 by linarith [hu.2]),max_eq_left (show u-2≤0 by linarith [hu.2])]

theorem arc_middle (r c : G.Slot) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    arc G 0 r c ((1+u)/3) = mkR3 r.val (-u) (-(c.val:ℝ)) := by
  have h : 3*((1+u)/3)=1+u := by ring
  have ne : 1+u-2≤0 := by linarith [hu.2]
  have ge : 1≤1+u := by linarith [hu.1]
  simp [arc,depth,phase,h,max_eq_left ne,min_eq_right hu.2,max_eq_right hu.1,
    max_eq_right (show 0≤1+u by linarith [hu.1]),min_eq_left ge]

theorem arc_last (r c : G.Slot) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    arc G 0 r c ((2+u)/3) = mkR3 ((1-u)*r.val+u*colMid G c) (-1) (-(c.val:ℝ)) := by
  have h : 3*((2+u)/3)=2+u := by ring
  have ge : 1≤2+u := by linarith [hu.1]
  have ge' : 1≤2+u-1 := by linarith [hu.1]
  simp [arc,depth,phase,h,min_eq_right hu.2,max_eq_right hu.1,
    max_eq_right (zero_le_one.trans ge),min_eq_left ge,
    max_eq_right (zero_le_one.trans ge'),min_eq_left ge']

/-- At a positive time, the transverse coordinates in the lower half of the
slab reveal the row first. In the upper half they reveal the column first.
Thus moving the midpoints and the connectors introduces no intersections. -/
private theorem arc_separates {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) {r c q d : G.Slot} {s u : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (h : arc G t r c s = arc G t q d u) :
    arc G 1 r c s = arc G 1 q d u := by
  have ht' := sub_nonneg.mpr ht.2
  have tpos := ht.1
  have y : -(depth t s) = -(depth t u) := congrArg (fun p : R3 => p 1) h
  obtain rfl := (depth_strict ht).injective (neg_injective y)
  have x := congrArg (fun p : R3 => p 0) h
  have z := neg_injective (congrArg (fun p : R3 => p 2) h :
    -(((1-t)*phase 0 s+t*s)*c.val + (1-t)*(1-phase 0 s)*rowMid G r) =
    -(((1-t)*phase 0 s+t*s)*d.val + (1-t)*(1-phase 0 s)*rowMid G q))
  change ((1-t)*(1-phase 2 s)+t*(1-s))*r.val+(1-t)*phase 2 s*colMid G c =
    ((1-t)*(1-phase 2 s)+t*(1-s))*q.val+(1-t)*phase 2 s*colMid G d at x
  have rpos (lo : s<1) : 0 < (1-t)*(1-phase 2 s)+t*(1-s) :=
    add_pos_of_nonneg_of_pos (mul_nonneg ht' (sub_nonneg.mpr (phase_le_one ..)))
      (mul_pos tpos (sub_pos.mpr lo))
  have cpos (hi : 0<s) : 0 < (1-t)*phase 0 s+t*s :=
    add_pos_of_nonneg_of_pos (mul_nonneg ht' (phase_nonneg ..)) (mul_pos tpos hi)
  rw [arc_one,arc_one]
  by_cases low : s ≤ 1/2
  · have phase2 : phase 2 s=0 := by
      rw [phase,max_eq_left (by push_cast; linarith),min_eq_right zero_le_one]
    have eqr : r=q := by
      apply Fin.ext
      have rx := rpos (by linarith)
      rw [phase2] at x rx
      have he : (r.val:ℝ)=q.val := mul_left_cancel₀ rx.ne' (by simpa only [mul_zero,zero_mul,add_zero] using x)
      exact_mod_cast he
    subst q
    rcases hs.1.eq_or_lt with eq | pos
    · simp [← eq]
    · have eqc : c=d := Fin.ext (by exact_mod_cast mul_left_cancel₀ (cpos pos).ne' (add_right_cancel z))
      rw [eqc]
  · have phase0 : phase 0 s=1 := by
      unfold phase
      norm_num only [Nat.cast_zero,sub_zero]
      exact min_eq_left (le_max_of_le_right (by linarith))
    have eqc : c=d := by
      apply Fin.ext
      have cz := cpos (by linarith)
      rw [phase0] at z cz
      have he : (c.val:ℝ)=d.val := mul_left_cancel₀ cz.ne' (by simpa only [sub_self,mul_zero,zero_mul,add_zero] using z)
      exact_mod_cast he
    subst d
    rcases hs.2.lt_or_eq with lt | eq
    · have eqr : r=q := Fin.ext (by exact_mod_cast mul_left_cancel₀ (rpos lt).ne' (add_right_cancel x))
      rw [eqr]
    · simp [eq]

private def markRow : Label G → G.Slot
  | .inl r => r
  | .inr c => G.xRow c

private def markColumn : Label G → G.Slot
  | .inl r => G.oRow.symm r
  | .inr c => c

/-- Increasing on O arcs and decreasing on X arcs, as dictated by the
orientation of the polygon. -/
private def fraction : Label G → ℝ → ℝ
  | .inl _,u => u
  | .inr _,u => 1-u

noncomputable def arcPoint (t : ℝ) (v : Label G) (u : ℝ) : R3 :=
  arc G t (markRow G v) (markColumn G v) (fraction G v u)

theorem arcPoint_one (v : Label G) (u : ℝ) : arcPoint G 1 v u = (model G).edge 1 v u := by
  cases v with
  | inl r =>
    rw [arcPoint,arc_one]
    change mkR3 _ _ _ = lineMap (corner G (.inl r)) (corner G (.inr _)) u
    exact (coordinates G r _ u).symm
  | inr c =>
    rw [arcPoint,arc_one]
    change mkR3 _ _ _ = lineMap (corner G (.inr c)) (corner G (.inl _)) u
    exact (coordinates_rev G c _ u).symm

theorem arcPoint_time (t : ℝ) (v : Label G) (u : ℝ) :
    lineMap (arcPoint G 0 v u) (arcPoint G 1 v u) t = arcPoint G t v u := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [arcPoint,arc,depth,mkR3,lineMap_apply_module,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul] <;> ring

theorem arcPoint_injective_of_pos {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    Function.Injective (fun p : Label G × Ico (0:ℝ) 1 => arcPoint G t p.1 p.2.val) := by
  rintro ⟨v,⟨s,hs⟩⟩ ⟨w,⟨u,hu⟩⟩ eq
  have hmem : fraction G v s ∈ Icc (0:ℝ) 1 := by
    cases v <;> simp [fraction] <;> constructor <;> linarith [hs.1,hs.2]
  have e : arcPoint G 1 v s = arcPoint G 1 w u := arc_separates G ht hmem eq
  rw [arcPoint_one,arcPoint_one] at e
  exact (model G).edge_injective 1 e

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GridAxes
