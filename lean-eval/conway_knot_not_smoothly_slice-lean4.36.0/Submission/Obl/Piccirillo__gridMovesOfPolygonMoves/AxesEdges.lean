import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.AxesMotion
import Submission.Obl.Piccirillo__openBackwardGridRows.GridEdges

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GridAxes

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure AffineMap Set
open Submission.Lib.RectangularDiagrams
open Submission.Obl.Piccirillo__openBackwardGridRows (Part gridPoint gridPoint_injective)

noncomputable section

/-- The row and the column each have a vertex at their midpoint. -/
inductive Piece where
  | rowStart | rowEnd | down | columnStart | columnEnd | up
  deriving DecidableEq

variable (G : Grid)

abbrev Edge := G.Slot × Piece

def basePart : Piece → Part
  | .rowStart | .rowEnd => .row
  | .columnStart | .columnEnd => .column
  | .down => .down
  | .up => .up

def baseTime : Piece → ℝ → ℝ
  | .rowStart | .columnStart => fun u => u/2
  | .rowEnd | .columnEnd => fun u => (1+u)/2
  | .down | .up => id

private theorem baseTime_mem (k : Piece) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    baseTime k u ∈ Ico (0:ℝ) 1 := by
  cases k <;> constructor <;> dsimp [baseTime] <;> linarith [hu.1,hu.2]

private theorem base_param_injective {k l : Piece} {u v : ℝ}
    (hu : u ∈ Ico (0:ℝ) 1) (hv : v ∈ Ico (0:ℝ) 1)
    (label : basePart k = basePart l) (time : baseTime k u = baseTime l v) : k=l ∧ u=v := by
  cases k <;> cases l <;> simp_all only [basePart,baseTime,id_eq,reduceCtorEq,true_and,false_and] <;>
    linarith [hu.1,hu.2,hv.1,hv.2]

def sourcePoint (e : Edge G) (u : ℝ) : R3 :=
  gridPoint G (e.1,basePart e.2) (baseTime e.2 u)

private theorem source_injective {e f : Edge G} {u v : ℝ} (hu : u ∈ Ico (0:ℝ) 1)
    (hv : v ∈ Ico (0:ℝ) 1) (h : sourcePoint G e u = sourcePoint G f v) : e=f ∧ u=v := by
  obtain ⟨edges,time⟩ := gridPoint_injective G (baseTime_mem _ hu) (baseTime_mem _ hv) h
  obtain ⟨piece,uv⟩ := base_param_injective hu hv (congrArg Prod.snd edges) time
  exact ⟨Prod.ext (congrArg (Prod.fst (β := Part)) edges) piece,uv⟩

def mark (e : Edge G) : Label G := match e.2 with
  | .rowStart => .inr e.1
  | .rowEnd | .down | .columnStart => .inl (G.xRow e.1)
  | .columnEnd | .up => .inr (G.next e.1)

def third : Piece → ℕ
  | .rowEnd | .columnEnd => 0
  | .down | .up => 1
  | .columnStart | .rowStart => 2

def markTime (k : Piece) (u : ℝ) : ℝ := (third k + u)/3

private theorem markTime_mem (k : Piece) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    markTime k u ∈ Ico (0:ℝ) 1 := by
  cases k <;> constructor <;> norm_num [markTime,third] <;> linarith [hu.1,hu.2]

private theorem mark_param_injective {e f : Edge G} {u v : ℝ}
    (hu : u ∈ Ico (0:ℝ) 1) (hv : v ∈ Ico (0:ℝ) 1)
    (label : mark G e = mark G f) (time : markTime e.2 u = markTime f.2 v) : e=f ∧ u=v := by
  have clocks : (third e.2 : ℝ)+u = third f.2+v := (div_left_inj₀ (by norm_num : (3:ℝ) ≠ 0)).mp time
  have floor := congrArg Int.floor clocks
  simp only [Int.floor_natCast_add,Int.floor_eq_zero_iff.mpr hu,Int.floor_eq_zero_iff.mpr hv,add_zero] at floor
  have same : third e.2 = third f.2 := by exact_mod_cast floor
  rw [same] at clocks
  refine ⟨?_,add_left_cancel clocks⟩
  rcases e with ⟨c,k⟩
  rcases f with ⟨d,l⟩
  cases k <;> cases l <;>
    simp_all [mark,third]

private theorem next_mark (c : G.Slot) :
    G.oRow (G.next c) = G.xRow c := G.oRow.apply_symm_apply _

theorem source_on_arc (c : G.Slot) (k : Piece) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    sourcePoint G (c,k) u = arcPoint G 0 (mark G (c,k)) (markTime k u) := by
  have hv : 1-u ∈ Icc (0:ℝ) 1 := ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have h0 : 1-(2+u)/3=(1-u)/3 := by ring
  have h1 : 1-(1+u)/3=(1+(1-u))/3 := by ring
  have h2 : 1-u/3=(2+(1-u))/3 := by ring
  have nextcol : G.oRow.symm (G.xRow c) = G.next c := rfl
  cases k
  · change _ = arc G 0 (G.xRow c) c (1-(2+u)/3)
    rw [h0,arc_first G _ _ hv]
    simp [sourcePoint,basePart,baseTime,gridPoint,Submission.Obl.Piccirillo__openBackwardGridRows.rowX,
      Submission.Obl.Piccirillo__openBackwardGridRows.colZ,Submission.Obl.Piccirillo__openBackwardGridRows.mix,rowMid,nextcol]
    congr 1
    ring
  · change _ = arc G 0 (G.xRow c) (G.oRow.symm (G.xRow c)) ((0+u)/3)
    rw [zero_add,arc_first G _ _ hu]
    simp [sourcePoint,basePart,baseTime,gridPoint,Submission.Obl.Piccirillo__openBackwardGridRows.rowX,
      Submission.Obl.Piccirillo__openBackwardGridRows.colZ,Submission.Obl.Piccirillo__openBackwardGridRows.mix,rowMid,nextcol]
    congr 1
    ring
  · change _ = arc G 0 (G.xRow c) (G.oRow.symm (G.xRow c)) ((1+u)/3)
    rw [arc_middle G _ _ hu]
    rfl
  · change _ = arc G 0 (G.xRow c) (G.oRow.symm (G.xRow c)) ((2+u)/3)
    rw [arc_last G _ _ hu]
    simp [sourcePoint,basePart,baseTime,gridPoint,Submission.Obl.Piccirillo__openBackwardGridRows.rowX,
      Submission.Obl.Piccirillo__openBackwardGridRows.colZ,Submission.Obl.Piccirillo__openBackwardGridRows.mix,colMid,nextcol,next_mark]
    congr 1
    ring
  · change _ = arc G 0 (G.xRow (G.next c)) (G.next c) (1-(0+u)/3)
    rw [zero_add,h2,arc_last G _ _ hv]
    simp [sourcePoint,basePart,baseTime,gridPoint,Submission.Obl.Piccirillo__openBackwardGridRows.rowX,
      Submission.Obl.Piccirillo__openBackwardGridRows.colZ,Submission.Obl.Piccirillo__openBackwardGridRows.mix,colMid,next_mark]
    congr 1
    ring
  · change _ = arc G 0 (G.xRow (G.next c)) (G.next c) (1-(1+u)/3)
    rw [h1,arc_middle G _ _ hv]
    change mkR3 _ (u-1) _ = mkR3 _ (-(1-u)) _
    rw [neg_sub]
    rfl

def point (t : ℝ) (e : Edge G) (u : ℝ) : R3 :=
  lineMap (sourcePoint G e u) ((model G).edge 1 (mark G e) (markTime e.2 u)) t

theorem point_on_arc (t : ℝ) (e : Edge G) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    point G t e u = arcPoint G t (mark G e) (markTime e.2 u) := by
  rcases e with ⟨c,k⟩
  rw [point,source_on_arc _ _ _ hu,← arcPoint_one,arcPoint_time]

theorem point_injective {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {e f : Edge G} {u v : ℝ}
    (hu : u ∈ Ico (0:ℝ) 1) (hv : v ∈ Ico (0:ℝ) 1)
    (h : point G t e u = point G t f v) : e=f ∧ u=v := by
  rcases ht.1.eq_or_lt with eq | pos
  · subst t
    simp only [point,lineMap_apply_zero] at h
    exact source_injective G hu hv h
  rw [point_on_arc _ _ _ (Ico_subset_Icc_self hu),point_on_arc _ _ _ (Ico_subset_Icc_self hv)] at h
  have eq := arcPoint_injective_of_pos G ⟨pos,ht.2⟩
    (a₁ := (mark G e,⟨markTime e.2 u,markTime_mem _ hu⟩))
    (a₂ := (mark G f,⟨markTime f.2 v,markTime_mem _ hv⟩)) h
  exact mark_param_injective G hu hv (congrArg Prod.fst eq) (congrArg (fun p => p.2.val) eq)

end

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GridAxes
