import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Rail
import Submission.Obl.Piccirillo__openBackwardGridRows.OpeningEdges

namespace Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Spreading

open LeanEval.KnotTheory Set Function
open Submission.Lib.RectangularDiagrams
open Submission.Obl.Piccirillo__openBackwardGridRows (rowX rowX_injective next_ne Connector)
open scoped unitInterval

noncomputable section

def level (c : ℕ) (j : ℝ) (t : I) := blend c (5*c+j) t
def near (t : I) := blend (-1) 0 t
def far (G : Grid) (t : I) := blend G.size.val (5*G.size.val) t

private theorem blend_strict {a b c d : ℝ} (h : a < c) (h' : b < d) (t : I) :
    blend a b t < blend c d t := by
  by_cases ht : (t:ℝ) = 1
  · simpa [ht] using h'
  · exact blend_lt h h'.le ⟨t.2.1, lt_of_le_of_ne t.2.2 ht⟩

theorem level_mono (c : ℕ) {j k : ℝ} (h : j ≤ k) (t : I) :
    level c j t ≤ level c k t :=
  blend_mono le_rfl (add_le_add_right h _) t.2

theorem level_sep {c d : ℕ} (h : c < d) (t : I) :
    level c 4 t < level d 1 t := by
  have h' : (c:ℝ) + 1 ≤ d := by exact_mod_cast h
  exact blend_strict (by exact_mod_cast h) (by linarith) t

variable (G : Grid)

theorem near_lt (d : G.Slot) (t : I) : near t < level d.val 1 t := by
  have hd : (0:ℝ) ≤ d.val := by positivity
  exact blend_strict (by linarith) (by linarith) t

theorem lt_far (c : G.Slot) (t : I) : level c.val 4 t < far G t := by
  have hc : (c:ℝ)+1 ≤ G.size.val := by exact_mod_cast c.isLt
  exact blend_strict (by linarith) (by linarith) t

def backward (c : G.Slot) := decide (G.next c < c)

theorem row_order (c : G.Slot) (t : I) :
    if backward G c then level (G.next c).val 1 t < level c.val 4 t
    else level c.val 4 t < level (G.next c).val 1 t := by
  by_cases h : G.next c < c
  · simp only [backward, h, decide_true, ite_true]
    exact (level_mono _ (by norm_num : (1:ℝ) ≤ 4) _).trans_lt
      ((level_sep h t).trans_le (level_mono _ (by norm_num : (1:ℝ) ≤ 4) _))
  · simpa [backward,h] using level_sep (show c < G.next c from lt_of_le_of_ne (le_of_not_gt h) (next_ne G c).symm) t

def rail (c : G.Slot) (k : Rail) (t : I) (u : ℝ) : R3 :=
  let p := railSample (near t) (far G t) (level c.val 4 t) (level (G.next c).val 1 t) k u
  xyz (rowX G c) p.1 p.2

def connector (c : G.Slot) (k : Connector) (t : I) (u : ℝ) : R3 :=
  let d := G.next c
  match k with
  | .down => xyz (rowX G c) (blend 0 (-1) u) (blend (level d.val 1 t) (level d.val 2 t) u)
  | .column => xyz (blend (rowX G c) (rowX G d) u) (-1) (blend (level d.val 2 t) (level d.val 3 t) u)
  | .up => xyz (rowX G d) (blend (-1) 0 u) (blend (level d.val 3 t) (level d.val 4 t) u)

abbrev Piece := Rail ⊕ Connector

def pieces (c : G.Slot) : List Piece :=
  (railList (backward G c)).map Sum.inl ++ [.inr .down, .inr .column, .inr .up]

def point (c : G.Slot) : Piece → I → ℝ → R3
  | .inl k => rail G c k
  | .inr k => connector G c k

def edge (c : G.Slot) (k : Piece) : MovingEdge :=
  (fun t => point G c k t 0, fun t => point G c k t 1)

theorem edge_point (c : G.Slot) (k : Piece) (t : I) (u : ℝ) :
    edgePoint (edge G c k) t u = point G c k t u := by
  rcases k with k|k <;> cases k <;>
    simp [edge,edgePoint,point,rail,connector,railSample]

theorem edge_cont (c : G.Slot) (k : Piece) : Continuous (edge G c k).1 := by
  rcases k with k|k <;> cases k <;>
    simp only [edge,point,rail,connector,railSample,blend_zero] <;>
    apply xyz_cont
  all_goals first | exact continuous_const | (unfold level blend; fun_prop) | (unfold near blend; fun_prop) | (unfold far blend; fun_prop)

private theorem row_inj {c d : G.Slot} {k l : Rail} {t : I} {u v : ℝ}
    (hk : k ∈ railList (backward G c)) (hl : l ∈ railList (backward G d))
    (hu : u ∈ Ico (0:ℝ) 1) (hv : v ∈ Ico (0:ℝ) 1)
    (h : rail G c k t u = rail G d l t v) : c = d ∧ k = l ∧ u = v := by
  obtain rfl := rowX_injective G (congrArg (fun p : R3 => p 0) h)
  refine ⟨rfl, railSample_injective _ (near_lt G _ t) (lt_far G _ t) (row_order G _ t)
    hk hl hu hv (Prod.ext ?_ ?_)⟩
  · exact congrArg (fun p : R3 => p 1) h
  · exact neg_inj.mp (congrArg (fun p : R3 => p 2) h)

private theorem connector_bounds (c : G.Slot) (k : Connector) (t : I) {u : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) : -(connector G c k t u 2) ∈
      Icc (level (G.next c).val 1 t) (level (G.next c).val 4 t) := by
  let d := (G.next c).val
  have bounds {j m : ℝ} (hj : j ∈ Icc (1:ℝ) 4) (hm : m ∈ Icc (1:ℝ) 4) :
      blend (level d j t) (level d m t) u ∈ Icc (level d 1 t) (level d 4 t) :=
    ⟨by simpa using blend_mono (level_mono d hj.1 t) (level_mono d hm.1 t) hu,
     by simpa using blend_mono (level_mono d hj.2 t) (level_mono d hm.2 t) hu⟩
  cases k <;> simp only [connector,xyz_z,neg_neg] <;> apply bounds <;> constructor <;> norm_num

private theorem connector_projection (c : G.Slot) (k : Connector) (t : I) (u : ℝ) :
    Piccirillo__openBackwardGridRows.gridPoint G (c,k.part) u =
      xyz (connector G c k t u 0) (connector G c k t u 1) (G.next c).val := by
  ext i
  fin_cases i <;> cases k <;> simp [connector,Connector.part,Piccirillo__openBackwardGridRows.gridPoint,
    Piccirillo__openBackwardGridRows.colZ,Piccirillo__openBackwardGridRows.mix,xyz,blend,
    LeanEval.KnotTheory.BraidClosure.mkR3] <;> ring

private theorem connector_inj {c d : G.Slot} {k l : Connector} {t : I} {u v : ℝ}
    (hu : u ∈ Ico (0:ℝ) 1) (hv : v ∈ Ico (0:ℝ) 1)
    (h : connector G c k t u = connector G d l t v) : c = d ∧ k = l ∧ u = v := by
  have hc := connector_bounds G c k t ⟨hu.1,hu.2.le⟩
  have hd := connector_bounds G d l t ⟨hv.1,hv.2.le⟩
  rw [h] at hc
  have he : G.next c = G.next d := by
    rcases lt_trichotomy (G.next c) (G.next d) with hlt|eq|hlt
    · exact ((level_sep hlt t).not_ge (hd.1.trans hc.2)).elim
    · exact eq
    · exact ((level_sep hlt t).not_ge (hc.1.trans hd.2)).elim
  obtain rfl := G.next.injective he
  have hp := Piccirillo__openBackwardGridRows.gridPoint_injective G hu hv
    ((connector_projection G c k t u).trans ((h ▸ connector_projection G c l t v).symm))
  refine ⟨rfl,?_,hp.2⟩
  have hs := congrArg Prod.snd hp.1
  cases k <;> cases l <;> cases hs <;> rfl

private theorem row_connector {c d : G.Slot} {k : Rail} {l : Connector} {t : I} {u v : ℝ}
    (hk : k ∈ railList (backward G c)) (hu : u ∈ Ico (0:ℝ) 1) (hv : v ∈ Ico (0:ℝ) 1) :
    rail G c k t u ≠ connector G d l t v := by
  intro h
  have hy : 0 ≤ rail G c k t u 1 := rail_height_nonneg _ _ _ _ _ hu
  rw [h] at hy
  cases l with
  | column => norm_num [connector] at hy
  | up => simp only [connector,xyz_y,blend] at hy; linarith [hv.2]
  | down =>
    have hv0 : v = 0 := by simp only [connector,xyz_y,blend] at hy; linarith [hv.1]
    subst v
    obtain rfl := rowX_injective G (congrArg (fun p : R3 => p 0) h)
    have he := rail_ne_terminal _ (near_lt G _ _) (lt_far G _ _) (row_order G _ t) hk hu
    apply he
    apply Prod.ext
    · simpa [connector,rail] using congrArg (fun p : R3 => p 1) h
    · simpa [connector,rail] using congrArg (fun p : R3 => -(p 2)) h

theorem point_inj {c d : G.Slot} {k l : Piece} {t : I} {u v : ℝ}
    (hk : k ∈ pieces G c) (hl : l ∈ pieces G d)
    (hu : u ∈ Ico (0:ℝ) 1) (hv : v ∈ Ico (0:ℝ) 1)
    (h : point G c k t u = point G d l t v) : c = d ∧ k = l ∧ u = v := by
  rcases k with k|k <;> rcases l with l|l <;> simp [pieces] at hk hl
  · obtain ⟨rfl,rfl,rfl⟩ := row_inj G hk hl hu hv h
    exact ⟨rfl,rfl,rfl⟩
  · exact (row_connector G hk hu hv h).elim
  · exact (row_connector G hl hv hu h.symm).elim
  · obtain ⟨rfl,rfl,rfl⟩ := connector_inj G hu hv h
    exact ⟨rfl,rfl,rfl⟩

end
end Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Spreading
