-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0325 at 42d917d,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/Degree.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.Static.Charts

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand

open Submission.Lib.KirbyBands (Plane)
open Static

namespace Degree

/-- Cross a directed edge from below, using half-open horizontal intervals. -/
def hit (z a b : Plane) : ℤ :=
  if a.1 ≤ z.1 ∧ z.1 < b.1 ∧ 0 ≤ area a b z then 1 else 0

def edge (z a b : Plane) : ℤ := hit z a b - hit z b a

def turn (z a b c : Plane) : ℤ := edge z a b + edge z b c + edge z c a

def score (p : ℕ → Plane) (z : Plane) (es : List (ℕ × ℕ)) : ℤ :=
  (es.map (fun e => edge z (p e.1) (p e.2))).sum

theorem area_swap (a b c : Plane) : area b a c = -area a b c := by unfold area; ring

theorem area_cyc (a b c : Plane) : area b c a = area a b c := by unfold area; ring

private theorem cyc (z a b c : Plane) : turn z b c a = turn z a b c := by unfold turn; abel

private theorem cross_id (z a b c : Plane) :
    (c.1-a.1)*area a b z - (b.1-a.1)*area a c z = (z.1-a.1)*area a b c := by
  unfold area
  ring

private theorem left (z a b c : Plane) (ha : a.1 ≤ z.1) (hb : z.1 < b.1) (hc : z.1 < c.1)
    (pos : 0 < area a b c) : 0 ≤ turn z a b c := by
  have mono (h : 0 ≤ area a c z) : 0 ≤ area a b z := by
    apply nonneg_of_mul_nonneg_right (a := c.1-a.1) _ (sub_pos.mpr (ha.trans_lt hc))
    nlinarith only [cross_id z a b c,mul_nonneg (sub_nonneg.mpr ha) pos.le,
      mul_nonneg (sub_nonneg.mpr (ha.trans_lt hb).le) h]
  simp only [turn,edge,hit,ha,hb,hc,not_le.mpr hb,not_le.mpr hc,not_lt.mpr ha,
    false_and,true_and,ite_false,sub_zero,add_zero,zero_sub]
  split_ifs <;> first | omega | grind

private theorem right (z a b c : Plane) (ha : z.1 < a.1) (hb : b.1 ≤ z.1) (hc : c.1 ≤ z.1)
    (pos : 0 < area a b c) : 0 ≤ turn z a b c := by
  have mono (h : 0 ≤ area b a z) : 0 ≤ area c a z := by
    rw [area_swap a b] at h
    rw [area_swap a c]
    apply nonneg_of_mul_nonneg_right (a := a.1-b.1) _ (sub_pos.mpr (hb.trans_lt ha))
    nlinarith only [cross_id z a b c,mul_nonneg (sub_nonneg.mpr ha.le) pos.le,
      mul_nonneg (sub_nonneg.mpr (hc.trans_lt ha).le) h]
  simp only [turn,edge,hit,ha,hb,hc,not_lt.mpr hb,not_lt.mpr hc,not_le.mpr ha,
    false_and,true_and,and_false,ite_false,sub_zero,add_zero,zero_sub]
  split_ifs <;> first | omega | grind

theorem nonnegative (z a b c : Plane) (pos : 0 < area a b c) : 0 ≤ turn z a b c := by
  rcases le_or_gt a.1 z.1 with A|A <;> rcases le_or_gt b.1 z.1 with B|B <;>
    rcases le_or_gt c.1 z.1 with C|C
  all_goals first
    | solve | simp [turn,edge,hit,not_lt.mpr A,not_lt.mpr B,not_lt.mpr C]
    | solve | simp [turn,edge,hit,not_le.mpr A,not_le.mpr B,not_le.mpr C]
    | exact left _ _ _ _ A B C pos
    | exact right _ _ _ _ A B C pos
    | rw [← cyc]; exact left _ _ _ _ B C A (area_cyc a b c ▸ pos)
    | rw [← cyc]; exact right _ _ _ _ B C A (area_cyc a b c ▸ pos)
    | rw [cyc z c a b]; exact left _ _ _ _ C A B (by rwa [← area_cyc])
    | rw [cyc z c a b]; exact right _ _ _ _ C A B (by rwa [← area_cyc])

structure Strict (z a b c : Plane) : Prop where
  ab : 0 < area a b z
  bc : 0 < area b c z
  ca : 0 < area c a z
  lo : a.1 ≤ z.1 ∨ b.1 ≤ z.1 ∨ c.1 ≤ z.1
  hi : z.1 < a.1 ∨ z.1 < b.1 ∨ z.1 < c.1

theorem interior {z a b c : Plane} (h : Strict z a b c) : turn z a b c = 1 := by
  obtain ⟨ab,bc,ca,lo,hi⟩ := h
  have ba := (area_swap a b z).trans_lt (neg_neg_of_pos ab)
  have cb := (area_swap b c z).trans_lt (neg_neg_of_pos bc)
  have ac := (area_swap c a z).trans_lt (neg_neg_of_pos ca)
  simp only [turn,edge,hit,ab.le,bc.le,ca.le,not_le.mpr ba,not_le.mpr cb,not_le.mpr ac,
    and_true,and_false,ite_false,sub_zero]
  split_ifs <;> grind

private theorem score_swap (p : ℕ → Plane) (z : Plane) (es : List (ℕ × ℕ)) :
    score p z (es.map Prod.swap) = -score p z es := by
  induction es with
  | nil => simp [score]
  | cons e es ih =>
    change edge z (p e.2) (p e.1) + score p z (es.map Prod.swap) = -(edge z (p e.1) (p e.2) + score p z es)
    rw [ih]; unfold edge; omega

theorem balance {fs rim} (hb : BalancedBoundary fs rim) (p : ℕ → Plane) (z : Plane) :
    (fs.map (fun f => turn z (p f.a) (p f.b) (p f.c))).sum = score p z rim := by
  have h := (hb.map (fun e => edge z (p e.1) (p e.2))).sum_eq
  have app (a b) : score p z (a++b) = score p z a + score p z b := by simp [score]
  change score p z (_ ++ _) = score p z (_ ++ _) at h
  rw [app,app,score_swap,score_swap] at h
  suffices H : score p z (fs.flatMap Face.edges) = (fs.map (fun f => turn z (p f.a) (p f.b) (p f.c))).sum by omega
  clear h hb
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.flatMap_cons,app,ih,List.map_cons,List.sum_cons]
    congr 1
    simp [score,Face.edges,turn,add_assoc]

/-- In a positively oriented mesh of boundary degree at most one, distinct
faces cannot contain the same point in their open interiors. -/
theorem unique {fs rim p z} (hb : BalancedBoundary fs rim)
    (pos : ∀ t ∈ fs, 0 < area (p t.a) (p t.b) (p t.c)) (bound : score p z rim ≤ 1)
    {f g : Face} (hf : f ∈ fs) (hg : g ∈ fs)
    (one : Strict z (p f.a) (p f.b) (p f.c)) (two : Strict z (p g.a) (p g.b) (p g.c)) : f = g := by
  by_contra ne
  let w (t : Face) := turn z (p t.a) (p t.b) (p t.c)
  have perm := List.perm_cons_erase hf
  have mem : g ∈ fs.erase f := (List.mem_cons.mp (perm.mem_iff.mp hg)).resolve_left (fun e => ne e.symm)
  have hsum : (fs.map w).sum = w f + ((fs.erase f).map w).sum := (perm.map w).sum_eq
  have small := List.single_le_sum (l := (fs.erase f).map w)
    (by
      intro k hk
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hk
      exact nonnegative _ _ _ _ (pos t (List.erase_subset ht)))
    (w g) (List.mem_map_of_mem mem)
  have total : (fs.map w).sum = score p z rim := balance hb p z
  have wf : w f = 1 := interior one
  have wg : w g = 1 := interior two
  omega

end Degree
end Submission.Obl.Piccirillo__spliceFramesOfTorusBand
