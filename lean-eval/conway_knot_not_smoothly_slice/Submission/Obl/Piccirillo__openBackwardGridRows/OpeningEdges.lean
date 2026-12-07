import Submission.Obl.Piccirillo__openBackwardGridRows.RowOpening
import Submission.Obl.Piccirillo__openBackwardGridRows.SpatialLink

namespace Submission.Obl.Piccirillo__openBackwardGridRows

open Set LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.RectangularDiagrams Submission.Lib.BraidCircuits
open Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid (Follows orbit_follows)

noncomputable section

variable (G : Grid)

inductive Connector where
  | down | column | up
  deriving DecidableEq

def Connector.part : Connector → Part
  | .down => .down | .column => .column | .up => .up

private theorem Connector.part_injective : Function.Injective Connector.part := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

abbrev OpeningPart := Fin 8 ⊕ Connector
abbrev OpeningEdge := G.Slot × OpeningPart

def rowPoint (s : ℝ) (c : G.Slot) (j : ℕ) (u : ℝ) : R3 :=
  let a : ℝ := c.val
  let b : ℝ := (G.next c).val
  mkR3 (rowX G c) (rowSample (openingHeight a b s) j u)
    (-(rowSample (openingTime G.size.val a b s) j u))

def openingPoint (s : ℝ) : OpeningEdge G → ℝ → R3
  | (c,.inl j), u => rowPoint G s c j.val u
  | (c,.inr k), u => gridPoint G (c,k.part) u

theorem rowPoint_first (s : ℝ) (c : G.Slot) :
    rowPoint G s c 0 0 = mkR3 (rowX G c) 0 (colZ G c) := by
  by_cases h : (G.next c).val < c.val <;>
    simp [rowPoint, openingTime, openingHeight, rowSample, rowFraction, bendHeight, openedTime, mix, colZ, h]

theorem rowPoint_last (s : ℝ) (c : G.Slot) :
    rowPoint G s c 8 0 = mkR3 (rowX G c) 0 (colZ G (G.next c)) := by
  by_cases h : (G.next c).val < c.val <;>
    simp [rowPoint, openingTime, openingHeight, rowSample, rowFraction, bendHeight, openedTime, mix, colZ, h]

theorem rowPoint_next (s : ℝ) (c : G.Slot) (j : ℕ) :
    rowPoint G s c j 1 = rowPoint G s c (j+1) 0 := by simp [rowPoint, rowSample, mix]

private theorem rowPoint_inj {s : ℝ} (hs : s ∈ Icc 0 1) {c d : G.Slot} {j k : ℕ} {u v : ℝ}
    (hu : RowParam j u) (hv : RowParam k v) (h : rowPoint G s c j u = rowPoint G s d k v) :
    c = d ∧ j = k ∧ u = v := by
  have hx : rowX G c = rowX G d := congrArg (fun p : R3 => p 0) h
  obtain rfl := rowX_injective G hx
  have hy := congrArg (fun p : R3 => p 1) h
  have hz := congrArg (fun p : R3 => p 2) h
  refine ⟨rfl,opening_samples_injective (N := G.size.val) (a := c.val) (b := (G.next c).val)
    ?_ (by exact_mod_cast c.isLt) (Nat.cast_nonneg _) hs hu hv (neg_inj.mp hz) hy⟩
  exact_mod_cast (show c.val ≠ (G.next c).val from fun he => next_ne G c (Fin.ext he.symm))

private theorem row_connector_ne {s : ℝ} (hs : s ∈ Icc 0 1) (c d : G.Slot)
    (j : Fin 8) (k : Connector) {u v : ℝ}
    (hu : u ∈ Ico 0 1) (hv : v ∈ Ico 0 1) :
    rowPoint G s c j.val u ≠ gridPoint G (d,k.part) v := by
  intro h
  have hy := congrArg (fun p : R3 => p 1) h
  have hpos : 0 ≤ rowPoint G s c j.val u 1 :=
    opening_sample_nonneg hs (Ico_subset_Icc_self hu) _
  cases k with
  | column => change _ = -1 at hy; linarith
  | up => change _ = v-1 at hy; linarith [hv.2]
  | down =>
    change _ = -v at hy
    have hv₀ : v = 0 := by linarith [hv.1]
    subst v
    have e : rowPoint G s c j.val u = rowPoint G s d 8 0 := by
      rw [rowPoint_last]
      simpa [gridPoint,Connector.part] using h
    have he := (rowPoint_inj G hs ⟨j.isLt.le,hu,by omega⟩
      (j := j.val) (k := 8) (v := 0) (by norm_num [RowParam]) e).2.1
    omega

theorem openingPoint_injective {s : ℝ} (hs : s ∈ Icc 0 1) {e f : OpeningEdge G} {u v : ℝ}
    (hu : u ∈ Ico 0 1) (hv : v ∈ Ico 0 1) (h : openingPoint G s e u = openingPoint G s f v) :
    e = f ∧ u = v := by
  obtain ⟨c,i|k⟩ := e
  all_goals obtain ⟨d,j|l⟩ := f
  · obtain ⟨rfl,hij,rfl⟩ := rowPoint_inj G hs ⟨i.isLt.le,hu,by omega⟩ ⟨j.isLt.le,hv,by omega⟩ h
    obtain rfl := Fin.ext hij
    exact ⟨rfl,rfl⟩
  · exact (row_connector_ne G hs c d i l hu hv h).elim
  · exact (row_connector_ne G hs d c j k hv hu h.symm).elim
  · obtain ⟨he,huv⟩ := gridPoint_injective G hu hv (show gridPoint G (c,k.part) u = _ from h)
    obtain rfl : c = d := congrArg Prod.fst he
    obtain rfl := Connector.part_injective (congrArg Prod.snd he)
    exact ⟨rfl,huv⟩

private theorem mk_x (x y z : ℝ) : mkR3 x y z 0 = x := rfl
private theorem mk_y (x y z : ℝ) : mkR3 x y z 1 = y := rfl
private theorem mk_z (x y z : ℝ) : mkR3 x y z 2 = z := rfl

theorem openingPoint_lineMap (s : ℝ) (e : OpeningEdge G) (u : ℝ) :
    AffineMap.lineMap (openingPoint G s e 0) (openingPoint G s e 1) u = openingPoint G s e u := by
  obtain ⟨c,j|k⟩ := e
  · ext i
    fin_cases i <;> simp [openingPoint, rowPoint, rowSample, mix, AffineMap.lineMap_apply_module,
      PiLp.add_apply, PiLp.smul_apply, mk_x, mk_y, mk_z, smul_eq_mul] <;> ring
  · exact gridPoint_lineMap G _ u

def openingParts : List OpeningPart :=
  [.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7,.inr .down,.inr .column,.inr .up]

def openingBlock (c : G.Slot) := openingParts.map (Prod.mk c)
def openingEdges (c : G.Slot) := (orbitStrands G.next c).flatMap (openingBlock G)

theorem openingEdges_follow (s : ℝ) (c : G.Slot) :
    Follows (fun e => openingPoint G s e 0) (fun e => openingPoint G s e 1)
      (mkR3 (rowX G c) 0 (colZ G c)) (openingEdges G c) (mkR3 (rowX G c) 0 (colZ G c)) := by
  apply (orbit_follows G.next c).flatMap (fun j => mkR3 (rowX G j) 0 (colZ G j))
  intro j _
  norm_num [Follows, openingBlock, openingParts, openingPoint, rowPoint_next, rowPoint_first,
    rowPoint_last, Connector.part, gridPoint, mix]

theorem openingEdges_nodup (c : G.Slot) : (openingEdges G c).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun j _ => (show openingParts.Nodup by decide).map (Prod.mk_right_injective j),
    (orbitStrands_nodup G.next c).imp ?_⟩
  intro a b hab e he hf
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  obtain ⟨k,_,h⟩ := List.mem_map.mp hf
  exact hab (congrArg Prod.fst h.symm)

theorem mem_openingEdges {c : G.Slot} {e : OpeningEdge G} :
    e ∈ openingEdges G c ↔ G.next.SameCycle c e.1 := by
  constructor
  · intro he
    obtain ⟨d,hd,hd'⟩ := List.mem_flatMap.mp he
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hd'
    exact mem_orbitStrands_iff.mp hd
  · intro h
    refine List.mem_flatMap.mpr ⟨e.1,mem_orbitStrands_iff.mpr h,List.mem_map.mpr ⟨e.2,?_,rfl⟩⟩
    have all_parts : ∀ k : OpeningPart, k ∈ openingParts := by
      rintro (j|k)
      · fin_cases j <;> decide
      · cases k <;> decide
    exact all_parts _

end

end Submission.Obl.Piccirillo__openBackwardGridRows
