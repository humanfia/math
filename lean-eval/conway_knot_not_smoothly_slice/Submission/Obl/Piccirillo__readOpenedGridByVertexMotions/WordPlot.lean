import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Graphs
import Submission.Lib.ClosedBraidTrace

namespace Submission.Obl.Piccirillo__readOpenedGridByVertexMotions

open LeanEval.KnotTheory Set Function
open Submission.Lib.BraidLee Submission.Lib.ClosedBraidTrace
open Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid
open scoped unitInterval

noncomputable section

def clip (s : ℝ) := max 0 (min 1 s)

@[simp] theorem clip_of_mem {s : ℝ} (hs : s ∈ Icc 0 1) : clip s = s := by
  simp [clip,min_eq_right hs.2,max_eq_right hs.1]

theorem clip_mem (s : ℝ) : clip s ∈ Icc 0 1 := ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

theorem pl_clip : PL clip := (PL.const 0).max ((PL.const 1).min PL.id)

def rowPoint (p : ℕ) : Plane := (p,0)

def letterPlot (g : ℤ) (p : ℕ) (s : ℝ) : Plane :=
  ((slab g (clip s) p).re, (slab g (clip s) p).im)

theorem letter_formula (g p s) : letterPlot g p s =
    (blend p (endPos [g] p) (if p = overSlot g then clip (2*clip s-1/2) else clip s),
      if p = overSlot g then min 1 (4*min (clip s) (1-clip s)) else 0) := rfl

@[simp] theorem letter_zero (g : ℤ) (p : ℕ) : letterPlot g p 0 = rowPoint p := by
  by_cases h : p = overSlot g <;> norm_num [letter_formula,rowPoint,clip,h,blend]

@[simp] theorem letter_one (g : ℤ) (p : ℕ) : letterPlot g p 1 = rowPoint (endPos [g] p) := by
  by_cases h : p = overSlot g <;> norm_num [letter_formula,rowPoint,clip,h,blend]

theorem pl_letter (g : ℤ) (p : ℕ) : PL (fun s => (letterPlot g p s).1) ∧
    PL (fun s => (letterPlot g p s).2) := by
  let a (s : ℝ) := if p = overSlot g then clip (2*clip s-1/2) else clip s
  have pa : PL a := by
    unfold a
    split
    · exact pl_clip.comp ((pl_clip.scale 2).sub (PL.const (1/2)))
    · exact pl_clip
  have px := (((PL.const 1).sub pa).scale (p:ℝ)).add (pa.scale ((endPos [g] p):ℝ))
  constructor
  · change PL (fun s => blend (p:ℝ) (endPos [g] p:ℝ) (a s))
    convert px using 1
    funext s
    dsimp only [blend]
    ring
  · change PL (fun s => if p = overSlot g then min 1 (4 * min (clip s) (1-clip s)) else 0)
    split
    · exact (PL.const 1).min ((pl_clip.min ((PL.const 1).sub pl_clip)).scale 4)
    · exact PL.const _

theorem letter_height (g : ℤ) (p : ℕ) (s : ℝ) : (letterPlot g p s).2 ∈ Icc 0 1 := by
  change (if p = overSlot g then min 1 (4*min (clip s) (1-clip s)) else 0) ∈ _
  split
  · exact ⟨le_min zero_le_one (mul_nonneg (by norm_num)
      (le_min (clip_mem _).1 (sub_nonneg.mpr (clip_mem _).2))), min_le_left ..⟩
  · simp

theorem letter_x_bounds (g : ℤ) (p : ℕ) (s lo hi : ℝ)
    (hp : (p:ℝ) ∈ Icc lo hi) (hq : (endPos [g] p : ℝ) ∈ Icc lo hi) :
    (letterPlot g p s).1 ∈ Icc lo hi := by
  let a := if p = overSlot g then clip (2*clip s-1/2) else clip s
  have ha : a ∈ Icc 0 1 := by dsimp only [a]; split <;> apply clip_mem
  change blend _ _ a ∈ _
  exact ⟨by simpa using blend_mono hp.1 hq.1 ha, by simpa using blend_mono hp.2 hq.2 ha⟩

theorem plane_at_piece {g p l} (hl : l ∈ pieces g p) (k : ℕ) (u : I) :
    atPage (letterPlot g p (l.depth u)) ((k : ℝ) + l.depth u) = slabPoint g k p l u := by
  have lo := u.2.1
  have hi := u.2.2
  have depthmem : l.depth u ∈ Icc 0 1 := by cases l <;> simp [SlabPiece.depth] <;> constructor <;> linarith
  rw [letter_formula, clip_of_mem depthmem]
  by_cases h : p = overSlot g
  · simp [pieces,h] at hl
    have ha : clip (2*l.depth u-1/2) = l.across u ∧
        min 1 (4*min (l.depth u) (1-l.depth u)) = l.liftY u := by
      rcases hl with rfl|rfl|rfl
      · change max 0 (min 1 (2*((u:ℝ)/4)-1/2)) = 0 ∧ min 1 (4*min ((u:ℝ)/4) (1-(u:ℝ)/4)) = u
          -- The rising edge remains over its original slot.
        constructor
        · apply max_eq_left; exact (min_le_right ..).trans (by linarith)
        · rw [min_eq_left (by linarith : (u:ℝ)/4 ≤ 1-(u:ℝ)/4),min_eq_right (by linarith)]; ring
      · simp only [SlabPiece.depth,SlabPiece.across,SlabPiece.liftY]
        have e : 2*(1/4+(u:ℝ)/2)-1/2 = u := by ring
        rw [e,clip_of_mem u.2,min_eq_left (show (1:ℝ) ≤ 4*min (1/4+(u:ℝ)/2) (1-(1/4+(u:ℝ)/2)) by
          rcases le_total (1/4+(u:ℝ)/2) (1-(1/4+(u:ℝ)/2)) with k|k <;>
            first | rw [min_eq_left k]; linarith | rw [min_eq_right k]; linarith)]
        exact ⟨rfl,rfl⟩
      · simp only [SlabPiece.depth,SlabPiece.across,SlabPiece.liftY,clip]
        rw [min_eq_left (by linarith : (1:ℝ) ≤ 2*(3/4+(u:ℝ)/4)-1/2),
          min_eq_right (by linarith : 1-(3/4+(u:ℝ)/4) ≤ 3/4+(u:ℝ)/4),
          min_eq_right (by linarith : 4*(1-(3/4+(u:ℝ)/4)) ≤ 1)]
        constructor <;> norm_num <;> ring
    simp only [ite_eq_left h,ha.1,ha.2,atPage,xyz,blend,slabPoint]
    congr 1 <;> ring
  · obtain rfl : l = .ground := by simpa [pieces,h] using hl
    simp only [ite_eq_right h,atPage,xyz,blend,slabPoint,SlabPiece.depth,SlabPiece.across,SlabPiece.liftY]
    congr 1 <;> ring

theorem exists_piece (g : ℤ) (p : ℕ) (s : ℝ) (hs : s ∈ Ico 0 1) :
    ∃ l ∈ pieces g p, ∃ u : I, (u:ℝ) < 1 ∧ l.depth u = s := by
  by_cases hp : p = overSlot g
  · by_cases hlo : s < 1/4
    · exact ⟨.rise,by simp [pieces,hp],⟨4*s, by constructor <;> linarith [hs.1]⟩,
        by change 4*s<1; linarith,by change 4*s/4=s; ring⟩
    by_cases hhi : s < 3/4
    · exact ⟨.bridge,by simp [pieces,hp],⟨2*(s-1/4),by constructor <;> linarith⟩,
        by change 2*(s-1/4)<1; linarith,by change 1/4 + 2*(s-1/4)/2=s; ring⟩
    · exact ⟨.fall,by simp [pieces,hp],⟨4*(s-3/4),by constructor <;> linarith [hs.2]⟩,
        by change 4*(s-3/4)<1; linarith [hs.2],by change 3/4 + 4*(s-3/4)/4=s; ring⟩
  · exact ⟨.ground,by simp [pieces,hp],⟨s,hs.1,hs.2.le⟩,hs.2,rfl⟩

theorem letter_inj (g : ℤ) {s : ℝ} (hs : s ∈ Ico 0 1) : Injective fun p => letterPlot g p s := by
  intro p q he
  obtain ⟨l,hl,u,hu,hdu⟩ := exists_piece g p s hs
  obtain ⟨m,hm,v,hv,hdv⟩ := exists_piece g q s hs
  apply (slabPoint_injective (k := 0) hl hm ⟨u.2.1,hu⟩ ⟨v.2.1,hv⟩ ?_).1
  rw [← plane_at_piece hl, ← plane_at_piece hm,hdu,hdv]
  exact congrArg (fun q => atPage q _) he

/-- A strand of the reading in depth coordinates, continued constantly on
both sides of its word. -/
def walk : List ℤ → ℕ → ℝ → Plane
  | [], p, _ => rowPoint p
  | g::w, p, s => if s < 1 then letterPlot g p s else walk w (endPos [g] p) (s-1)

theorem walk_nonpos (w) (p : ℕ) {s : ℝ} (hs : s ≤ 0) : walk w p s = rowPoint p := by
  cases w with
  | nil => rfl
  | cons g w =>
    rw [walk,ite_eq_left (by linarith : s < 1)]
    have e : clip s = clip 0 := by simp [clip,min_eq_right (hs.trans zero_le_one),hs]
    exact (congrArg (fun v => ((slab g v p).re,(slab g v p).im)) e).trans (letter_zero g p)

theorem walk_past (w) (p : ℕ) {s : ℝ} (hs : (w.length : ℝ) ≤ s) :
    walk w p s = rowPoint (endPos w p) := by
  induction w generalizing p s with
  | nil => rfl
  | cons g w ih =>
    simp only [List.length_cons, Nat.cast_add,Nat.cast_one] at hs
    rw [walk,ite_eq_right (by have := Nat.cast_nonneg (α := ℝ) w.length; linarith : ¬s < 1),
      ih _ (by linarith)]
    rfl

@[simp] theorem walk_zero (w) (p : ℕ) : walk w p 0 = rowPoint p := walk_nonpos w p le_rfl
@[simp] theorem walk_end (w) (p : ℕ) : walk w p w.length = rowPoint (endPos w p) := walk_past w p le_rfl

theorem walk_pl (w) (p : ℕ) : PL (fun s => (walk w p s).1) ∧ PL (fun s => (walk w p s).2) := by
  induction w generalizing p with
  | nil => exact ⟨PL.const _,PL.const _⟩
  | cons g w ih =>
    have h {h : Plane → ℝ} (a : PL (fun s => h (letterPlot g p s)))
        (b : PL (fun s => h (walk w (endPos [g] p) s))) :
        PL fun s => h (walk (g::w) p s) := by
      have shift : PL (fun s => h (walk w (endPos [g] p) (s-1))) :=
        b.comp (PL.id.sub (PL.const _))
      simpa only [walk,apply_ite h] using a.glue shift 1 (by simp)
    exact ⟨h (pl_letter g p).1 (ih _).1,h (pl_letter g p).2 (ih _).2⟩

theorem walk_inj (w) (s : ℝ) : Injective fun p => walk w p s := by
  have hr : Injective rowPoint := fun _ _ h => Nat.cast_injective (R := ℝ) (congrArg Prod.fst h)
  by_cases hs : s ≤ 0
  · simpa only [walk_nonpos _ _ hs] using hr
  induction w generalizing s with
  | nil => exact hr
  | cons g w ih =>
    by_cases h : s < 1
    · simpa only [walk,ite_eq_left h] using letter_inj g ⟨(le_of_not_ge hs),h⟩
    · simp only [walk,ite_eq_right h]
      by_cases h' : s-1 ≤ 0
      · simp only [walk_nonpos _ _ h']; exact fun i j eq => endPos_injective [g] (hr eq)
      · exact (ih _ h').comp (endPos_injective [g])

theorem walk_height (w) (p : ℕ) (s : ℝ) : (walk w p s).2 ∈ Icc 0 1 := by
  induction w generalizing p s with
  | nil => simp [walk,rowPoint]
  | cons g w ih => rw [walk]; split <;> first | exact letter_height .. | apply ih

theorem walk_append_left (u v) (p : ℕ) {s : ℝ} (hs : s ≤ u.length) :
    walk (u++v) p s = walk u p s := by
  induction u generalizing p s with
  | nil => exact walk_nonpos v p (by simpa using hs)
  | cons g u ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hs
    simp only [List.cons_append,walk]
    split
    · rfl
    · apply ih; linarith

theorem walk_append_right (u v) (p : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    walk (u++v) p (u.length + s) = walk v (endPos u p) s := by
  induction u generalizing p with
  | nil => simp [endPos]
  | cons g u ih =>
    simp only [List.cons_append,walk,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [ite_eq_right (by have := Nat.cast_nonneg (α := ℝ) u.length; linarith :
      ¬(u.length:ℝ)+1+s<1),show (u.length:ℝ)+1+s-1 = u.length+s by ring,ih]
    rfl

theorem walk_segment (u v w) (p : ℕ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) v.length) :
    walk (u ++ v ++ w) p (u.length+s) = walk v (endPos u p) s := by
  rw [List.append_assoc,walk_append_right _ _ _ hs.1,walk_append_left _ _ _ hs.2]

open Submission.Lib.RibbonPresentation

def slot {n} (i : Fin n) : ℝ := (i.val:ℝ)+1

def wordFront (d : Diagram) : Plot (Fin d.strands) := fun i => walk d.word (i.val+1)

end
end Submission.Obl.Piccirillo__readOpenedGridByVertexMotions
