import Submission.Lib.LeeTripleGrid.Grid
import Submission.Lib.LeeMovieRank

namespace Submission.Lib.LeeTripleGrid

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open scoped Classical

/-- Three distinguished consecutive columns and an arbitrary exterior braid word. -/
structure Strip where
  n : ℕ
  left : ℕ
  fits : left+2 < n
  w : List ℤ

namespace Strip
variable (b : Strip)

def letter (s : Bool) (r : Fin 3) : ℤ := ((b.left + Grid.generator s r + 1 : ℕ) : ℤ)
def diagram (s : Bool) : Diagram :=
  ⟨b.n, b.letter s 0 :: b.letter s 1 :: b.letter s 2 :: b.w⟩

abbrev Row := Fin (b.w.length+3)
abbrev ERow := Fin (b.w.length+1)
abbrev Col := Fin b.n
abbrev Pt := b.Row × b.Col
abbrev EPt := b.ERow × b.Col
abbrev Tail := Fin b.w.length
abbrev ExtRes := b.Tail → Bool

def column (k : Fin 3) : b.Col :=
  ⟨b.left+k.val, by have := b.fits; have := k.isLt; omega⟩

theorem col_inj : Function.Injective b.column := fun _ _ h =>
  Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

def localRow (r : Fin 3) : b.Row := ⟨r.val,by have := r.isLt; omega⟩
def tailRow (r : b.Tail) : b.Row := ⟨r.val+3,by have := r.isLt; omega⟩

theorem rows {P : b.Row → Prop} (hl : ∀ r, P (b.localRow r)) (ht : ∀ r, P (b.tailRow r)) :
    ∀ j, P j := by
  intro j
  by_cases h : j.val < 3
  · exact hl ⟨j.val,h⟩
  · let r : b.Tail := ⟨j.val-3, by have := j.isLt; omega⟩
    exact (show b.tailRow r = j from Fin.ext (by dsimp [tailRow,r]; omega)) ▸ ht r

def gridLevel (l : Fin 4) : b.Row := ⟨l.val % (b.w.length+3), Nat.mod_lt _ (by omega)⟩
def frameLevel (e : b.ERow) : b.Row := ⟨(e.val+3) % (b.w.length+3), Nat.mod_lt _ (by omega)⟩
def gridNode (p : Grid.Point) : b.Pt := (b.gridLevel p.1,b.column p.2)
def frameNode (p : b.EPt) : b.Pt := (b.frameLevel p.1,p.2)
def top : b.ERow := Fin.last b.w.length
def bottom : b.ERow := 0
def portNode (p : Grid.Port) : b.EPt :=
  (if p.val < 3 then b.top else b.bottom, b.column (Grid.atPort p).2)

theorem grid_port (p : Grid.Port) :
    b.gridNode (Grid.atPort p) = b.frameNode (b.portNode p) := by
  refine Prod.ext ?_ rfl
  apply Fin.ext
  change (if p.val < 3 then (0 : Fin 4) else 3).val % _ = ((if p.val < 3 then b.top else b.bottom).val+3) % _
  split <;> simp [top,bottom]

theorem grid_before (r : Fin 3) : b.gridLevel r.castSucc = b.localRow r := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt (by have := r.isLt; change r.val < _; omega)

theorem frame_before (r : b.Tail) : b.frameLevel r.castSucc = b.tailRow r := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt (by have := r.isLt; change r.val+3 < _; omega)

def bits (s : Bool) (v : Grid.Mask) (t : b.ExtRes) : Resolution (b.diagram s) :=
  fun j => if h : j.val < 3 then Grid.bit v ⟨j.val,h⟩ else
    t ⟨j.val-3,by have := j.isLt; change j.val < b.w.length+3 at this; omega⟩

theorem bits_local (s : Bool) (v : Grid.Mask) (t : b.ExtRes) (r : Fin 3) :
    b.bits s v t (b.localRow r) = Grid.bit v r := by simp [bits,localRow,r.isLt]

theorem bits_tail (s : Bool) (v : Grid.Mask) (t : b.ExtRes) (r : b.Tail) :
    b.bits s v t (b.tailRow r) = t r := by simp [bits,tailRow]

theorem get_local (s : Bool) (r : Fin 3) :
    (b.diagram s).word[(b.localRow r).val] = b.letter s r := by fin_cases r <;> rfl

theorem get_tail (s : Bool) (r : b.Tail) : (b.diagram s).word[(b.tailRow r).val] = b.w[r] := by
  change (_ :: _ :: _ :: b.w)[r.val+3] = b.w[r]
  simp

theorem orient_local (s : Bool) (r : Fin 3) : oriented (b.diagram s) (b.localRow r) = false := by
  change decide ((b.diagram s).word[(b.localRow r).val] < 0) = false
  rw [get_local]
  simp [letter]; omega

/-- Compatibility of a family of node values with a single resolved crossing. -/
def Compatible {n : ℕ} {A : Type} (g : ℤ) (vert : Prop) (u v : Fin n → A) : Prop :=
  (∀ k, (vert ∨ ¬ (k.val+1 = g.natAbs ∨ k.val = g.natAbs)) → u k = v k) ∧
  (¬vert → ∀ i k : Fin n, i.val+1 = g.natAbs → k.val = g.natAbs → u i = u k ∧ v i = v k)

def next {d : Diagram} (j : Crossing d) : Crossing d :=
  ⟨nextLevel j,Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

theorem next_local (s : Bool) (r : Fin 3) : next (d := b.diagram s) (b.localRow r) = b.gridLevel r.succ := rfl

theorem next_tail (s : Bool) (r : b.Tail) : next (d := b.diagram s) (b.tailRow r) = b.frameLevel r.succ := by
  apply Fin.ext
  change (r.val+3+1) % _ = (r.val+1+3) % _
  congr 1

theorem respects_iff {d : Diagram} {A : Type} (u : Resolution d) (f : Node d → A) :
    (∀ p q, joined u p q → f p = f q) ↔
    ∀ j : Crossing d, Compatible d.word[j] (u j = oriented d j)
      (fun k => f (j,k)) (fun k => f (next j,k)) := by
  constructor
  · intro h j
    exact ⟨fun k hk => h _ _ ⟨j,Or.inl ⟨rfl,rfl,rfl,hk⟩⟩,
      fun hn i k hi hk => ⟨h _ _ ⟨j,Or.inr ⟨hn,hi,hk,Or.inl ⟨rfl,rfl⟩⟩⟩,
        h _ _ ⟨j,Or.inr ⟨hn,hi,hk,Or.inr ⟨rfl,rfl⟩⟩⟩⟩⟩
  · rintro h ⟨p,i⟩ ⟨q,k⟩ ⟨j,hj⟩
    rcases hj with ⟨h₁,h₂,h₃,h₄⟩ | ⟨hn,hi,hk,hl⟩
    · change i = k at h₃
      subst k
      exact (show p = j from h₁) ▸ (show q = next j from Fin.ext h₂) ▸ (h j).1 i h₄
    · obtain ⟨hu,hv⟩ := (h j).2 hn i k hi hk
      rcases hl with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact (show p = j from h₁) ▸ (show q = j from h₂) ▸ hu
      · exact (show p = next j from Fin.ext h₁) ▸ (show q = next j from Fin.ext h₂) ▸ hv

/-- Conditions on the columns incident to the small strip and on the
unaffected strands going straight through it. -/
theorem local_compatible_iff {A : Type} (s : Bool) (v : Grid.Mask) (r : Fin 3)
    (f : b.Pt → A) :
    Compatible (b.letter s r) (Grid.bit v r = false)
      (fun k => f (b.gridLevel r.castSucc,k)) (fun k => f (b.gridLevel r.succ,k)) ↔
    (∀ p q, Grid.edge s v r p q → f (b.gridNode p) = f (b.gridNode q)) ∧
    (∀ k, (∀ l, k ≠ b.column l) →
      f (b.gridLevel r.castSucc,k) = f (b.gridLevel r.succ,k)) := by
  let g := Grid.generator s r
  have hg : g ≤ 1 := by simp [g,Grid.generator]; cases s ^^ decide (r = 1) <;> decide
  have ga : (b.letter s r).natAbs = b.left+g+1 := rfl
  have outside (k : b.Col) (hf : ∀ l, k ≠ b.column l) :
      ¬(k.val+1 = (b.letter s r).natAbs ∨ k.val = (b.letter s r).natAbs) := by
    rw [ga]
    rintro (ha | ha)
    · exact hf ⟨g,by omega⟩ (Fin.ext (by change _ = b.left+g; omega))
    · exact hf ⟨g+1,by omega⟩ (Fin.ext (by change _ = b.left+(g+1); omega))
  constructor
  · intro h
    refine ⟨?_, fun k hk => h.1 _ (Or.inr (outside k hk))⟩
    rintro ⟨l,i⟩ ⟨m,k⟩ (⟨hl,hm,hik,hv⟩ | ⟨hv,hi,hk,hl,hm⟩)
    · change l.val = r.val at hl
      change m.val = r.val+1 at hm
      change i = k at hik
      rw [show l = r.castSucc from Fin.ext hl,show m = r.succ from Fin.ext hm,hik]
      apply h.1
      rcases hv with hv | ⟨h₁,h₂⟩
      · exact Or.inl hv
      · right
        change i.val ≠ g at h₁
        change i.val ≠ g+1 at h₂
        change ¬(b.left+k.val+1 = _ ∨ b.left+k.val = _)
        rw [ga]
        rw [hik] at h₁ h₂
        omega
    · change l = m at hl
      change i.val = g at hi
      change k.val = g+1 at hk
      have hh := h.2 (by simp [hv]) (b.column i) (b.column k)
        (by change b.left+i.val+1 = _; rw [ga,hi]) (by change b.left+k.val = _; rw [ga,hk]; omega)
      rcases hm with hm | hm
      · rw [← hl,show l = r.castSucc from Fin.ext hm]; exact hh.1
      · rw [← hl,show l = r.succ from Fin.ext hm]; exact hh.2
  · rintro ⟨h,hf⟩
    constructor
    · intro k hk
      by_cases he : ∃ l, k = b.column l
      · obtain ⟨l,rfl⟩ := he
        apply h (r.castSucc,l) (r.succ,l) (Or.inl ⟨rfl,rfl,rfl,?_⟩)
        rcases hk with hbit | ho
        · exact Or.inl hbit
        · right
          change ¬(b.left+l.val+1 = _ ∨ b.left+l.val = _) at ho
          rw [ga] at ho
          change l.val ≠ g ∧ l.val ≠ g+1
          omega
      · exact hf _ (not_exists.mp he)
    · intro hv i k hi hk
      rw [ga] at hi hk
      let l : Fin 3 := ⟨g,by omega⟩
      let m : Fin 3 := ⟨g+1,by omega⟩
      rw [show i = b.column l from Fin.ext (by change _ = b.left+g; omega),
        show k = b.column m from Fin.ext (by change _ = b.left+(g+1); omega)]
      have ht := Bool.eq_true_of_not_eq_false hv
      exact ⟨h (r.castSucc,l) (r.castSucc,m) (Or.inr ⟨ht,rfl,rfl,rfl,Or.inl rfl⟩),
        h (r.succ,l) (r.succ,m) (Or.inr ⟨ht,rfl,rfl,rfl,Or.inr rfl⟩)⟩

end Strip
end Submission.Lib.LeeTripleGrid
