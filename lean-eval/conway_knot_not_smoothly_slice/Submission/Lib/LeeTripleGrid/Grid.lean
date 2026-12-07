import Mathlib

namespace Submission.Lib.LeeTripleGrid.Grid

/-- Rows are read from the top down, columns from left to right. The mask
stores the horizontal smoothings in bits zero through two. -/
abbrev Mask := Fin 8
abbrev Point := Fin 4 × Fin 3
abbrev Port := Fin 6
abbrev Shape := Fin 5

def bit (v : Mask) (r : Fin 3) : Bool := v.val.testBit r.val

/-- Left endpoint of the crossing in row r. -/
def generator (side : Bool) (r : Fin 3) : ℕ :=
  (side ^^ decide (r = 1)).toNat

def edge (side : Bool) (v : Mask) (r : Fin 3) (p q : Point) : Prop :=
  let g := generator side r
  (p.1.val = r.val ∧ q.1.val = r.val+1 ∧ p.2 = q.2 ∧
    (bit v r = false ∨ (p.2.val ≠ g ∧ p.2.val ≠ g+1))) ∨
  (bit v r = true ∧ p.2.val = g ∧ q.2.val = g+1 ∧
    p.1 = q.1 ∧ (p.1.val = r.val ∨ p.1.val = r.val+1))

local instance edgeDec (s : Bool) (v : Mask) (r : Fin 3) (p q : Point) :
    Decidable (edge s v r p q) := by unfold edge; infer_instance

def atPort (b : Port) : Point :=
  (if b.val < 3 then 0 else 3, ⟨b.val % 3,Nat.mod_lt _ (by decide)⟩)

def bubblePoint : Point := (1,1)

private def num (p : Point) : Fin 12 := ⟨3*p.1.val + p.2.val, by
  have := p.1.isLt; have := p.2.isLt; omega⟩

private def fromNum (p : Fin 12) : Point :=
  (⟨p.val / 3, by have := p.isLt; omega⟩,⟨p.val % 3,Nat.mod_lt _ (by decide)⟩)

private def portTable (side : Bool) : Mask → Fin 12 → Fin 7 :=
  if side then ![
    ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2],
    ![0, 1, 1, 0, 4, 4, 0, 4, 4, 0, 4, 4],
    ![0, 0, 2, 0, 0, 2, 3, 3, 2, 3, 3, 2],
    ![0, 1, 1, 0, 0, 0, 3, 3, 0, 3, 3, 0],
    ![0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 4, 4],
    ![0, 1, 1, 0, 6, 6, 0, 6, 6, 0, 4, 4],
    ![0, 0, 2, 0, 0, 2, 2, 2, 2, 2, 4, 4],
    ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 4, 4]]
  else ![
    ![0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2],
    ![0, 0, 2, 3, 3, 2, 3, 3, 2, 3, 3, 2],
    ![0, 1, 1, 0, 1, 1, 0, 4, 4, 0, 4, 4],
    ![0, 0, 2, 2, 2, 2, 2, 4, 4, 2, 4, 4],
    ![0, 0, 2, 0, 0, 2, 0, 0, 2, 3, 3, 2],
    ![0, 0, 2, 6, 6, 2, 6, 6, 2, 3, 3, 2],
    ![0, 1, 1, 0, 1, 1, 0, 0, 0, 3, 3, 0],
    ![0, 0, 2, 2, 2, 2, 2, 2, 2, 3, 3, 2]]

private def nextTable (side : Bool) : Mask → Fin 12 → Fin 12 :=
  if side then ![
    ![0, 1, 2, 0, 1, 2, 3, 4, 5, 6, 7, 8],
    ![0, 1, 1, 0, 7, 4, 3, 10, 5, 6, 10, 8],
    ![0, 4, 2, 0, 3, 2, 9, 6, 5, 9, 7, 8],
    ![0, 1, 1, 0, 3, 4, 9, 6, 5, 9, 7, 8],
    ![0, 1, 5, 0, 1, 8, 3, 4, 7, 6, 10, 10],
    ![0, 1, 1, 0, 4, 4, 3, 4, 5, 6, 10, 10],
    ![0, 4, 2, 0, 3, 2, 7, 8, 5, 6, 10, 10],
    ![0, 1, 1, 0, 3, 4, 7, 8, 5, 6, 10, 10]]
  else ![
    ![0, 1, 2, 0, 1, 2, 3, 4, 5, 6, 7, 8],
    ![0, 0, 2, 6, 3, 2, 9, 4, 5, 9, 7, 8],
    ![0, 1, 5, 0, 1, 4, 3, 10, 7, 6, 10, 8],
    ![0, 0, 2, 4, 5, 2, 3, 10, 7, 6, 10, 8],
    ![0, 4, 2, 0, 7, 2, 3, 6, 5, 9, 9, 8],
    ![0, 0, 2, 4, 4, 2, 3, 4, 5, 9, 9, 8],
    ![0, 1, 5, 0, 1, 4, 3, 6, 7, 9, 9, 8],
    ![0, 0, 2, 4, 5, 2, 3, 6, 7, 9, 9, 8]]


/-- Each arc is named by its first boundary endpoint, or by the internal
circle in the mask with first and third horizontal smoothings. -/
def trace (s : Bool) (v : Mask) (p : Point) : Option Port :=
  let t := portTable s v (num p)
  if h : t.val < 6 then some ⟨t.val,h⟩ else none

def representative (t : Option Port) : Point := t.elim bubblePoint atPort

private def next (s : Bool) (v : Mask) (p : Point) : Point :=
  fromNum (nextTable s v (num p))

def shape (s : Bool) : Mask → Shape :=
  if s then ![0, 2, 1, 4, 2, 2, 3, 2] else ![0, 1, 2, 3, 1, 1, 4, 1]

def portClass : Shape → Port → Port := ![
    ![0, 1, 2, 0, 1, 2],
    ![0, 0, 2, 3, 3, 2],
    ![0, 1, 1, 0, 4, 4],
    ![0, 0, 2, 2, 4, 4],
    ![0, 1, 1, 3, 3, 0]]

-- The two finite tables above are certified against the defining smoothing
-- edges. Iterating the listed next step follows the arc to its endpoint.
set_option maxRecDepth 8192 in
private theorem step_checked : ∀ (s : Bool) (v : Mask) (p : Point),
    p = next s v p ∨ ∃ r, edge s v r p (next s v p) ∨ edge s v r (next s v p) p := by
  decide

set_option maxRecDepth 8192 in
private theorem walk_checked : ∀ (s : Bool) (v : Mask) (p : Point),
    (next s v)^[8] p = representative (trace s v p) := by decide

theorem to_representative {α : Type*} (s : Bool) (v : Mask) (f : Point → α)
    (h : ∀ r p q, edge s v r p q → f p = f q) (p : Point) :
    f p = f (representative (trace s v p)) := by
  have step (x : Point) : f x = f (next s v x) := by
    rcases step_checked s v x with he | ⟨r,hr | hr⟩
    · exact congrArg f he
    · exact h _ _ _ hr
    · exact (h _ _ _ hr).symm
  have walk (k : ℕ) : f p = f ((next s v)^[k] p) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (step _)
  exact (walk 8).trans (congrArg f (walk_checked s v p))

set_option maxRecDepth 8192 in
theorem trace_edge : ∀ (s : Bool) (v : Mask) (r : Fin 3) (p q : Point),
    edge s v r p q → trace s v p = trace s v q := by decide

theorem trace_port : ∀ (s : Bool) (v : Mask) (b : Port),
    trace s v (atPort b) = some (portClass (shape s v) b) := by decide

theorem class_idem : ∀ (t : Shape) (b : Port),
    portClass t (portClass t b) = portClass t b := by decide

theorem free_of_trace : ∀ (s : Bool) (v : Mask) (p : Point),
    trace s v p = none → v = 5 := by decide

theorem trace_bubble : ∀ s : Bool, trace s 5 bubblePoint = none := by decide

end Submission.Lib.LeeTripleGrid.Grid
