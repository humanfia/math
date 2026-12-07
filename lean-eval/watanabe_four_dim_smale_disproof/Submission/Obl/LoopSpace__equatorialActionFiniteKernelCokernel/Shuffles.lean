module

public import Mathlib

/-! # Staircase chains for two and three pointed triangles

Each axis of a simplex in the product is specified by the first vertex with
label 1 and the first vertex with label 2. A missing axis denotes the basepoint.
-/

namespace Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel

namespace Shuffle

abbrev Row := Option (ℕ × ℕ)
abbrev Table := List Row
abbrev Terms (α : Type) := List (Bool × α)

def signed {A : Type} [AddCommGroup A] (neg : Bool) (a : A) := if neg then -a else a

def eval {A α : Type} [AddCommGroup A] (c : Terms α) (f : α → A) : A :=
  (c.map fun s ↦ signed s.1 (f s.2)).sum

theorem eval_hom {A B α : Type} [AddCommGroup A] [AddCommGroup B] (g : A →+ B)
    (c : Terms α) (f : α → A) : g (eval c f) = eval c (fun x ↦ g (f x)) := by
  induction c with
  | nil => exact g.map_zero
  | cons h t ih =>
    rcases h with ⟨b,x⟩
    cases b <;> simp_all [eval, signed]

def subst {α β : Type} (c : Terms α) (g : α → Terms β) : Terms β :=
  c.flatMap fun t ↦ (g t.2).map fun s ↦ (t.1 ^^ s.1,s.2)

theorem eval_subst {α β A : Type} [AddCommGroup A] (c : Terms α) (g : α → Terms β) (f : β → A) :
    eval (subst c g) f = eval c (fun x ↦ eval (g x) f) := by
  induction c with
  | nil => rfl
  | cons h t ih =>
    rcases h with ⟨b,x⟩
    change eval (_ ++ _) f = signed b _ + _
    simp only [eval, List.map_append, List.sum_append, List.map_map]
    congr 1
    · induction g x with
      | nil => cases b <;> simp [signed]
      | cons a l il =>
        rcases a with ⟨d,y⟩
        cases b <;> cases d <;> simp_all [signed, eval, neg_add_rev, add_comm]

/-- The face or interval that omits a label belongs to the collapsed boundary. -/
def canon (n a b : ℕ) : Row :=
  if 0 < a ∧ a < b ∧ b ≤ n then some (a,b) else none

def faceRow (n i : ℕ) : Row → Row
  | none => none
  | some (a,b) => canon n (if i < a then a-1 else a) (if i < b then b-1 else b)

def blockRow (j : ℕ) : Row → Row
  | none => none
  | some (a,b) => canon 2 (a-j) (b-j)

private def invCount : List ℕ → ℕ
  | [] => 0
  | a :: l => l.countP (· < a) + invCount l

private def paths (k : ℕ) : Terms Table :=
  ((List.range (2*k)).permutations').filterMap fun p ↦
    let v := (List.range k).map fun i ↦ (p.getD (2*i) 0 + 1, p.getD (2*i+1) 0 + 1)
    if v.all (fun ab ↦ ab.1 < ab.2) then some (invCount p % 2 == 1, v.map some) else none

/-- Expand the product of the differences between the given triangles and their
constant triangles. -/
def corners : Table → Terms Table
  | [] => [(false,[])]
  | a::t => subst [(false,a),(true,none)] fun b ↦ (corners t).map fun (s,v) ↦ (s,b::v)

def chains (k : ℕ) := subst (paths k) corners

def faces (n : ℕ) (v : Table) : Terms Table :=
  (List.range (n+2)).map fun i ↦ (i%2 == 1, v.map (faceRow n i))

def pos {α : Type} (c : Terms α) := c.filterMap fun (s,x) ↦ if s then none else some x
def neg {α : Type} (c : Terms α) := c.filterMap fun (s,x) ↦ if s then some x else none

private theorem eval_eq {α A : Type} [AddCommGroup A] (c : Terms α) (f : α → A) :
    eval c f = ((pos c).map f).sum - ((neg c).map f).sum := by
  induction c with
  | nil => simp [eval, pos, neg]
  | cons h t ih =>
    rcases h with ⟨b,x⟩
    cases b <;> simp [eval, pos, neg, signed] at * <;> rw [ih] <;> abel

private def tableKey (v : Table) := v.foldl (fun m r ↦ 64*m + match r with
  | none => 0
  | some (a,b) => 1+8*a+b) 0

private def radix : ℕ → List Table → List Table
  | 0, l => l
  | _+1, [] => []
  | n+1, x::xs =>
    let l := x::xs
    let p := fun v ↦ (tableKey v).testBit n
    radix n (l.filter p) ++ radix n (l.filter fun v ↦ !p v)

private theorem radix_perm (n : ℕ) (l : List Table) : (radix n l).Perm l := by
  induction n generalizing l with
  | zero => exact .refl _
  | succ n ih =>
    cases l with
    | nil => exact .refl _
    | cons x xs =>
      exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

def balanced (c : Terms Table) : Bool :=
  radix 18 (pos c) == radix 18 (neg c)

theorem eval_zero_of_balanced {A : Type} [AddCommGroup A] {c : Terms Table}
    (hc : balanced c = true) (f : Table → A) : eval c f = 0 := by
  unfold balanced at hc
  have heq := beq_iff_eq.mp hc
  have hp := (radix_perm 18 (pos c)).symm.trans
    (heq.symm ▸ radix_perm 18 (neg c))
  rw [eval_eq, (hp.map f).sum_eq, sub_self]

def axis (k i : ℕ) : Table :=
  (List.range k).map fun l ↦ if l = i then some (1,2) else none

def window (v : Table) (j : ℕ) := v.map (blockRow (2*j))

def active (v : Table) := v.findIdx Option.isSome

def windowsValid (k : ℕ) :=
  (chains k).all fun t ↦ (List.range k).all fun j ↦
    let w := window t.2 j
    w == axis k (active w)

def complete (k : ℕ) (v : Table) :=
  (List.range k).all fun j ↦ active (window v j) < k

def weight (k : ℕ) := eval (chains k) (fun v ↦ if complete k v then (1 : ℤ) else 0)

def tails (k : ℕ) : Terms Table := (chains k).map fun (s,v) ↦ (s,v.tail)

set_option maxRecDepth 100000 in
theorem square_data : windowsValid 2 = true ∧ weight 2 = 2 ∧ balanced (tails 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cube_data : windowsValid 3 = true ∧ weight 3 = 6 ∧ balanced (tails 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem square_boundary : balanced (subst (chains 2) (faces 3)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem cube_boundary : balanced (subst (chains 3) (faces 5)) = true := by decide +kernel

end Shuffle
end Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel
