import Submission.Obl.Quartic__randomized_totalization.Tree

set_option autoImplicit false

namespace Submission.Obl.Quartic__randomized_totalization.Tree

variable {ι κ α : Type*}

/-- A tree outputting the coordinate proposed after q earlier queries. -/
def probe : Tree ι α → ℕ → Tree ι (Option ι)
  | .leaf _, _ => .leaf none
  | .node i _ _, 0 => .leaf (some i)
  | .node i l r, q + 1 => .node i (l.probe q) (r.probe q)

@[simp] theorem eval_probe (T : Tree ι α) (x : ι → Bool) (q : ℕ) :
    (T.probe q).eval x = (T.trace x)[q]? := by
  induction T generalizing q with
  | leaf a => simp [probe, eval, trace]
  | node i l r ihl ihr =>
    cases q with
    | zero => simp [probe, eval, trace]
    | succ q => cases hx : x i <;> simp [probe, eval, trace, hx, ihl, ihr]

def queryCount (T : Tree ι α) (x : ι → Bool) (p : ι → Bool) : ℕ := (T.trace x).countP p

theorem queryCount_probe_le (T : Tree ι α) (x : ι → Bool) (p : ι → Bool) (q : ℕ) :
    (T.probe q).queryCount x p ≤ T.queryCount x p := by
  induction T generalizing q with
  | leaf a => simp [probe, queryCount, trace]
  | node i l r ihl ihr =>
    cases q with
    | zero => simp [probe, queryCount, trace]
    | succ q =>
      cases hx : x i
      · simpa [probe, queryCount, trace, hx, List.countP_cons] using
          Nat.add_le_add_right (ihl q) (if p i then 1 else 0)
      · simpa [probe, queryCount, trace, hx, List.countP_cons] using
          Nat.add_le_add_right (ihr q) (if p i then 1 else 0)

/-- Free queries are evaluated using fixed side information. -/
def restrict (select : ι → Option κ) (outside : ι → Bool) : Tree ι α → Tree κ α
  | .leaf a => .leaf a
  | .node i l r => match select i with
    | none => if outside i then restrict select outside r else restrict select outside l
    | some j => .node j (restrict select outside l) (restrict select outside r)

def restrictedInput (select : ι → Option κ) (outside : ι → Bool) (u : κ → Bool) (i : ι) : Bool :=
  match select i with
  | none => outside i
  | some j => u j

@[simp] theorem eval_restrict (select : ι → Option κ) (outside : ι → Bool)
    (T : Tree ι α) (u : κ → Bool) :
    (T.restrict select outside).eval u = T.eval (restrictedInput select outside u) := by
  induction T with
  | leaf a => rfl
  | node i l r ihl ihr =>
    cases hi : select i with
    | none => cases hx : outside i <;> simp [restrict, hi, hx, eval, restrictedInput, ihl, ihr]
    | some j => cases hx : u j <;> simp [restrict, hi, hx, eval, restrictedInput, ihl, ihr]

@[simp] theorem trace_length_restrict (select : ι → Option κ) (outside : ι → Bool)
    (T : Tree ι α) (u : κ → Bool) :
    ((T.restrict select outside).trace u).length =
      T.queryCount (restrictedInput select outside u) (fun i => (select i).isSome) := by
  induction T with
  | leaf a => rfl
  | node i l r ihl ihr =>
    cases hi : select i with
    | none => cases hx : outside i <;> simp [restrict, hi, hx, trace, queryCount,
        restrictedInput, ihl, ihr]
    | some j => cases hx : u j <;> simp [restrict, hi, hx, trace, queryCount,
        restrictedInput, ihl, ihr]

/-- Abort before query L+1; leaves already reached retain their output. -/
def cap (default : α) : Tree ι α → ℕ → Tree ι α
  | .leaf a, _ => .leaf a
  | .node _ _ _, 0 => .leaf default
  | .node i l r, L + 1 => .node i (cap default l L) (cap default r L)

theorem depth_cap (a : α) (T : Tree ι α) (L : ℕ) : (T.cap a L).depth ≤ L := by
  induction T generalizing L with
  | leaf b => simp [cap, depth]
  | node i l r ihl ihr =>
    cases L with
    | zero => simp [cap, depth]
    | succ L => simpa [cap, depth] using Nat.succ_le_succ (max_le (ihl L) (ihr L))

theorem eval_cap_of_length_le (a : α) (T : Tree ι α) (L : ℕ) (x : ι → Bool)
    (h : (T.trace x).length ≤ L) : (T.cap a L).eval x = T.eval x := by
  induction T generalizing L with
  | leaf b => rfl
  | node i l r ihl ihr =>
    cases L with
    | zero => simp [trace] at h
    | succ L =>
      cases hx : x i
      · have hl : (l.trace x).length ≤ L := by simpa [trace, hx] using h
        simpa [cap, eval, hx] using ihl L hl
      · have hr : (r.trace x).length ≤ L := by simpa [trace, hx] using h
        simpa [cap, eval, hx] using ihr L hr

end Submission.Obl.Quartic__randomized_totalization.Tree
