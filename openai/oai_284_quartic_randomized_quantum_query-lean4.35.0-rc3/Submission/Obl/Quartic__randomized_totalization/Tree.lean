import Mathlib
import ChallengeDeps

set_option autoImplicit false

namespace Submission.Obl.Quartic__randomized_totalization

open QueryComplexity

/-- A binary query tree with an arbitrary finite output alphabet. -/
inductive Tree (ι α : Type*) where
  | leaf : α → Tree ι α
  | node : ι → Tree ι α → Tree ι α → Tree ι α

namespace Tree

variable {ι α β : Type*}

def eval : Tree ι α → (ι → Bool) → α
  | .leaf a, _ => a
  | .node i f t, x => if x i then t.eval x else f.eval x

def depth : Tree ι α → ℕ
  | .leaf _ => 0
  | .node _ f t => max f.depth t.depth + 1

def trace : Tree ι α → (ι → Bool) → List ι
  | .leaf _, _ => []
  | .node i f t, x => i :: (if x i then t.trace x else f.trace x)

theorem trace_length_le (T : Tree ι α) (x : ι → Bool) : (T.trace x).length ≤ T.depth := by
  induction T with
  | leaf a => simp [trace, depth]
  | node i f t ihf iht =>
    cases h : x i <;> simp only [trace, h, Bool.false_eq_true, if_false, if_true,
      List.length_cons, depth]
    · exact Nat.succ_le_succ (ihf.trans (Nat.le_max_left _ _))
    · exact Nat.succ_le_succ (iht.trans (Nat.le_max_right _ _))

/-- Agreement on the queried coordinates forces the same execution. -/
theorem eval_eq_of_agree (T : Tree ι α) (x y : ι → Bool)
    (h : ∀ i ∈ T.trace x, x i = y i) : T.eval x = T.eval y := by
  induction T with
  | leaf a => rfl
  | node i f t ihf iht =>
    have hi : x i = y i := h i (by simp [trace])
    cases hx : x i <;> have hy := hi.symm.trans hx <;>
      simp only [eval, hx, hy, Bool.false_eq_true, if_false, if_true]
    · apply ihf
      intro j hj
      exact h j (by simp [trace, hx, hj])
    · apply iht
      intro j hj
      exact h j (by simp [trace, hx, hj])

/-- The first queried differing coordinate lies on both executions. -/
theorem mem_trace_transfer (T : Tree ι α) (x y : ι → Bool) (j : ι)
    (hj : j ∈ T.trace x) (h : ∀ i ∈ T.trace x, i ≠ j → x i = y i) :
    j ∈ T.trace y := by
  induction T with
  | leaf a => simp [trace] at hj
  | node i f t ihf iht =>
    by_cases hij : i = j
    · subst i; simp [trace]
    have hi : x i = y i := h i (by simp [trace]) hij
    cases hx : x i <;> have hy := hi.symm.trans hx
    · have hjf : j ∈ f.trace x := by simpa [trace, hx, Ne.symm hij] using hj
      have := ihf hjf (fun k hk hkj => h k (by simp [trace, hx, hk]) hkj)
      simpa [trace, hy, Ne.symm hij] using this
    · have hjt : j ∈ t.trace x := by simpa [trace, hx, Ne.symm hij] using hj
      have := iht hjt (fun k hk hkj => h k (by simp [trace, hx, hk]) hkj)
      simpa [trace, hy, Ne.symm hij] using this

/-- Pairwise charging for searching for a single hidden exceptional bit. -/
theorem mem_trace_or (T : Tree ι α) (x y : ι → Bool) (j k : ι)
    (hj : j ∈ T.trace x) (h : ∀ i, i ≠ j → i ≠ k → x i = y i) :
    k ∈ T.trace x ∨ j ∈ T.trace y := by
  classical
  by_cases hk : k ∈ T.trace x
  · exact Or.inl hk
  · right
    exact T.mem_trace_transfer x y j hj fun i hi hij => h i hij (by
      intro hik; subst i; exact hk hi)

def map (f : α → β) : Tree ι α → Tree ι β
  | .leaf a => .leaf (f a)
  | .node i l r => .node i (map f l) (map f r)

@[simp] theorem eval_map (f : α → β) (T : Tree ι α) (x : ι → Bool) :
    (T.map f).eval x = f (T.eval x) := by
  induction T with
  | leaf a => rfl
  | node i l r ihl ihr => cases h : x i <;> simp [map, eval, h, ihl, ihr]

@[simp] theorem depth_map (f : α → β) (T : Tree ι α) : (T.map f).depth = T.depth := by
  induction T <;> simp_all [map, depth]

/-- Convert the trusted Boolean-output decision trees without changing their behavior. -/
def ofDecisionTree {n : ℕ} : DecisionTree n → Tree (Fin n) Bool
  | .leaf b => .leaf b
  | .node i l r => .node i (ofDecisionTree l) (ofDecisionTree r)

@[simp] theorem eval_ofDecisionTree {n : ℕ} (T : DecisionTree n) (x : Fin n → Bool) :
    (ofDecisionTree T).eval x = T.eval x := by
  induction T <;> simp_all [ofDecisionTree, eval, DecisionTree.eval]

@[simp] theorem depth_ofDecisionTree {n : ℕ} (T : DecisionTree n) :
    (ofDecisionTree T).depth = T.depth := by
  induction T <;> simp_all [ofDecisionTree, depth, DecisionTree.depth]

/-- Change the names of input coordinates. -/
def reindex {κ : Type*} (f : ι → κ) : Tree ι α → Tree κ α
  | .leaf a => .leaf a
  | .node i l r => .node (f i) (reindex f l) (reindex f r)

@[simp] theorem eval_reindex {κ : Type*} (f : ι → κ) (T : Tree ι α) (x : κ → Bool) :
    (T.reindex f).eval x = T.eval (x ∘ f) := by
  induction T <;> simp_all [reindex, eval]

@[simp] theorem depth_reindex {κ : Type*} (f : ι → κ) (T : Tree ι α) :
    (T.reindex f).depth = T.depth := by
  induction T <;> simp_all [reindex, depth]

end Tree

end Submission.Obl.Quartic__randomized_totalization

namespace Submission.Obl.Quartic__randomized_totalization.Tree

variable {ι α : Type*}

/-- The subtree reached by a list of answers. Extra answers at a leaf are ignored. -/
def follow : Tree ι α → List Bool → Tree ι α
  | T, [] => T
  | .leaf a, _ :: _ => .leaf a
  | .node _ l r, b :: bs => follow (if b then r else l) bs

@[simp] theorem follow_nil (T : Tree ι α) : T.follow [] = T := rfl

@[simp] theorem follow_leaf (a : α) (bs : List Bool) : (Tree.leaf a : Tree ι α).follow bs = .leaf a := by
  cases bs <;> rfl

theorem follow_append (T : Tree ι α) (bs cs : List Bool) :
    T.follow (bs ++ cs) = (T.follow bs).follow cs := by
  induction bs generalizing T with
  | nil => rfl
  | cons b bs ih =>
    cases T with
    | leaf a => simp
    | node i l r => simpa only [List.cons_append, follow] using ih (if b then r else l)

def next (T : Tree ι α) (bs : List Bool) : Option ι :=
  match T.follow bs with
  | .leaf _ => none
  | .node i _ _ => some i

def output (T : Tree ι α) (default : α) (bs : List Bool) : α :=
  match T.follow bs with
  | .leaf a => a
  | .node _ _ _ => default

def step (T : Tree ι α) (x : ι → Bool) (bs : List Bool) : List Bool :=
  match T.next bs with
  | none => bs
  | some i => bs ++ [x i]

def advance (T : Tree ι α) (x : ι → Bool) : ℕ → Tree ι α
  | 0 => T
  | q + 1 => match advance T x q with
    | .leaf a => .leaf a
    | .node i l r => if x i then r else l

@[simp] theorem eval_advance (T : Tree ι α) (x : ι → Bool) (q : ℕ) :
    (T.advance x q).eval x = T.eval x := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [advance]
    cases h : T.advance x q with
    | leaf a => simpa [h, eval] using ih
    | node i l r => cases hx : x i <;> simpa [h, eval, hx] using ih

theorem depth_advance (T : Tree ι α) (x : ι → Bool) (q : ℕ) :
    (T.advance x q).depth ≤ T.depth - q := by
  induction q with
  | zero => simp [advance]
  | succ q ih =>
    rw [advance]
    cases h : T.advance x q with
    | leaf a => simp [depth]
    | node i l r =>
      have hn : max l.depth r.depth + 1 ≤ T.depth - q := by simpa [h, depth] using ih
      cases hx : x i <;> simp only [hx, Bool.false_eq_true, if_false, if_true]
      · have := Nat.le_max_left l.depth r.depth; omega
      · have := Nat.le_max_right l.depth r.depth; omega

theorem follow_iterate_step (T : Tree ι α) (x : ι → Bool) (q : ℕ) :
    T.follow ((T.step x)^[q] []) = T.advance x q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Function.iterate_succ_apply', step, next]
    rw [ih]
    cases h : T.advance x q with
    | leaf a => simpa [h, advance] using ih
    | node i l r =>
      rw [follow_append, ih, h]
      simp only [follow, advance, h, follow_nil]

theorem next_iterate_eq_none (T : Tree ι α) (x : ι → Bool) {q : ℕ} (hq : T.depth ≤ q) :
    T.next ((T.step x)^[q] []) = none := by
  have hd := T.depth_advance x q
  rw [Nat.sub_eq_zero_of_le hq] at hd
  rw [next, follow_iterate_step]
  cases h : T.advance x q with
  | leaf a => rfl
  | node i l r => simp [h, depth] at hd

theorem output_iterate (T : Tree ι α) (x : ι → Bool) (a : α) {q : ℕ} (hq : T.depth ≤ q) :
    T.output a ((T.step x)^[q] []) = T.eval x := by
  have hn := T.next_iterate_eq_none x hq
  have he := T.eval_advance x q
  rw [output, follow_iterate_step]
  cases h : T.advance x q with
  | leaf b => simpa [h, eval] using he
  | node i l r => simp [next, follow_iterate_step, h] at hn

end Submission.Obl.Quartic__randomized_totalization.Tree
