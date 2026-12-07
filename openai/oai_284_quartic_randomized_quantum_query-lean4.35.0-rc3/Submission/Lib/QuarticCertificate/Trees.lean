/-
Adapted from: here:o004
-/

import ChallengeDeps
import Mathlib.Data.Fin.Tuple.Basic

set_option autoImplicit false

namespace Submission.Lib.QuarticCertificate

open QueryComplexity

/-- Substitute a global bit or a fixed Boolean value for each input of a tree. -/
def treeSubst {n k : ℕ} (wire : Fin n → Fin k ⊕ Bool) :
    DecisionTree n → DecisionTree k
  | .leaf b => .leaf b
  | .node j t₀ t₁ =>
    match wire j with
    | .inl i => .node i (treeSubst wire t₀) (treeSubst wire t₁)
    | .inr false => treeSubst wire t₀
    | .inr true => treeSubst wire t₁

theorem treeSubst_eval {n k : ℕ} (wire : Fin n → Fin k ⊕ Bool)
    (T : DecisionTree n) (x : Fin k → Bool) :
    (treeSubst wire T).eval x = T.eval (fun j => (wire j).elim x id) := by
  induction T with
  | leaf b => rfl
  | node j t₀ t₁ h₀ h₁ =>
    cases h : wire j with
    | inl i => simp [treeSubst, h, DecisionTree.eval, h₀, h₁]
    | inr b => cases b <;> simp [treeSubst, h, DecisionTree.eval, h₀, h₁]

theorem treeSubst_depth {n k : ℕ} (wire : Fin n → Fin k ⊕ Bool)
    (T : DecisionTree n) : (treeSubst wire T).depth ≤ T.depth := by
  induction T with
  | leaf b => exact le_rfl
  | node j t₀ t₁ h₀ h₁ =>
    cases h : wire j with
    | inl i =>
      simpa [treeSubst, h, DecisionTree.depth] using
        Nat.add_le_add_right (max_le_max h₀ h₁) 1
    | inr b =>
      cases b
      · simpa [treeSubst, h, DecisionTree.depth] using
          h₀.trans ((le_max_left _ _).trans (Nat.le_succ _))
      · simpa [treeSubst, h, DecisionTree.depth] using
          h₁.trans ((le_max_right _ _).trans (Nat.le_succ _))

/-- Read a finite vector of bits before choosing a continuation. -/
def treeRead {n : ℕ} : {k : ℕ} → (Fin k → Fin n) →
    ((Fin k → Bool) → DecisionTree n) → DecisionTree n
  | 0, _, finish => finish Fin.elim0
  | k + 1, qs, finish =>
    .node (qs 0)
      (treeRead (fun j : Fin k => qs j.succ) (fun bs => finish (Fin.cons false bs)))
      (treeRead (fun j : Fin k => qs j.succ) (fun bs => finish (Fin.cons true bs)))

theorem treeRead_eval {n k : ℕ} (qs : Fin k → Fin n)
    (finish : (Fin k → Bool) → DecisionTree n) (x : Fin n → Bool) :
    (treeRead qs finish).eval x = (finish (fun j => x (qs j))).eval x := by
  induction k with
  | zero =>
    exact congrArg (fun bs => (finish bs).eval x) (Subsingleton.elim _ _)
  | succ k ih =>
    simp only [treeRead, DecisionTree.eval, ih]
    split <;> rename_i hx
    · congr 2
      funext j
      refine Fin.cases ?_ (fun b => ?_) j
      · simpa using hx.symm
      · simp
    · congr 2
      funext j
      refine Fin.cases ?_ (fun b => ?_) j
      · simp only [Fin.cons_zero]
        exact Bool.eq_false_iff.mpr hx |>.symm
      · simp

theorem treeRead_depth {n k d : ℕ} (qs : Fin k → Fin n)
    (finish : (Fin k → Bool) → DecisionTree n)
    (hfinish : ∀ bs, (finish bs).depth ≤ d) :
    (treeRead qs finish).depth ≤ k + d := by
  induction k with
  | zero => simpa only [treeRead, Nat.zero_add] using hfinish Fin.elim0
  | succ k ih =>
    simp only [treeRead, DecisionTree.depth]
    have h₀ := ih (fun j : Fin k => qs j.succ)
      (fun bs => finish (Fin.cons false bs)) (fun bs => hfinish _)
    have h₁ := ih (fun j : Fin k => qs j.succ)
      (fun bs => finish (Fin.cons true bs)) (fun bs => hfinish _)
    omega

end Submission.Lib.QuarticCertificate
