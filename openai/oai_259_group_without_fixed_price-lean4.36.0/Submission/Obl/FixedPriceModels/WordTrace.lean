import Submission.Obl.FixedPriceModels.Paths
import Submission.Obl.FixedPriceModels.RandomModel
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.List.Fold

/-! # The trajectory of a reduced word in a permutation action -/

namespace Submission.Obl.FixedPriceModels

/-- Apply one signed letter in the sampled right-action convention. -/
def letterStep {ι V : Type*} (p : ι → Equiv.Perm V) (a : ι × Bool) (x : V) : V :=
  cond a.2 ((p a.1)⁻¹ x) (p a.1 x)

/-- Follow the first j letters of a list, in list order. -/
def wordTrajectory {ι V : Type*} (p : ι → Equiv.Perm V)
    (w : List (ι × Bool)) (x : V) (j : ℕ) : V :=
  (w.take j).foldl (fun v a => letterStep p a v) x

@[simp] theorem wordTrajectory_zero {ι V : Type*} (p : ι → Equiv.Perm V)
    (w : List (ι × Bool)) (x : V) : wordTrajectory p w x 0 = x := by
  simp [wordTrajectory]

theorem letterStep_eq {ι V : Type*} (p : ι → Equiv.Perm V)
    (a : ι × Bool) (x : V) :
    letterStep p a x = randomModel p (FreeGroup.mk [a]) x := by
  rcases a with ⟨i, b⟩
  cases b <;> simp [letterStep, randomModel, FreeGroup.lift_mk]

/-- Reversing the word accounts for the order of function composition. -/
theorem foldl_letterStep {ι V : Type*} (p : ι → Equiv.Perm V)
    (w : List (ι × Bool)) (x : V) :
    w.foldl (fun v a => letterStep p a v) x = randomModel p (FreeGroup.mk w.reverse) x := by
  induction w generalizing x with
  | nil => simp [randomModel, FreeGroup.lift_mk]
  | cons a w ih =>
      rw [List.foldl_cons, ih, List.reverse_cons, ← FreeGroup.mul_mk,
        map_mul, Equiv.Perm.mul_apply, ← letterStep_eq]

@[simp] theorem wordTrajectory_endpoint {ι V : Type*} (p : ι → Equiv.Perm V)
    (w : List (ι × Bool)) (x : V) :
    wordTrajectory p w x w.length = randomModel p (FreeGroup.mk w.reverse) x := by
  simp only [wordTrajectory, List.take_length]
  exact foldl_letterStep p w x

theorem wordTrajectory_succ {ι V : Type*} (p : ι → Equiv.Perm V)
    (w : List (ι × Bool)) (x : V) (j : ℕ) (hj : j < w.length) :
    wordTrajectory p w x (j + 1) = letterStep p w[j] (wordTrajectory p w x j) := by
  rw [wordTrajectory, List.take_succ_eq_append_getElem hj, List.foldl_append]
  rfl

/-- Reversal preserves the absence of cancellations. -/
theorem isReduced_reverse {ι : Type*} {w : List (ι × Bool)}
    (hw : FreeGroup.IsReduced w) : FreeGroup.IsReduced w.reverse := by
  apply List.isChain_reverse.mpr
  exact List.IsChain.imp (fun {a b} h hab => (h hab.symm).symm) hw

/-- The initial segment of a reduced word satisfies the finite no-backtracking predicate. -/
theorem noBacktrack_prefix {ι : Type*} {w : List (ι × Bool)}
    (hw : FreeGroup.IsReduced w) (m : ℕ) (hm : m + 1 ≤ w.length) :
    NoBacktrack (fun j : Fin (m + 1) => w.get (Fin.castLE hm j)) := by
  intro j h
  have hj : j.val + 1 < w.length := by have := j.isLt; omega
  have hh := (List.isChain_iff_getElem.mp hw) j.val hj
  exact hh h

/-- A signed step satisfies its positive permutation-entry constraint. -/
theorem letterStep_constraint {ι V : Type*} (p : ι → Equiv.Perm V)
    (a : ι × Bool) (x : V) :
    p a.1 (cond a.2 (letterStep p a x) x) = cond a.2 x (letterStep p a x) := by
  rcases a with ⟨i, b⟩
  cases b <;> simp [letterStep]

/-- The trajectory of a word realizes all the signed edge constraints in every prefix. -/
theorem wordTrajectory_edges {ι V : Type*} (p : ι → Equiv.Perm V)
    (w : List (ι × Bool)) (x : V) (m : ℕ) (hm : m + 1 ≤ w.length) :
    let q := fun j : Fin (m + 1) => w.get (Fin.castLE hm j)
    let z := fun j : Fin (m + 2) => wordTrajectory p w x j
    ∀ j, p (q j).1 (edgeSource q z j) = edgeTarget q z j := by
  intro q z j
  have hj : j.val < w.length := lt_of_lt_of_le j.isLt hm
  have hstep := wordTrajectory_succ p w x j.val hj
  change p (w[j.val]).1
    (cond (w[j.val]).2 (wordTrajectory p w x (j.val + 1)) (wordTrajectory p w x j.val)) =
      cond (w[j.val]).2 (wordTrajectory p w x j.val) (wordTrajectory p w x (j.val + 1))
  rw [hstep]
  exact letterStep_constraint p w[j.val] (wordTrajectory p w x j.val)

end Submission.Obl.FixedPriceModels
