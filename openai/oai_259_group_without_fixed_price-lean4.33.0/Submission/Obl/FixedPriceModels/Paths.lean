import Submission.Obl.FixedPriceModels.Constraints
import Mathlib.Data.Fin.Tuple.Basic

/-! The first self-intersection of a nonbacktracking permutation path. -/

namespace Submission.Obl.FixedPriceModels

/-- The input and output of a positive permutation entry along a signed path. -/
def edgeSource {ι V : Type*} {m : ℕ} (q : Fin (m + 1) → ι × Bool)
    (z : Fin (m + 2) → V) (j : Fin (m + 1)) : V :=
  cond (q j).2 (z j.succ) (z j.castSucc)

def edgeTarget {ι V : Type*} {m : ℕ} (q : Fin (m + 1) → ι × Bool)
    (z : Fin (m + 2) → V) (j : Fin (m + 1)) : V :=
  cond (q j).2 (z j.castSucc) (z j.succ)

def NoBacktrack {ι : Type*} {m : ℕ} (q : Fin (m + 1) → ι × Bool) : Prop :=
  ∀ j : Fin m, (q j.castSucc).1 = (q j.succ).1 → (q j.castSucc).2 = (q j.succ).2

lemma reversed_edges_adjacent {V : Type*} {m : ℕ} (z : Fin (m + 2) → V)
    (hz : Function.Injective (fun j : Fin (m + 1) => z j.castSucc))
    {a b : Fin (m + 1)} (hab : a ≠ b)
    (h₁ : z a.castSucc = z b.succ) (h₂ : z a.succ = z b.castSucc) :
    (∃ j : Fin m, a = j.castSucc ∧ b = j.succ) ∨
      (∃ j : Fin m, b = j.castSucc ∧ a = j.succ) := by
  rcases lt_or_gt_of_ne hab with hal | hbl
  · have ha : a.val < m := by have := b.isLt; change a.val < b.val at hal; omega
    let j : Fin m := ⟨a.val, ha⟩
    have haj : a = j.castSucc := Fin.ext rfl
    have heq : a.succ = j.succ.castSucc := Fin.ext rfl
    have hbj : b = j.succ := hz (show z b.castSucc = z j.succ.castSucc by rw [← heq]; exact h₂.symm)
    exact Or.inl ⟨j, haj, hbj⟩
  · have hb : b.val < m := by have := a.isLt; change b.val < a.val at hbl; omega
    let j : Fin m := ⟨b.val, hb⟩
    have hbj : b = j.castSucc := Fin.ext rfl
    have heq : b.succ = j.succ.castSucc := Fin.ext rfl
    have haj : a = j.succ := hz (show z a.castSucc = z j.succ.castSucc by rw [← heq]; exact h₁)
    exact Or.inr ⟨j, hbj, haj⟩

/-- Before its first repeated vertex, a reduced path requests a fresh permutation entry. -/
lemma path_inputs_injective {ι V : Type*} {m : ℕ}
    (q : Fin (m + 1) → ι × Bool) (z : Fin (m + 2) → V)
    (hq : NoBacktrack q)
    (hz : Function.Injective (fun j : Fin (m + 1) => z j.castSucc))
    (p : ι → Equiv.Perm V)
    (hp : ∀ j, p (q j).1 (edgeSource q z j) = edgeTarget q z j) :
    Function.Injective (fun j => ((q j).1, edgeSource q z j)) := by
  intro a b h
  have hl : (q a).1 = (q b).1 := congrArg (fun x : ι × V => x.1) h
  have hs : edgeSource q z a = edgeSource q z b := congrArg (fun x : ι × V => x.2) h
  have ht : edgeTarget q z a = edgeTarget q z b := by rw [← hp a, ← hp b, hl, hs]
  by_cases hab : a = b
  · exact hab
  have noReverse (h₁ : z a.castSucc = z b.succ) (h₂ : z a.succ = z b.castSucc)
      (hne : (q a).2 ≠ (q b).2) : False := by
    rcases reversed_edges_adjacent z hz hab h₁ h₂ with ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
    · exact hne (hq j hl)
    · exact hne (hq j hl.symm).symm
  cases ha : (q a).2 <;> cases hb : (q b).2
  · apply hz
    simpa [edgeSource, ha, hb] using hs
  · exfalso
    apply noReverse
    · simpa [edgeSource, ha, hb] using hs
    · simpa [edgeTarget, ha, hb] using ht
    · simp [ha, hb]
  · exfalso
    apply noReverse
    · simpa [edgeTarget, ha, hb] using ht
    · simpa [edgeSource, ha, hb] using hs
    · simp [ha, hb]
  · apply hz
    simpa [edgeTarget, ha, hb] using ht

lemma probability_simple_path_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n m : ℕ} (q : Fin (m + 1) → ι × Bool) (z : Fin (m + 2) → Fin n)
    (hq : NoBacktrack q)
    (hz : Function.Injective (fun j : Fin (m + 1) => z j.castSucc)) (hmn : m + 1 < n) :
    probability (fun p : ι → Equiv.Perm (Fin n) =>
      ∀ j, p (q j).1 (edgeSource q z j) = edgeTarget q z j) ≤
        (1 / ((n - (m + 1) : ℕ) : ℝ)) ^ (m + 1) := by
  classical
  by_cases hex : ∃ p : ι → Equiv.Perm (Fin n),
      ∀ j, p (q j).1 (edgeSource q z j) = edgeTarget q z j
  · obtain ⟨p₀, hp₀⟩ := hex
    exact probability_constraints_le (fun j => (q j).1) (edgeSource q z) (edgeTarget q z)
      (path_inputs_injective q z hq hz p₀ hp₀) hmn
  · have heq : probability (fun p : ι → Equiv.Perm (Fin n) =>
        ∀ j, p (q j).1 (edgeSource q z j) = edgeTarget q z j) = 0 := by
      unfold probability
      apply Finset.expect_eq_zero
      intro p hp
      rw [if_neg (fun h => hex ⟨p, h⟩)]
    rw [heq]
    positivity

/-- Every closed nonempty path has a first repeated vertex. -/
lemma exists_first_repeat {V : Type*} (f : ℕ → V) {L : ℕ} (hL : 0 < L)
    (hclose : f L = f 0) :
    ∃ m : ℕ, m < L ∧
      Function.Injective (fun j : Fin (m + 1) => f j) ∧
      ∃ j : Fin (m + 1), f (m + 1) = f j := by
  classical
  have hex : ∃ t : ℕ, ∃ j : ℕ, j < t ∧ f t = f j := ⟨L, 0, hL, hclose⟩
  obtain ⟨j, hj, htj⟩ := Nat.find_spec hex
  have ht : 0 < Nat.find hex := by omega
  obtain ⟨m, htm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [htm] at hj htj
  have hm : m < L := by
    have := Nat.find_min' hex (show ∃ j, j < L ∧ f L = f j from ⟨0, hL, hclose⟩)
    omega
  refine ⟨m, hm, ?_, ⟨⟨j, hj⟩, htj⟩⟩
  intro a b hab
  apply Fin.ext
  by_contra hn
  rcases lt_or_gt_of_ne hn with hal | hbl
  · exact Nat.find_min hex (show b.val < Nat.find hex by rw [htm]; exact b.isLt) ⟨a, hal, hab.symm⟩
  · exact Nat.find_min hex (show a.val < Nat.find hex by rw [htm]; exact a.isLt) ⟨b, hbl, hab⟩

end Submission.Obl.FixedPriceModels
