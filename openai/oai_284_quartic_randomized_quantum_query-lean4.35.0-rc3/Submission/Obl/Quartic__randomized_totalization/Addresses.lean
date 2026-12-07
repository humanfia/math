import Submission.Obl.Quartic__randomized_totalization.Inputs
import Submission.Obl.Quartic__randomized_totalization.Simulation
import Submission.Obl.Quartic__randomized_totalization.CappedTree

set_option autoImplicit false

namespace Submission.Obl.Quartic__randomized_totalization

open Finset

variable {m r b N S : ℕ}

def selectAddress (i : Fin m) : BitIndex m r b N S → Option (Fin r × Fin N)
  | .inr (.inl (k, h, j)) => if k = i then some (h, j) else none
  | _ => none

def isAddress (i : Fin m) : BitIndex m r b N S → Bool
  | .inr (.inl (k, _, _)) => decide (k = i)
  | _ => false

@[simp] theorem isSome_selectAddress (i : Fin m) (q : BitIndex m r b N S) :
    (selectAddress i q).isSome = isAddress i q := by
  rcases q with ⟨k, j⟩ | (⟨k, h, j⟩ | ⟨k, s, v⟩)
  · rfl
  · by_cases hk : k = i <;> simp [selectAddress, isAddress, hk]
  · rfl

/-- The number of queries made in a column's address instances. -/
def addressCount (T : Tree (BitIndex m r b N S) Bool) (x : BitIndex m r b N S → Bool)
    (i : Fin m) : ℕ := T.queryCount x (isAddress i)

theorem sum_addressCount_le (T : Tree (BitIndex m r b N S) Bool)
    (x : BitIndex m r b N S → Bool) : (∑ i, addressCount T x i) ≤ T.depth := by
  have hlist (xs : List (BitIndex m r b N S)) :
      (∑ i : Fin m, xs.countP (isAddress i)) ≤ xs.length := by
    induction xs with
    | nil => simp
    | cons q xs ih =>
      have hq : (∑ i : Fin m, if isAddress i q then 1 else 0) ≤ (1 : ℕ) := by
        rcases q with ⟨k, j⟩ | (⟨k, h, j⟩ | ⟨k, s, v⟩) <;> simp [isAddress]
      simpa only [List.countP_cons, Finset.sum_add_distrib, List.length_cons] using
        Nat.add_le_add ih hq
  exact (hlist (T.trace x)).trans (T.trace_length_le x)

/-- Markov's counting bound for the uniformly chosen heavy column. -/
theorem heavy_bound [Nonempty (Fin m)] (T : Tree (BitIndex m r b N S) Bool)
    (x : BitIndex m r b N S → Bool) {L : ℕ} (hL : 1 ≤ L) :
    (Law.uniform (Fin m)).expect (fun i => indicator (L < addressCount T x i)) ≤
      (T.depth : ℝ) / ((m : ℝ) * L) := by
  classical
  have hm : (0 : ℝ) < m := by
    have hn : 0 < m := by simpa using (Fintype.card_pos (α := Fin m))
    exact_mod_cast hn
  have hl : (0 : ℝ) < L := by exact_mod_cast hL
  have hi (i : Fin m) : (L : ℝ) * indicator (L < addressCount T x i) ≤ addressCount T x i := by
    by_cases h : L < addressCount T x i
    · simp only [indicator, h, if_true, mul_one]
      exact_mod_cast h.le
    · simp [indicator, h]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
  rw [← Finset.mul_sum] at hs
  have hcount : (∑ i : Fin m, (addressCount T x i : ℝ)) ≤ T.depth := by
    exact_mod_cast sum_addressCount_le T x
  rw [Law.expect_uniform, Fintype.card_fin]
  apply (div_le_iff₀ hm).mpr
  have hdiv : (∑ i : Fin m, indicator (L < addressCount T x i)) ≤ (T.depth : ℝ) / L :=
    (le_div_iff₀ hl).mpr (by linarith)
  calc
    _ ≤ (T.depth : ℝ) / L := hdiv
    _ = (T.depth : ℝ) / ((m : ℝ) * L) * m := by field_simp

@[simp] theorem restricted_dummy (Z : Fin m → Fin m)
    (A : Fin m → Fin r → Fin N → Bool) (i : Fin m) (U : Fin r → Fin N → Bool) :
    Tree.restrictedInput (selectAddress (b := b) (S := S) i) (dummy Z A)
      (fun p => U p.1 p.2) = dummy Z (Function.update A i U) := by
  funext q
  rcases q with ⟨k, j⟩ | (⟨k, h, j⟩ | ⟨k, s, v⟩)
  · rfl
  · by_cases hk : k = i <;> simp [Tree.restrictedInput, selectAddress, dummy, hk]
  · rfl

/-- Read the address part of a proposed cell query; other proposals have a fixed default. -/
def proposedAddress (i : Fin m) : Option (BitIndex m r b N S) → (Fin r → Bool)
  | some (.inr (.inr (k, s, _))) => if k = i then s else fun _ => false
  | _ => fun _ => false

def CorrectCell (P : (Fin N → Bool) → Option Bool)
    (A : Fin m → Fin r → Fin N → Bool) (i : Fin m)
    (q : Option (BitIndex m r b N S)) : Prop :=
  ∃ (s : Fin r → Bool) (v : (Fin m × Fin b) ⊕ (Fin r × Fin S)),
    q = some (cell i s v) ∧ ∀ h, P (A i h) = some (s h)

/-- Per-time address bound before averaging over the other columns. -/
theorem capped_address_fixed (hc : CappedProduct) {L : ℕ} (hr : 1 ≤ r)
    (P : (Fin N → Bool) → Option Bool) (μ : Law (Fin N → Bool)) (beta : ℝ)
    (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1)
    (hhard : ∀ T : QueryComplexity.DecisionTree N, T.depth ≤ L →
      (∑ a, if P a = some (T.eval a) then μ.weight a else 0) ≤ beta)
    (T : Tree (BitIndex m r b N S) Bool) (q : ℕ) (Z : Fin m → Fin m)
    (A : Fin m → Fin r → Fin N → Bool) (i : Fin m) :
    (Law.pi (fun _ : Fin r => μ)).expect (fun U => indicator
      (addressCount T (dummy Z (Function.update A i U)) i ≤ L ∧
        CorrectCell P (Function.update A i U) i
          ((T.probe q).eval (dummy Z (Function.update A i U))))) ≤ beta ^ r := by
  classical
  let B := ((T.probe q).restrict (selectAddress i) (dummy Z A)).cap none L
  let C := B.map (proposedAddress i)
  have hC : C.depth ≤ L := by
    rw [Tree.depth_map]
    exact Tree.depth_cap _ _ _
  have hprod := capped_tree hc hr P μ.weight beta μ.nonneg μ.total hb0 hb1 hhard C hC
  change (Law.pi (fun _ : Fin r => μ)).expect
    (fun U => indicator (∀ h, P (U h) = some (C.eval (fun p => U p.1 p.2) h))) ≤ beta ^ r at hprod
  apply le_trans ((Law.pi (fun _ : Fin r => μ)).expect_mono (fun U => ?_)) hprod
  apply indicator_mono
  rintro ⟨hcount, s, v, hq, hs⟩
  have hlen : (((T.probe q).restrict (selectAddress i) (dummy Z A)).trace
      (fun p => U p.1 p.2)).length ≤ L := by
    rw [Tree.trace_length_restrict, restricted_dummy]
    simp only [isSome_selectAddress]
    exact (T.queryCount_probe_le (dummy Z (Function.update A i U)) (isAddress i) q).trans hcount
  have hev : C.eval (fun p => U p.1 p.2) = s := by
    rw [Tree.eval_map]
    rw [Tree.eval_cap_of_length_le _ _ _ _ hlen]
    rw [Tree.eval_restrict, restricted_dummy, hq]
    simp [proposedAddress]
  intro h
  simpa only [hev, Function.update_self] using hs h

/-- The joint nonheavy/proposed-correct-address event is small, without conditioning on nonheavy. -/
theorem capped_address (hc : CappedProduct) {L : ℕ} (hr : 1 ≤ r)
    (P : (Fin N → Bool) → Option Bool) (μ : Law (Fin N → Bool)) (beta : ℝ)
    (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1)
    (hhard : ∀ T : QueryComplexity.DecisionTree N, T.depth ≤ L →
      (∑ a, if P a = some (T.eval a) then μ.weight a else 0) ≤ beta)
    (T : Tree (BitIndex m r b N S) Bool) (q : ℕ) (Z : Fin m → Fin m) (i : Fin m) :
    (Law.pi (fun _ : Fin m => Law.pi (fun _ : Fin r => μ))).expect (fun A => indicator
      (addressCount T (dummy Z A) i ≤ L ∧ CorrectCell P A i ((T.probe q).eval (dummy Z A)))) ≤ beta ^ r := by
  apply Law.expect_pi_le _ i
  intro A
  exact capped_address_fixed hc hr P μ beta hb0 hb1 hhard T q Z A i

end Submission.Obl.Quartic__randomized_totalization
