import Submission.Lib.RibbonPermutation.CycleSurgery

/-!
Generic cycle, component and genus-zero permutation bookkeeping.
Adapted from: here:o023
Original proofs written in this workspace by session x0081.
-/


set_option autoImplicit false

namespace Submission.Lib.RibbonPermutation

open Equiv

noncomputable local instance decidableSwap (p : Prop) : Decidable p := Classical.propDecidable p

private def SwapCycleLaw (D : Type*) : Prop :=
  ∀ [DecidableEq D] (σ : Perm D) (a b : D), a ≠ b →
    (Nat.card (CycleClasses (swap a b * σ)) : ℤ) =
      (Nat.card (CycleClasses σ) : ℤ) + if σ.SameCycle a b then 1 else -1

private theorem swapCycleLaw_none {D : Type*} [Fintype D] [DecidableEq D]
    (ih : SwapCycleLaw D) (σ : Perm (Option D)) (b : D) :
    (Nat.card (CycleClasses (swap none (some b) * σ)) : ℤ) =
      (Nat.card (CycleClasses σ) : ℤ) + if σ.SameCycle none (some b) then 1 else -1 := by
  classical
  let σ' : Perm (Option D) := swap none (some b) * σ
  cases he : σ none with
  | none =>
    have hr : σ'.removeNone = σ.removeNone := by
      apply Equiv.optionCongr_injective
      rw [map_equiv_removeNone, map_equiv_removeNone]
      simp [σ', Perm.mul_apply, he, Perm.one_def]
    have hn : σ' none ≠ none := by simp [σ', Perm.mul_apply, he]
    have hc₁ := card_cycles_removeNone_of_eq σ he
    have hc₂ := card_cycles_removeNone_of_ne σ' hn
    have hs : ¬ σ.SameCycle none (some b) := by
      intro h
      exact Option.some_ne_none b (h.eq_of_left he).symm
    simp only [if_neg hs]
    change (Nat.card (CycleClasses σ') : ℤ) = _
    rw [hr] at hc₂
    omega
  | some c =>
    by_cases hcb : c = b
    · subst c
      have hr : σ'.removeNone = σ.removeNone := by
        apply Equiv.optionCongr_injective
        rw [map_equiv_removeNone, map_equiv_removeNone]
        simp [σ', Perm.mul_apply, he, Perm.one_def]
      have hn : σ none ≠ none := by simp [he]
      have hf : σ' none = none := by simp [σ', Perm.mul_apply, he]
      have hc₁ := card_cycles_removeNone_of_ne σ hn
      have hc₂ := card_cycles_removeNone_of_eq σ' hf
      have hs : σ.SameCycle none (some b) := by
        simpa only [he] using
          (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.rfl (f := σ) (x := none)))
      simp only [if_pos hs]
      change (Nat.card (CycleClasses σ') : ℤ) = _
      rw [hr] at hc₂
      omega
    · have hbc : b ≠ c := Ne.symm hcb
      have hn : σ none ≠ none := by simp [he]
      have hn' : σ' none ≠ none := by
        simp [σ', Perm.mul_apply, he, swap_apply_of_ne_of_ne, hcb]
      have hr : σ'.removeNone = swap b c * σ.removeNone := by
        apply Equiv.optionCongr_injective
        rw [map_equiv_removeNone]
        have hmul : (swap b c * σ.removeNone).optionCongr =
            (swap b c).optionCongr * σ.removeNone.optionCongr := by
          ext (_ | x) <;> rfl
        rw [hmul, Equiv.optionCongr_swap]
        rw [map_equiv_removeNone]
        dsimp only [σ']
        rw [Perm.mul_apply, he]
        have hcswap : swap none (some b) (some c) = some c :=
          swap_apply_of_ne_of_ne (by simp) (by simpa using hcb)
        rw [hcswap, ← mul_assoc, mul_swap_eq_swap_mul]
        rw [swap_apply_left, swap_apply_of_ne_of_ne (by simp) (by simpa using hbc)]
        rw [swap_comm (some c) (some b), mul_assoc]
      have hs : σ.SameCycle none (some b) ↔
          Perm.SameCycle σ.removeNone c b := by
        rw [← Perm.sameCycle_apply_left (f := σ) (x := none), he]
        exact (sameCycle_removeNone σ c b).symm
      have hc₁ := card_cycles_removeNone_of_ne σ hn
      have hc₂ := card_cycles_removeNone_of_ne σ' hn'
      have hi := ih σ.removeNone c b hcb
      rw [swap_comm c b, ← hr, hc₁, hc₂, ← hs] at hi
      by_cases hsame : σ.SameCycle none (some b) <;>
        simpa only [σ', hsame, reduceIte] using hi

/-- A transposition splits one cycle or joins two cycles, counted with singleton cycles. -/
theorem card_cycles_swap_mul {D : Type*} [Finite D] [DecidableEq D]
    (σ : Perm D) (a b : D) (hab : a ≠ b) :
    (Nat.card (CycleClasses (swap a b * σ)) : ℤ) =
      (Nat.card (CycleClasses σ) : ℤ) + if σ.SameCycle a b then 1 else -1 := by
  suffices h : SwapCycleLaw D from h σ a b hab
  refine (Finite.induction_empty_option (P := SwapCycleLaw) ?_ ?_ ?_ D : SwapCycleLaw D)
  · intro α β e ih decβ τ a b hab
    let : DecidableEq α := Classical.decEq α
    let σ : Perm α := e.symm.permCongr τ
    have he (x : α) : τ (e x) = e (σ x) := by simp [σ]
    have ht (x : α) : (swap a b * τ) (e x) =
        e ((swap (e.symm a) (e.symm b) * σ) x) := by
      simp only [Perm.mul_apply, e.injective.map_swap, he, e.apply_symm_apply]
    have hcard₁ := card_cycles_congr e σ τ he
    have hcard₂ := card_cycles_congr e (swap (e.symm a) (e.symm b) * σ)
      (swap a b * τ) ht
    have hsame := sameCycle_congr e σ τ he (e.symm a) (e.symm b)
    simp only [e.apply_symm_apply] at hsame
    have hne : e.symm a ≠ e.symm b := e.symm.injective.ne hab
    have hi := ih σ (e.symm a) (e.symm b) hne
    rw [hcard₁, hcard₂, hsame] at hi
    exact hi
  · intro _ σ a
    exact PEmpty.elim a
  · intro α _ ih decOption
    let : DecidableEq α := Classical.decEq α
    have hdec : decOption = @Option.instDecidableEq α (Classical.decEq α) :=
      Subsingleton.elim _ _
    cases hdec
    intro τ a b hab
    cases a with
    | none =>
      cases b with
      | none => exact (hab rfl).elim
      | some b =>
        have hh := swapCycleLaw_none ih τ b
        by_cases hs : τ.SameCycle none (some b) <;> simpa [hs] using hh
    | some a =>
      cases b with
      | none =>
        have hh := swapCycleLaw_none ih τ a
        by_cases hs : τ.SameCycle none (some a) <;>
          simpa [swap_comm (some a) none, Perm.sameCycle_comm (x := some a), hs] using hh
      | some b =>
        have hne : a ≠ b := fun h => hab (congrArg some h)
        have hfix : (swap (some a) (some b) * τ) none = none ↔ τ none = none := by
          change swap (some a) (some b) (τ none) = none ↔ τ none = none
          have hn : swap (some a) (some b) none = none :=
            swap_apply_of_ne_of_ne (by intro h; cases h) (by intro h; cases h)
          simpa only [hn] using
            (show swap (some a) (some b) (τ none) = swap (some a) (some b) none ↔
              τ none = none from (swap (some a) (some b)).injective.eq_iff)
        have hc₁ := card_cycles_removeNone τ
        have hc₂ := card_cycles_removeNone (swap (some a) (some b) * τ)
        simp only [removeNone_swap_some_mul, hfix] at hc₂
        have hi := ih τ.removeNone a b hne
        have hs := sameCycle_removeNone τ a b
        simp only [hs] at hi
        split_ifs at hi ⊢ <;> omega

/-- Swapping successors in one cycle increases the cycle count by one. -/
theorem card_cycles_swap_mul_of_same {D : Type*} [Finite D] [DecidableEq D]
    (σ : Perm D) (a b : D) (hab : a ≠ b) (h : σ.SameCycle a b) :
    Nat.card (CycleClasses (swap a b * σ)) = Nat.card (CycleClasses σ) + 1 := by
  have hc := card_cycles_swap_mul σ a b hab
  rw [if_pos h] at hc
  omega

/-- Swapping successors in distinct cycles joins exactly those two cycles. -/
theorem card_cycles_swap_mul_of_not_same {D : Type*} [Finite D] [DecidableEq D]
    (σ : Perm D) (a b : D) (h : ¬ σ.SameCycle a b) :
    Nat.card (CycleClasses σ) = Nat.card (CycleClasses (swap a b * σ)) + 1 := by
  have hab : a ≠ b := fun he => h (he.sameCycle σ)
  have hc := card_cycles_swap_mul σ a b hab
  rw [if_neg h] at hc
  omega

/-- The same cut/join formula for swapping inputs instead of successors. -/
theorem card_cycles_mul_swap {D : Type*} [Finite D] [DecidableEq D]
    (σ : Perm D) (a b : D) (hab : a ≠ b) :
    (Nat.card (CycleClasses (σ * swap a b)) : ℤ) =
      (Nat.card (CycleClasses σ) : ℤ) + if σ.SameCycle a b then 1 else -1 := by
  have hc := card_cycles_swap_mul σ (σ a) (σ b) (σ.injective.ne hab)
  simpa only [← mul_swap_eq_swap_mul, Perm.sameCycle_apply_left,
    Perm.sameCycle_apply_right] using hc

end Submission.Lib.RibbonPermutation
