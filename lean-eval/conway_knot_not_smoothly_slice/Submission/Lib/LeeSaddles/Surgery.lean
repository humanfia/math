import Mathlib

namespace Submission.Lib.LeeSaddles

open Equiv Equiv.Perm

private theorem no_sameCycle_of_return {α : Type*} [Finite α] (f : Perm α) (x y : α)
    (n : ℕ) (hn : 0 < n) (hreturn : (f ^ n) x = x)
    (hmiss : ∀ k < n, (f ^ k) x ≠ y) : ¬ f.SameCycle x y := by
  classical
  intro h
  have he := h.exists_nat_pow_eq
  let k := Nat.find he
  have hk : (f ^ k) x = y := Nat.find_spec he
  by_cases hkn : k < n
  · exact hmiss k hkn hk
  · have hshort : (f ^ (k - n)) x = y := by
      rwa [← hreturn, ← mul_apply, ← pow_add, Nat.sub_add_cancel (by omega : n ≤ k)]
    exact Nat.find_min he (show k - n < k by omega) hshort

/-- Cutting two arrows and exchanging their targets joins distinct cycles and
separates points on a single cycle. Fixed points are cycles in this statement. -/
theorem sameCycle_mul_swap {α : Type*} [Finite α] [DecidableEq α] (f : Perm α)
    {x y : α} (hxy : x ≠ y) : (f * swap x y).SameCycle x y ↔ ¬ f.SameCycle x y := by
  classical
  let g := f * swap x y
  have he : ∃ n : ℕ, 0 < n ∧ ((f ^ n) x = x ∨ (f ^ n) x = y) :=
    ⟨orderOf f, orderOf_pos f, Or.inl (by rw [pow_orderOf_eq_one, one_apply])⟩
  let n := Nat.find he
  have hn : 0 < n := (Nat.find_spec he).1
  have hfirst (k : ℕ) (hk : 0 < k) (hlt : k < n) : (f ^ k) x ≠ x ∧ (f ^ k) x ≠ y := by
    have hm := Nat.find_min he hlt
    exact ⟨fun h => hm ⟨hk, Or.inl h⟩, fun h => hm ⟨hk, Or.inr h⟩⟩
  have hpath (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) : (g ^ k) y = (f ^ k) x := by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simp [g, mul_apply]
      · have hm := hfirst (k+1) (by omega) (by omega)
        rw [pow_succ', pow_succ' f, mul_apply, mul_apply, ih (by omega) (by omega)]
        exact congrArg f (swap_apply_of_ne_of_ne hm.1 hm.2)
  rcases (Nat.find_spec he).2 with hx | hy
  · have hf := no_sameCycle_of_return f x y n hn hx (fun k hk => by
      cases k with
      | zero => simpa using hxy
      | succ k => exact (hfirst _ (by omega) hk).2)
    have hg : g.SameCycle y x := ⟨(n : ℤ), by rw [zpow_natCast, hpath n hn le_rfl, hx]⟩
    exact ⟨fun _ => hf, fun _ => hg.symm⟩
  · have hg := no_sameCycle_of_return g y x n hn ((hpath n hn le_rfl).trans hy) (fun k hk => by
      cases k with
      | zero => simpa using hxy.symm
      | succ k => rw [hpath _ (by omega) (by omega)]; exact (hfirst _ (by omega) hk).1)
    have hf : f.SameCycle x y := ⟨(n : ℤ), by rwa [zpow_natCast]⟩
    exact ⟨fun h => (hg h.symm).elim, fun h => (h hf).elim⟩

end Submission.Lib.LeeSaddles
