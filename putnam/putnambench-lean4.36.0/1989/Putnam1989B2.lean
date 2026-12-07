import Mathlib

open Nat

namespace Putnam1989B2

variable {S : Type} [Semigroup S]

def spow (a : S) (n : ℕ) : S :=
  (a * ·)^[n] a

@[simp]
lemma spow_zero (a : S) : spow a 0 = a :=
  rfl

lemma spow_succ (a : S) (n : ℕ) : spow a (n + 1) = a * spow a n := by
  simpa [spow] using Function.iterate_succ_apply' (a * ·) n a

lemma iterate_spow (a : S) (m n : ℕ) : (a * ·)^[m] (spow a n) = spow a (m + n) := by
  simpa [spow] using (Function.iterate_add_apply (a * ·) m n a).symm

lemma spow_mul (a : S) (m n : ℕ) : spow a m * spow a n = spow a (m + n + 1) := by
  induction m with
  | zero =>
      simpa [Nat.zero_add] using (spow_succ a n).symm
  | succ m ih =>
      calc
        spow a (m + 1) * spow a n = (a * spow a m) * spow a n := by
          rw [spow_succ]
        _ = a * (spow a m * spow a n) := by
          rw [mul_assoc]
        _ = a * spow a (m + n + 1) := by
          rw [ih]
        _ = spow a ((m + n + 1) + 1) := by
          exact (spow_succ a (m + n + 1)).symm
        _ = spow a ((m + 1) + n + 1) := by
          congr 1
          omega

lemma exists_period_of_repeated_spow [IsCancelMul S] {a : S} {i j : ℕ}
    (hij : i < j) (hpow : spow a i = spow a j) :
    ∃ k : ℕ, spow a (k + 1) = a := by
  let f : S → S := fun x => a * x
  let k := j - i - 1
  refine ⟨k, ?_⟩
  have hj : j = i + (k + 1) := by
    omega
  have hiter : f^[i] a = f^[i] (spow a (k + 1)) := by
    simpa [spow, f, hj, Function.iterate_add_apply] using hpow
  have hf_inj : Function.Injective f := by
    intro x y hxy
    exact mul_left_cancel hxy
  exact (hf_inj.iterate i) hiter.symm

lemma idempotent_of_period (a : S) {k : ℕ} (hper : spow a (k + 1) = a) :
    spow a k * spow a k = spow a k := by
  have hiter := congrArg ((a * ·)^[k]) hper
  have hcycle : spow a (k + (k + 1)) = spow a k := by
    rw [iterate_spow] at hiter; exact hiter
  calc
    spow a k * spow a k = spow a (k + k + 1) := spow_mul a k k
    _ = spow a (k + (k + 1)) := by
      rfl
    _ = spow a k := hcycle

lemma exists_period_of_finite_powers [IsCancelMul S] (a : S)
    (hfin : {spow a n | n : ℕ}.Finite) :
    ∃ k : ℕ, spow a (k + 1) = a := by
  classical
  let P : Set S := {spow a n | n : ℕ}
  haveI : Finite P := hfin.to_subtype
  let q : ℕ → P := fun n => ⟨spow a n, by exact ⟨n, rfl⟩⟩
  obtain ⟨i, j, hne, hq⟩ := Finite.exists_ne_map_eq_of_infinite q
  have hpow : spow a i = spow a j := congrArg Subtype.val hq
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · exact exists_period_of_repeated_spow hij hpow
  · exact exists_period_of_repeated_spow hji hpow.symm

lemma exists_idempotent_of_finite_powers [Nonempty S] [IsCancelMul S]
    (hfin : ∀ a : S, {spow a n | n : ℕ}.Finite) :
    ∃ e : S, e * e = e := by
  obtain ⟨a⟩ := ‹Nonempty S›
  obtain ⟨k, hper⟩ := exists_period_of_finite_powers a (hfin a)
  exact ⟨spow a k, idempotent_of_period a hper⟩

lemma identity_of_idempotent [IsCancelMul S] {e : S} (he : e * e = e) :
    ∀ x : S, e * x = x ∧ x * e = x := by
  intro x
  constructor
  · apply mul_left_cancel (a := e)
    rw [← mul_assoc, he]
  · exact mul_right_cancel (by
      rw [mul_assoc, he])

lemma inverse_of_finite_powers [IsCancelMul S] {e x : S}
    (hfin : ∀ a : S, {spow a n | n : ℕ}.Finite)
    (hid : ∀ z : S, e * z = z ∧ z * e = z) :
    ∃ y : S, x * y = e ∧ y * x = e := by
  obtain ⟨k, hper⟩ := exists_period_of_finite_powers x (hfin x)
  have hpow_e : spow x k = e := by
    apply mul_left_cancel (a := x)
    calc
      x * spow x k = spow x (k + 1) := (spow_succ x k).symm
      _ = x := hper
      _ = x * e := (hid x).2.symm
  cases k with
  | zero =>
      have hx : x = e := by
        simpa [spow_zero] using hpow_e
      exact ⟨e, (hid x).2.trans hx, (hid x).1.trans hx⟩
  | succ k =>
      refine ⟨spow x k, ?_, ?_⟩
      · simpa [spow_succ] using hpow_e
      · simpa [spow_zero, Nat.zero_add] using (spow_mul x k 0).trans hpow_e

end Putnam1989B2

-- Note: This formalization uses "Type" rather than "Type*" as the underlying structure for a semigroup.
abbrev putnam_1989_b2_solution : Prop := True
-- True
/--
Let $S$ be a non-empty set with an associative operation that is left and right cancellative ($xy=xz$ implies $y=z$, and $yx=zx$ implies $y=z$). Assume that for every $a$ in $S$ the set $\{a^n:\,n=1, 2, 3, \ldots\}$ is finite. Must $S$ be a group?
-/
theorem putnam_1989_b2 :
    (∀ (S : Type) [Nonempty S] [Semigroup S] [IsCancelMul S]
      (h_fin : ∀ a : S, {(a * ·)^[n] a | n : ℕ}.Finite),
      ∃ e : S, ∀ x, e * x = x ∧ x * e = x ∧ ∃ y, x * y = e ∧ y * x = e) ↔
    putnam_1989_b2_solution :=
by
  constructor
  · intro _
    trivial
  · intro _ S _ _ _ h_fin
    have hfin : ∀ a : S, {Putnam1989B2.spow a n | n : ℕ}.Finite := by
      intro a
      simpa [Putnam1989B2.spow] using h_fin a
    obtain ⟨e, he⟩ := Putnam1989B2.exists_idempotent_of_finite_powers hfin
    have hid := Putnam1989B2.identity_of_idempotent he
    refine ⟨e, ?_⟩
    intro x
    exact ⟨(hid x).1, (hid x).2, Putnam1989B2.inverse_of_finite_powers hfin hid⟩
