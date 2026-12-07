import Submission.Obl.RankRibbonAlternatingPaths.Basic

set_option autoImplicit false

namespace Submission.Obl.RankRibbonSmoothingEuler

open Submission.Obl.RankRibbonAlternatingPaths

/-- A component starting at a tau-fixed point is one alternating cycle. -/
theorem sameCycle_of_connected {D : Type*} (β τ : Equiv.Perm D)
    (hβ : Function.Involutive β) (hτ : Function.Involutive τ)
    (a b : D) (ha : τ a = a)
    (hab : Relation.EqvGen (fun x y : D => y = β x ∨ y = τ x) a b) :
    (step β τ).SameCycle a b := by
  let A := step β τ
  have hs : A * τ * A = τ := by
    simpa only [pow_one] using sandwich β τ hβ hτ 1
  have hc : τ * A * τ⁻¹ = A⁻¹ := by
    calc
      τ * A * τ⁻¹ = A⁻¹ * (A * τ * A) * τ⁻¹ := by group
      _ = A⁻¹ := by rw [hs]; group
  have ht {x y : D} (h : A.SameCycle x y) : A.SameCycle (τ x) (τ y) := by
    have h' := h.conj (g := τ)
    rw [hc] at h'
    exact h'.of_inv
  have closed {y : D} (h : A.SameCycle a y) : A.SameCycle a (τ y) := by
    simpa only [ha] using ht h
  have tau_iff (y : D) : A.SameCycle a y ↔ A.SameCycle a (τ y) := by
    refine ⟨closed, fun h => ?_⟩
    have h' := closed h
    rw [hτ y] at h'
    exact h'
  have beta_iff (y : D) : A.SameCycle a y ↔ A.SameCycle a (β y) := by
    have he : β y = A (τ y) := by
      change β y = β (τ (τ y))
      rw [hτ y]
    rw [he, Equiv.Perm.sameCycle_apply_right]
    exact tau_iff y
  have preserves {x y : D}
      (h : Relation.EqvGen (fun x y : D => y = β x ∨ y = τ x) x y) :
      A.SameCycle a x ↔ A.SameCycle a y := by
    induction h with
    | rel x y h =>
      rcases h with rfl | rfl
      · exact beta_iff x
      · exact tau_iff x
    | refl => rfl
    | symm x y h ih => exact ih.symm
    | trans x y z h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (preserves hab).mp Equiv.Perm.SameCycle.rfl

/-- A distinct exposed endpoint in an alternating component is its antipode. -/
theorem eq_partner_of_connected {D : Type*} [Finite D] (β τ : Equiv.Perm D)
    (hβ : Function.Involutive β) (hτ : Function.Involutive τ)
    (hfree : ∀ x, β x ≠ x) (a b : D) (ha : τ a = a) (hb : τ b = b)
    (hne : b ≠ a)
    (hab : Relation.EqvGen (fun x y : D => y = β x ∨ y = τ x) a b) :
    b = partner β τ a := by
  let A := step β τ
  let m := Function.minimalPeriod A a / 2
  obtain ⟨hm, hperiod⟩ := even_period β τ hβ hτ hfree a ha
  change 0 < m at hm
  change Function.minimalPeriod A a = m + m at hperiod
  obtain ⟨n, hn⟩ := (sameCycle_of_connected β τ hβ hτ a b ha hab).exists_nat_pow_eq
  let r := n % Function.minimalPeriod A a
  have hr : r < m + m := by
    dsimp only [r]
    rw [← hperiod]
    exact Nat.mod_lt _ (by omega)
  have he : (A ^ r) a = b := by
    have h := Function.iterate_mod_minimalPeriod_eq (f := (A : D → D)) (x := a) (n := n)
    change (A ^ r) a = (A ^ n) a at h
    exact h.trans hn
  have hrpos : 0 < r := by
    by_contra h
    have hz : r = 0 := by omega
    exact hne (by simpa only [hz, pow_zero, Equiv.Perm.one_apply] using he.symm)
  have hmle : m ≤ r := by
    by_contra h
    have hlt : r < Function.minimalPeriod (step β τ) a / 2 := by
      change r < m
      omega
    have hnf := no_fixed_between β τ hβ hτ hfree a ha r hrpos hlt
    change τ ((A ^ r) a) ≠ (A ^ r) a at hnf
    exact hnf (by rw [he]; exact hb)
  have hrle : r ≤ m := by
    by_contra h
    have hpf := partner_fixed β τ hβ hτ hfree a ha
    have hpp : Function.minimalPeriod A (partner β τ a) = Function.minimalPeriod A a :=
      period_pow A a m
    have hnf := no_fixed_between β τ hβ hτ hfree (partner β τ a) hpf
      (r - m) (by omega) (by rw [hpp]; change r - m < m; omega)
    have hshift : (A ^ (r - m)) (partner β τ a) = b := by
      change (A ^ (r - m)) ((A ^ m) a) = b
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hmle]
      exact he
    change τ ((A ^ (r - m)) (partner β τ a)) ≠ _ at hnf
    rw [hshift] at hnf
    exact hnf hb
  have hrm : r = m := by omega
  change b = (A ^ m) a
  rw [← hrm]
  exact he.symm

/-- The supplied endpoint pairing is the exact alternating first-return map. -/
theorem track_first_return (D d : ℕ) (β τ : Equiv.Perm (Fin D))
    (e : Fin d ↪ Fin D) (α : Equiv.Perm (Fin d))
    (hβ : Function.Involutive β) (hfree : ∀ x, β x ≠ x)
    (hτ : Function.Involutive τ)
    (hfixed : ∀ x : Fin D, τ x = x ↔ ∃ i : Fin d, e i = x)
    (hαfree : ∀ i, α i ≠ i)
    (hpath : ∀ i : Fin d, Relation.EqvGen
      (fun x y : Fin D => y = β x ∨ y = τ x) (e i) (e (α i))) :
    ∀ i : Fin d, ∃ m : ℕ, 0 < m ∧ ((β * τ) ^ m) (e i) = e (α i) ∧
      ∀ t : ℕ, 0 < t → t < m → ¬ ∃ j : Fin d, e j = ((β * τ) ^ t) (e i) := by
  intro i
  have he (j : Fin d) : τ (e j) = e j := (hfixed _).mpr ⟨j, rfl⟩
  have hp : e (α i) = partner β τ (e i) :=
    eq_partner_of_connected β τ hβ hτ hfree (e i) (e (α i)) (he i) (he (α i))
      (fun h => hαfree i (e.injective h)) (hpath i)
  refine ⟨Function.minimalPeriod (step β τ) (e i) / 2,
    (even_period β τ hβ hτ hfree (e i) (he i)).1, hp.symm, ?_⟩
  intro t ht htm ⟨j, hj⟩
  exact no_fixed_between β τ hβ hτ hfree (e i) (he i) t ht htm
    ((congrArg τ hj).symm.trans ((he j).trans hj))

end Submission.Obl.RankRibbonSmoothingEuler
