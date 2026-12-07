import Mathlib

/-!
# Pairing exposed endpoints of two alternating involutions

The product of two involutions acts as a cyclic shift. On a cycle containing a
fixed point of the second involution, the first involution being fixed-point-free
forces the cycle length to be even. The other exposed endpoint is its antipode.
-/

set_option autoImplicit false

namespace Submission.Obl.RankRibbonAlternatingPaths

noncomputable section

variable {D : Type*}

abbrev step (β τ : Equiv.Perm D) : Equiv.Perm D := β * τ

/-- Reflection through the second involution reverses the cyclic shift. -/
theorem sandwich (β τ : Equiv.Perm D)
    (hβ : Function.Involutive β) (hτ : Function.Involutive τ) (k : ℕ) :
    (step β τ ^ k) * τ * (step β τ ^ k) = τ := by
  have hb : β * β = 1 := by ext x; exact hβ x
  have ht : τ * τ = 1 := by ext x; exact hτ x
  have hs : step β τ * τ * step β τ = τ := by
    calc
      _ = β * (τ * τ) * β * τ := by simp only [step, mul_assoc]
      _ = τ := by rw [ht, mul_one, hb, one_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    nth_rw 1 [pow_succ]
    rw [pow_succ']
    calc
      _ = step β τ ^ k * (step β τ * τ * step β τ) * step β τ ^ k := by
        simp only [mul_assoc]
      _ = τ := by rw [hs, ih]

/-- The other reflection has its axis halfway between adjacent positions. -/
theorem sandwich_first (β τ : Equiv.Perm D)
    (hβ : Function.Involutive β) (hτ : Function.Involutive τ) (k : ℕ) :
    (step β τ ^ k) * β * (step β τ ^ (k + 1)) = τ := by
  have hb : β * β = 1 := by ext x; exact hβ x
  have hbt : β * step β τ = τ := by
    dsimp only [step]
    rw [← mul_assoc, hb, one_mul]
  rw [pow_succ']
  calc
    _ = step β τ ^ k * (β * step β τ) * step β τ ^ k := by simp only [mul_assoc]
    _ = τ := by rw [hbt, sandwich β τ hβ hτ]

variable [Finite D]

omit [Finite D] in
/-- A finite permutation returns after its minimal positive period. -/
theorem pow_period (f : Equiv.Perm D) (x : D) :
    (f ^ Function.minimalPeriod f x) x = x := by
  simpa only [← Equiv.Perm.coe_pow] using (Function.iterate_minimalPeriod (f := f) (x := x))

/-- Period is constant along an orbit. -/
theorem period_pow (f : Equiv.Perm D) (x : D) (k : ℕ) :
    Function.minimalPeriod f ((f ^ k) x) = Function.minimalPeriod f x := by
  simpa only [← Equiv.Perm.coe_pow] using
    Function.minimalPeriod_apply_iterate (f.injective.mem_periodicPts x) k

/-- At an exposed endpoint, the alternating orbit has even positive length. -/
theorem even_period (β τ : Equiv.Perm D)
    (hβ : Function.Involutive β) (hτ : Function.Involutive τ)
    (hfree : ∀ x, β x ≠ x) (x : D) (hx : τ x = x) :
    0 < Function.minimalPeriod (step β τ) x / 2 ∧
      Function.minimalPeriod (step β τ) x =
        Function.minimalPeriod (step β τ) x / 2 + Function.minimalPeriod (step β τ) x / 2 := by
  let f := step β τ
  have hp : 0 < Function.minimalPeriod f x :=
    Function.minimalPeriod_pos_of_mem_periodicPts (f.injective.mem_periodicPts x)
  rcases Nat.even_or_odd (Function.minimalPeriod f x) with ⟨k, hk⟩ | ⟨k, hk⟩
  · dsimp only [f] at hp hk
    omega
  · exfalso
    let y := (f ^ (k + 1)) x
    have ha : (f ^ k) (β y) = x := by
      have h := congrArg (fun e : Equiv.Perm D => e x) (sandwich_first β τ hβ hτ k)
      simpa only [Equiv.Perm.mul_apply, hx] using h
    have hb : (f ^ k) y = x := by
      dsimp only [y]
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      change Function.minimalPeriod f x = 2 * k + 1 at hk
      rw [show k + (k + 1) = Function.minimalPeriod f x by omega]
      exact pow_period f x
    exact hfree y ((f ^ k).injective (ha.trans hb.symm))

/-- The other exposed endpoint is halfway around the alternating orbit. -/
def partner (β τ : Equiv.Perm D) (x : D) : D :=
  (step β τ ^ (Function.minimalPeriod (step β τ) x / 2)) x

/-- The antipode is fixed by the second involution. -/
theorem partner_fixed (β τ : Equiv.Perm D)
    (hβ : Function.Involutive β) (hτ : Function.Involutive τ)
    (hfree : ∀ x, β x ≠ x) (x : D) (hx : τ x = x) :
    τ (partner β τ x) = partner β τ x := by
  obtain ⟨hk, hp⟩ := even_period β τ hβ hτ hfree x hx
  let k := Function.minimalPeriod (step β τ) x / 2
  apply (step β τ ^ k).injective
  have ha := congrArg (fun e : Equiv.Perm D => e x) (sandwich β τ hβ hτ k)
  have hb : (step β τ ^ k) (partner β τ x) = x := by
    dsimp only [partner, k]
    rw [← Equiv.Perm.mul_apply, ← pow_add, ← hp]
    exact pow_period (step β τ) x
  have ha' : (step β τ ^ k) (τ (partner β τ x)) = x := by
    simpa only [Equiv.Perm.mul_apply, hx, partner] using ha
  exact ha'.trans hb.symm

/-- Following the exposed-endpoint pairing twice returns to its source. -/
theorem partner_partner (β τ : Equiv.Perm D)
    (hβ : Function.Involutive β) (hτ : Function.Involutive τ)
    (hfree : ∀ x, β x ≠ x) (x : D) (hx : τ x = x) :
    partner β τ (partner β τ x) = x := by
  obtain ⟨hk, hp⟩ := even_period β τ hβ hτ hfree x hx
  dsimp only [partner]
  rw [period_pow, ← Equiv.Perm.mul_apply, ← pow_add, ← hp]
  exact pow_period (step β τ) x

/-- The paired exposed endpoints are distinct. -/
theorem partner_ne (β τ : Equiv.Perm D)
    (hβ : Function.Involutive β) (hτ : Function.Involutive τ)
    (hfree : ∀ x, β x ≠ x) (x : D) (hx : τ x = x) :
    partner β τ x ≠ x := by
  obtain ⟨hk, hp⟩ := even_period β τ hβ hτ hfree x hx
  intro he
  have hr : Function.IsPeriodicPt (step β τ)
      (Function.minimalPeriod (step β τ) x / 2) x := by
    simpa only [partner, Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow] using he
  have hz := hr.eq_zero_of_lt_minimalPeriod (by omega)
  omega

/-- No position strictly between the endpoints is exposed. -/
theorem no_fixed_between (β τ : Equiv.Perm D)
    (hβ : Function.Involutive β) (hτ : Function.Involutive τ)
    (hfree : ∀ x, β x ≠ x) (x : D) (hx : τ x = x)
    (j : ℕ) (hj : 0 < j) (hjk : j < Function.minimalPeriod (step β τ) x / 2) :
    τ ((step β τ ^ j) x) ≠ (step β τ ^ j) x := by
  obtain ⟨hk, hp⟩ := even_period β τ hβ hτ hfree x hx
  intro he
  have hs := congrArg (fun e : Equiv.Perm D => e x) (sandwich β τ hβ hτ j)
  have hr : (step β τ ^ (j + j)) x = x := by
    rw [pow_add, Equiv.Perm.mul_apply]
    simpa only [Equiv.Perm.mul_apply, he, hx] using hs
  have hperiod : Function.IsPeriodicPt (step β τ) (j + j) x := by
    simpa only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow] using hr
  have hz := hperiod.eq_zero_of_lt_minimalPeriod (by omega)
  omega


omit [Finite D] in
/-- Two successive orientation reversals preserve a letter. -/
theorem label_step {A : Type*} (L : D → A × Bool) (β τ : Equiv.Perm D)
    (hβl : ∀ x, L (β x) = ((L x).1, !(L x).2))
    (hτl : ∀ x, τ x ≠ x → L (τ x) = ((L x).1, !(L x).2))
    (x : D) (hx : τ x ≠ x) : L (step β τ x) = L x := by
  change L (β (τ x)) = L x
  rw [hβl, hτl x hx]
  simp

/-- The two exposed endpoints carry opposite signed letters. -/
theorem partner_label {A : Type*} (L : D → A × Bool) (β τ : Equiv.Perm D)
    (hβ : Function.Involutive β) (hτ : Function.Involutive τ)
    (hfree : ∀ x, β x ≠ x)
    (hβl : ∀ x, L (β x) = ((L x).1, !(L x).2))
    (hτl : ∀ x, τ x ≠ x → L (τ x) = ((L x).1, !(L x).2))
    (x : D) (hx : τ x = x) :
    L (partner β τ x) = ((L x).1, !(L x).2) := by
  obtain ⟨hk, hp⟩ := even_period β τ hβ hτ hfree x hx
  have hl : ∀ j, 0 < j → j ≤ Function.minimalPeriod (step β τ) x / 2 →
      L ((step β τ ^ j) x) = ((L x).1, !(L x).2) := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hj hjk
      by_cases hz : j = 0
      · subst j
        simpa only [Nat.zero_add, pow_one, step, Equiv.Perm.mul_apply, hx] using hβl x
      · rw [pow_succ', Equiv.Perm.mul_apply,
          label_step L β τ hβl hτl _
            (no_fixed_between β τ hβ hτ hfree x hx j (by omega) (by omega))]
        exact ih (by omega) (by omega)
  exact hl _ hk le_rfl

omit [Finite D] in
/-- One alternating step stays inside the component generated by the two involutions. -/
theorem connected_step (β τ : Equiv.Perm D) (x : D) :
    Relation.EqvGen (fun x y : D => y = β x ∨ y = τ x) x (step β τ x) := by
  exact Relation.EqvGen.trans x (τ x) _
    (Relation.EqvGen.rel _ _ (Or.inr rfl)) (Relation.EqvGen.rel _ _ (Or.inl rfl))

omit [Finite D] in
/-- Any number of alternating steps stays in the same component. -/
theorem connected_pow (β τ : Equiv.Perm D) (x : D) (k : ℕ) :
    Relation.EqvGen (fun x y : D => y = β x ∨ y = τ x) x ((step β τ ^ k) x) := by
  induction k with
  | zero => exact Relation.EqvGen.refl x
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact Relation.EqvGen.trans _ _ _ ih (connected_step β τ _)

/-- Pair the indexed fixed points of the second involution along alternating paths. -/
theorem exists_endpoint_pairing {A : Type*} (d : ℕ) (L : D → A × Bool)
    (β τ : Equiv.Perm D) (e : Fin d ↪ D)
    (hβ : Function.Involutive β)
    (hβl : ∀ x, L (β x) = ((L x).1, !(L x).2))
    (hτ : Function.Involutive τ)
    (hfixed : ∀ x, τ x = x ↔ ∃ i, e i = x)
    (hτl : ∀ x, τ x ≠ x → L (τ x) = ((L x).1, !(L x).2)) :
    ∃ α : Equiv.Perm (Fin d),
      (∀ i, α (α i) = i) ∧ (∀ i, α i ≠ i) ∧
      (∀ i, L (e (α i)) = ((L (e i)).1, !(L (e i)).2)) ∧
      (∀ i, Relation.EqvGen (fun x y : D => y = β x ∨ y = τ x) (e i) (e (α i))) := by
  classical
  have hfree : ∀ x, β x ≠ x := by
    intro x he
    have hb : (L x).2 = !(L x).2 := by
      simpa [he] using congrArg Prod.snd (hβl x)
    cases (L x).2 <;> simp at hb
  have he (i : Fin d) : τ (e i) = e i := (hfixed (e i)).mpr ⟨i, rfl⟩
  have hex : ∀ i : Fin d, ∃ j : Fin d, e j = partner β τ (e i) := by
    intro i
    exact (hfixed _).mp (partner_fixed β τ hβ hτ hfree (e i) (he i))
  choose a ha using hex
  have hi : Function.Involutive a := by
    intro i
    apply e.injective
    rw [ha, ha, partner_partner β τ hβ hτ hfree _ (he i)]
  let α : Equiv.Perm (Fin d) := hi.toPerm
  have hα (i : Fin d) : e (α i) = partner β τ (e i) := ha i
  refine ⟨α, hi, ?_, ?_, ?_⟩
  · intro i hf
    have hp := partner_ne β τ hβ hτ hfree (e i) (he i)
    exact hp ((hα i).symm.trans (congrArg e hf))
  · intro i
    rw [hα]
    exact partner_label L β τ hβ hτ hfree hβl hτl (e i) (he i)
  · intro i
    rw [hα]
    exact connected_pow β τ (e i) _

end

end Submission.Obl.RankRibbonAlternatingPaths
