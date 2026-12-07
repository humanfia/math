import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.odd_prime_support_finite`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.odd_prime_support_finite`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/odd_prime_support_finite/`
belong to this obligation.
-/

namespace Submission.Obl.odd_prime_support_finite

/-- **B.** If `f` is bonza then `f n ∣ n ^ n` (divisibility in `ℕ`).

Apply Bonza at `(n, n)`: `f n ∣ n ^ n - (f n) ^ (f n)`, and `f n ∣ (f n) ^ (f n)`
as `f n ≥ 1`; subtract. -/
theorem dvd_pow_self_of_bonza {f : ℕ+ → ℕ+} (hf : Bonza f) (n : ℕ+) :
    (f n : ℕ) ∣ (n : ℕ) ^ (n : ℕ) := by
  have h := hf n n
  have h2 : (f n : ℤ) ∣ (f n : ℤ) ^ ((f n) : ℕ) :=
    dvd_pow_self _ (by exact_mod_cast (f n).pos.ne')
  have h3 : (f n : ℤ) ∣ (n : ℤ) ^ (n : ℕ) := by
    have hsum : (f n : ℤ) ∣
        ((n : ℤ) ^ (n : ℕ) - (f n : ℤ) ^ ((f n) : ℕ)) + (f n : ℤ) ^ ((f n) : ℕ) :=
      dvd_add h h2
    simpa using hsum
  have h4 : ((f n : ℕ) : ℤ) ∣ (((n : ℕ) ^ (n : ℕ) : ℕ) : ℤ) := by
    push_cast
    exact h3
  exact Int.natCast_dvd_natCast.mp h4

/-- **B, corollary.** A prime dividing a value of a bonza `f` divides its argument. -/
theorem prime_dvd_of_dvd_of_bonza {f : ℕ+ → ℕ+} (hf : Bonza f) {q : ℕ} (hq : q.Prime)
    {n : ℕ+} (h : q ∣ (f n : ℕ)) : q ∣ (n : ℕ) :=
  hq.dvd_of_dvd_pow (dvd_trans h (dvd_pow_self_of_bonza hf n))

/-- **C.** If a prime `p` divides some value `f a`, then for every `n`,
`p ∣ f n ↔ p ∣ n`. -/
theorem prime_dvd_iff_of_bonza {f : ℕ+ → ℕ+} (hf : Bonza f) {p : ℕ} (hp : p.Prime)
    {a : ℕ+} (ha : p ∣ (f a : ℕ)) (n : ℕ+) :
    p ∣ (f n : ℕ) ↔ p ∣ (n : ℕ) := by
  refine ⟨prime_dvd_of_dvd_of_bonza hf hp, ?_⟩
  intro hpn
  have h := hf a n
  have hpa : (p : ℤ) ∣ (f a : ℤ) := by exact_mod_cast ha
  have hpnZ : (p : ℤ) ∣ (n : ℤ) ^ (a : ℕ) := by
    have hnat : p ∣ (n : ℕ) ^ (a : ℕ) := dvd_pow hpn (a.pos.ne')
    exact_mod_cast hnat
  have hpow : (p : ℤ) ∣ (f n : ℤ) ^ ((f a) : ℕ) := by
    have hsub : (p : ℤ) ∣
        (n : ℤ) ^ (a : ℕ) - ((n : ℤ) ^ (a : ℕ) - (f n : ℤ) ^ ((f a) : ℕ)) :=
      dvd_sub hpnZ (dvd_trans hpa h)
    simpa [sub_sub_cancel] using hsub
  have hpowNat : p ∣ (f n : ℕ) ^ ((f a) : ℕ) := by
    refine Int.natCast_dvd_natCast.mp ?_
    push_cast
    exact hpow
  exact hp.dvd_of_dvd_pow hpowNat

end Submission.Obl.odd_prime_support_finite

theorem Submission.odd_prime_support_finite : ∀ (f : ℕ+ → ℕ+), Bonza f → (∃ B : ℕ, ∀ p : ℕ, p.Prime → (∃ a : ℕ+, p ∣ (f a : ℕ)) → p ≤ B) → ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (∃ a : ℕ+, p ∣ (f a : ℕ)) := by
  intro f hf hbound p hp hp2
  obtain ⟨B, hB⟩ := hbound
  rintro ⟨a, ha⟩
  have hC := Submission.Obl.odd_prime_support_finite.prime_dvd_iff_of_bonza hf hp ha
  -- Dirichlet: a prime `q > B` with `q ≡ 2 (mod p)`.
  have hcop : Nat.Coprime 2 p := by
    rw [Nat.coprime_two_left]
    exact hp.odd_of_ne_two hp2
  obtain ⟨q, hBq, hq, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq B (q := p) (a := 2) hp.ne_zero hcop
  let q' : ℕ+ := ⟨q, hq.pos⟩
  -- `q` is not in the support, so it does not divide `f q'`.
  have hq_not : ¬ q ∣ (f q' : ℕ) := by
    intro h
    have hle : q ≤ B := hB q hq ⟨q', h⟩
    omega
  -- Hence `f q' = 1`.
  have hfq_nat : (f q' : ℕ) = 1 := by
    by_contra hne
    obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd hne
    have hrq : r ∣ (q : ℕ) :=
      Submission.Obl.odd_prime_support_finite.prime_dvd_of_dvd_of_bonza hf hr hrdvd
    have hreq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
    exact hq_not (hreq ▸ hrdvd)
  -- `p ∣ f p`, by C with `n = p`.
  have hpfp : p ∣ (f ⟨p, hp.pos⟩ : ℕ) := (hC ⟨p, hp.pos⟩).mpr (dvd_refl p)
  -- Bonza at `(p, q')` gives `p ∣ q ^ p - 1`.
  have hZ : (p : ℤ) ∣ (q : ℤ) ^ (p : ℕ) - 1 := by
    have hpZ : (p : ℤ) ∣ (f ⟨p, hp.pos⟩ : ℤ) := by exact_mod_cast hpfp
    have hfqZ : (f q' : ℤ) = 1 := by exact_mod_cast hfq_nat
    have hBon := hf ⟨p, hp.pos⟩ q'
    rw [hfqZ, one_pow] at hBon
    exact dvd_trans hpZ hBon
  -- But `q ≡ 2 (mod p)` and Fermat give `q ^ p ≡ 2 (mod p)`, a contradiction.
  have hq_pow_one : q ^ p ≡ 1 [MOD p] := by
    rw [Nat.modEq_iff_dvd]
    push_cast
    have := dvd_neg.mpr hZ
    rwa [neg_sub] at this
  have hfermat : 2 ^ p ≡ 2 [MOD p] := by
    have h := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
    calc 2 ^ p = 2 ^ (p - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hp.pos]
      _ ≡ 1 * 2 [MOD p] := h.mul (Nat.ModEq.refl 2)
      _ = 2 := by norm_num
  have hq_pow_two : q ^ p ≡ 2 [MOD p] :=
    (hqmod.pow p).trans hfermat
  have h12 : (1 : ℕ) ≡ 2 [MOD p] := hq_pow_one.symm.trans hq_pow_two
  have hp1Z : (p : ℤ) ∣ 1 := by
    have := h12.dvd
    simpa using this
  exact hp.not_dvd_one (by exact_mod_cast hp1Z)
