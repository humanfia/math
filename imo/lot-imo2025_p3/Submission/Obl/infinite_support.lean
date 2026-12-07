import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.infinite_support`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.infinite_support`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/infinite_support/`
belong to this obligation.
-/

namespace Submission.Obl.infinite_support

variable {f : ℕ+ → ℕ+}

/-- From Bonza at `(n, n)`: `f n` divides `n ^ n`. -/
theorem bonza_dvd_pow (hf : Bonza f) (n : ℕ+) : (f n : ℤ) ∣ (n : ℤ) ^ (n : ℕ) := by
  have h1 : (f n : ℤ) ∣ (n : ℤ) ^ (n : ℕ) - (f n : ℤ) ^ ((f n) : ℕ) := hf n n
  have h2 : (f n : ℤ) ∣ (f n : ℤ) ^ ((f n) : ℕ) :=
    dvd_pow_self _ (Nat.pos_iff_ne_zero.mp (f n).pos)
  have h3 : (f n : ℤ) ∣ (n : ℤ) ^ (n : ℕ) - (f n : ℤ) ^ ((f n) : ℕ) +
      (f n : ℤ) ^ ((f n) : ℕ) := dvd_add h1 h2
  simpa using h3

/-- The same divisibility, as natural numbers. -/
theorem bonza_dvd_pow_nat (hf : Bonza f) (n : ℕ+) : (f n : ℕ) ∣ (n : ℕ) ^ (n : ℕ) := by
  have h := bonza_dvd_pow hf n
  exact_mod_cast h

/-- If a prime divides some value of a bonza `f`, then it divides `f n` iff it divides `n`. -/
theorem prime_dvd_iff (hf : Bonza f) {p : ℕ} (hp : p.Prime)
    (hS : ∃ a : ℕ+, p ∣ (f a : ℕ)) (n : ℕ+) : p ∣ (f n : ℕ) ↔ p ∣ (n : ℕ) := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hpn
    exact hp.dvd_of_dvd_pow (dvd_trans hpn (bonza_dvd_pow_nat hf n))
  · intro hpn
    obtain ⟨a, ha⟩ := hS
    have hpfa : (p : ℤ) ∣ (f a : ℤ) := by exact_mod_cast ha
    obtain ⟨c, hc⟩ := hf a n
    have hpX : (p : ℤ) ∣ ((n : ℤ) ^ (a : ℕ) - (f n : ℤ) ^ ((f a) : ℕ)) := by
      rw [hc]
      exact dvd_mul_of_dvd_left hpfa c
    have hzero : (((n : ℤ) ^ (a : ℕ) - (f n : ℤ) ^ ((f a) : ℕ) : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpX
    have hmain : ((n : ℕ) : ZMod p) ^ (a : ℕ) = ((f n : ℕ) : ZMod p) ^ ((f a) : ℕ) := by
      have h := hzero
      push_cast at h
      exact sub_eq_zero.mp h
    have hn0 : ((n : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpn
    rw [hn0, zero_pow (Nat.pos_iff_ne_zero.mp a.pos)] at hmain
    have hfa_ne : ((f a) : ℕ) ≠ 0 := Nat.pos_iff_ne_zero.mp (f a).pos
    have hfn0 : ((f n : ℕ) : ZMod p) = 0 := (pow_eq_zero_iff hfa_ne).mp hmain.symm
    exact (ZMod.natCast_eq_zero_iff _ _).mp hfn0

/-- If a prime divides some value of a bonza `f`, then `f P` is a power of `p`
for every positive `P` with `(P : ℕ) = p`. -/
theorem eq_prime_pow (hf : Bonza f) {p : ℕ} {P : ℕ+} (hP : (P : ℕ) = p)
    (hp : p.Prime) : ∃ E : ℕ, (f P : ℕ) = p ^ E := by
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ (f P : ℕ) → d = p := by
    intro d hd hdvd
    have h' : d ∣ (P : ℕ) := (prime_dvd_iff hf hd ⟨P, hdvd⟩ P).mp hdvd
    rw [hP] at h'
    exact (Nat.prime_dvd_prime_iff_eq hd hp).mp h'
  exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd
    (Nat.pos_iff_ne_zero.mp (f P).pos) huniq⟩

/-- If a prime divides some value of a bonza `f`, then `p ∣ f n - n` for every `n`. -/
theorem prime_dvd_sub (hf : Bonza f) {p : ℕ} (hp : p.Prime)
    (hS : ∃ a : ℕ+, p ∣ (f a : ℕ)) (n : ℕ+) :
    (p : ℤ) ∣ (f n : ℤ) - (n : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  let P : ℕ+ := ⟨p, hp.pos⟩
  have hP : (P : ℕ) = p := rfl
  obtain ⟨E, hE⟩ := eq_prime_pow hf hP hp
  have hpP : p ∣ (P : ℕ) := by rw [hP]
  have hpf : p ∣ (f P : ℕ) := (prime_dvd_iff hf hp hS P).mpr hpP
  obtain ⟨c, hc⟩ := hf P n
  have hpX : (p : ℤ) ∣ ((n : ℤ) ^ (P : ℕ) - (f n : ℤ) ^ ((f P) : ℕ)) := by
    rw [hc]
    exact dvd_mul_of_dvd_left (by exact_mod_cast hpf) c
  have hzero : (((n : ℤ) ^ (P : ℕ) - (f n : ℤ) ^ ((f P) : ℕ) : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpX
  have hmain : ((n : ℕ) : ZMod p) ^ (P : ℕ) = ((f n : ℕ) : ZMod p) ^ ((f P) : ℕ) := by
    have h := hzero
    push_cast at h
    exact sub_eq_zero.mp h
  rw [hP, ZMod.pow_card, hE, ZMod.pow_card_pow] at hmain
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [← hmain, sub_self]

end Submission.Obl.infinite_support

theorem Submission.infinite_support : ∀ (f : ℕ+ → ℕ+), Bonza f → (∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ a : ℕ+, p ∣ (f a : ℕ)) → ∀ n : ℕ+, f n = n := by
  intro f hf hunb n
  by_contra hne
  have hz : (f n : ℤ) - (n : ℤ) ≠ 0 := by
    intro h
    apply hne
    have h1 : (f n : ℤ) = (n : ℤ) := sub_eq_zero.mp h
    have h2 : (f n : ℕ) = (n : ℕ) := by exact_mod_cast h1
    exact Subtype.ext h2
  obtain ⟨p, hpB, hp, hS⟩ := hunb ((f n : ℤ) - (n : ℤ)).natAbs
  have hdvd : (p : ℤ) ∣ (f n : ℤ) - (n : ℤ) :=
    Submission.Obl.infinite_support.prime_dvd_sub hf hp hS n
  have h1 : (p : ℤ).natAbs ∣ ((f n : ℤ) - (n : ℤ)).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
  have h2 : (p : ℤ).natAbs = p := by simp
  rw [h2] at h1
  have h3 : 0 < ((f n : ℤ) - (n : ℤ)).natAbs := by
    rw [Int.natAbs_pos]
    exact hz
  have h4 : p ≤ ((f n : ℤ) - (n : ℤ)).natAbs := Nat.le_of_dvd h3 h1
  omega
