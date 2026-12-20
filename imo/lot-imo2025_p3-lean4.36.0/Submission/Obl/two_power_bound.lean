import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.two_power_bound`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.two_power_bound`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/two_power_bound/`
belong to this obligation.
-/

namespace Submission.Obl.two_power_bound

open Int

/-- For a bonza `f`, `f n` divides `n ^ n` (as natural numbers). -/
lemma dvd_pow_self_of_bonza (f : ℕ+ → ℕ+) (hf : Bonza f) (n : ℕ+) :
    (f n : ℕ) ∣ n ^ (n : ℕ) := by
  have h := hf n n
  have hpow : (f n : ℤ) ∣ (f n : ℤ) ^ ((f n) : ℕ) :=
    dvd_pow_self (f n : ℤ) (PNat.pos (f n)).ne'
  have h' : (f n : ℤ) ∣ (n : ℤ) ^ (n : ℕ) := by
    simpa using dvd_add h hpow
  have h'' : ((f n : ℕ) : ℤ) ∣ ((n ^ (n : ℕ) : ℕ) : ℤ) := by
    rw [Nat.cast_pow]
    exact h'
  exact Int.natCast_dvd_natCast.mp h''

/-- Every prime divisor of `f n` divides `n`. -/
lemma prime_dvd_of_dvd_f (f : ℕ+ → ℕ+) (hf : Bonza f) {p : ℕ} (hp : p.Prime) (n : ℕ+)
    (h : p ∣ (f n : ℕ)) : p ∣ (n : ℕ) :=
  hp.dvd_of_dvd_pow (dvd_trans h (dvd_pow_self_of_bonza f hf n))

/-- If no odd prime divides a value of `f`, then every value of `f` is a power of `2`. -/
lemma eq_two_pow (f : ℕ+ → ℕ+)
    (H : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (∃ a : ℕ+, p ∣ (f a : ℕ))) (n : ℕ+) :
    ∃ k : ℕ, (f n : ℕ) = 2 ^ k := by
  have huniq : ∀ {q : ℕ}, q.Prime → q ∣ (f n : ℕ) → q = 2 := by
    intro q hq hqd
    by_contra hq2
    exact H q hq hq2 ⟨n, hqd⟩
  exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (PNat.pos (f n)).ne' huniq⟩

/-- `f 5 = 1`. -/
lemma f_five_eq_one (f : ℕ+ → ℕ+) (hf : Bonza f)
    (H : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (∃ a : ℕ+, p ∣ (f a : ℕ))) :
    (f 5 : ℕ) = 1 := by
  obtain ⟨k, hk⟩ := eq_two_pow f H 5
  have h2 : ¬ 2 ∣ (f 5 : ℕ) := by
    intro h
    have h25 : (2 : ℕ) ∣ (5 : ℕ) := prime_dvd_of_dvd_f f hf Nat.prime_two 5 h
    norm_num at h25
  rcases k with - | k
  · rw [hk]
    norm_num
  · exfalso
    rw [hk] at h2
    exact h2 (dvd_pow_self 2 (Nat.succ_ne_zero k))

/-- For every `n`, `f n` divides `5 ^ n - 1`. -/
lemma dvd_five_pow_sub_one (f : ℕ+ → ℕ+) (hf : Bonza f) (hf5 : (f 5 : ℕ) = 1) (n : ℕ+) :
    (f n : ℕ) ∣ 5 ^ (n : ℕ) - 1 := by
  have h := hf n 5
  have h5 : (f 5 : ℤ) = 1 := by exact_mod_cast hf5
  have h' : (f n : ℤ) ∣ (5 : ℤ) ^ (n : ℕ) - 1 := by
    simpa [h5] using h
  have hle : 1 ≤ 5 ^ (n : ℕ) :=
    Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have hcast : ((5 ^ (n : ℕ) - 1 : ℕ) : ℤ) = (5 : ℤ) ^ (n : ℕ) - 1 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [← Int.natCast_dvd_natCast, hcast]
  exact h'

/-- `v₂(5 ^ n - 1) = v₂(n) + 2` for every nonzero even `n`. -/
lemma padicValNat_five_pow_sub_one {n : ℕ} (hn : n ≠ 0) (he : Even n) :
    padicValNat 2 (5 ^ n - 1) = padicValNat 2 n + 2 := by
  have hmn : 5 ^ n - 1 ≠ 0 := by
    have hlt : 1 < 5 ^ n := one_lt_pow' (by norm_num : (1 : ℕ) < 5) hn
    omega
  have hbridge : ∀ m : ℕ, m ≠ 0 → padicValNat 2 m = multiplicity 2 m := by
    intro m hm
    first
      | exact Nat.padicValNat_def Nat.prime_two
      | exact Nat.padicValNat_def Nat.prime_two m
      | exact Nat.padicValNat_def Nat.prime_two hm
      | exact Nat.padicValNat_def Nat.prime_two m hm
      | exact Nat.padicValNat_def hm Nat.prime_two
      | exact Nat.padicValNat_def 2 m
      | exact Nat.padicValNat_def
      | exact Nat.padicValNat_def m
      | exact Nat.padicValNat_def hm
      | exact padicValNat.eq_multiplicity 2 m
      | (rw [padicValNat]; exact dif_pos Nat.prime_two)
      | exact?
      | simp [padicValNat, Nat.prime_two, hm]
  rw [hbridge (5 ^ n - 1) hmn, hbridge n hn]
  have h := padicValNat.pow_two_sub_one (x := 5) (n := n) (by norm_num) (by norm_num) hn he
  have h6 : multiplicity 2 (5 + 1) = 1 := by
    have k1 : 2 ^ 1 ∣ (5 + 1 : ℕ) ↔ (1 : ℕ) ≤ multiplicity 2 (5 + 1) :=
      Nat.pow_dvd_iff_le_padicValNat (by norm_num : (2 : ℕ) ≠ 1) (by norm_num : (5 + 1 : ℕ) ≠ 0)
    have k2 : 2 ^ 2 ∣ (5 + 1 : ℕ) ↔ (2 : ℕ) ≤ multiplicity 2 (5 + 1) :=
      Nat.pow_dvd_iff_le_padicValNat (by norm_num : (2 : ℕ) ≠ 1) (by norm_num : (5 + 1 : ℕ) ≠ 0)
    have h1 : (1 : ℕ) ≤ multiplicity 2 (5 + 1) := k1.mp (by norm_num : 2 ^ 1 ∣ (5 + 1 : ℕ))
    have h2 : ¬ ((2 : ℕ) ≤ multiplicity 2 (5 + 1)) := fun hc =>
      (by norm_num : ¬ (2 ^ 2 ∣ (5 + 1 : ℕ))) (k2.mpr hc)
    omega
  have h4 : multiplicity 2 (5 - 1) = 2 := by
    have k1 : 2 ^ 2 ∣ (5 - 1 : ℕ) ↔ (2 : ℕ) ≤ multiplicity 2 (5 - 1) :=
      Nat.pow_dvd_iff_le_padicValNat (by norm_num : (2 : ℕ) ≠ 1) (by norm_num : (5 - 1 : ℕ) ≠ 0)
    have k2 : 2 ^ 3 ∣ (5 - 1 : ℕ) ↔ (3 : ℕ) ≤ multiplicity 2 (5 - 1) :=
      Nat.pow_dvd_iff_le_padicValNat (by norm_num : (2 : ℕ) ≠ 1) (by norm_num : (5 - 1 : ℕ) ≠ 0)
    have h1 : (2 : ℕ) ≤ multiplicity 2 (5 - 1) := k1.mp (by norm_num : 2 ^ 2 ∣ (5 - 1 : ℕ))
    have h2 : ¬ ((3 : ℕ) ≤ multiplicity 2 (5 - 1)) := fun hc =>
      (by norm_num : ¬ (2 ^ 3 ∣ (5 - 1 : ℕ))) (k2.mpr hc)
    omega
  rw [h6, h4] at h
  omega

/-- The bound in the even case. -/
lemma bound_of_even (f : ℕ+ → ℕ+) (hf : Bonza f)
    (H : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (∃ a : ℕ+, p ∣ (f a : ℕ)))
    {n : ℕ+} (he : Even (n : ℕ)) : (f n : ℝ) ≤ 4 * (n : ℝ) := by
  obtain ⟨k, hk⟩ := eq_two_pow f H n
  have hf5 := f_five_eq_one f hf H
  have hdvd := dvd_five_pow_sub_one f hf hf5 n
  have hn0 : (n : ℕ) ≠ 0 := (PNat.pos n).ne'
  have h5n : 5 ^ (n : ℕ) - 1 ≠ 0 := by
    have hlt : 1 < 5 ^ (n : ℕ) := one_lt_pow' (by norm_num : (1 : ℕ) < 5) hn0
    omega
  have hkvd : 2 ^ k ∣ 5 ^ (n : ℕ) - 1 := by
    rw [← hk]
    exact hdvd
  have hbridge : ∀ m : ℕ, m ≠ 0 → padicValNat 2 m = multiplicity 2 m := by
    intro m hm
    first
      | exact Nat.padicValNat_def Nat.prime_two
      | exact Nat.padicValNat_def Nat.prime_two m
      | exact Nat.padicValNat_def Nat.prime_two hm
      | exact Nat.padicValNat_def Nat.prime_two m hm
      | exact Nat.padicValNat_def hm Nat.prime_two
      | exact Nat.padicValNat_def 2 m
      | exact Nat.padicValNat_def
      | exact Nat.padicValNat_def m
      | exact Nat.padicValNat_def hm
      | exact padicValNat.eq_multiplicity 2 m
      | (rw [padicValNat]; exact dif_pos Nat.prime_two)
      | exact?
      | simp [padicValNat, Nat.prime_two, hm]
  have hk_le : k ≤ padicValNat 2 (5 ^ (n : ℕ) - 1) := by
    rw [hbridge (5 ^ (n : ℕ) - 1) h5n]
    exact (Nat.pow_dvd_iff_le_padicValNat (by norm_num : (2 : ℕ) ≠ 1) h5n).mp hkvd
  rw [padicValNat_five_pow_sub_one hn0 he] at hk_le
  have h1 : (f n : ℕ) ≤ 2 ^ (padicValNat 2 (n : ℕ) + 2) := by
    rw [hk]
    exact Nat.pow_le_pow_right (by norm_num) hk_le
  have h2 : 2 ^ (padicValNat 2 (n : ℕ) + 2) = 4 * 2 ^ padicValNat 2 (n : ℕ) := by
    rw [pow_add]
    norm_num
    ring
  have h3 : 2 ^ padicValNat 2 (n : ℕ) ∣ (n : ℕ) := by
    rw [hbridge (n : ℕ) hn0]
    exact pow_padicValNat_dvd 2 (n : ℕ)
  have h4 : 2 ^ padicValNat 2 (n : ℕ) ≤ (n : ℕ) := Nat.le_of_dvd (PNat.pos n) h3
  have h5 : (f n : ℕ) ≤ 4 * (n : ℕ) := by
    calc (f n : ℕ) ≤ 2 ^ (padicValNat 2 (n : ℕ) + 2) := h1
      _ = 4 * 2 ^ padicValNat 2 (n : ℕ) := h2
      _ ≤ 4 * (n : ℕ) := Nat.mul_le_mul_left 4 h4
  exact_mod_cast h5

/-- The bound in the odd case: then `f n = 1`. -/
lemma bound_of_odd (f : ℕ+ → ℕ+) (hf : Bonza f)
    (H : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (∃ a : ℕ+, p ∣ (f a : ℕ)))
    {n : ℕ+} (ho : Odd (n : ℕ)) : (f n : ℝ) ≤ 4 * (n : ℝ) := by
  obtain ⟨k, hk⟩ := eq_two_pow f H n
  have h2n : ¬ 2 ∣ (n : ℕ) := by
    obtain ⟨m, hm⟩ := ho
    rintro ⟨c, hc⟩
    omega
  have h2f : ¬ 2 ∣ (f n : ℕ) := fun h => h2n (prime_dvd_of_dvd_f f hf Nat.prime_two n h)
  have hk0 : k = 0 := by
    rcases k with - | k
    · rfl
    · exfalso
      rw [hk] at h2f
      exact h2f (dvd_pow_self 2 (Nat.succ_ne_zero k))
  have hfn : (f n : ℕ) = 1 := by
    rw [hk, hk0]
    norm_num
  have hn1 : 1 ≤ (n : ℕ) := PNat.pos n
  have hle : (f n : ℕ) ≤ 4 * (n : ℕ) := by
    rw [hfn]
    omega
  exact_mod_cast hle

end Submission.Obl.two_power_bound

theorem Submission.two_power_bound : ∀ (f : ℕ+ → ℕ+), Bonza f → (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (∃ a : ℕ+, p ∣ (f a : ℕ))) → ∀ n : ℕ+, (f n : ℝ) ≤ 4 * (n : ℝ) := by
  intro f hf H n
  rcases Nat.even_or_odd (n : ℕ) with he | ho
  · exact Submission.Obl.two_power_bound.bound_of_even f hf H he
  · exact Submission.Obl.two_power_bound.bound_of_odd f hf H ho
