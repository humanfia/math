import Mathlib
import ChallengeDeps
import Submission.Obl.periodic_implies_main
set_option linter.unusedVariables false

/-!
# `Submission.bad_atom_pair`

Let `a` be a valid sequence, suppose every admissible number above `a 0` is a term, and let
`d` be an atom (admissible, with no proper admissible divisor) divisible by a prime `q > a 0`.
Then there is another atom `e ≠ d`, divisible by `q`, whose only prime common with `d` is `q`.

Proof. Write `m := d / q`. Since `d` is an atom, `m` is a proper divisor of `d`, hence is not
admissible; so some term `x = a n` is coprime to `m`. As `d` and `x` share a prime and `x` is
coprime to `m = d / q`, that prime must be `q`, so `q ∣ x`. Let `e` be the least admissible
divisor of `x`. It is an atom, it is coprime to `m`, and it is distinct from `d` (else
`m = 1`, `d = q`, and `q` admissible would give `q ∣ a 0 < q`).

It remains to see `q ∣ e`. Suppose not. The *multiplicativity trick* says that if `T` is a
term with `q ∣ T` and `u` is a term with `q ∤ u`, then `gcd u (T / q) > 1`: for `k` coprime
to `u * (T / q)` and large, `k * T` is again a term, so it meets `u`, while `u` is coprime
to `k`, to `q` and to `T / q`, which is impossible. Applying this with `T := d` and
`u := k * e` for `k` large and coprime to `q * m` gives `gcd (k * e) m > 1`, but
`gcd e m = 1` and `gcd k m = 1`, a contradiction. Hence `q ∣ e`, and every common prime of
`d` and `e` divides both `x` and `m`, so equals `q`.
-/

open scoped Classical
open Submission.Obl.periodic_implies_main

namespace Submission.Obl.bad_atom_pair

/-- `gcd (N * c + 1) N = 1`: a number one more than a multiple of `N` is coprime to `N`. -/
lemma gcd_mul_add_one (N c : ℕ) : Nat.gcd (N * c + 1) N = 1 := by
  have h1 : Nat.gcd (N * c + 1) N ∣ N := Nat.gcd_dvd_right (N * c + 1) N
  have h2 : Nat.gcd (N * c + 1) N ∣ N * c + 1 := Nat.gcd_dvd_left (N * c + 1) N
  have h3 : Nat.gcd (N * c + 1) N ∣ N * c := h1.mul_right c
  have h4 : Nat.gcd (N * c + 1) N ∣ (N * c + 1) - N * c := Nat.dvd_sub h2 h3
  rw [Nat.add_sub_cancel_left] at h4
  exact Nat.dvd_one.mp h4

/-- A positive multiple of an admissible number is admissible. -/
lemma adm_mul {a : ℕ → ℕ} (ha : IsValidSeq a) {b : ℕ} (hb : Adm a b) {k : ℕ}
    (hk : 1 ≤ k) : Adm a (b * k) := by
  intro n
  have hg : 1 < Nat.gcd b (a n) := hb n
  have hpos : 0 < Nat.gcd (b * k) (a n) :=
    Nat.gcd_pos_of_pos_right (b * k) (by have := ha.1 n; omega)
  have hdvd : Nat.gcd b (a n) ∣ Nat.gcd (b * k) (a n) :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left b (a n)).trans (Nat.dvd_mul_right b k))
      (Nat.gcd_dvd_right b (a n))
  exact lt_of_lt_of_le hg (Nat.le_of_dvd hpos hdvd)

/-- **Multiplicativity trick.** If `T` is a term divisible by the prime `q` and `u` is a term
not divisible by `q`, then `u` shares a factor with `T / q`. -/
lemma key_multiplicativity {a : ℕ → ℕ} {q : ℕ} (ha : IsValidSeq a)
    (hH : ∀ b : ℕ, Adm a b → a 0 < b → ∃ m : ℕ, b = a m)
    (hq : Nat.Prime q) {T u : ℕ} (hT : ∃ t : ℕ, T = a t) (hqT : q ∣ T)
    (hu : ∃ t : ℕ, u = a t) (hqu : ¬ q ∣ u) :
    1 < Nat.gcd u (T / q) := by
  have hTadm : Adm a T := by
    obtain ⟨t, ht⟩ := hT
    rw [ht]
    exact adm_term ha t
  have huadm : Adm a u := by
    obtain ⟨t, ht⟩ := hu
    rw [ht]
    exact adm_term ha t
  rcases Nat.eq_zero_or_pos T with hT0 | hTpos
  · rw [hT0]
    have h : Nat.gcd u (0 / q) = u := by simp
    rw [h]
    obtain ⟨t, ht⟩ := hu
    rw [ht]
    exact ha.1 t
  · have hTq : 0 < T / q := Nat.div_pos (Nat.le_of_dvd hTpos hqT) hq.pos
    have hTdec : q * (T / q) = T := Nat.mul_div_cancel' hqT
    by_contra hcon
    have hgcd_le : Nat.gcd u (T / q) ≤ 1 := not_lt.mp hcon
    have hu_pos : 0 < u := by
      obtain ⟨t, ht⟩ := hu
      rw [ht]
      have := ha.1 t
      omega
    have hgcd_pos : 0 < Nat.gcd u (T / q) := Nat.gcd_pos_of_pos_right u hTq
    have hgcd1 : Nat.gcd u (T / q) = 1 := le_antisymm hgcd_le (Nat.succ_le_of_lt hgcd_pos)
    set N : ℕ := u * (T / q) with hN
    set k : ℕ := N * (a 0 + 1) + 1 with hk
    have hNpos : 0 < N := by
      rw [hN]
      exact Nat.mul_pos hu_pos hTq
    have hkN : Nat.gcd k N = 1 := by
      rw [hk]
      exact gcd_mul_add_one N (a 0 + 1)
    have hk_gt : a 0 < k := by
      rw [hk]
      have h1 : 1 ≤ N := hNpos
      have h2 : (a 0 + 1) * 1 ≤ (a 0 + 1) * N := Nat.mul_le_mul_left (a 0 + 1) h1
      have h3 : a 0 + 1 ≤ N * (a 0 + 1) := by
        rw [Nat.mul_comm]
        simpa using h2
      omega
    have hk1 : 1 ≤ k := by omega
    have hkT_adm : Adm a (k * T) := by
      have h := adm_mul ha hTadm hk1
      rwa [Nat.mul_comm] at h
    have hkT_gt : a 0 < k * T := by
      have hT1 : 1 ≤ T := hTpos
      calc a 0 < k := hk_gt
        _ = k * 1 := (Nat.mul_one k).symm
        _ ≤ k * T := Nat.mul_le_mul_left k hT1
    obtain ⟨tk, htk⟩ := hH (k * T) hkT_adm hkT_gt
    have hmeet : 1 < Nat.gcd u (k * T) := by
      rw [htk]
      exact huadm tk
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (n := Nat.gcd u (k * T)) hmeet.ne'
    have hpu : p ∣ u := hpdvd.trans (Nat.gcd_dvd_left u (k * T))
    have hpkT : p ∣ k * T := hpdvd.trans (Nat.gcd_dvd_right u (k * T))
    have hpq : p ≠ q := by
      intro hpq
      exact hqu (hpq ▸ hpu)
    rcases hp.dvd_mul.mp hpkT with hpk | hpT
    · have hpN : p ∣ N := by
        rw [hN]
        exact hpu.mul_right (T / q)
      have hg : p ∣ Nat.gcd k N := Nat.dvd_gcd hpk hpN
      rw [hkN] at hg
      exact hp.not_dvd_one hg
    · have hpT' : p ∣ q * (T / q) := by rwa [← hTdec] at hpT
      rcases hp.dvd_mul.mp hpT' with hpq' | hpTq
      · rcases (Nat.dvd_prime hq).mp hpq' with h1 | h1
        · exact hp.ne_one h1
        · exact hpq h1
      · have hg : p ∣ Nat.gcd u (T / q) := Nat.dvd_gcd hpu hpTq
        rw [hgcd1] at hg
        exact hp.not_dvd_one hg

end Submission.Obl.bad_atom_pair

open Submission.Obl.bad_atom_pair

theorem Submission.bad_atom_pair : ∀ a : ℕ → ℕ, IsValidSeq a → (∀ b : ℕ, (∀ n : ℕ, 1 < Nat.gcd b (a n)) → a 0 < b → ∃ m : ℕ, b = a m) → ∀ d q : ℕ, (∀ n : ℕ, 1 < Nat.gcd d (a n)) → (∀ e : ℕ, e ∣ d → e ≠ d → ¬ (∀ n : ℕ, 1 < Nat.gcd e (a n))) → Nat.Prime q → a 0 < q → q ∣ d → ∃ e : ℕ, e ≠ d ∧ (∀ n : ℕ, 1 < Nat.gcd e (a n)) ∧ (∀ f : ℕ, f ∣ e → f ≠ e → ¬ (∀ n : ℕ, 1 < Nat.gcd f (a n))) ∧ q ∣ e ∧ (∀ p : ℕ, Nat.Prime p → p ∣ d → p ∣ e → p = q) := by
  intro a ha hH d q hd hdmin hq hqD hqd
  have hdAdm : Adm a d := hd
  have hdminAdm : ∀ e, e ∣ d → e ≠ d → ¬ Adm a e := hdmin
  have hD1 : 1 < a 0 := ha.1 0
  have hDpos : 0 < a 0 := by omega
  -- `d` is nonzero, hence positive and greater than `a 0`
  have hd0 : d ≠ 0 := by
    intro h0
    exact hdminAdm (a 0) (by rw [h0]; exact Nat.dvd_zero (a 0)) (by rw [h0]; omega)
      (adm_term ha 0)
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
  have hdD : a 0 < d := by
    have hle : q ≤ d := Nat.le_of_dvd hdpos hqd
    omega
  -- `m = d / q` is a proper divisor of the atom `d`, so it is not admissible
  set m : ℕ := d / q with hm
  have hqmd : q * m = d := by
    rw [hm]
    exact Nat.mul_div_cancel' hqd
  have hmpos : 0 < m := by
    rw [hm]
    exact Nat.div_pos (Nat.le_of_dvd hdpos hqd) hq.pos
  have hmdvd : m ∣ d := ⟨q, by rw [mul_comm]; exact hqmd.symm⟩
  have hmned : m ≠ d := by
    rw [hm]
    exact Nat.ne_of_lt (Nat.div_lt_self hdpos hq.one_lt)
  have hmnot : ¬ Adm a m := fun h => hdminAdm m hmdvd hmned h
  -- some term `x` is coprime to `m`
  obtain ⟨n, hn⟩ : ∃ n, Nat.gcd m (a n) = 1 := by
    obtain ⟨n, hn'⟩ := not_forall.mp hmnot
    have hpos : 0 < Nat.gcd m (a n) := Nat.gcd_pos_of_pos_left (a n) hmpos
    have hle : Nat.gcd m (a n) ≤ 1 := not_lt.mp hn'
    exact ⟨n, le_antisymm hle (Nat.succ_le_of_lt hpos)⟩
  -- that term must be divisible by `q`
  have hqan : q ∣ a n := by
    have hg : 1 < Nat.gcd d (a n) := hd n
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (n := Nat.gcd d (a n)) hg.ne'
    have hpd : p ∣ d := hpdvd.trans (Nat.gcd_dvd_left d (a n))
    have hpan : p ∣ a n := hpdvd.trans (Nat.gcd_dvd_right d (a n))
    by_cases hpq : p = q
    · rwa [hpq] at hpan
    · exfalso
      have hpm : p ∣ m := by
        have hpqm : p ∣ q * m := by rwa [← hqmd] at hpd
        rcases hp.dvd_mul.mp hpqm with h1 | h1
        · rcases (Nat.dvd_prime hq).mp h1 with h2 | h2
          · exact absurd h2 hp.ne_one
          · exact absurd h2 hpq
        · exact h1
      have hpg : p ∣ Nat.gcd m (a n) := Nat.dvd_gcd hpm hpan
      rw [hn] at hpg
      exact hp.not_dvd_one hpg
  -- take the least admissible divisor `e` of `x = a n`
  set x : ℕ := a n with hx
  have hxadm : Adm a x := by rw [hx]; exact adm_term ha n
  have hxpos : 0 < x := by rw [hx]; have := ha.1 n; omega
  have hex : ∃ e, e ∣ x ∧ Adm a e := ⟨x, dvd_rfl, hxadm⟩
  set e : ℕ := Nat.find hex with hedef
  have he : e ∣ x ∧ Adm a e := Nat.find_spec hex
  have he_min : ∀ f, f ∣ x → Adm a f → e ≤ f := fun f h1 h2 => Nat.find_min' hex ⟨h1, h2⟩
  have he_strict : ∀ f, f < e → ¬(f ∣ x ∧ Adm a f) := fun f h => Nat.find_min hex h
  have hex_dvd : e ∣ x := he.1
  have headm : Adm a e := he.2
  have hepos : 0 < e := Nat.pos_of_dvd_of_pos hex_dvd hxpos
  have heatom : ∀ f, f ∣ e → f ≠ e → ¬ Adm a f := by
    intro f hfe hfne hf
    have hfx : f ∣ x := hfe.trans hex_dvd
    have hfle : f ≤ e := Nat.le_of_dvd hepos hfe
    have hflt : f < e := Nat.lt_of_le_of_ne hfle hfne
    exact he_strict f hflt ⟨hfx, hf⟩
  -- `e` is coprime to `m`
  have hxm : Nat.gcd x m = 1 := by
    rw [hx, Nat.gcd_comm]
    exact hn
  have hem : Nat.gcd e m = 1 := by
    have hdvd : Nat.gcd e m ∣ Nat.gcd x m := Nat.gcd_dvd_gcd_of_dvd_left (n := m) hex_dvd
    rw [hxm] at hdvd
    exact Nat.dvd_one.mp hdvd
  -- and `e` is divisible by `q`
  have hqe : q ∣ e := by
    by_contra hqne
    set N : ℕ := q * m with hN
    set k : ℕ := N * (a 0 + 1) + 1 with hk
    set u : ℕ := k * e with hu
    have hNpos : 0 < N := by rw [hN]; exact Nat.mul_pos hq.pos hmpos
    have hkN : Nat.gcd k N = 1 := by rw [hk]; exact gcd_mul_add_one N (a 0 + 1)
    have hk_gt : a 0 < k := by
      rw [hk]
      have h1 : 1 ≤ N := hNpos
      have h2 : (a 0 + 1) * 1 ≤ (a 0 + 1) * N := Nat.mul_le_mul_left (a 0 + 1) h1
      have h3 : a 0 + 1 ≤ N * (a 0 + 1) := by
        rw [Nat.mul_comm]
        simpa using h2
      omega
    have hk1 : 1 ≤ k := by omega
    have huadm : Adm a u := by
      rw [hu]
      have h := adm_mul ha headm hk1
      rwa [Nat.mul_comm] at h
    have hu_gt : a 0 < u := by
      rw [hu]
      have he1 : 1 ≤ e := hepos
      calc a 0 < k := hk_gt
        _ = k * 1 := (Nat.mul_one k).symm
        _ ≤ k * e := Nat.mul_le_mul_left k he1
    have hu_not : ¬ q ∣ u := by
      rw [hu]
      have hqk : ¬ q ∣ k := by
        intro hqk
        have hqN : q ∣ N := by rw [hN]; exact Nat.dvd_mul_right q m
        have hg : q ∣ Nat.gcd k N := Nat.dvd_gcd hqk hqN
        rw [hkN] at hg
        exact hq.ne_one (Nat.dvd_one.mp hg)
      intro h
      rcases hq.dvd_mul.mp h with h1 | h1
      · exact hqk h1
      · exact hqne h1
    have hdterm : ∃ t, d = a t := hH d hdAdm hdD
    have huterm : ∃ t, u = a t := hH u huadm hu_gt
    have hukey : 1 < Nat.gcd u (d / q) :=
      key_multiplicativity ha hH hq hdterm hqd huterm hu_not
    have hkey : 1 < Nat.gcd u m := by
      rwa [hm]
    have hkm : Nat.gcd k m = 1 := by
      have hmN : m ∣ N := by rw [hN]; exact Nat.dvd_mul_left m q
      have hdvd : Nat.gcd k m ∣ Nat.gcd k N :=
        Nat.dvd_gcd (Nat.gcd_dvd_left k m) ((Nat.gcd_dvd_right k m).trans hmN)
      rw [hkN] at hdvd
      exact Nat.dvd_one.mp hdvd
    have hke_m : Nat.gcd (k * e) m = 1 := by
      have hcop : Nat.Coprime (k * e) m := by
        rw [Nat.coprime_mul_iff_left]
        exact ⟨by rwa [Nat.coprime_iff_gcd_eq_one], by rwa [Nat.coprime_iff_gcd_eq_one]⟩
      exact hcop.gcd_eq_one
    have hnot : ¬ 1 < Nat.gcd u m := by
      rw [hu, hke_m]
      exact Nat.lt_irrefl 1
    exact hnot hkey
  refine ⟨e, ?_, headm, heatom, hqe, ?_⟩
  · -- `e ≠ d`: otherwise `m = 1` and `d = q`, but `q` admissible forces `q ∣ a 0 < q`
    intro hed
    have hdx : d ∣ x := by rw [← hed]; exact hex_dvd
    have hmx : m ∣ x := hmdvd.trans hdx
    have hm1 : m = 1 := by
      have h : m ∣ Nat.gcd x m := Nat.dvd_gcd hmx (dvd_refl m)
      rw [hxm] at h
      exact Nat.dvd_one.mp h
    have hdq : d = q := by
      rw [← hqmd, hm1, Nat.mul_one]
    have hqd_a0 : q ∣ a 0 := by
      have hg : 1 < Nat.gcd q (a 0) := by
        have h := hdAdm 0
        rwa [hdq] at h
      have hgd : Nat.gcd q (a 0) ∣ a 0 := Nat.gcd_dvd_right q (a 0)
      rcases (Nat.dvd_prime hq).mp (Nat.gcd_dvd_left q (a 0)) with h1 | h1
      · omega
      · rwa [h1] at hgd
    have hle : q ≤ a 0 := Nat.le_of_dvd hDpos hqd_a0
    omega
  · -- every prime common to `d` and `e` divides `x` and `m`, so it is `q`
    intro p hp hpd hpe
    by_contra hpq
    have hpm : p ∣ m := by
      have hpqm : p ∣ q * m := by rwa [← hqmd] at hpd
      rcases hp.dvd_mul.mp hpqm with h1 | h1
      · rcases (Nat.dvd_prime hq).mp h1 with h2 | h2
        · exact absurd h2 hp.ne_one
        · exact absurd h2 hpq
      · exact h1
    have hpx : p ∣ x := hpe.trans hex_dvd
    have hpg : p ∣ Nat.gcd m x := Nat.dvd_gcd hpm hpx
    have hgxm : Nat.gcd m x = 1 := by rw [Nat.gcd_comm]; exact hxm
    rw [hgxm] at hpg
    exact hp.not_dvd_one hpg
