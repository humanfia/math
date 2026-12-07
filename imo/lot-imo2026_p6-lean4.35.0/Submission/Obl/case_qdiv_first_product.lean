import Mathlib
import ChallengeDeps
import Submission.Lib.AtomDescent
set_option linter.unusedVariables false

/-!
# `Submission.case_qdiv_first_product`

Case A of the exclusion: `T = q * c` is the least positive admissible number divisible by the
prime `q > a 0`, and `c` is an atom not divisible by `q`.  We derive a contradiction.

The proof only uses that some atom is divisible by `q` (the given `d`), the atom structure
(`Submission.Lib.AtomDescent`) and the multiplicativity trick.  Let `m` be the **least**
q-atom cofactor, i.e. the least `m` with `q * m` an atom; then `c < m <= a 0` (descent).
Let `u = a N` be the first term coprime to `m`.  Since `q * m` is an atom, the
multiplicativity trick shows that every q-free admissible number meets `m`; hence `u` is
q-divisible.

Two facts about the first term `u` coprime to `m`:

* every multiple `m * k` with `a 0 < m * k < u` is a term (otherwise the minimality clause
  gives a term below `u` coprime to it, but every term below `u` meets `m`); hence
  `gcd k u > 1` for those `k`;
* consequently no power of `m` lies in `(a 0, u)`, so `u <= m * a 0`.

Writing `u = q * u₁` we get `u₁ < m`.  An atom `f | u` is q-divisible (a q-free one would
meet `m` by the trick), `f = q * f'` with `f' | u₁`, and `f'` is a q-atom cofactor with
`c < f' < m`, contradicting the minimality of `m`.
-/

open scoped Classical
open Submission.Lib.AtomDescent

namespace Submission.Obl.case_qdiv_first_product

end Submission.Obl.case_qdiv_first_product

open Submission.Obl.case_qdiv_first_product

theorem Submission.case_qdiv_first_product : ∀ a : ℕ → ℕ, IsValidSeq a → (∀ n : ℕ, a (n + 1) ≤ a n + a 0) → (∀ d : ℕ, (∀ n : ℕ, 1 < Nat.gcd d (a n)) → 1 < d → ∃ p : ℕ, Nat.Prime p ∧ p ≤ a 0 ∧ p ∣ d) → (∀ b : ℕ, (∀ n : ℕ, 1 < Nat.gcd b (a n)) → a 0 < b → ∃ m : ℕ, b = a m) → ∀ d e q : ℕ, (∀ n : ℕ, 1 < Nat.gcd d (a n)) → (∀ f : ℕ, f ∣ d → f ≠ d → ¬ (∀ n : ℕ, 1 < Nat.gcd f (a n))) → (∀ n : ℕ, 1 < Nat.gcd e (a n)) → (∀ f : ℕ, f ∣ e → f ≠ e → ¬ (∀ n : ℕ, 1 < Nat.gcd f (a n))) → d ≠ e → Nat.Prime q → a 0 < q → q ∣ d → q ∣ e → (∀ p : ℕ, Nat.Prime p → p ∣ d → p ∣ e → p = q) → (∀ u : ℕ, (∀ n : ℕ, 1 < Nat.gcd u (a n)) → ¬ q ∣ u → 1 < Nat.gcd u (d / q) ∧ 1 < Nat.gcd u (e / q)) → (∀ X : ℕ, a 0 ≤ X → ∃ n : ℕ, X < a n ∧ a n ≤ X + 2 * (a 0) ∧ ¬ q ∣ a n) → (∃ p : ℕ, Nat.Prime p ∧ p ≤ a 0 ∧ p ∣ d / q) → ∀ T c : ℕ, 1 < T → (∀ n : ℕ, 1 < Nat.gcd T (a n)) → q ∣ T → (∀ b : ℕ, (∀ n : ℕ, 1 < Nat.gcd b (a n)) → 1 < b → b < T → ¬ q ∣ b) → (∀ n : ℕ, 1 < Nat.gcd c (a n)) → (∀ f : ℕ, f ∣ c → f ≠ c → ¬ (∀ n : ℕ, 1 < Nat.gcd f (a n))) → ¬ q ∣ c → T = q * c → False := by
  intro a ha hgap hsmall hH d e q hd hdmin he hemin hdne hq hqD hqd hqe hcommon hA1 hA2 hA3 T c hT1 hTadm hTq hTmin hcadm hcatom hqc hTeq
  have hH' : ∀ b : ℕ, Adm a b → a 0 < b → ∃ m : ℕ, b = a m := fun b hb hgt => hH b hb hgt
  have hTpos : 0 < T := by omega
  -- `d` is an admissible atom, hence a q-atom
  have hd_atom : IsAtom a d := ⟨hd, hdmin⟩
  have hqd_atom : IsAtom a (q * (d / q)) := by
    have h : q * (d / q) = d := Nat.mul_div_cancel' hqd
    rw [h]; exact hd_atom
  -- `m` : the least q-atom cofactor
  have hexm : ∃ m' : ℕ, IsAtom a (q * m') := ⟨d / q, hqd_atom⟩
  set m : ℕ := Nat.find hexm with hmdef
  have hm_atom : IsAtom a (q * m) := by rw [hmdef]; exact Nat.find_spec hexm
  have hm_least : ∀ m' : ℕ, IsAtom a (q * m') → m ≤ m' := by
    intro m' h
    rw [hmdef]
    exact Nat.find_min' hexm h
  have hm_adm : Adm a (q * m) := hm_atom.1
  have hm_ne0 : m ≠ 0 := by
    intro h
    have hatom0 : IsAtom a (q * m) := hm_atom
    rw [h, Nat.mul_zero] at hatom0
    exact hatom0.2 (a 1) (Nat.dvd_zero _) (by have := ha.1 1; omega) (term_adm ha 1)
  have hm_prod_ne0 : q * m ≠ 0 := Nat.mul_ne_zero (by omega) hm_ne0
  have hm_gt1 : 1 < q * m := one_lt_of_ne_zero_adm hm_prod_ne0 hm_adm
  -- `T <= q * m`, so `c <= m`
  have hTle : T ≤ q * m := by
    by_contra h
    exact hTmin (q * m) hm_adm hm_gt1 (by omega) (dvd_mul_right q m)
  have hcm : c ≤ m := by
    rw [hTeq] at hTle
    exact Nat.le_of_mul_le_mul_left hTle hq.pos
  have hcpos : 0 < c := Nat.pos_of_dvd_of_pos ⟨q, by rw [hTeq, mul_comm]⟩ hTpos
  have hcne : c ≠ m := by
    intro heq
    have hqc_atom : IsAtom a (q * c) := by rw [heq]; exact hm_atom
    exact hqc_atom.2 c ⟨q, by rw [mul_comm]⟩ (by nlinarith [hq.two_le, hcpos]) hcadm
  have hclt : c < m := lt_of_le_of_ne hcm hcne
  have hc2 : 2 ≤ c := by
    rcases Nat.lt_or_ge c 2 with h | h
    · have hc1 : c = 1 := by omega
      have h1 := hcadm 0
      rw [hc1, Nat.gcd_one_left] at h1
      omega
    · exact h
  have hm3 : 3 ≤ m := by omega
  -- `m <= a 0` by the descent
  have hmD : m ≤ a 0 := by
    by_contra h
    have hlt : a 0 < m := by omega
    obtain ⟨m', hm'lt, hm'le, hm'cop, hm'atom⟩ := descend ha hH' hq hqD hm_atom hlt
    have hle := hm_least m' hm'atom
    omega
  -- `m` is not admissible
  have hm_notadm : ¬ Adm a m :=
    hm_atom.2 m ⟨q, by rw [mul_comm]⟩ (by nlinarith [hq.two_le, hm3])
  -- `u = a N` : the first term coprime to `m`
  have hexu : ∃ n : ℕ, Nat.gcd m (a n) = 1 := by
    by_contra hcon
    apply hm_notadm
    intro n
    rcases Nat.lt_or_ge 1 (Nat.gcd m (a n)) with h | h
    · exact h
    · exfalso
      apply hcon
      have hpos : 0 < Nat.gcd m (a n) := Nat.gcd_pos_of_pos_right _ (by have := ha.1 n; omega)
      exact ⟨n, by omega⟩
  set N : ℕ := Nat.find hexu with hNdef
  have hu_gcd : Nat.gcd m (a N) = 1 := Nat.find_spec hexu
  have hbefore : ∀ i : ℕ, i < N → 1 < Nat.gcd m (a i) := by
    intro i hi
    rcases Nat.lt_or_ge 1 (Nat.gcd m (a i)) with h | h
    · exact h
    · exfalso
      have hpos : 0 < Nat.gcd m (a i) := Nat.gcd_pos_of_pos_right _ (by have := ha.1 i; omega)
      have heq : Nat.gcd m (a i) = 1 := by omega
      exact Nat.find_min hexu hi heq
  have hu_adm : Adm a (a N) := term_adm ha N
  have hu_gt1 : 1 < a N := ha.1 N
  -- Claim 1: every multiple `m * k` in `(a 0, a N)` is a term
  have hterm : ∀ k : ℕ, a 0 < m * k → m * k < a N → ∃ j : ℕ, m * k = a j := by
    intro k hkD hkU
    by_contra hcon
    have hxadm : ¬ Adm a (m * k) := by
      intro hx
      obtain ⟨j, hj⟩ := hH' (m * k) hx hkD
      exact hcon ⟨j, hj⟩
    obtain ⟨i, hilt, higcd⟩ := exists_coprime_term_lt ha hkD hxadm
    have hiN : i < N := by
      by_contra h
      have hle : N ≤ i := by omega
      have hmono : a N ≤ a i := mono ha hle
      omega
    have h1 := hbefore i hiN
    have h2 : 1 < Nat.gcd (m * k) (a i) := by
      have hpos : 0 < Nat.gcd (m * k) (a i) :=
        Nat.gcd_pos_of_pos_right _ (by have := ha.1 i; omega)
      have hdvd : Nat.gcd m (a i) ∣ Nat.gcd (m * k) (a i) :=
        Nat.dvd_gcd ((Nat.gcd_dvd_left m (a i)).trans (dvd_mul_right m k))
          (Nat.gcd_dvd_right m (a i))
      exact lt_of_lt_of_le h1 (Nat.le_of_dvd hpos hdvd)
    rw [higcd] at h2
    omega
  -- Claim 2: those `k` share a prime with `u`
  have hrun : ∀ k : ℕ, a 0 < m * k → m * k < a N → 1 < Nat.gcd k (a N) := by
    intro k hkD hkU
    obtain ⟨j, hj⟩ := hterm k hkD hkU
    have hxadm : Adm a (m * k) := by rw [hj]; exact term_adm ha j
    have hmeet : 1 < Nat.gcd (m * k) (a N) := hxadm N
    obtain ⟨p, hp, hpd⟩ :=
      Nat.exists_prime_and_dvd (n := Nat.gcd (m * k) (a N)) (by omega)
    have hpu : p ∣ a N := hpd.trans (Nat.gcd_dvd_right _ _)
    have hpx : p ∣ m * k := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpk : p ∣ k := by
      rcases (hp.dvd_mul).mp hpx with h | h
      · have hpg : p ∣ Nat.gcd m (a N) := Nat.dvd_gcd h hpu
        rw [hu_gcd] at hpg
        exact absurd hpg hp.not_dvd_one
      · exact h
    exact lt_of_lt_of_le hp.one_lt
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by have := ha.1 N; omega))
        (Nat.dvd_gcd hpk hpu))
  -- Claim 3: no power of `m` lies in `(a 0, a N)`
  have hpow : ∀ j : ℕ, 1 ≤ j → m ^ j ≤ a 0 ∨ a N ≤ m ^ j := by
    intro j hj
    by_contra h
    push_neg at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hk : m * m ^ j' = m ^ (j' + 1) := by rw [pow_succ']
    have hr := hrun (m ^ j') (by rw [hk]; exact h1) (by rw [hk]; exact h2)
    have hc : Nat.Coprime m (a N) := by
      rw [Nat.coprime_iff_gcd_eq_one]; exact hu_gcd
    have hc' : Nat.Coprime (m ^ j') (a N) := hc.pow_left j'
    have hone : Nat.gcd (m ^ j') (a N) = 1 := Nat.coprime_iff_gcd_eq_one.mp hc'
    omega
  -- hence `u <= m * a 0`
  have hexj : ∃ j : ℕ, a N ≤ m ^ j := by
    refine ⟨a N, ?_⟩
    have h2 : 2 ≤ m := by omega
    have h3 : a N < 2 ^ (a N) := Nat.lt_two_pow_self
    have h4 : 2 ^ (a N) ≤ m ^ (a N) := Nat.pow_le_pow_left h2 (a N)
    omega
  set j₀ : ℕ := Nat.find hexj with hj₀def
  have hj₀spec : a N ≤ m ^ j₀ := Nat.find_spec hexj
  have hj₀min : ∀ i : ℕ, i < j₀ → ¬ (a N ≤ m ^ i) := fun i hi => Nat.find_min hexj hi
  have hj₀pos : 0 < j₀ := by
    rcases Nat.eq_zero_or_pos j₀ with h | h
    · exfalso
      rw [h] at hj₀spec
      simp at hj₀spec
      omega
    · exact h
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : ℕ, j₀ = j₁ + 1 := ⟨j₀ - 1, by omega⟩
  have hj₁lt : m ^ j₁ < a N := by
    by_contra h
    exact hj₀min j₁ (by omega) (by omega)
  have hj₁le : m ^ j₁ ≤ a 0 := by
    rcases Nat.eq_zero_or_pos j₁ with h | h
    · rw [h, pow_zero]; omega
    · rcases hpow j₁ h with h2 | h2
      · exact h2
      · omega
  have hbound : a N ≤ m * a 0 := by
    have h1 : m ^ j₀ = m * m ^ j₁ := by rw [hj₁, pow_succ']
    rw [h1] at hj₀spec
    exact le_trans hj₀spec (Nat.mul_le_mul_left m hj₁le)
  -- `u` is q-divisible
  have hqN : q ∣ a N := by
    by_contra h
    have hr := qfree_meets_cofactor ha hH' hm_adm hq hqD (dvd_mul_right q m) hu_adm h
    rw [Nat.mul_div_cancel_left m hq.pos] at hr
    rw [Nat.gcd_comm] at hu_gcd
    omega
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : ℕ, a N = q * u₁ := hqN
  have hu₁pos : 0 < u₁ := by
    rcases Nat.eq_zero_or_pos u₁ with h | h
    · rw [h, Nat.mul_zero] at hu₁
      omega
    · exact h
  have hu₁lt : u₁ < m := by
    have h2 : q * u₁ ≤ m * a 0 := by rw [← hu₁]; exact hbound
    nlinarith [h2, hqD, hu₁pos, hcpos]
  -- an atom `f | u` is q-divisible
  obtain ⟨f, hf_atom, hf_dvd⟩ := exists_atom_dvd ha hu_adm hu_gt1
  have hf_ne0 : f ≠ 0 := by
    rintro rfl
    exact hf_atom.2 (a 1) (Nat.dvd_zero _) (by have := ha.1 1; omega) (term_adm ha 1)
  have hf_gt1 : 1 < f := one_lt_of_ne_zero_adm hf_ne0 hf_atom.1
  have hf_q : q ∣ f := by
    by_contra h
    have hr := qfree_meets_cofactor ha hH' hm_adm hq hqD (dvd_mul_right q m) hf_atom.1 h
    rw [Nat.mul_div_cancel_left m hq.pos] at hr
    have hd : Nat.gcd f m ∣ Nat.gcd (a N) m :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left f m).trans hf_dvd) (Nat.gcd_dvd_right f m)
    rw [Nat.gcd_comm (a N) m, hu_gcd] at hd
    have hone : Nat.gcd f m = 1 := Nat.dvd_one.mp hd
    omega
  have hfq_exists : ∃ f' : ℕ, f = q * f' := hf_q
  obtain ⟨f', hf'⟩ := hfq_exists
  -- `f' | u₁`
  have hf'_dvd : f' ∣ u₁ := by
    obtain ⟨t, ht⟩ := hf_dvd
    have h1 : q * (f' * t) = q * u₁ := by
      rw [← hu₁, ht, hf']; ring
    exact ⟨t, (Nat.eq_of_mul_eq_mul_left hq.pos h1).symm⟩
  have hf'_lt : f' < f := by
    have hpos : 0 < f' := Nat.pos_of_dvd_of_pos hf'_dvd hu₁pos
    rw [hf']
    nlinarith [hq.two_le, hpos]
  -- `f'` is not admissible (proper divisor of the atom `f`)
  have hf'_notadm : ¬ Adm a f' :=
    hf_atom.2 f' ⟨q, by rw [hf', mul_comm]⟩ (by omega)
  -- but it is a q-atom cofactor with `c < f' < m`
  have hf'_gt_c : c < f' := by
    have hle : c ≤ f' := by
      have hTle' : T ≤ f := by
        by_contra h
        exact hTmin f hf_atom.1 hf_gt1 (by omega) hf_q
      rw [hTeq] at hTle'
      rw [hf'] at hTle'
      exact Nat.le_of_mul_le_mul_left hTle' hq.pos
    have hne : c ≠ f' := by
      intro h
      exact hf'_notadm (h ▸ hcadm)
    omega
  have hf'_lt_m : f' < m := by
    have hle : f' ≤ u₁ := Nat.le_of_dvd hu₁pos hf'_dvd
    omega
  exact absurd (hm_least f' (by rw [← hf']; exact hf_atom)) (by omega)
