import Mathlib
import ChallengeDeps

/-!
# Atoms of the greedy admissible set, and a descent on large-prime atoms

For a valid sequence `a` (`IsValidSeq a`), call `b` **admissible** when it shares a factor `> 1`
with every term (`Adm a b`), and an **atom** when it is admissible and no proper divisor is.
This module proves the structural facts used to exclude two atoms sharing exactly one prime
larger than `a 0`:

* `exists_atom_dvd`: every admissible `b > 1` is a multiple of an atom;
* `adm_iff_meets_atoms`: `Adm a b ↔ b` meets every atom (so the admissible numbers are exactly
  the hitting sets of the atom family, and the atoms are its minimal hitting sets);
* `atoms_pairwise`: any two atoms share a factor `> 1`;
* `atom_squarefree`: atoms are squarefree;
* `descend`: the descent lemma. If `q > a 0` is prime and `q * m` is an atom with `m > a 0`, then
  there is another atom `q * m'` with `m' < m` (indeed `m' ≤ m / q`) and `m'` coprime to `m`.

The descent is the key input for the exclusion: applied to the least cofactor of a prime
`q > a 0` it shows that least cofactor is `< q` and, when all such cofactors are `≥ c`, at most
`a 0`; iterating it traps the cofactors in a finite window.

Adapted from: here:o009 (the multiplicativity trick).
-/

set_option linter.unusedVariables false

namespace Submission.Lib.AtomDescent

/-- `Adm a b`: `b` shares a factor `> 1` with every term of the sequence. -/
def Adm (a : ℕ → ℕ) (b : ℕ) : Prop := ∀ n : ℕ, 1 < Nat.gcd b (a n)

/-- `IsAtom a f`: `f` is admissible and no proper divisor of it is admissible. -/
def IsAtom (a : ℕ → ℕ) (f : ℕ) : Prop :=
  Adm a f ∧ ∀ g : ℕ, g ∣ f → g ≠ f → ¬ Adm a g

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

/-- Every term of a valid sequence is admissible. -/
lemma term_adm {a : ℕ → ℕ} (ha : IsValidSeq a) (n : ℕ) : Adm a (a n) := by
  intro k
  rcases Nat.lt_or_ge k n with hlt | hge
  · obtain ⟨j, hj⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have h := (ha.2 j).2.1 k (by omega)
    rw [hj]
    exact h
  · rcases Nat.eq_or_lt_of_le hge with heq | hgt
    · rw [heq]
      rw [Nat.gcd_self]
      exact ha.1 k
    · obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have h := (ha.2 j).2.1 n (by omega)
      rw [hj, Nat.gcd_comm]
      exact h

/-- An admissible nonzero number exceeds `1`. -/
lemma one_lt_of_ne_zero_adm {a : ℕ → ℕ} {b : ℕ} (hb0 : b ≠ 0) (hb : Adm a b) : 1 < b := by
  have h := hb 0
  have hle : Nat.gcd b (a 0) ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) (Nat.gcd_dvd_left b (a 0))
  omega

/-- The sequence is monotone. -/
lemma mono {a : ℕ → ℕ} (ha : IsValidSeq a) : ∀ {i j : ℕ}, i ≤ j → a i ≤ a j := by
  intro i j h
  induction j with
  | zero =>
      have hi : i = 0 := Nat.le_zero.mp h
      subst hi
      exact le_rfl
  | succ j ih =>
      rcases Nat.eq_or_lt_of_le h with heq | hlt
      · subst heq
        exact le_rfl
      · have hij : i ≤ j := by omega
        have h1 : a i ≤ a j := ih hij
        have h2 : a j < a (j + 1) := (ha.2 j).1
        omega

/-- The sequence grows at least linearly. -/
lemma le_add {a : ℕ → ℕ} (ha : IsValidSeq a) : ∀ n : ℕ, a 0 + n ≤ a n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have h := (ha.2 n).1
      omega

/-- If `b > a 0` is not admissible, some term below `b` is coprime to it. -/
lemma exists_coprime_term_lt {a : ℕ → ℕ} (ha : IsValidSeq a) {b : ℕ}
    (hbD : a 0 < b) (hb : ¬ Adm a b) :
    ∃ n : ℕ, a n < b ∧ Nat.gcd b (a n) = 1 := by
  classical
  have hlow := le_add ha
  have hex : ∃ n : ℕ, b < a n := ⟨b + 1, by have := hlow (b + 1); omega⟩
  set n : ℕ := Nat.find hex with hn
  have hspec : b < a n := Nat.find_spec hex
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h] at hspec
      omega
    · exact h
  have hprev : a (n - 1) ≤ b := by
    have hnot := Nat.find_min hex (m := n - 1) (by omega)
    omega
  have hne : a (n - 1) ≠ b := by
    intro h
    exact hb (h ▸ term_adm ha (n - 1))
  have hlt : a (n - 1) < b := Nat.lt_of_le_of_ne hprev hne
  have hn_eq : n - 1 + 1 = n := by omega
  have hmin := (ha.2 (n - 1)).2.2 b hlt (by rw [hn_eq]; exact hspec)
  obtain ⟨i, hi, hg⟩ := hmin
  exact ⟨i, lt_of_le_of_lt (mono ha hi) hlt, hg⟩

/-- Every admissible `b > 1` is a multiple of an atom. -/
lemma exists_atom_dvd {a : ℕ → ℕ} (ha : IsValidSeq a) {b : ℕ} (hb : Adm a b) (hb1 : 1 < b) :
    ∃ f : ℕ, IsAtom a f ∧ f ∣ b := by
  classical
  have hex : ∃ g : ℕ, g ∣ b ∧ Adm a g := ⟨b, dvd_rfl, hb⟩
  set f : ℕ := Nat.find hex with hf
  have hfspec : f ∣ b ∧ Adm a f := Nat.find_spec hex
  have hfmin : ∀ g : ℕ, g ∣ b → Adm a g → f ≤ g := fun g h1 h2 => Nat.find_min' hex ⟨h1, h2⟩
  have hfpos : 0 < f := Nat.pos_of_dvd_of_pos hfspec.1 (by omega)
  refine ⟨f, ⟨hfspec.2, ?_⟩, hfspec.1⟩
  intro g hg hgne hgadm
  have hgle : g ≤ f := Nat.le_of_dvd hfpos hg
  have hfle : f ≤ g := hfmin g (hg.trans hfspec.1) hgadm
  have hglt : g < f := by omega
  exact Nat.find_min hex hglt ⟨hg.trans hfspec.1, hgadm⟩

/-- **Multiplicativity trick.** If `d` is admissible, `q > a 0` is prime, `q ∣ d`, `u` is
admissible and `q ∤ u`, then `u` shares a factor `> 1` with `d / q`. -/
lemma qfree_meets_cofactor {a : ℕ → ℕ} (ha : IsValidSeq a)
    (hH : ∀ b : ℕ, Adm a b → a 0 < b → ∃ m : ℕ, b = a m)
    {d q : ℕ} (hd : Adm a d) (hq : Nat.Prime q) (hDq : a 0 < q) (hqd : q ∣ d)
    {u : ℕ} (hu : Adm a u) (hqu : ¬ q ∣ u) :
    1 < Nat.gcd u (d / q) := by
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · subst hd0
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hqu (dvd_zero q)
    have h1 : 1 < Nat.gcd u (a 0) := hu 0
    have h2 : Nat.gcd u (a 0) ≤ u :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) (Nat.gcd_dvd_left u (a 0))
    simp only [Nat.zero_div, Nat.gcd_zero_right]
    omega
  · have hdq : q * (d / q) = d := Nat.mul_div_cancel' hqd
    have hdqne : d / q ≠ 0 := by
      intro h
      rw [h, Nat.mul_zero] at hdq
      omega
    have hdqpos : 0 < d / q := Nat.pos_of_ne_zero hdqne
    have hDd : a 0 < d := by
      have hqd_le : q ≤ d := by
        rw [← hdq]
        calc q = q * 1 := (Nat.mul_one q).symm
          _ ≤ q * (d / q) := Nat.mul_le_mul_left q hdqpos
      omega
    obtain ⟨t, ht⟩ := hH d hd hDd
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hqu (dvd_zero q)
    have hu1 : 0 < u := Nat.pos_of_ne_zero hu0
    set M : ℕ := u * (d / q) with hMdef
    set k : ℕ := M * (a 0 + 1) + 1 with hkdef
    have hMpos : 0 < M := by
      rw [hMdef]
      exact Nat.mul_pos hu1 hdqpos
    have hkM : Nat.gcd k M = 1 := by
      rw [hkdef]
      exact gcd_mul_add_one M (a 0 + 1)
    have hkgt : a 0 < k := by
      rw [hkdef]
      have h1 : 1 ≤ M := hMpos
      have h2 : a 0 + 1 ≤ M * (a 0 + 1) := by
        calc a 0 + 1 = 1 * (a 0 + 1) := (Nat.one_mul _).symm
          _ ≤ M * (a 0 + 1) := Nat.mul_le_mul_right _ h1
      omega
    have hk1 : 1 ≤ k := by omega
    have hkdadm : Adm a (k * d) := by
      have h := adm_mul ha hd hk1
      rwa [Nat.mul_comm] at h
    have hkdgt : a 0 < k * d := by
      calc a 0 < k := hkgt
        _ = k * 1 := (Nat.mul_one k).symm
        _ ≤ k * d := Nat.mul_le_mul_left k (by omega)
    obtain ⟨s, hs⟩ := hH (k * d) hkdadm hkdgt
    have hmeet : 1 < Nat.gcd u (k * d) := by
      rw [hs]
      exact hu s
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (n := Nat.gcd u (k * d)) (by omega)
    have hpu : p ∣ u := hpg.trans (Nat.gcd_dvd_left u (k * d))
    have hpkd : p ∣ k * d := hpg.trans (Nat.gcd_dvd_right u (k * d))
    have hpq : p ≠ q := by
      intro hpq
      rw [hpq] at hpu
      exact hqu hpu
    have hpk : ¬ p ∣ k := by
      intro hpk
      have hpM : p ∣ M := by
        rw [hMdef]
        exact dvd_mul_of_dvd_left hpu (d / q)
      have hdiv : p ∣ Nat.gcd k M := Nat.dvd_gcd hpk hpM
      rw [hkM] at hdiv
      exact hp.not_dvd_one hdiv
    have hpd : p ∣ d := by
      rcases hp.dvd_mul.mp hpkd with h | h
      · exact absurd h hpk
      · exact h
    have hpdq : p ∣ d / q := by
      have h : p ∣ q * (d / q) := by
        rw [hdq]
        exact hpd
      rcases hp.dvd_mul.mp h with h | h
      · rcases (Nat.dvd_prime hq).mp h with h1 | h1
        · exact absurd h1 hp.ne_one
        · exact absurd h1 hpq
      · exact h
    have hpos : 0 < Nat.gcd u (d / q) := Nat.gcd_pos_of_pos_right u hdqpos
    exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hpos (Nat.dvd_gcd hpu hpdq))

/-- **Characterisation.** `b` is admissible iff it meets every atom. -/
lemma adm_iff_meets_atoms {a : ℕ → ℕ} (ha : IsValidSeq a)
    (hH : ∀ b : ℕ, Adm a b → a 0 < b → ∃ m : ℕ, b = a m) (b : ℕ) :
    Adm a b ↔ ∀ f : ℕ, IsAtom a f → 1 < Nat.gcd b f := by
  constructor
  · intro hb f hf
    have hfne : f ≠ 0 := by
      rintro rfl
      exact hf.2 (a 1) (Nat.dvd_zero (a 1)) (by have := ha.1 1; omega) (term_adm ha 1)
    have hf2 : 2 ≤ f := by
      have := one_lt_of_ne_zero_adm hfne hf.1
      omega
    rcases Nat.eq_zero_or_pos b with hb0 | hbpos
    · subst hb0
      have := one_lt_of_ne_zero_adm hfne hf.1
      simpa using this
    · set k : ℕ := b * f * (a 0 + 1) + 1 with hkdef
      have hkN : Nat.gcd k (b * f) = 1 := by
        rw [hkdef]
        exact gcd_mul_add_one (b * f) (a 0 + 1)
      have hbf1 : 1 ≤ b * f := by
        have h1 : 1 ≤ b := by omega
        have h2 : 1 ≤ f := by omega
        exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      have hkgt : a 0 < k := by
        rw [hkdef]
        have h2 : a 0 + 1 ≤ b * f * (a 0 + 1) := by
          calc a 0 + 1 = 1 * (a 0 + 1) := (Nat.one_mul _).symm
            _ ≤ b * f * (a 0 + 1) := Nat.mul_le_mul_right _ hbf1
        omega
      have hk1 : 1 ≤ k := by omega
      have hfk_adm : Adm a (f * k) := adm_mul ha hf.1 hk1
      have hfk_gt : a 0 < f * k := by
        calc a 0 < k := hkgt
          _ = 1 * k := (Nat.one_mul k).symm
          _ ≤ f * k := Nat.mul_le_mul_right k (by omega : 1 ≤ f)
      obtain ⟨m, hm⟩ := hH (f * k) hfk_adm hfk_gt
      have hmeet : 1 < Nat.gcd b (f * k) := by
        rw [hm]
        exact hb m
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (n := Nat.gcd b (f * k)) (by omega)
      have hpb : p ∣ b := hpg.trans (Nat.gcd_dvd_left b (f * k))
      have hpfk : p ∣ f * k := hpg.trans (Nat.gcd_dvd_right b (f * k))
      have hpk : ¬ p ∣ k := by
        intro hpk
        have hpdv : p ∣ Nat.gcd k (b * f) := Nat.dvd_gcd hpk (hpb.mul_right f)
        rw [hkN] at hpdv
        exact hp.not_dvd_one hpdv
      have hpf : p ∣ f := by
        rcases hp.dvd_mul.mp hpfk with h | h
        · exact h
        · exact absurd h hpk
      have hpos : 0 < Nat.gcd b f := Nat.gcd_pos_of_pos_right b (by omega)
      exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hpos (Nat.dvd_gcd hpb hpf))
  · intro h n
    have hterm : Adm a (a n) := term_adm ha n
    have hn1 : 1 < a n := ha.1 n
    obtain ⟨f, hf, hfd⟩ := exists_atom_dvd ha hterm hn1
    have h1 : 1 < Nat.gcd b f := h f hf
    have hdown : Nat.gcd b f ∣ Nat.gcd b (a n) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left b f) ((Nat.gcd_dvd_right b f).trans hfd)
    have hpos : 0 < Nat.gcd b (a n) := Nat.gcd_pos_of_pos_right b (by omega)
    exact lt_of_lt_of_le h1 (Nat.le_of_dvd hpos hdown)

/-- Atoms are pairwise non-coprime. -/
lemma atoms_pairwise {a : ℕ → ℕ} (ha : IsValidSeq a)
    (hH : ∀ b : ℕ, Adm a b → a 0 < b → ∃ m : ℕ, b = a m) {f g : ℕ}
    (hf : IsAtom a f) (hg : IsAtom a g) : 1 < Nat.gcd f g :=
  (adm_iff_meets_atoms ha hH f).mp hf.1 g hg

/-- Atoms are squarefree: no prime square divides an atom. -/
lemma atom_squarefree {a : ℕ → ℕ} (ha : IsValidSeq a)
    (hH : ∀ b : ℕ, Adm a b → a 0 < b → ∃ m : ℕ, b = a m)
    {f p : ℕ} (hf : IsAtom a f) (hp : Nat.Prime p) (hpdvd : p * p ∣ f) : False := by
  classical
  have hfne : f ≠ 0 := by
    rintro rfl
    exact hf.2 (a 1) (Nat.dvd_zero (a 1)) (by have := ha.1 1; omega) (term_adm ha 1)
  obtain ⟨c, hc⟩ := hpdvd
  have hpf : p ∣ f := ⟨p * c, by rw [hc, mul_assoc]⟩
  set g : ℕ := f / p with hg
  have hfg : p * g = f := Nat.mul_div_cancel' hpf
  have hgpos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.mul_zero] at hfg
      omega
    · exact h
  have hgne : g ≠ f := by
    intro heq
    have h2 : 2 * g ≤ p * g := Nat.mul_le_mul_right g hp.two_le
    rw [hfg] at h2
    omega
  apply hf.2 g (Nat.div_dvd_of_dvd hpf) hgne
  intro n
  have h := hf.1 n
  obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd (n := Nat.gcd f (a n)) (by omega)
  have hlf : l ∣ f := hld.trans (Nat.gcd_dvd_left f (a n))
  have hlan : l ∣ a n := hld.trans (Nat.gcd_dvd_right f (a n))
  have hlg : l ∣ g := by
    by_cases hlp : l = p
    · have hgc : g = p * c := by
        rw [hg, hc, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
      rw [hlp, hgc]
      exact dvd_mul_right p c
    · rw [← hfg] at hlf
      rcases hl.dvd_mul.mp hlf with h1 | h1
      · rcases (Nat.dvd_prime hp).mp h1 with h2 | h2
        · exact absurd h2 hl.ne_one
        · exact absurd h2 hlp
      · exact h1
  have hpos : 0 < Nat.gcd g (a n) := Nat.gcd_pos_of_pos_right g (by have := ha.1 n; omega)
  exact lt_of_lt_of_le hl.one_lt (Nat.le_of_dvd hpos (Nat.dvd_gcd hlg hlan))

/-- **Descent lemma.** Let `q > a 0` be prime and `f = q * m` an atom with `m > a 0`. Then
there is another atom `q * m'` with `m' < m` (indeed `m' ≤ m / q`) and `m'` coprime to `m`. -/
lemma descend {a : ℕ → ℕ} (ha : IsValidSeq a)
    (hH : ∀ b : ℕ, Adm a b → a 0 < b → ∃ m : ℕ, b = a m)
    {q m : ℕ} (hq : Nat.Prime q) (hDq : a 0 < q)
    (hatom : IsAtom a (q * m)) (hmD : a 0 < m) :
    ∃ m' : ℕ, m' < m ∧ m' ≤ m / q ∧ Nat.Coprime m' m ∧ IsAtom a (q * m') := by
  classical
  have hq2 : 2 ≤ q := hq.two_le
  have hm2 : 2 ≤ m := by have := ha.1 0; omega
  -- `m` is a proper divisor of the atom `q * m`, hence not admissible
  have hmdvd : m ∣ q * m := ⟨q, by rw [mul_comm]⟩
  have hmne : m ≠ q * m := by
    have : q * m ≥ 2 * m := Nat.mul_le_mul_right m hq2
    omega
  have hmnot : ¬ Adm a m := hatom.2 m hmdvd hmne
  -- a term `t < m` coprime to `m`
  obtain ⟨i, hilt, higcd⟩ := exists_coprime_term_lt ha hmD hmnot
  have htadm : Adm a (a i) := term_adm ha i
  have ht1 : 1 < a i := ha.1 i
  obtain ⟨h, hhatom, hhdvd⟩ := exists_atom_dvd ha htadm ht1
  have hhadm : Adm a h := hhatom.1
  have hih : Nat.gcd h m = 1 := by
    have hd : Nat.gcd h m ∣ Nat.gcd (a i) m :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left h m).trans hhdvd) (Nat.gcd_dvd_right h m)
    have h1 : Nat.gcd (a i) m = 1 := by rw [Nat.gcd_comm]; exact higcd
    rw [h1] at hd
    exact Nat.dvd_one.mp hd
  by_cases hqh : q ∣ h
  · -- the witness atom is `q`-divisible: `h = q * (h / q)`
    have hheq : q * (h / q) = h := Nat.mul_div_cancel' hqh
    have hle : h ≤ a i := Nat.le_of_dvd (by omega) hhdvd
    have hlt : q * (h / q) < m := by
      rw [hheq]
      exact lt_of_le_of_lt hle hilt
    refine ⟨h / q, ?_, ?_, ?_, ?_⟩
    · -- `h / q < m`
      have h1 : h / q ≤ q * (h / q) := Nat.le_mul_of_pos_left (h / q) (by omega)
      omega
    · -- `h / q ≤ m / q`
      rw [Nat.le_div_iff_mul_le hq.pos]
      rw [mul_comm]
      omega
    · -- `h / q` is coprime to `m`
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd : Nat.gcd (h / q) m ∣ Nat.gcd (q * (h / q)) m :=
        Nat.dvd_gcd ((Nat.gcd_dvd_left (h / q) m).trans (Nat.dvd_mul_left (h / q) q))
          (Nat.gcd_dvd_right (h / q) m)
      rw [hheq, hih] at hd
      exact Nat.dvd_one.mp hd
    · -- `q * (h / q)` is the atom `h`
      rwa [hheq]
  · -- otherwise `h` is `q`-free and the multiplicativity trick contradicts `gcd h m = 1`
    exfalso
    have hkey : 1 < Nat.gcd h (q * m / q) :=
      qfree_meets_cofactor (a := a) (d := q * m) (q := q) (u := h)
        ha hH hatom.1 hq hDq (dvd_mul_right q m) hhadm hqh
    have hdiv : q * m / q = m := Nat.mul_div_cancel_left m hq.pos
    rw [hdiv] at hkey
    have hd : Nat.gcd h m ∣ Nat.gcd (a i) m :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left h m).trans hhdvd) (Nat.gcd_dvd_right h m)
    have h1 : Nat.gcd (a i) m = 1 := by rw [Nat.gcd_comm]; exact higcd
    rw [h1] at hd
    have h2 : Nat.gcd h m = 1 := Nat.dvd_one.mp hd
    omega

end Submission.Lib.AtomDescent
