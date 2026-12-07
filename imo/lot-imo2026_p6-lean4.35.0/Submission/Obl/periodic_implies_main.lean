import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.periodic_implies_main`

Assume every admissible number `b` (one with `1 < gcd b (a n)` for every `n`) has a prime
`p ≤ a 0` dividing both `b` and every term of `a`.  Put `M := (a 0)!`.  Then admissibility is
`M`-periodic, so it depends only on the residue modulo `M`; the number `T` of admissible residues
is positive, and the sequence `a` advances through the admissible numbers, so
`a (n + T) = a n + M` for every `n`.
-/

namespace Submission.Obl.periodic_implies_main

open scoped Classical

/-- `Adm a b` says that `b` has a common factor `> 1` with every term of `a`. -/
def Adm (a : ℕ → ℕ) (b : ℕ) : Prop := ∀ n : ℕ, 1 < Nat.gcd b (a n)

/-- `Mfact a` is `(a 0)!`, the modulus of periodicity. -/
def Mfact (a : ℕ → ℕ) : ℕ := Nat.factorial (a 0)

lemma Mfact_pos (a : ℕ → ℕ) : 0 < Mfact a := Nat.factorial_pos _

lemma prime_dvd_Mfact {a : ℕ → ℕ} {p : ℕ} (hp : Nat.Prime p) (hpD : p ≤ a 0) :
    p ∣ Mfact a :=
  Nat.dvd_factorial hp.pos hpD

section Valid

variable {a : ℕ → ℕ}

/-- `a` is strictly increasing. -/
lemma a_strictMono (ha : IsValidSeq a) : StrictMono a :=
  strictMono_nat_of_lt_succ fun n => (ha.2 n).1

/-- Every term of the sequence is admissible. -/
lemma adm_term (ha : IsValidSeq a) (n : ℕ) : Adm a (a n) := by
  intro m
  rcases Nat.lt_trichotomy n m with h | h | h
  · have h' := (ha.2 (m - 1)).2.1 n (by omega)
    rwa [show m - 1 + 1 = m by omega, Nat.gcd_comm] at h'
  · subst h
    rw [Nat.gcd_self]
    exact ha.1 n
  · have h' := (ha.2 (n - 1)).2.1 m (by omega)
    rwa [show n - 1 + 1 = n by omega] at h'

/-- `0` is admissible (`gcd 0 (a n) = a n > 1`). -/
lemma adm_zero (ha : IsValidSeq a) : Adm a 0 := by
  intro n
  rw [Nat.gcd_zero_left]
  exact ha.1 n

/-- `a (n+1)` is the least admissible number strictly above `a n`. -/
lemma least_adm_succ (ha : IsValidSeq a) (n : ℕ) :
    Adm a (a (n + 1)) ∧ a n < a (n + 1) ∧
      ∀ b : ℕ, Adm a b → a n < b → a (n + 1) ≤ b := by
  refine ⟨adm_term ha (n + 1), (ha.2 n).1, ?_⟩
  intro b hb hlt
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨i, hi, hgcd⟩ := (ha.2 n).2.2 b hlt hcon
  have hgi := hb i
  rw [hgcd] at hgi
  exact absurd hgi (by norm_num)

end Valid

section Periodic

variable {a : ℕ → ℕ}

/-- Under `hsp`, admissibility is exactly divisibility by small primes term by term. -/
lemma adm_iff_ex (ha : IsValidSeq a)
    (hsp : ∀ b : ℕ, Adm a b → ∀ n : ℕ, ∃ p : ℕ, Nat.Prime p ∧ p ≤ a 0 ∧ p ∣ b ∧ p ∣ a n)
    (b : ℕ) :
    Adm a b ↔ ∀ n : ℕ, ∃ p : ℕ, Nat.Prime p ∧ p ≤ a 0 ∧ p ∣ b ∧ p ∣ a n := by
  constructor
  · intro hb n
    exact hsp b hb n
  · intro h n
    obtain ⟨p, hp, hpD, hpb, hpa⟩ := h n
    have hpg : p ∣ Nat.gcd b (a n) := Nat.dvd_gcd hpb hpa
    have hpos : 0 < Nat.gcd b (a n) :=
      Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right b (a n)) (by have := ha.1 n; omega)
    exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hpos hpg)

/-- Admissibility is `M = (a 0)!`-periodic. -/
lemma adm_add_Mfact (ha : IsValidSeq a)
    (hsp : ∀ b : ℕ, Adm a b → ∀ n : ℕ, ∃ p : ℕ, Nat.Prime p ∧ p ≤ a 0 ∧ p ∣ b ∧ p ∣ a n)
    (b : ℕ) : Adm a b ↔ Adm a (b + Mfact a) := by
  rw [adm_iff_ex ha hsp b, adm_iff_ex ha hsp (b + Mfact a)]
  constructor
  · rintro h n
    obtain ⟨p, hp, hpD, hpb, hpa⟩ := h n
    exact ⟨p, hp, hpD, (Nat.dvd_add_left (prime_dvd_Mfact hp hpD)).mpr hpb, hpa⟩
  · rintro h n
    obtain ⟨p, hp, hpD, hpbM, hpa⟩ := h n
    exact ⟨p, hp, hpD, (Nat.dvd_add_left (prime_dvd_Mfact hp hpD)).mp hpbM, hpa⟩

/-- Admissibility depends only on the residue modulo `M = (a 0)!`. -/
lemma adm_mod (ha : IsValidSeq a)
    (hsp : ∀ b : ℕ, Adm a b → ∀ n : ℕ, ∃ p : ℕ, Nat.Prime p ∧ p ≤ a 0 ∧ p ∣ b ∧ p ∣ a n)
    (b : ℕ) : Adm a b ↔ Adm a (b % Mfact a) := by
  have hM : 0 < Mfact a := Mfact_pos a
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    rcases lt_or_ge b (Mfact a) with h | h
    · rw [Nat.mod_eq_of_lt h]
    · have hb : b - Mfact a + Mfact a = b := Nat.sub_add_cancel h
      have h1 : Adm a b ↔ Adm a (b - Mfact a) := by
        have h := adm_add_Mfact ha hsp (b - Mfact a)
        rw [hb] at h
        exact h.symm
      have h2 : Adm a (b - Mfact a) ↔ Adm a ((b - Mfact a) % Mfact a) :=
        ih (b - Mfact a) (by omega)
      have hmod : (b - Mfact a) % Mfact a = b % Mfact a := by
        conv_rhs => rw [← hb]
        rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
      rw [h1, h2, hmod]

end Periodic

/-- `shiftTo a b r` is the unique integer in `(b, b + M]` whose residue modulo
`M = (a 0)!` is `r`, for `r < M`. -/
def shiftTo (a : ℕ → ℕ) (b r : ℕ) : ℕ :=
  b + 1 + ((r + Mfact a - (b + 1) % Mfact a) % Mfact a)

lemma shiftTo_mem {a : ℕ → ℕ} (b r : ℕ) (hr : r < Mfact a) :
    shiftTo a b r ∈ Finset.Icc (b + 1) (b + Mfact a) := by
  rw [Finset.mem_Icc]
  unfold shiftTo
  have hM := Mfact_pos a
  have hlt := Nat.mod_lt (r + Mfact a - (b + 1) % Mfact a) hM
  constructor
  · exact Nat.le_add_right _ _
  · omega

lemma shiftTo_mod {a : ℕ → ℕ} (b r : ℕ) (hr : r < Mfact a) :
    shiftTo a b r % Mfact a = r := by
  have hM := Mfact_pos a
  unfold shiftTo
  set u := (b + 1) % Mfact a with hu
  set d := (r + Mfact a - u) % Mfact a with hd
  have hult : u < Mfact a := by rw [hu]; exact Nat.mod_lt _ hM
  have hdlt : d < Mfact a := by rw [hd]; exact Nat.mod_lt _ hM
  have hdmod : d ≡ r + Mfact a - u [MOD Mfact a] := by
    rw [hd]; exact Nat.mod_modEq _ _
  have h1 : (b + 1 + d) % Mfact a = (u + d) % Mfact a := by
    rw [Nat.add_mod, ← hu, Nat.mod_eq_of_lt hdlt]
  have h2 : u + d ≡ u + (r + Mfact a - u) [MOD Mfact a] := hdmod.add_left u
  have h3 : u + (r + Mfact a - u) = r + Mfact a := by omega
  have h4 : r + Mfact a ≡ r [MOD Mfact a] := Nat.add_modEq_right
  have h5 : (u + d) % Mfact a = r % Mfact a := (h3 ▸ h2).trans h4
  rw [h1]
  rwa [Nat.mod_eq_of_lt hr] at h5

/-- The admissible numbers in the window `(b, b + M]` correspond bijectively to the admissible
residues modulo `M`. -/
lemma card_adm_Icc {a : ℕ → ℕ} (ha : IsValidSeq a)
    (hsp : ∀ b : ℕ, Adm a b → ∀ n : ℕ, ∃ p : ℕ, Nat.Prime p ∧ p ≤ a 0 ∧ p ∣ b ∧ p ∣ a n)
    (b : ℕ) :
    ((Finset.Icc (b + 1) (b + Mfact a)).filter (Adm a)).card
      = ((Finset.range (Mfact a)).filter (Adm a)).card := by
  classical
  have hM : 0 < Mfact a := Mfact_pos a
  refine Finset.card_bij' (fun x _ => x % Mfact a) (fun r _ => shiftTo a b r) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt _ hM, (adm_mod ha hsp x).mp (Finset.mem_filter.mp hx).2⟩
  · intro r hr
    rw [Finset.mem_filter] at hr
    rw [Finset.mem_filter]
    refine ⟨shiftTo_mem b r (Finset.mem_range.mp hr.1), ?_⟩
    rw [adm_mod ha hsp (shiftTo a b r), shiftTo_mod b r (Finset.mem_range.mp hr.1)]
    exact hr.2
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_Icc] at hx
    have hxIcc : b + 1 ≤ x ∧ x ≤ b + Mfact a := hx.1
    have hjmem : shiftTo a b (x % Mfact a) ∈ Finset.Icc (b + 1) (b + Mfact a) :=
      shiftTo_mem b (x % Mfact a) (Nat.mod_lt _ hM)
    have hjmod : shiftTo a b (x % Mfact a) % Mfact a = x % Mfact a :=
      shiftTo_mod b (x % Mfact a) (Nat.mod_lt _ hM)
    have hmod : x ≡ shiftTo a b (x % Mfact a) [MOD Mfact a] := hjmod.symm
    rw [Finset.mem_Icc] at hjmem
    have h1 : x ≤ shiftTo a b (x % Mfact a) :=
      Nat.ModEq.le_of_lt_add hmod (by
        have hlt : b < shiftTo a b (x % Mfact a) := Nat.lt_of_succ_le hjmem.1
        exact lt_of_le_of_lt hxIcc.2 (Nat.add_lt_add_right hlt _))
    have h2 : shiftTo a b (x % Mfact a) ≤ x :=
      Nat.ModEq.le_of_lt_add (Nat.ModEq.symm hmod) (by
        have hlt : b < x := Nat.lt_of_succ_le hxIcc.1
        exact lt_of_le_of_lt hjmem.2 (Nat.add_lt_add_right hlt _))
    omega
  · intro r hr
    rw [Finset.mem_filter] at hr
    exact shiftTo_mod b r (Finset.mem_range.mp hr.1)

/-- The admissible numbers in `(a n, a (n+k)]` are exactly `k` in number. -/
lemma card_adm_window {a : ℕ → ℕ} (ha : IsValidSeq a) (n k : ℕ) :
    ((Finset.Icc (a n + 1) (a (n + k))).filter (Adm a)).card = k := by
  classical
  induction k with
  | zero =>
    have hempty : Finset.Icc (a n + 1) (a (n + 0)) = ∅ :=
      Finset.Icc_eq_empty_of_lt (by simp)
    rw [hempty, Finset.filter_empty, Finset.card_empty]
  | succ k ih =>
    have hstep :
        (Finset.Icc (a n + 1) (a (n + (k + 1)))).filter (Adm a)
          = (Finset.Icc (a n + 1) (a (n + k))).filter (Adm a) ∪ {a (n + k + 1)} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, hAdm⟩
        by_cases hx : x ≤ a (n + k)
        · exact Or.inl ⟨⟨h1, hx⟩, hAdm⟩
        · right
          have hlt : a (n + k) < x := by omega
          have hle := (least_adm_succ ha (n + k)).2.2 x hAdm hlt
          show x = a (n + k + 1)
          have h2' : x ≤ a (n + k + 1) := h2
          omega
      · rintro (⟨⟨h1, h2⟩, hAdm⟩ | rfl)
        · refine ⟨⟨h1, ?_⟩, hAdm⟩
          show x ≤ a (n + k + 1)
          have hmono : a (n + k) < a (n + k + 1) := (a_strictMono ha) (by omega)
          omega
        · refine ⟨⟨?_, le_rfl⟩, adm_term ha (n + k + 1)⟩
          show a n + 1 ≤ a (n + k + 1)
          have hmono : a n < a (n + k + 1) := (a_strictMono ha) (by omega)
          omega
    have hdisj :
        Disjoint ((Finset.Icc (a n + 1) (a (n + k))).filter (Adm a)) {a (n + k + 1)} := by
      rw [Finset.disjoint_left]
      intro x hx hx2
      rw [Finset.mem_filter, Finset.mem_Icc] at hx
      rw [Finset.mem_singleton] at hx2
      have hmono := (a_strictMono ha) (show n + k < n + k + 1 by omega)
      omega
    rw [hstep, Finset.card_union_of_disjoint hdisj, ih, Finset.card_singleton]

end Submission.Obl.periodic_implies_main

open Submission.Obl.periodic_implies_main in
theorem Submission.periodic_implies_main :
    ∀ a : ℕ → ℕ, IsValidSeq a →
      (∀ b : ℕ, (∀ n : ℕ, 1 < Nat.gcd b (a n)) →
        ∀ n : ℕ, ∃ p : ℕ, Nat.Prime p ∧ p ≤ a 0 ∧ p ∣ b ∧ p ∣ a n) →
      ∃ T L : ℕ, 0 < T ∧ 0 < L ∧ ∀ n : ℕ, a (n + T) = a n + L := by
  intro a ha hsp
  classical
  let T : ℕ := ((Finset.range (Mfact a)).filter (fun r => Adm a r)).card
  have hT : 0 < T :=
    Finset.card_pos.mpr
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Mfact_pos a), adm_zero ha⟩⟩
  refine ⟨T, Mfact a, hT, Mfact_pos a, ?_⟩
  intro n
  have h1 : ((Finset.Icc (a n + 1) (a (n + T))).filter (Adm a)).card = T :=
    card_adm_window ha n T
  have h2 : ((Finset.Icc (a n + 1) (a n + Mfact a)).filter (Adm a)).card = T :=
    card_adm_Icc ha hsp (a n)
  have hC : a (n + T) ∈ (Finset.Icc (a n + 1) (a (n + T))).filter (Adm a) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, le_rfl⟩, adm_term ha (n + T)⟩
    have hmono := (a_strictMono ha) (show n < n + T by omega)
    omega
  have hD : a n + Mfact a ∈ (Finset.Icc (a n + 1) (a n + Mfact a)).filter (Adm a) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.add_le_add_left (Mfact_pos a) (a n), le_rfl⟩, ?_⟩
    exact (adm_add_Mfact ha hsp (a n)).mp (adm_term ha n)
  have hle1 : a (n + T) ≤ a n + Mfact a := by
    by_contra hcon
    rw [not_le] at hcon
    have hsub : (Finset.Icc (a n + 1) (a n + Mfact a)).filter (Adm a)
        ⊆ ((Finset.Icc (a n + 1) (a (n + T))).filter (Adm a)).erase (a (n + T)) := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_Icc] at hx
      rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨by omega, ⟨⟨hx.1.1, by omega⟩, hx.2⟩⟩
    have hcard := Finset.card_le_card hsub
    rw [h2, Finset.card_erase_of_mem hC, h1] at hcard
    omega
  have hle2 : a n + Mfact a ≤ a (n + T) := by
    by_contra hcon
    rw [not_le] at hcon
    have hsub : (Finset.Icc (a n + 1) (a (n + T))).filter (Adm a)
        ⊆ ((Finset.Icc (a n + 1) (a n + Mfact a)).filter (Adm a)).erase (a n + Mfact a) := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_Icc] at hx
      rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨by omega, ⟨⟨hx.1.1, by omega⟩, hx.2⟩⟩
    have hcard := Finset.card_le_card hsub
    rw [h1, Finset.card_erase_of_mem hD, h2] at hcard
    omega
  exact le_antisymm hle1 hle2
