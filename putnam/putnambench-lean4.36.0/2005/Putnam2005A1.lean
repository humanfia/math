import Mathlib

open Nat

namespace Putnam2005A1

def term (p : ℕ × ℕ) : ℕ := 2 ^ p.1 * 3 ^ p.2

def shift2 (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + 1, p.2)

def shift3 (p : ℕ × ℕ) : ℕ × ℕ := (p.1, p.2 + 1)

def antiRel (p q : ℕ × ℕ) : Prop := ¬ term p ∣ term q ∧ ¬ term q ∣ term p

def Good (B n : ℕ) (l : List (ℕ × ℕ)) : Prop :=
  (l.map term).sum = n ∧ l.Pairwise antiRel ∧ ∀ p ∈ l, p.1 < B

lemma term_shift2 (p : ℕ × ℕ) : term (shift2 p) = 2 * term p := by
  rcases p with ⟨r, s⟩
  simp [term, shift2, pow_succ]
  ring

lemma term_shift3 (p : ℕ × ℕ) : term (shift3 p) = 3 * term p := by
  rcases p with ⟨r, s⟩
  simp [term, shift3, pow_succ]
  ring

lemma dvd_of_shift2_dvd {p q : ℕ × ℕ} (h : term (shift2 p) ∣ term (shift2 q)) :
    term p ∣ term q := by
  rw [term_shift2 p, term_shift2 q] at h
  exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℕ) ≠ 0)).mp h

lemma dvd_of_shift3_dvd {p q : ℕ × ℕ} (h : term (shift3 p) ∣ term (shift3 q)) :
    term p ∣ term q := by
  rw [term_shift3 p, term_shift3 q] at h
  exact (mul_dvd_mul_iff_left (by norm_num : (3 : ℕ) ≠ 0)).mp h

lemma anti_shift2 {p q : ℕ × ℕ} (h : antiRel p q) : antiRel (shift2 p) (shift2 q) := by
  constructor
  · intro hd
    exact h.1 (dvd_of_shift2_dvd hd)
  · intro hd
    exact h.2 (dvd_of_shift2_dvd hd)

lemma anti_shift3 {p q : ℕ × ℕ} (h : antiRel p q) : antiRel (shift3 p) (shift3 q) := by
  constructor
  · intro hd
    exact h.1 (dvd_of_shift3_dvd hd)
  · intro hd
    exact h.2 (dvd_of_shift3_dvd hd)

lemma sum_shift2 (l : List (ℕ × ℕ)) :
    ((l.map shift2).map term).sum = 2 * (l.map term).sum := by
  calc
    ((l.map shift2).map term).sum = (l.map fun p => 2 * term p).sum := by
      rw [List.map_map]
      exact congrArg List.sum (List.map_congr_left (fun p _ => term_shift2 p))
    _ = 2 * (l.map term).sum := by rw [List.sum_map_mul_left]

lemma sum_shift3 (l : List (ℕ × ℕ)) :
    ((l.map shift3).map term).sum = 3 * (l.map term).sum := by
  calc
    ((l.map shift3).map term).sum = (l.map fun p => 3 * term p).sum := by
      rw [List.map_map]
      exact congrArg List.sum (List.map_congr_left (fun p _ => term_shift3 p))
    _ = 3 * (l.map term).sum := by rw [List.sum_map_mul_left]

lemma two_not_dvd_three_pow (s : ℕ) : ¬ 2 ∣ 3 ^ s := by
  intro h
  have h23 : (2 : ℕ) ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h
  norm_num at h23

lemma three_not_dvd_two_pow (r : ℕ) : ¬ 3 ∣ 2 ^ r := by
  intro h
  have h32 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
  norm_num at h32

lemma pure2_not_dvd_shift3 {q : ℕ} {p : ℕ × ℕ} (hr : p.1 < q) :
    ¬ term (q, 0) ∣ term (shift3 p) := by
  rcases p with ⟨r, s⟩
  intro h
  have h' : 2 ^ q ∣ term (shift3 (r, s)) := by
    simpa [term] using h
  have hle : r + 1 ≤ q := Nat.succ_le_of_lt hr
  have hpow : 2 ^ (r + 1) ∣ 2 ^ q := pow_dvd_pow 2 hle
  have hdiv : 2 ^ (r + 1) ∣ term (shift3 (r, s)) := hpow.trans h'
  have hdiv' : 2 ^ r * 2 ∣ 2 ^ r * 3 ^ (s + 1) := by
    simpa [term, shift3, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hdiv
  have h2 : 2 ∣ 3 ^ (s + 1) := by
    exact (mul_dvd_mul_iff_left (pow_ne_zero r (by norm_num : (2 : ℕ) ≠ 0))).mp hdiv'
  exact two_not_dvd_three_pow (s + 1) h2

lemma shift3_not_dvd_pure2 {q : ℕ} {p : ℕ × ℕ} : ¬ term (shift3 p) ∣ term (q, 0) := by
  rcases p with ⟨r, s⟩
  intro h
  have h' : term (shift3 (r, s)) ∣ 2 ^ q := by
    simpa [term] using h
  have h3left : 3 ∣ term (shift3 (r, s)) := by
    dsimp [term, shift3]
    exact dvd_mul_of_dvd_right (dvd_pow_self 3 (Nat.succ_ne_zero s)) (2 ^ r)
  have h3 : 3 ∣ 2 ^ q := h3left.trans h'
  exact three_not_dvd_two_pow q h3

lemma good_one {B : ℕ} (hB : 0 < B) : Good B 1 [(0, 0)] := by
  simp [Good, term, antiRel, hB]

lemma good_mono_bound {B C n : ℕ} {l : List (ℕ × ℕ)} (hBC : B ≤ C) (h : Good B n l) :
    Good C n l := by
  rcases h with ⟨hs, hp, hb⟩
  exact ⟨hs, hp, fun p hp => lt_of_lt_of_le (hb p hp) hBC⟩

lemma good_shift2 {B n : ℕ} {l : List (ℕ × ℕ)} (h : Good B n l) :
    Good (B + 1) (2 * n) (l.map shift2) := by
  rcases h with ⟨hsum, hpair, hb⟩
  constructor
  · calc
      ((l.map shift2).map term).sum = 2 * (l.map term).sum := sum_shift2 l
      _ = 2 * n := by rw [hsum]
  constructor
  · exact hpair.map shift2 (fun _ _ hpq => anti_shift2 hpq)
  · intro p hp
    rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
    exact Nat.succ_lt_succ (hb x hx)

lemma good_shift3 {B n : ℕ} {l : List (ℕ × ℕ)} (h : Good B n l) :
    Good B (3 * n) (l.map shift3) := by
  rcases h with ⟨hsum, hpair, hb⟩
  constructor
  · calc
      ((l.map shift3).map term).sum = 3 * (l.map term).sum := sum_shift3 l
      _ = 3 * n := by rw [hsum]
  constructor
  · exact hpair.map shift3 (fun _ _ hpq => anti_shift3 hpq)
  · intro p hp
    rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
    exact hb x hx

lemma good_add_pure2 {q B n : ℕ} {l : List (ℕ × ℕ)} (hqB : q < B) (h : Good q n l) :
    Good B (3 * n + 2 ^ q) ((q, 0) :: l.map shift3) := by
  rcases h with ⟨hsum, hpair, hb⟩
  constructor
  · calc
      (((q, 0) :: l.map shift3).map term).sum =
          2 ^ q + ((l.map shift3).map term).sum := by
        simp [term]
      _ = 2 ^ q + 3 * n := by rw [sum_shift3, hsum]
      _ = 3 * n + 2 ^ q := by omega
  constructor
  · rw [List.pairwise_cons]
    constructor
    · intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact ⟨pure2_not_dvd_shift3 (hb x hx), shift3_not_dvd_pure2⟩
    · exact hpair.map shift3 (fun _ _ hpq => anti_shift3 hpq)
  · intro p hp
    rcases List.mem_cons.mp hp with hp0 | hp_tail
    · rw [hp0]
      exact hqB
    · rcases List.mem_map.mp hp_tail with ⟨x, hx, rfl⟩
      exact lt_trans (hb x hx) hqB

lemma two_pow_mod_three_even (k : ℕ) : (2 ^ (2 * k)) % 3 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      have hbase : (2 : ℕ) ^ 2 % 3 = 1 := by norm_num
      rw [Nat.mul_mod, ih, hbase]

lemma two_pow_mod_three_odd (k : ℕ) : (2 ^ (2 * k + 1)) % 3 = 2 := by
  rw [pow_add]
  rw [Nat.mul_mod, two_pow_mod_three_even]
  norm_num

lemma parity_sub_two_even {B : ℕ} (hB : 3 ≤ B) (hBe : B % 2 = 0) :
    ∃ k, B - 2 = 2 * k := by
  use B / 2 - 1
  have h := Nat.div_add_mod B 2
  omega

lemma parity_sub_one_even {B : ℕ} (hB : 3 ≤ B) (hBe : B % 2 = 0) :
    ∃ k, B - 1 = 2 * k + 1 := by
  use B / 2 - 1
  have h := Nat.div_add_mod B 2
  omega

lemma parity_sub_one_odd {B : ℕ} (hB : 3 ≤ B) (hBo : B % 2 = 1) :
    ∃ k, B - 1 = 2 * k := by
  use B / 2
  have h := Nat.div_add_mod B 2
  omega

lemma parity_sub_two_odd {B : ℕ} (hB : 3 ≤ B) (hBo : B % 2 = 1) :
    ∃ k, B - 2 = 2 * k + 1 := by
  use B / 2 - 1
  have h := Nat.div_add_mod B 2
  omega

lemma pow_B_sub_two_mod_even {B : ℕ} (hB : 3 ≤ B) (hBe : B % 2 = 0) :
    (2 ^ (B - 2)) % 3 = 1 := by
  obtain ⟨k, hk⟩ := parity_sub_two_even hB hBe
  rw [hk, two_pow_mod_three_even]

lemma pow_B_sub_one_mod_even {B : ℕ} (hB : 3 ≤ B) (hBe : B % 2 = 0) :
    (2 ^ (B - 1)) % 3 = 2 := by
  obtain ⟨k, hk⟩ := parity_sub_one_even hB hBe
  rw [hk, two_pow_mod_three_odd]

lemma pow_B_sub_one_mod_odd {B : ℕ} (hB : 3 ≤ B) (hBo : B % 2 = 1) :
    (2 ^ (B - 1)) % 3 = 1 := by
  obtain ⟨k, hk⟩ := parity_sub_one_odd hB hBo
  rw [hk, two_pow_mod_three_even]

lemma pow_B_sub_two_mod_odd {B : ℕ} (hB : 3 ≤ B) (hBo : B % 2 = 1) :
    (2 ^ (B - 2)) % 3 = 2 := by
  obtain ⟨k, hk⟩ := parity_sub_two_odd hB hBo
  rw [hk, two_pow_mod_three_odd]

lemma pow_bound_sub_two {B : ℕ} (hB : 2 ≤ B) : 2 ^ B ≤ 4 * 2 ^ (B - 2) := by
  have hsplit : B = (B - 2) + 2 := by omega
  conv_lhs => rw [hsplit]
  rw [pow_add]
  ring_nf
  exact le_rfl

lemma pow_bound_sub_one {B : ℕ} (hB : 1 ≤ B) : 2 ^ B ≤ 4 * 2 ^ (B - 1) := by
  have hsplit : B = (B - 1) + 1 := by omega
  conv_lhs => rw [hsplit]
  rw [pow_add]
  nlinarith [pow_pos (by norm_num : (0 : ℕ) < 2) (B - 1)]

lemma choose_q {B n : ℕ} (hB : 3 ≤ B) (hnmod : n % 3 = 1 ∨ n % 3 = 2) :
    ∃ q, 0 < q ∧ q < B ∧ (2 ^ q) % 3 = n % 3 ∧ 2 ^ B ≤ 4 * 2 ^ q := by
  by_cases hBe : B % 2 = 0
  · by_cases hn1 : n % 3 = 1
    · refine ⟨B - 2, by omega, by omega, ?_, pow_bound_sub_two (by omega : 2 ≤ B)⟩
      rw [pow_B_sub_two_mod_even hB hBe, hn1]
    · have hn2 : n % 3 = 2 := by omega
      refine ⟨B - 1, by omega, by omega, ?_, pow_bound_sub_one (by omega : 1 ≤ B)⟩
      rw [pow_B_sub_one_mod_even hB hBe, hn2]
  · have hBo : B % 2 = 1 := by
      have h := Nat.mod_two_eq_zero_or_one B
      omega
    by_cases hn1 : n % 3 = 1
    · refine ⟨B - 1, by omega, by omega, ?_, pow_bound_sub_one (by omega : 1 ≤ B)⟩
      rw [pow_B_sub_one_mod_odd hB hBo, hn1]
    · have hn2 : n % 3 = 2 := by omega
      refine ⟨B - 2, by omega, by omega, ?_, pow_bound_sub_two (by omega : 2 ≤ B)⟩
      rw [pow_B_sub_two_mod_odd hB hBo, hn2]

lemma exists_good_lt_two_pow : ∀ B n : ℕ, 0 < n → n < 2 ^ B → ∃ l : List (ℕ × ℕ), Good B n l := by
  intro B
  induction B using Nat.strong_induction_on with
  | ind B ihB =>
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      intro hnpos hnlt
      by_cases hn1 : n = 1
      · subst n
        have hBpos : 0 < B := by
          cases B with
          | zero => norm_num at hnlt
          | succ B' => exact Nat.succ_pos B'
        exact ⟨[(0, 0)], good_one hBpos⟩
      · by_cases h2 : 2 ∣ n
        · rcases h2 with ⟨m, rfl⟩
          cases B with
          | zero =>
              norm_num at hnlt
              omega
          | succ B' =>
              have hmpos : 0 < m := by omega
              have hmlt : m < 2 ^ B' := by
                have hlt2 : 2 * m < 2 * 2 ^ B' := by
                  simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hnlt
                exact (Nat.mul_lt_mul_left (by norm_num : 0 < 2)).mp hlt2
              obtain ⟨l, hl⟩ := ihB B' (Nat.lt_succ_self B') m hmpos hmlt
              exact ⟨l.map shift2, good_shift2 hl⟩
        · by_cases h3 : 3 ∣ n
          · rcases h3 with ⟨m, rfl⟩
            have hmpos : 0 < m := by omega
            have hmn : m < 3 * m := by nlinarith
            have hmlt : m < 2 ^ B := by
              have hmle : m ≤ 3 * m := by nlinarith
              exact lt_of_le_of_lt hmle hnlt
            obtain ⟨l, hl⟩ := ihn m hmn hmpos hmlt
            exact ⟨l.map shift3, good_shift3 hl⟩
          · have hnmod : n % 3 = 1 ∨ n % 3 = 2 := by
              have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num : 0 < 3)
              have hne : n % 3 ≠ 0 := by
                intro hz
                exact h3 (Nat.dvd_iff_mod_eq_zero.mpr hz)
              omega
            have hB3 : 3 ≤ B := by
              by_contra hnot
              have hBlt : B < 3 := Nat.lt_of_not_ge hnot
              interval_cases B
              · norm_num at hnlt
                omega
              · norm_num at hnlt
                omega
              · have hnlt4 : n < 4 := by simpa using hnlt
                interval_cases n <;> simp at hn1 h2 h3
            obtain ⟨q, hqpos, hqB, hqmod, hpowB⟩ := choose_q (B := B) (n := n) hB3 hnmod
            by_cases hnsmall : n < 2 ^ q
            · obtain ⟨l, hl⟩ := ihB q hqB n hnpos hnsmall
              exact ⟨l, good_mono_bound (le_of_lt hqB) hl⟩
            · have hTle : 2 ^ q ≤ n := le_of_not_gt hnsmall
              have hTne : 2 ^ q ≠ n := by
                intro heq
                apply h2
                rw [← heq]
                exact dvd_pow_self 2 (Nat.ne_of_gt hqpos)
              have hTlt : 2 ^ q < n := lt_of_le_of_ne hTle hTne
              obtain ⟨m, hmEq⟩ := (Nat.modEq_iff_exists_eq_add hTle).mp hqmod
              have hmpos : 0 < m := by omega
              have hnEq : n = 3 * m + 2 ^ q := by omega
              have hnlt4 : n < 4 * 2 ^ q := lt_of_lt_of_le hnlt hpowB
              have hmlt : m < 2 ^ q := by nlinarith
              obtain ⟨l, hl⟩ := ihB q hqB m hmpos hmlt
              refine ⟨(q, 0) :: l.map shift3, ?_⟩
              rw [hnEq]
              exact good_add_pure2 hqB hl

end Putnam2005A1

/--
Show that every positive integer is a sum of one or more numbers of the form $2^r 3^s$, where $r$ and $s$ are nonnegative integers and no summand divides another.
-/
theorem putnam_2005_a1
: ∀ n : ℤ, n > 0 → (∃ k : ℕ, ∃ a : Fin k → Fin 2 → ℕ, n = ∑ i : Fin k, 2^(a i 0)*3^(a i 1) ∧
(∀ i j : Fin k, i ≠ j → ¬(2^(a i 0)*3^(a i 1) ∣ 2^(a j 0)*3^(a j 1)))) :=
by
  intro n hn
  let N : ℕ := n.toNat
  have hNcast : (N : ℤ) = n := Int.toNat_of_nonneg (le_of_lt hn)
  have hNpos : 0 < N := by
    have : (0 : ℤ) < (N : ℤ) := by simpa [hNcast] using hn
    exact_mod_cast this
  have hNlt : N < 2 ^ (N + 1) := by
    have hsucc : N + 1 < 2 ^ (N + 1) := Nat.lt_two_pow_self (n := N + 1)
    omega
  obtain ⟨l, hgood⟩ := Putnam2005A1.exists_good_lt_two_pow (N + 1) N hNpos hNlt
  rcases hgood with ⟨hsum, hpair, -⟩
  let a : Fin l.length → Fin 2 → ℕ :=
    fun i b => if (b : ℕ) = 0 then (l[i.1]).1 else (l[i.1]).2
  refine ⟨l.length, a, ?_, ?_⟩
  · have hfinNat : (∑ i : Fin l.length, 2 ^ (a i 0) * 3 ^ (a i 1)) = N := by
      calc
        (∑ i : Fin l.length, 2 ^ (a i 0) * 3 ^ (a i 1))
            = ∑ i : Fin l.length, Putnam2005A1.term l[i.1] := by
              apply Finset.sum_congr rfl
              intro i _
              simp [a, Putnam2005A1.term]
        _ = (l.map Putnam2005A1.term).sum := by
              exact Fin.sum_univ_fun_getElem l Putnam2005A1.term
        _ = N := hsum
    rw [← hNcast]
    exact_mod_cast hfinNat.symm
  · intro i j hij hdvd
    have hpw := List.pairwise_iff_getElem.mp hpair
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hanti := hpw i.1 j.1 i.2 j.2 hlt
      exact hanti.1 (by simpa [a, Putnam2005A1.term] using hdvd)
    · have hanti := hpw j.1 i.1 j.2 i.2 hgt
      exact hanti.2 (by simpa [a, Putnam2005A1.term] using hdvd)
