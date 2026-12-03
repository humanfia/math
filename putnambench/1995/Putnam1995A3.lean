import Mathlib

open Filter Topology Real

lemma putnam_1995_a3_replace_num (a b : Fin 9 → ℤ) (i : Fin 9) :
    (∑ j : Fin 9, (if j = i then b j else a j) * (10 : ℤ)^j.1)
      = (∑ j : Fin 9, a j * (10 : ℤ)^j.1) + (b i - a i) * (10 : ℤ)^i.1 := by
  calc
    (∑ j : Fin 9, (if j = i then b j else a j) * (10 : ℤ)^j.1)
        = ∑ j : Fin 9, (a j * (10 : ℤ)^j.1 + if j = i then (b i - a i) * (10 : ℤ)^i.1 else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hji : j = i
          · subst hji
            simp
            ring
          · simp [hji]
    _ = (∑ j : Fin 9, a j * (10 : ℤ)^j.1) + ∑ j : Fin 9, (if j = i then (b i - a i) * (10 : ℤ)^i.1 else 0) := by
          rw [Finset.sum_add_distrib]
    _ = (∑ j : Fin 9, a j * (10 : ℤ)^j.1) + (b i - a i) * (10 : ℤ)^i.1 := by
          rw [Finset.sum_ite_eq']
          simp

lemma putnam_1995_a3_sum_replace_num (a b : Fin 9 → ℤ) :
    (∑ i : Fin 9, ∑ j : Fin 9, (if j = i then b j else a j) * (10 : ℤ)^j.1)
      = (∑ j : Fin 9, b j * (10 : ℤ)^j.1) + 8 * (∑ j : Fin 9, a j * (10 : ℤ)^j.1) := by
  calc
    (∑ i : Fin 9, ∑ j : Fin 9, (if j = i then b j else a j) * (10 : ℤ)^j.1)
        = ∑ i : Fin 9, ((∑ j : Fin 9, a j * (10 : ℤ)^j.1) + (b i - a i) * (10 : ℤ)^i.1) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [putnam_1995_a3_replace_num]
    _ = (∑ i : Fin 9, (∑ j : Fin 9, a j * (10 : ℤ)^j.1)) + ∑ i : Fin 9, (b i - a i) * (10 : ℤ)^i.1 := by
          rw [Finset.sum_add_distrib]
    _ = (∑ i : Fin 9, (∑ j : Fin 9, a j * (10 : ℤ)^j.1)) + ((∑ i : Fin 9, b i * (10 : ℤ)^i.1) - ∑ i : Fin 9, a i * (10 : ℤ)^i.1) := by
          congr 1
          calc
            (∑ i : Fin 9, (b i - a i) * (10 : ℤ)^i.1)
                = ∑ i : Fin 9, (b i * (10 : ℤ)^i.1 - a i * (10 : ℤ)^i.1) := by
                  apply Finset.sum_congr rfl
                  intro i _
                  ring
            _ = (∑ i : Fin 9, b i * (10 : ℤ)^i.1) - ∑ i : Fin 9, a i * (10 : ℤ)^i.1 := by
                  rw [Finset.sum_sub_distrib]
    _ = (∑ j : Fin 9, b j * (10 : ℤ)^j.1) + 8 * (∑ j : Fin 9, a j * (10 : ℤ)^j.1) := by
          simp [Finset.sum_const]
          ring

lemma putnam_1995_a3_coprime_pow10 (n : ℕ) : (7 : ℤ).gcd ((10 : ℤ)^n) = 1 := by
  rw [Int.gcd_eq_natAbs]
  simp [Int.natAbs_pow]
  exact (by norm_num : Nat.Coprime 7 10).pow_right n |>.gcd_eq_one

/--
The number $d_{1}d_{2}\dots d_{9}$ has nine (not necessarily distinct) decimal digits. The number $e_{1}e_{2}\dots e_{9}$ is such that each of the nine 9-digit numbers formed by replacing just one of the digits $d_{i}$ is $d_{1}d_{2}\dots d_{9}$ by the corresponding digit $e_{i}$ ($1 \leq i \leq 9$) is divisible by 7. The number $f_{1}f_{2}\dots f_{9}$ is related to $e_{1}e_{2}\dots e_{9}$ is the same way: that is, each of the nine numbers formed by replacing one of the $e_{i}$ by the corresponding $f_{i}$ is divisible by 7. Show that, for each $i$, $d_{i}-f_{i}$ is divisible by 7. [For example, if $d_{1}d_{2}\dots d_{9} = 199501996$, then $e_{6}$ may be 2 or 9, since $199502996$ and $199509996$ are multiples of 7.]
-/
theorem putnam_1995_a3
(relation : (Fin 9 → ℤ) → (Fin 9 → ℤ) → Prop)
(digits_to_num : (Fin 9 → ℤ) → ℤ)
(hdigits_to_num : digits_to_num = fun dig => ∑ i : Fin 9, (dig i) * 10^i.1)
(hrelation : ∀ d e : (Fin 9 → ℤ), relation d e ↔ (∀ i : Fin 9, d i < 10 ∧ d i ≥ 0 ∧ e i < 10 ∧ e i ≥ 0) ∧ (∀ i : Fin 9, 7 ∣ (digits_to_num (fun j : Fin 9 => if j = i then e j else d j))))
: ∀ d e f : (Fin 9 → ℤ), ((relation d e) ∧ (relation e f)) → (∀ i : Fin 9, 7 ∣ d i - f i) :=
by
  intro d e f h
  rw [hrelation d e, hrelation e f] at h
  rcases h with ⟨hde, hef⟩
  rcases hde with ⟨_, hde_div⟩
  rcases hef with ⟨_, hef_div⟩
  have hsum_de : 7 ∣ digits_to_num e + 8 * digits_to_num d := by
    have hsum : 7 ∣ ∑ i : Fin 9, digits_to_num (fun j : Fin 9 => if j = i then e j else d j) := by
      exact Finset.dvd_sum (fun i _ => hde_div i)
    have hsum_eq : (∑ i : Fin 9, digits_to_num (fun j : Fin 9 => if j = i then e j else d j)) = digits_to_num e + 8 * digits_to_num d := by
      simpa [hdigits_to_num] using putnam_1995_a3_sum_replace_num d e
    rw [hsum_eq] at hsum
    exact hsum
  have hnum_de : 7 ∣ digits_to_num d + digits_to_num e := by
    have hsub : 7 ∣ (digits_to_num e + 8 * digits_to_num d) - 7 * digits_to_num d :=
      hsum_de.sub (dvd_mul_right 7 (digits_to_num d))
    convert hsub using 1
    ring
  intro i
  have hboth : 7 ∣ digits_to_num (fun j : Fin 9 => if j = i then e j else d j) + digits_to_num (fun j : Fin 9 => if j = i then f j else e j) :=
    (hde_div i).add (hef_div i)
  have hprod_raw : 7 ∣ (digits_to_num (fun j : Fin 9 => if j = i then e j else d j) + digits_to_num (fun j : Fin 9 => if j = i then f j else e j)) - (digits_to_num d + digits_to_num e) :=
    hboth.sub hnum_de
  have hprod : 7 ∣ ((10 : ℤ)^i.1) * (f i - d i) := by
    convert hprod_raw using 1
    simp only [hdigits_to_num]
    rw [putnam_1995_a3_replace_num d e i, putnam_1995_a3_replace_num e f i]
    ring
  have hfmd : 7 ∣ f i - d i :=
    Int.dvd_of_dvd_mul_right_of_gcd_one hprod (putnam_1995_a3_coprime_pow10 i.1)
  rw [show d i - f i = -(f i - d i) by ring]
  exact dvd_neg.mpr hfmd
