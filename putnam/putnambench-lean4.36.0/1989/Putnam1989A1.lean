import Mathlib

-- 1
/--
How many primes among the positive integers, written as usual in base $10$, are alternating $1$'s and $0$'s, beginning and ending with $1$?
-/
theorem putnam_1989_a1
    (pdigalt : List ℕ → Prop)
    (hpdigalt : ∀ l, pdigalt l ↔ Odd l.length ∧ (∀ i, l.get i = if Even (i : ℕ) then 1 else 0)) :
    {p : ℕ | p.Prime ∧ pdigalt (Nat.digits 10 p)}.encard = ((1) : ℕ∞ ) := by
  have hsum : ∀ m : ℕ,
      (∑ i ∈ Finset.range (2 * m + 1), if Even i then 10 ^ i else 0) =
        ∑ j ∈ Finset.range (m + 1), 100 ^ j := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
        have hodd : ¬ Even (2 * m + 1) := by
          rw [Nat.not_even_iff_odd]
          exact ⟨m, by omega⟩
        have heven : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
        have hp : 10 ^ (2 * m + 1 + 1) = 100 ^ (m + 1) := by
          calc
            10 ^ (2 * m + 1 + 1) = 10 ^ (2 * (m + 1)) := by
              rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
            _ = (10 ^ 2) ^ (m + 1) := by rw [pow_mul]
            _ = 100 ^ (m + 1) := by norm_num
        calc
          ∑ i ∈ Finset.range (2 * (m + 1) + 1), (if Even i then 10 ^ i else 0)
              = ∑ i ∈ Finset.range ((2 * m + 1) + 2), (if Even i then 10 ^ i else 0) := by
                rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega]
          _ = ∑ i ∈ Finset.range (2 * m + 1), (if Even i then 10 ^ i else 0)
                + (if Even (2 * m + 1) then 10 ^ (2 * m + 1) else 0)
                + (if Even (2 * m + 1 + 1) then 10 ^ (2 * m + 1 + 1) else 0) := by
                  rw [Finset.sum_range_succ, Finset.sum_range_succ]
          _ = ∑ j ∈ Finset.range (m + 1), 100 ^ j + 100 ^ (m + 1) := by
                  simp [ih, hodd, heven, hp, add_assoc]
          _ = ∑ j ∈ Finset.range (m + 1 + 1), 100 ^ j := by
                  exact (Finset.sum_range_succ (fun j : ℕ => 100 ^ j) (m + 1)).symm
  have hdigit_value : ∀ {l : List ℕ} {m : ℕ},
      l.length = 2 * m + 1 →
      (∀ i : Fin l.length, l.get i = if Even (i : ℕ) then 1 else 0) →
      Nat.ofDigits 10 l = ∑ j ∈ Finset.range (m + 1), 100 ^ j := by
    intro l m hl hget
    calc
      Nat.ofDigits 10 l = (l.mapIdx fun i a => a * 10 ^ i).sum :=
        Nat.ofDigits_eq_sum_mapIdx 10 l
      _ = (List.ofFn fun i : Fin l.length =>
            (if Even (i : ℕ) then 1 else 0) * 10 ^ (i : ℕ)).sum := by
          rw [List.mapIdx_eq_ofFn]
          apply congrArg List.sum
          apply congrArg List.ofFn
          funext i
          rw [hget i]
      _ = ∑ i : Fin l.length, (if Even (i : ℕ) then 1 else 0) * 10 ^ (i : ℕ) :=
          List.sum_ofFn
      _ = ∑ i : Fin l.length, if Even (i : ℕ) then 10 ^ (i : ℕ) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases h : Even (i : ℕ) <;> simp [h]
      _ = ∑ i ∈ Finset.range l.length, if Even i then 10 ^ i else 0 := by
          simpa using
            (Fin.sum_univ_eq_sum_range (fun i : ℕ => if Even i then 10 ^ i else 0) l.length)
      _ = ∑ i ∈ Finset.range (2 * m + 1), if Even i then 10 ^ i else 0 := by rw [hl]
      _ = ∑ j ∈ Finset.range (m + 1), 100 ^ j := hsum m
  have heven_factor : ∀ m : ℕ,
      (∑ i ∈ Finset.range (2 * m), (100 : ℕ) ^ i) =
        101 * ∑ j ∈ Finset.range m, 100 ^ (2 * j) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        calc
          ∑ i ∈ Finset.range (2 * (m + 1)), (100 : ℕ) ^ i
              = ∑ i ∈ Finset.range (2 * m + 2), (100 : ℕ) ^ i := by
                rw [show 2 * (m + 1) = 2 * m + 2 by omega]
          _ = ∑ i ∈ Finset.range (2 * m), (100 : ℕ) ^ i + 100 ^ (2 * m) +
                100 ^ (2 * m + 1) := by
                rw [Finset.sum_range_succ, Finset.sum_range_succ]
          _ = 101 * ∑ j ∈ Finset.range m, (100 : ℕ) ^ (2 * j) + 100 ^ (2 * m) +
                100 ^ (2 * m + 1) := by rw [ih]
          _ = 101 * (∑ j ∈ Finset.range m, (100 : ℕ) ^ (2 * j) + 100 ^ (2 * m)) := by
                ring
          _ = 101 * ∑ j ∈ Finset.range (m + 1), (100 : ℕ) ^ (2 * j) := by
                rw [Finset.sum_range_succ]
  have hodd_factor : ∀ {k : ℕ}, Odd k →
      (∑ i ∈ Finset.range k, (100 : ℕ) ^ i) =
        (∑ i ∈ Finset.range k, (10 : ℕ) ^ i) * ((10 ^ k + 1) / 11) := by
    intro k hkodd
    let R100 := ∑ i ∈ Finset.range k, (100 : ℕ) ^ i
    let R10 := ∑ i ∈ Finset.range k, (10 : ℕ) ^ i
    let Q := (10 ^ k + 1) / 11
    have h100 : R100 * 99 + 1 = 100 ^ k := by
      dsimp [R100]
      simpa using (geom_sum_mul_add (99 : ℕ) k)
    have h10 : R10 * 9 + 1 = 10 ^ k := by
      dsimp [R10]
      simpa using (geom_sum_mul_add (9 : ℕ) k)
    have hdiv : 11 ∣ 10 ^ k + 1 := by
      simpa using (Odd.nat_add_dvd_pow_add_pow (x := 10) (y := 1) hkodd)
    have hQ : Q * 11 = 10 ^ k + 1 := by
      dsimp [Q]
      exact Nat.div_mul_cancel hdiv
    have hprod : (R10 * Q) * 99 + 1 = 100 ^ k := by
      calc
        (R10 * Q) * 99 + 1 = (R10 * 9) * (Q * 11) + 1 := by ring
        _ = (R10 * 9) * (10 ^ k + 1) + 1 := by rw [hQ]
        _ = (R10 * 9) * ((R10 * 9 + 1) + 1) + 1 := by rw [h10]
        _ = (R10 * 9 + 1) ^ 2 := by ring
        _ = (10 ^ k) ^ 2 := by rw [h10]
        _ = 100 ^ k := by
          calc
            (10 ^ k) ^ 2 = 10 ^ (k * 2) := by rw [pow_mul]
            _ = 10 ^ (2 * k) := by rw [Nat.mul_comm]
            _ = (10 ^ 2) ^ k := by rw [pow_mul]
            _ = 100 ^ k := by norm_num
    have hmul : R100 * 99 = (R10 * Q) * 99 := by omega
    have hmain : R100 = R10 * Q := Nat.mul_right_cancel (by norm_num : 0 < 99) hmul
    simpa [R100, R10, Q] using hmain
  have hodd_not_prime : ∀ {k p : ℕ}, Odd k → k ≠ 1 →
      p = ∑ i ∈ Finset.range k, (100 : ℕ) ^ i → ¬ p.Prime := by
    intro k p hkodd hkne hpval hpprime
    have hprod := hodd_factor hkodd
    have hk2 : 2 ≤ k := by
      rcases hkodd with ⟨r, hr⟩
      by_contra hlt
      have : k = 1 := by omega
      exact hkne this
    let A := ∑ i ∈ Finset.range k, (10 : ℕ) ^ i
    let B := (10 ^ k + 1) / 11
    have hAgeom : A * 9 + 1 = 10 ^ k := by
      dsimp [A]
      simpa using (geom_sum_mul_add (9 : ℕ) k)
    have hge : 100 ≤ 10 ^ k := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 10) hk2 : (10 : ℕ) ^ 2 ≤ 10 ^ k)
    have hAne : A ≠ 1 := by
      intro hA
      have hpow : 10 ^ k = 10 := by
        calc
          10 ^ k = A * 9 + 1 := hAgeom.symm
          _ = 10 := by rw [hA]
      omega
    have hdiv : 11 ∣ 10 ^ k + 1 := by
      simpa using (Odd.nat_add_dvd_pow_add_pow (x := 10) (y := 1) hkodd)
    have hBmul : B * 11 = 10 ^ k + 1 := by
      dsimp [B]
      exact Nat.div_mul_cancel hdiv
    have hBne : B ≠ 1 := by
      intro hB
      have hpowadd : 10 ^ k + 1 = 11 := by
        calc
          10 ^ k + 1 = B * 11 := hBmul.symm
          _ = 11 := by rw [hB]
      omega
    have hpProd : Nat.Prime (A * B) := by
      rw [← hprod]
      rw [← hpval]
      exact hpprime
    exact Nat.not_prime_mul hAne hBne hpProd
  have h101alt : pdigalt (Nat.digits 10 101) := by
    have h101 : Nat.digits 10 101 = [1, 0, 1] := by
      rw [Nat.digits_of_two_le_of_pos (by norm_num : 2 ≤ 10) (by norm_num : 0 < 101)]
      norm_num
    rw [h101, hpdigalt]
    constructor
    · norm_num
    · intro i
      fin_cases i <;> norm_num
  have hset : {p : ℕ | p.Prime ∧ pdigalt (Nat.digits 10 p)} = {101} := by
    ext p
    constructor
    · intro hp
      rcases hp with ⟨hpprime, hpalt⟩
      have hprop := (hpdigalt (Nat.digits 10 p)).mp hpalt
      rcases hprop with ⟨hlenodd, hget⟩
      rcases hlenodd with ⟨m, hlen⟩
      have hpval : p = ∑ j ∈ Finset.range (m + 1), (100 : ℕ) ^ j := by
        calc
          p = Nat.ofDigits 10 (Nat.digits 10 p) := (Nat.ofDigits_digits 10 p).symm
          _ = ∑ j ∈ Finset.range (m + 1), (100 : ℕ) ^ j := hdigit_value hlen hget
      by_cases hkeven : Even (m + 1)
      · rcases hkeven with ⟨r, hr⟩
        have hdiv : 101 ∣ p := by
          rw [hpval, hr, show r + r = 2 * r by omega]
          exact ⟨∑ j ∈ Finset.range r, (100 : ℕ) ^ (2 * j), heven_factor r⟩
        have h101eq : 101 = p :=
          (hpprime.eq_one_or_self_of_dvd 101 hdiv).resolve_left (by norm_num)
        exact Set.mem_singleton_iff.mpr h101eq.symm
      · have hkodd : Odd (m + 1) := Nat.not_even_iff_odd.mp hkeven
        by_cases hkone : m + 1 = 1
        · have hpone : p = 1 := by
            simpa [hkone] using hpval
          exact False.elim (hpprime.ne_one hpone)
        · have hnprime : ¬ p.Prime := hodd_not_prime hkodd hkone hpval
          exact False.elim (hnprime hpprime)
    · intro hp
      have hp101 : p = 101 := Set.mem_singleton_iff.mp hp
      subst p
      exact ⟨by norm_num, h101alt⟩
  rw [hset]
  exact Set.encard_singleton 101
