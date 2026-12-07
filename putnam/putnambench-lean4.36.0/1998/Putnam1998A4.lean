import Mathlib

private def putnam_1998_a4_lenPattern (n : ℕ) : ℕ :=
  if n % 3 = 0 then 0 else 1

private def putnam_1998_a4_valPattern (n : ℕ) : ZMod 11 :=
  match n % 6 with
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => -1
  | 4 => 2
  | _ => 1

private def putnam_1998_a4_val (A : ℕ → List ℕ) (n : ℕ) : ZMod 11 :=
  Nat.ofDigits (10 : ZMod 11) (A n).reverse

private lemma putnam_1998_a4_ofDigits_cons_zmod (hd : ℕ) (tl : List ℕ) :
    Nat.ofDigits (10 : ZMod 11) (hd :: tl) =
      (hd : ZMod 11) + (10 : ZMod 11) * Nat.ofDigits (10 : ZMod 11) tl := by
  simp [Nat.ofDigits_eq_foldr]

private lemma putnam_1998_a4_ofDigits_append_zmod (l₁ l₂ : List ℕ) :
    Nat.ofDigits (10 : ZMod 11) (l₁ ++ l₂) =
      Nat.ofDigits (10 : ZMod 11) l₁ +
        (10 : ZMod 11) ^ l₁.length * Nat.ofDigits (10 : ZMod 11) l₂ := by
  induction l₁ with
  | nil => simp [Nat.ofDigits_eq_foldr]
  | cons hd tl ih =>
      rw [List.cons_append, putnam_1998_a4_ofDigits_cons_zmod,
        putnam_1998_a4_ofDigits_cons_zmod, ih]
      simp [pow_succ]
      ring

private lemma putnam_1998_a4_cast_ofDigits_zmod (l : List ℕ) :
    ((Nat.ofDigits (10 : ℕ) l : ℕ) : ZMod 11) =
      Nat.ofDigits (10 : ZMod 11) l := by
  induction l with
  | nil => simp [Nat.ofDigits_eq_foldr]
  | cons hd tl ih =>
      rw [Nat.ofDigits_cons, putnam_1998_a4_ofDigits_cons_zmod]
      simp [ih]

private lemma putnam_1998_a4_div11_iff_ofDigits_zmod (l : List ℕ) :
    11 ∣ Nat.ofDigits (10 : ℕ) l ↔ Nat.ofDigits (10 : ZMod 11) l = 0 := by
  rw [(CharP.cast_eq_zero_iff (ZMod 11) 11 (Nat.ofDigits (10 : ℕ) l)).symm]
  rw [putnam_1998_a4_cast_ofDigits_zmod]

private lemma putnam_1998_a4_val_rec
    (A : ℕ → List ℕ)
    (hA : ∀ n > 0, A (n + 2) = A (n + 1) ++ A n)
    {n : ℕ} (hn : 0 < n) :
    putnam_1998_a4_val A (n + 2) =
      putnam_1998_a4_val A n +
        (10 : ZMod 11) ^ (A n).length * putnam_1998_a4_val A (n + 1) := by
  unfold putnam_1998_a4_val
  rw [hA n hn]
  rw [List.reverse_append]
  rw [putnam_1998_a4_ofDigits_append_zmod]
  simp [List.length_reverse]

private lemma putnam_1998_a4_ten_pow_mod11_of_mod2 (m : ℕ) :
    (10 : ZMod 11) ^ m = if m % 2 = 0 then 1 else -1 := by
  have h10 : (10 : ZMod 11) = -1 := by decide
  rw [h10, neg_one_pow_eq_pow_mod_two]
  have hm : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
  interval_cases m % 2 <;> simp

private lemma putnam_1998_a4_lenPattern_rec (m : ℕ) :
    (putnam_1998_a4_lenPattern (m + 2) +
        putnam_1998_a4_lenPattern (m + 1)) % 2 =
      putnam_1998_a4_lenPattern (m + 3) := by
  unfold putnam_1998_a4_lenPattern
  have hm : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases h : m % 3
  · have h1 : (m + 1) % 3 = 1 := by omega
    have h2 : (m + 2) % 3 = 2 := by omega
    have h3 : (m + 3) % 3 = 0 := by omega
    simp [h1, h2, h3]
  · have h1 : (m + 1) % 3 = 2 := by omega
    have h2 : (m + 2) % 3 = 0 := by omega
    have h3 : (m + 3) % 3 = 1 := by omega
    simp [h1, h2, h3]
  · have h1 : (m + 1) % 3 = 0 := by omega
    have h2 : (m + 2) % 3 = 1 := by omega
    have h3 : (m + 3) % 3 = 2 := by omega
    simp [h1, h2, h3]

private lemma putnam_1998_a4_valPattern_rec (m : ℕ) :
    putnam_1998_a4_valPattern (m + 1) +
        (if putnam_1998_a4_lenPattern (m + 1) = 0 then (1 : ZMod 11) else -1) *
          putnam_1998_a4_valPattern (m + 2) =
      putnam_1998_a4_valPattern (m + 3) := by
  unfold putnam_1998_a4_valPattern putnam_1998_a4_lenPattern
  have hm : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases h : m % 6
  · have h1 : (m + 1) % 6 = 1 := by omega
    have h2 : (m + 2) % 6 = 2 := by omega
    have h3 : (m + 3) % 6 = 3 := by omega
    have h13 : (m + 1) % 3 = 1 := by omega
    simp [h1, h2, h3, h13]
  · have h1 : (m + 1) % 6 = 2 := by omega
    have h2 : (m + 2) % 6 = 3 := by omega
    have h3 : (m + 3) % 6 = 4 := by omega
    have h13 : (m + 1) % 3 = 2 := by omega
    simp [h1, h2, h3, h13]
    decide
  · have h1 : (m + 1) % 6 = 3 := by omega
    have h2 : (m + 2) % 6 = 4 := by omega
    have h3 : (m + 3) % 6 = 5 := by omega
    have h13 : (m + 1) % 3 = 0 := by omega
    simp [h1, h2, h3, h13]
    decide
  · have h1 : (m + 1) % 6 = 4 := by omega
    have h2 : (m + 2) % 6 = 5 := by omega
    have h3 : (m + 3) % 6 = 0 := by omega
    have h13 : (m + 1) % 3 = 1 := by omega
    simp [h1, h2, h3, h13]
    decide
  · have h1 : (m + 1) % 6 = 5 := by omega
    have h2 : (m + 2) % 6 = 0 := by omega
    have h3 : (m + 3) % 6 = 1 := by omega
    have h13 : (m + 1) % 3 = 2 := by omega
    simp [h1, h2, h3, h13]
  · have h1 : (m + 1) % 6 = 0 := by omega
    have h2 : (m + 2) % 6 = 1 := by omega
    have h3 : (m + 3) % 6 = 2 := by omega
    have h13 : (m + 1) % 3 = 0 := by omega
    simp [h1, h2, h3, h13]

private lemma putnam_1998_a4_len_mod_two_eq
    (A : ℕ → List ℕ)
    (hA1 : A 1 = [0])
    (hA2 : A 2 = [1])
    (hA : ∀ n > 0, A (n + 2) = A (n + 1) ++ A n) :
    ∀ n, 1 ≤ n → (A n).length % 2 = putnam_1998_a4_lenPattern n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => omega
      | succ n =>
          cases n with
          | zero =>
              simp [hA1, putnam_1998_a4_lenPattern]
          | succ n =>
              cases n with
              | zero =>
                  simp [hA2, putnam_1998_a4_lenPattern]
              | succ m =>
                  change (A (m + 3)).length % 2 = putnam_1998_a4_lenPattern (m + 3)
                  have hlen :
                      (A (m + 3)).length = (A (m + 2)).length + (A (m + 1)).length := by
                    have h := congrArg List.length (hA (m + 1) (by omega))
                    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
                  have h1 :
                      (A (m + 1)).length % 2 = putnam_1998_a4_lenPattern (m + 1) :=
                    ih (m + 1) (by omega) (by omega)
                  have h2 :
                      (A (m + 2)).length % 2 = putnam_1998_a4_lenPattern (m + 2) :=
                    ih (m + 2) (by omega) (by omega)
                  rw [hlen]
                  rw [Nat.add_mod, h2, h1]
                  exact putnam_1998_a4_lenPattern_rec m

private lemma putnam_1998_a4_val_eq_pattern
    (A : ℕ → List ℕ)
    (hA1 : A 1 = [0])
    (hA2 : A 2 = [1])
    (hA : ∀ n > 0, A (n + 2) = A (n + 1) ++ A n) :
    ∀ n, 1 ≤ n → putnam_1998_a4_val A n = putnam_1998_a4_valPattern n := by
  have hlen := putnam_1998_a4_len_mod_two_eq A hA1 hA2 hA
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => omega
      | succ n =>
          cases n with
          | zero =>
              simp [putnam_1998_a4_val, hA1, putnam_1998_a4_valPattern,
                Nat.ofDigits_eq_foldr]
          | succ n =>
              cases n with
              | zero =>
                  simp [putnam_1998_a4_val, hA2, putnam_1998_a4_valPattern,
                    Nat.ofDigits_eq_foldr]
              | succ m =>
                  change putnam_1998_a4_val A (m + 3) =
                    putnam_1998_a4_valPattern (m + 3)
                  have hrec :
                      putnam_1998_a4_val A (m + 3) =
                        putnam_1998_a4_val A (m + 1) +
                          (10 : ZMod 11) ^ (A (m + 1)).length *
                            putnam_1998_a4_val A (m + 2) := by
                    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                      putnam_1998_a4_val_rec A hA (n := m + 1) (by omega)
                  have h1 :
                      putnam_1998_a4_val A (m + 1) =
                        putnam_1998_a4_valPattern (m + 1) :=
                    ih (m + 1) (by omega) (by omega)
                  have h2 :
                      putnam_1998_a4_val A (m + 2) =
                        putnam_1998_a4_valPattern (m + 2) :=
                    ih (m + 2) (by omega) (by omega)
                  have hp :
                      (A (m + 1)).length % 2 = putnam_1998_a4_lenPattern (m + 1) :=
                    hlen (m + 1) (by omega)
                  have hpow :
                      (10 : ZMod 11) ^ (A (m + 1)).length =
                        if putnam_1998_a4_lenPattern (m + 1) = 0 then 1 else -1 := by
                    rw [putnam_1998_a4_ten_pow_mod11_of_mod2, hp]
                  rw [hrec, h1, h2, hpow]
                  exact putnam_1998_a4_valPattern_rec m

private lemma putnam_1998_a4_valPattern_eq_zero_iff (n : ℕ) :
    putnam_1998_a4_valPattern n = 0 ↔ n % 6 = 1 := by
  unfold putnam_1998_a4_valPattern
  have hn : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases n % 6 <;> simp <;> decide

abbrev putnam_1998_a4_solution : Set ℕ := {n | n ≡ 1 [MOD 6]}
-- {n | n ≡ 1 [MOD 6]}
/--
Let $A_1=0$ and $A_2=1$. For $n>2$, the number $A_n$ is defined by concatenating the decimal expansions of $A_{n-1}$ and $A_{n-2}$ from left to right.  For example $A_3=A_2 A_1=10$, $A_4=A_3 A_2 = 101$, $A_5=A_4 A_3 = 10110$, and so forth.  Determine all $n$ such that $11$ divides $A_n$.
-/
theorem putnam_1998_a4
    (A : ℕ → List ℕ)
    (hA1 : A 1 = [0])
    (hA2 : A 2 = [1])
    (hA : ∀ n > 0, A (n + 2) = A (n + 1) ++ A n) :
    {n | 1 ≤ n ∧ 11 ∣ Nat.ofDigits 10 (A n).reverse} = putnam_1998_a4_solution :=
by
  rw [putnam_1998_a4_solution]
  ext n
  constructor
  · rintro ⟨hn, hdiv⟩
    have hz : putnam_1998_a4_val A n = 0 := by
      unfold putnam_1998_a4_val
      exact (putnam_1998_a4_div11_iff_ofDigits_zmod (A n).reverse).mp hdiv
    have hp := putnam_1998_a4_val_eq_pattern A hA1 hA2 hA n hn
    rw [hp] at hz
    change n % 6 = 1 % 6
    simpa using (putnam_1998_a4_valPattern_eq_zero_iff n).mp hz
  · intro hmod
    have hmod' : n % 6 = 1 := by
      change n % 6 = 1 % 6 at hmod
      simpa using hmod
    have hn : 1 ≤ n := by
      cases n with
      | zero => norm_num at hmod'
      | succ n => exact Nat.succ_le_succ (Nat.zero_le n)
    refine ⟨hn, ?_⟩
    apply (putnam_1998_a4_div11_iff_ofDigits_zmod (A n).reverse).mpr
    change putnam_1998_a4_val A n = 0
    rw [putnam_1998_a4_val_eq_pattern A hA1 hA2 hA n hn]
    exact (putnam_1998_a4_valPattern_eq_zero_iff n).mpr hmod'
