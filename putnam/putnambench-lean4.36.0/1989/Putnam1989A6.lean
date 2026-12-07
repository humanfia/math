import Mathlib

open Nat

-- Needed to make the `ite` below work; one *less* than the default!
-- https://leanprover.zulipchat.com/#narrow/channel/270676-lean4/topic/Success.20is.20not.20monotone.20in.20.60synthInstance.2EmaxSize.60/near/491823649
set_option synthInstance.maxSize 127

def putnam1989A6Good (l : List ℕ) : Prop :=
  ∀ i j : ℕ, ∀ hi : i < l.length, ∀ hj : j < l.length,
    i < j → l.get ⟨i, hi⟩ = 1 → l.get ⟨j, hj⟩ = 1 →
    (∀ k : ℕ, ∀ hk : k < l.length, i < k → k < j → l.get ⟨k, hk⟩ = 0) →
    Even (j - i - 1)

def putnam1989A6GoodFin (l : List ℕ) : Prop :=
  ∀ i j : Fin l.length, i < j → l.get i = 1 → l.get j = 1 →
    (∀ k, i < k → k < j → l.get k = 0) → Even ((j : ℕ) - (i : ℕ) - 1)

lemma putnam1989A6_goodFin_iff_good (l : List ℕ) :
    putnam1989A6GoodFin l ↔ putnam1989A6Good l := by
  constructor
  · intro h i j hi hj hij h_i h_j hzero
    exact h ⟨i, hi⟩ ⟨j, hj⟩ hij h_i h_j (by
      intro k hik hkj
      exact hzero k k.2 hik hkj)
  · intro h i j hij h_i h_j hzero
    exact h i j i.2 j.2 hij h_i h_j (by
      intro k hk hik hkj
      exact hzero ⟨k, hk⟩ hik hkj)

lemma putnam1989A6_even_add_two_iff (n : ℕ) : Even (n + 2) ↔ Even n := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m - 1, ?_⟩
    omega
  · rintro ⟨m, hm⟩
    refine ⟨m + 1, ?_⟩
    omega

lemma putnam1989A6_good_11_iff (l : List ℕ) :
    putnam1989A6Good (1 :: 1 :: l) ↔ putnam1989A6Good (1 :: l) := by
  constructor
  · intro h i j hi hj hij h_i h_j hzero
    have hi_new : i + 1 < (1 :: 1 :: l).length := by simpa using Nat.succ_lt_succ hi
    have hj_new : j + 1 < (1 :: 1 :: l).length := by simpa using Nat.succ_lt_succ hj
    have h_i_new : (1 :: 1 :: l).get ⟨i + 1, hi_new⟩ = 1 := by
      simpa using h_i
    have h_j_new : (1 :: 1 :: l).get ⟨j + 1, hj_new⟩ = 1 := by
      simpa using h_j
    have hzero_new : ∀ k : ℕ, ∀ hk : k < (1 :: 1 :: l).length,
        i + 1 < k → k < j + 1 → (1 :: 1 :: l).get ⟨k, hk⟩ = 0 := by
      intro k hk hik hkj
      cases k with
      | zero => omega
      | succ k =>
          have hk_old : k < (1 :: l).length := by simpa using Nat.lt_of_succ_lt_succ hk
          have := hzero k hk_old (by omega) (by omega)
          simpa using this
    have hev := h (i + 1) (j + 1) hi_new hj_new (by omega) h_i_new h_j_new hzero_new
    convert hev using 1
    omega
  · intro h i j hi hj hij h_i h_j hzero
    cases i with
    | zero =>
        cases j with
        | zero => omega
        | succ j =>
            cases j with
            | zero =>
                norm_num
            | succ _ =>
                have hz := hzero 1 (by simp) (by omega) (by omega)
                norm_num at hz
    | succ i =>
        cases j with
        | zero => omega
        | succ j =>
            have hi_old : i < (1 :: l).length := by simpa using Nat.lt_of_succ_lt_succ hi
            have hj_old : j < (1 :: l).length := by simpa using Nat.lt_of_succ_lt_succ hj
            have h_i_old : (1 :: l).get ⟨i, hi_old⟩ = 1 := by
              simpa using h_i
            have h_j_old : (1 :: l).get ⟨j, hj_old⟩ = 1 := by
              simpa using h_j
            have hzero_old : ∀ k : ℕ, ∀ hk : k < (1 :: l).length,
                i < k → k < j → (1 :: l).get ⟨k, hk⟩ = 0 := by
              intro k hk hik hkj
              have hk_new : k + 1 < (1 :: 1 :: l).length := by
                simpa using Nat.succ_lt_succ hk
              have := hzero (k + 1) hk_new (by omega) (by omega)
              simpa using this
            have hev := h i j hi_old hj_old (by omega) h_i_old h_j_old hzero_old
            convert hev using 1
            omega

lemma putnam1989A6_good_100_iff (l : List ℕ) :
    putnam1989A6Good (1 :: 0 :: 0 :: l) ↔ putnam1989A6Good (1 :: l) := by
  constructor
  · intro h i j hi hj hij h_i h_j hzero
    cases i with
    | zero =>
        cases j with
        | zero => omega
        | succ j0 =>
            have hj_new : (j0 + 1) + 2 < (1 :: 0 :: 0 :: l).length := by
              simp at hj ⊢
              omega
            have h_j_new : (1 :: 0 :: 0 :: l).get ⟨(j0 + 1) + 2, hj_new⟩ = 1 := by
              cases j0 <;> simpa using h_j
            have hzero_new : ∀ k : ℕ, ∀ hk : k < (1 :: 0 :: 0 :: l).length,
                0 < k → k < (j0 + 1) + 2 → (1 :: 0 :: 0 :: l).get ⟨k, hk⟩ = 0 := by
              intro k hk h0k hkj
              cases k with
              | zero => omega
              | succ k1 =>
                  cases k1 with
                  | zero => simp
                  | succ k2 =>
                      cases k2 with
                      | zero => simp
                      | succ k3 =>
                          have hk_old : k3 + 1 < (1 :: l).length := by
                            simp at hk ⊢
                            omega
                          have := hzero (k3 + 1) hk_old (by omega) (by omega)
                          simpa using this
            have hev := h 0 ((j0 + 1) + 2) (by simp) hj_new (by omega) (by simp) h_j_new hzero_new
            have hev2 : Even ((j0 + 1 - 0 - 1) + 2) := by simpa using hev
            exact (putnam1989A6_even_add_two_iff _).mp hev2
    | succ i0 =>
        cases j with
        | zero => omega
        | succ j0 =>
            have hi_new : (i0 + 1) + 2 < (1 :: 0 :: 0 :: l).length := by
              simp at hi ⊢
              omega
            have hj_new : (j0 + 1) + 2 < (1 :: 0 :: 0 :: l).length := by
              simp at hj ⊢
              omega
            have h_i_new : (1 :: 0 :: 0 :: l).get ⟨(i0 + 1) + 2, hi_new⟩ = 1 := by
              cases i0 <;> simpa using h_i
            have h_j_new : (1 :: 0 :: 0 :: l).get ⟨(j0 + 1) + 2, hj_new⟩ = 1 := by
              cases j0 <;> simpa using h_j
            have hzero_new : ∀ k : ℕ, ∀ hk : k < (1 :: 0 :: 0 :: l).length,
                (i0 + 1) + 2 < k → k < (j0 + 1) + 2 →
                  (1 :: 0 :: 0 :: l).get ⟨k, hk⟩ = 0 := by
              intro k hk hik hkj
              cases k with
              | zero => omega
              | succ k1 =>
                  cases k1 with
                  | zero => omega
                  | succ k2 =>
                      cases k2 with
                      | zero => omega
                      | succ k3 =>
                          have hk_old : k3 + 1 < (1 :: l).length := by
                            simp at hk ⊢
                            omega
                          have := hzero (k3 + 1) hk_old (by omega) (by omega)
                          simpa using this
            have hev := h ((i0 + 1) + 2) ((j0 + 1) + 2) hi_new hj_new
              (by omega) h_i_new h_j_new hzero_new
            simpa using hev
  · intro h i j hi hj hij h_i h_j hzero
    cases i with
    | zero =>
        cases j with
        | zero => omega
        | succ j1 =>
            cases j1 with
            | zero =>
                norm_num at h_j
            | succ j2 =>
                cases j2 with
                | zero =>
                    norm_num at h_j
                | succ j3 =>
                    have hj_old : j3 + 1 < (1 :: l).length := by
                      simp at hj ⊢
                      omega
                    have h_j_old : (1 :: l).get ⟨j3 + 1, hj_old⟩ = 1 := by
                      simpa using h_j
                    have hzero_old : ∀ k : ℕ, ∀ hk : k < (1 :: l).length,
                        0 < k → k < j3 + 1 → (1 :: l).get ⟨k, hk⟩ = 0 := by
                      intro k hk h0k hkj
                      cases k with
                      | zero => omega
                      | succ k0 =>
                          have hk_new : (k0 + 1) + 2 < (1 :: 0 :: 0 :: l).length := by
                            simp at hk ⊢
                            omega
                          have := hzero ((k0 + 1) + 2) hk_new (by omega) (by omega)
                          cases k0 <;> simpa using this
                    have hev := h 0 (j3 + 1) (by simp) hj_old (by omega) (by simp) h_j_old hzero_old
                    have hev_plus : Even ((j3 + 1 - 0 - 1) + 2) :=
                      (putnam1989A6_even_add_two_iff _).mpr hev
                    simpa using hev_plus
    | succ i1 =>
        cases i1 with
        | zero =>
            norm_num at h_i
        | succ i2 =>
            cases i2 with
            | zero =>
                norm_num at h_i
            | succ i3 =>
                cases j with
                | zero => omega
                | succ j1 =>
                    cases j1 with
                    | zero => omega
                    | succ j2 =>
                        cases j2 with
                        | zero => omega
                        | succ j3 =>
                            have hi_old : i3 + 1 < (1 :: l).length := by
                              simp at hi ⊢
                              omega
                            have hj_old : j3 + 1 < (1 :: l).length := by
                              simp at hj ⊢
                              omega
                            have h_i_old : (1 :: l).get ⟨i3 + 1, hi_old⟩ = 1 := by
                              simpa using h_i
                            have h_j_old : (1 :: l).get ⟨j3 + 1, hj_old⟩ = 1 := by
                              simpa using h_j
                            have hzero_old : ∀ k : ℕ, ∀ hk : k < (1 :: l).length,
                                i3 + 1 < k → k < j3 + 1 → (1 :: l).get ⟨k, hk⟩ = 0 := by
                              intro k hk hik hkj
                              cases k with
                              | zero => omega
                              | succ k0 =>
                                  have hk_new : (k0 + 1) + 2 < (1 :: 0 :: 0 :: l).length := by
                                    simp at hk ⊢
                                    omega
                                  have := hzero ((k0 + 1) + 2) hk_new (by omega) (by omega)
                                  cases k0 <;> simpa using this
                            have hev := h (i3 + 1) (j3 + 1) hi_old hj_old
                              (by omega) h_i_old h_j_old hzero_old
                            simpa using hev

lemma putnam1989A6_not_good_101 (l : List ℕ) :
    ¬ putnam1989A6Good (1 :: 0 :: 1 :: l) := by
  intro h
  have hev : Even (2 - 0 - 1) := h 0 2 (by simp) (by simp) (by omega) (by simp)
    (by simp) (by
      intro k _ h0k hk2
      have hk_eq : k = 1 := by omega
      subst hk_eq
      simp)
  norm_num at hev

lemma putnam1989A6_digits_two_mul_add_one (n : ℕ) :
    Nat.digits 2 (2 * n + 1) = 1 :: Nat.digits 2 n := by
  have h := Nat.digits_add 2 (by norm_num : 1 < 2) 1 n
    (by norm_num : 1 < 2) (Or.inl one_ne_zero)
  simpa [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

lemma putnam1989A6_digits_four_mul (n : ℕ) (hn : 0 < n) :
    Nat.digits 2 (4 * n) = 0 :: 0 :: Nat.digits 2 n := by
  have h := Nat.digits_base_pow_mul (b := 2) (k := 2) (m := n)
    (by norm_num : 1 < 2) hn
  simpa [pow_two, Nat.mul_assoc] using h

lemma putnam1989A6_digits_four_mul_add_two (n : ℕ) :
    Nat.digits 2 (4 * n + 2) = 0 :: 1 :: Nat.digits 2 n := by
  have h0 := Nat.digits_add 2 (by norm_num : 1 < 2) 0 (2 * n + 1)
    (by norm_num : 0 < 2) (Or.inr (by omega : 2 * n + 1 ≠ 0))
  rw [putnam1989A6_digits_two_mul_add_one n] at h0
  convert h0 using 2
  omega

lemma putnam1989A6_coeff_expand_four_mul {F : Type*} [Field F]
    (f : PowerSeries F) (n : ℕ) :
    PowerSeries.coeff (4 * n) (f.expand 4 (by norm_num)) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_expand]
  simp

lemma putnam1989A6_coeff_expand_four_mul_add_one {F : Type*} [Field F]
    (f : PowerSeries F) (n : ℕ) :
    PowerSeries.coeff (4 * n + 1) (f.expand 4 (by norm_num)) = 0 := by
  rw [PowerSeries.coeff_expand]
  simp [show ¬ 4 ∣ 4 * n + 1 by omega]

lemma putnam1989A6_coeff_expand_four_mul_add_two {F : Type*} [Field F]
    (f : PowerSeries F) (n : ℕ) :
    PowerSeries.coeff (4 * n + 2) (f.expand 4 (by norm_num)) = 0 := by
  rw [PowerSeries.coeff_expand]
  simp [show ¬ 4 ∣ 4 * n + 2 by omega]

lemma putnam1989A6_coeff_expand_four_mul_add_three {F : Type*} [Field F]
    (f : PowerSeries F) (n : ℕ) :
    PowerSeries.coeff (4 * n + 3) (f.expand 4 (by norm_num)) = 0 := by
  rw [PowerSeries.coeff_expand]
  simp [show ¬ 4 ∣ 4 * n + 3 by omega]

lemma putnam1989A6_coeff_expand_two_even {F : Type*} [Field F]
    (f : PowerSeries F) (n : ℕ) :
    PowerSeries.coeff (2 * n) (f.expand 2 (by norm_num)) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_expand]
  simp

lemma putnam1989A6_coeff_expand_two_odd {F : Type*} [Field F]
    (f : PowerSeries F) (n : ℕ) :
    PowerSeries.coeff (2 * n + 1) (f.expand 2 (by norm_num)) = 0 := by
  rw [PowerSeries.coeff_expand]
  simp [show ¬ 2 ∣ 2 * n + 1 by omega]

lemma putnam1989A6_coeff_X_mul_expand_two_four_mul {F : Type*} [Field F]
    (f : PowerSeries F) (n : ℕ) :
    PowerSeries.coeff (4 * n) (PowerSeries.X * f.expand 2 (by norm_num)) = 0 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hsucc : 4 * n = (4 * n - 1) + 1 := by omega
    rw [hsucc, PowerSeries.coeff_succ_X_mul]
    have hodd : 4 * n - 1 = 2 * (2 * n - 1) + 1 := by omega
    rw [hodd]
    exact putnam1989A6_coeff_expand_two_odd f (2 * n - 1)

/--
Let $\alpha=1+a_1x+a_2x^2+\cdots$ be a formal power series with coefficients in the field of two elements. Let
\[
a_n =
\begin{cases}
1 & \parbox{2in}{if every block of zeros in the binary expansion of $n$ has an even number of zeros in the block} \\[.3in]
0 & \text{otherwise.}
\end{cases}
\]
(For example, $a_{36}=1$ because $36=100100_2$ and $a_{20}=0$ because $20=10100_2.$) Prove that $\alpha^3+x\alpha+1=0.$
-/
theorem putnam_1989_a6
(F : Type*) [Field F] [Fintype F]
(hF : Fintype.card F = 2)
(α : PowerSeries F)
(hα : ∀ n : ℕ, let bin := [1] ++ (digits 2 n) ++ [1]; PowerSeries.coeff n α = ite (∀ i j : Fin bin.length, i < j → bin.get i = 1 → bin.get j = 1 → (∀ k, i < k → k < j → bin.get k = 0) → Even ((j : ℕ) - (i : ℕ) - 1)) 1 0)
: (α ^ 3 + PowerSeries.X * α + 1 = 0) := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  haveI : CharP F 2 := charP_of_card_eq_prime (R := F) hF
  have hcoeff : ∀ n : ℕ,
      PowerSeries.coeff n α = if putnam1989A6Good (1 :: (digits 2 n ++ [1])) then 1 else 0 := by
    intro n
    let bin := [1] ++ digits 2 n ++ [1]
    let P : Prop := ∀ i j : Fin bin.length, i < j → bin.get i = 1 → bin.get j = 1 →
      (∀ k, i < k → k < j → bin.get k = 0) → Even ((j : ℕ) - (i : ℕ) - 1)
    have h := hα n
    change PowerSeries.coeff n α = if P then 1 else 0 at h
    have hpiff : P ↔ putnam1989A6GoodFin (1 :: (digits 2 n ++ [1])) := by
      subst P
      subst bin
      simp [putnam1989A6GoodFin]
    have hgiff : P ↔ putnam1989A6Good (1 :: (digits 2 n ++ [1])) :=
      hpiff.trans (putnam1989A6_goodFin_iff_good _)
    by_cases hp : P
    · have hg : putnam1989A6Good (1 :: (digits 2 n ++ [1])) := hgiff.mp hp
      rw [if_pos hg]
      simpa [hp] using h
    · have hg : ¬ putnam1989A6Good (1 :: (digits 2 n ++ [1])) := fun hg => hp (hgiff.mpr hg)
      rw [if_neg hg]
      simpa [hp] using h
  have coeff_odd : ∀ n : ℕ, PowerSeries.coeff (2 * n + 1) α = PowerSeries.coeff n α := by
    intro n
    rw [hcoeff (2 * n + 1), hcoeff n, putnam1989A6_digits_two_mul_add_one]
    simp [putnam1989A6_good_11_iff]
  have coeff_four : ∀ n : ℕ, PowerSeries.coeff (4 * n) α = PowerSeries.coeff n α := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      rw [hcoeff (4 * n), hcoeff n, putnam1989A6_digits_four_mul n hnpos]
      simp [putnam1989A6_good_100_iff]
  have coeff_four_two : ∀ n : ℕ, PowerSeries.coeff (4 * n + 2) α = 0 := by
    intro n
    rw [hcoeff (4 * n + 2), putnam1989A6_digits_four_mul_add_two]
    simp [putnam1989A6_not_good_101]
  have hrec : α = α.expand 4 (by norm_num) + PowerSeries.X * α.expand 2 (by norm_num) := by
    apply PowerSeries.ext
    intro m
    have hr : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases hmod : m % 4
    · have hm : m = 4 * (m / 4) := by
        have h := Nat.div_add_mod m 4
        omega
      rw [hm, coeff_four]
      simp [putnam1989A6_coeff_X_mul_expand_two_four_mul]
    · have hm : m = 4 * (m / 4) + 1 := by
        have h := Nat.div_add_mod m 4
        omega
      rw [hm]
      have hleft : PowerSeries.coeff (4 * (m / 4) + 1) α =
          PowerSeries.coeff (2 * (m / 4)) α := by
        convert coeff_odd (2 * (m / 4)) using 1
        ring_nf
      rw [hleft]
      simp [putnam1989A6_coeff_expand_four_mul_add_one]
      convert (putnam1989A6_coeff_expand_two_even α (2 * (m / 4))).symm using 1
      ring_nf
    · have hm : m = 4 * (m / 4) + 2 := by
        have h := Nat.div_add_mod m 4
        omega
      rw [hm, coeff_four_two]
      simp [putnam1989A6_coeff_expand_four_mul_add_two]
      convert (putnam1989A6_coeff_expand_two_odd α (2 * (m / 4))).symm using 1
      ring_nf
    · have hm : m = 4 * (m / 4) + 3 := by
        have h := Nat.div_add_mod m 4
        omega
      rw [hm]
      have hleft : PowerSeries.coeff (4 * (m / 4) + 3) α =
          PowerSeries.coeff (2 * (m / 4) + 1) α := by
        convert coeff_odd (2 * (m / 4) + 1) using 1
        ring_nf
      rw [hleft]
      simp [putnam1989A6_coeff_expand_four_mul_add_three]
      convert (putnam1989A6_coeff_expand_two_even α (2 * (m / 4) + 1)).symm using 1
      ring_nf
  have hFrob : frobenius F 2 = RingHom.id F := by
    ext x
    rw [frobenius_def]
    simpa [hF] using (FiniteField.pow_card x)
  have expand_two_sq : ∀ f : PowerSeries F, f.expand 2 (by norm_num) = f ^ 2 := by
    intro f
    have hm := (MvPowerSeries.map_frobenius_expand (σ := Unit) (R := F) 2 (by norm_num) (f := f))
    simpa [hFrob, MvPowerSeries.map_id] using! hm
  have expand_four_fourth : ∀ f : PowerSeries F, f.expand 4 (by norm_num) = f ^ 4 := by
    intro f
    have hm := PowerSeries.expand_mul (R := F) 2 (by norm_num) 2 (by norm_num) f
    calc
      f.expand 4 (by norm_num) = (f.expand 2 (by norm_num)).expand 2 (by norm_num) := by
        simpa using hm
      _ = (f ^ 2).expand 2 (by norm_num) := by rw [expand_two_sq f]
      _ = (f ^ 2) ^ 2 := expand_two_sq (f ^ 2)
      _ = f ^ 4 := by ring
  have hrec_pow : α = α ^ 4 + PowerSeries.X * α ^ 2 := by
    simpa [expand_four_fourth α, expand_two_sq α] using hrec
  have add_self_zero : ∀ x : PowerSeries F, x + x = 0 := by
    intro x
    apply PowerSeries.ext
    intro n
    have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
    simp
    linear_combination (PowerSeries.coeff n x) * htwo
  have hcoeff0 : PowerSeries.coeff 0 α = 1 := by
    have hgood0 : putnam1989A6Good (1 :: (digits 2 0 ++ [1])) := by
      simp [Nat.digits_zero, putnam1989A6Good]
      intro i j hij hi _ hj _ _
      have hcases : i = 0 ∧ j = 1 := by omega
      rcases hcases with ⟨rfl, rfl⟩
      norm_num
    rw [hcoeff 0]
    rw [if_pos hgood0]
  have hunit : IsUnit α := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [hcoeff0]
    exact isUnit_one
  have hmain : α ^ 4 + PowerSeries.X * α ^ 2 + α = 0 := by
    calc
      α ^ 4 + PowerSeries.X * α ^ 2 + α = α + α := by rw [← hrec_pow]
      _ = 0 := add_self_zero α
  have hprod : α * (α ^ 3 + PowerSeries.X * α + 1) = 0 := by
    calc
      α * (α ^ 3 + PowerSeries.X * α + 1) = α ^ 4 + PowerSeries.X * α ^ 2 + α := by
        ring
      _ = 0 := hmain
  exact hunit.mul_left_cancel
    (by simpa using hprod : α * (α ^ 3 + PowerSeries.X * α + 1) = α * 0)
