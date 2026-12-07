import Mathlib

def b : ℕ → ℤ
| 0 => 0
| n + 1 => 2 * (b n) ^ 2 + b n + 1

def derivProd : ℕ → ℤ
| 0 => 1
| n + 1 => derivProd n * (4 * b n + 1)

def diffProd (n : ℕ) : ℕ → ℤ
| 0 => 1
| i + 1 => diffProd n i * (2 * (b (n + i) + b i) + 1)

def shiftedDerivProd (n : ℕ) : ℕ → ℤ
| 0 => 1
| i + 1 => shiftedDerivProd n i * (4 * b (n + i) + 1)

lemma pow_two_ne_zero (m : ℕ) : ((2 : ℤ) ^ m) ≠ 0 := by
  exact pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0)

lemma int_dvd_mul_sub_mul {M a b c d : ℤ} (hab : M ∣ a - b) (hcd : M ∣ c - d) :
    M ∣ a * c - b * d := by
  rcases hab with ⟨u, hu⟩
  rcases hcd with ⟨v, hv⟩
  refine ⟨u * c + b * v, ?_⟩
  calc
    a * c - b * d = (a - b) * c + b * (c - d) := by ring
    _ = (M * u) * c + b * (M * v) := by rw [hu, hv]
    _ = M * (u * c + b * v) := by ring

lemma int_dvd_sub_trans {M a b c : ℤ} (hab : M ∣ a - b) (hbc : M ∣ b - c) :
    M ∣ a - c := by
  rcases hab with ⟨u, hu⟩
  rcases hbc with ⟨v, hv⟩
  refine ⟨u + v, ?_⟩
  calc
    a - c = (a - b) + (b - c) := by ring
    _ = M * u + M * v := by rw [hu, hv]
    _ = M * (u + v) := by ring

lemma pow_two_succ_dvd_two_mul {m : ℕ} {x : ℤ} (h : ((2 : ℤ) ^ m) ∣ x) :
    ((2 : ℤ) ^ (m + 1)) ∣ 2 * x := by
  rcases h with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  rw [hu, pow_succ]
  ring

lemma pow_two_add_two_dvd_four_mul {m : ℕ} {x : ℤ} (h : ((2 : ℤ) ^ m) ∣ x) :
    ((2 : ℤ) ^ (m + 2)) ∣ 4 * x := by
  rcases h with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  rw [hu]
  ring_nf

lemma pow_two_dvd_of_congr {m : ℕ} {x : ℤ}
    (h : ((2 : ℤ) ^ (m + 1)) ∣ x - (2 : ℤ) ^ m) :
    ((2 : ℤ) ^ m) ∣ x := by
  rcases h with ⟨u, hu⟩
  refine ⟨1 + 2 * u, ?_⟩
  calc
    x = (x - (2 : ℤ) ^ m) + (2 : ℤ) ^ m := by ring
    _ = (2 : ℤ) ^ (m + 1) * u + (2 : ℤ) ^ m := by rw [hu]
    _ = (2 : ℤ) ^ m * (1 + 2 * u) := by
      rw [pow_succ]
      ring

lemma not_pow_two_succ_dvd_pow (m : ℕ) : ¬ ((2 : ℤ) ^ (m + 1)) ∣ (2 : ℤ) ^ m := by
  intro h
  rcases h with ⟨z, hz⟩
  have hcancel : (1 : ℤ) = 2 * z := by
    apply mul_left_cancel₀ (pow_two_ne_zero m)
    calc
      (2 : ℤ) ^ m * 1 = (2 : ℤ) ^ m := by ring
      _ = (2 : ℤ) ^ (m + 1) * z := by rw [hz]
      _ = ((2 : ℤ) ^ m * 2) * z := by rw [pow_succ]
      _ = (2 : ℤ) ^ m * (2 * z) := by ring
  have hdiv : (2 : ℤ) ∣ (1 : ℤ) := ⟨z, hcancel⟩
  norm_num at hdiv

lemma exact_pow_two_from_congr (m : ℕ) (x : ℤ)
    (h : ((2 : ℤ) ^ (m + 1)) ∣ x - (2 : ℤ) ^ m) :
    ((2 : ℤ) ^ m ∣ x) ∧ ¬ ((2 : ℤ) ^ (m + 1) ∣ x) := by
  constructor
  · exact pow_two_dvd_of_congr h
  · intro hx
    have htarget : ((2 : ℤ) ^ (m + 1)) ∣ (2 : ℤ) ^ m := by
      rcases hx with ⟨u, hu⟩
      rcases h with ⟨v, hv⟩
      refine ⟨u - v, ?_⟩
      calc
        (2 : ℤ) ^ m = x - (x - (2 : ℤ) ^ m) := by ring
        _ = x - (2 : ℤ) ^ (m + 1) * v := by rw [hv]
        _ = (2 : ℤ) ^ (m + 1) * u - (2 : ℤ) ^ (m + 1) * v := by rw [hu]
        _ = (2 : ℤ) ^ (m + 1) * (u - v) := by ring
    exact not_pow_two_succ_dvd_pow m htarget

lemma b_add_sub (n i : ℕ) :
    b (n + i) - b i = b n * diffProd n i := by
  induction i with
  | zero =>
      simp [b, diffProd]
  | succ i ih =>
      have hidx : n + (i + 1) = n + i + 1 := by omega
      calc
        b (n + (i + 1)) - b (i + 1)
            = (b (n + i) - b i) * (2 * (b (n + i) + b i) + 1) := by
              rw [hidx]
              simp [b]
              ring
        _ = b n * diffProd n (i + 1) := by
              rw [ih, diffProd]
              ring

lemma b_two_mul_sub (n : ℕ) :
    b (2 * n) - b n = b n * diffProd n n := by
  have h := b_add_sub n n
  simpa [two_mul] using h

lemma b_two_mul_eq (n : ℕ) :
    b (2 * n) = b n * (diffProd n n + 1) := by
  have h := b_two_mul_sub n
  calc
    b (2 * n) = (b (2 * n) - b n) + b n := by ring
    _ = b n * diffProd n n + b n := by rw [h]
    _ = b n * (diffProd n n + 1) := by ring

lemma derivProd_add (n i : ℕ) :
    derivProd (n + i) = derivProd n * shiftedDerivProd n i := by
  induction i with
  | zero =>
      simp [shiftedDerivProd]
  | succ i ih =>
      have hidx : n + (i + 1) = n + i + 1 := by omega
      rw [hidx, derivProd, ih, shiftedDerivProd]
      ring

lemma diffProd_congr_derivProd (n i m : ℕ) (hbn : ((2 : ℤ) ^ m) ∣ b n) :
    ((2 : ℤ) ^ (m + 1)) ∣ diffProd n i - derivProd i := by
  induction i with
  | zero =>
      simp [diffProd, derivProd]
  | succ i ih =>
      have hdelta : ((2 : ℤ) ^ m) ∣ b (n + i) - b i := by
        rw [b_add_sub n i]
        exact dvd_mul_of_dvd_left hbn _
      have hfactor :
          ((2 : ℤ) ^ (m + 1)) ∣
            (2 * (b (n + i) + b i) + 1) - (4 * b i + 1) := by
        have h2 := pow_two_succ_dvd_two_mul (m := m) hdelta
        convert h2 using 1
        ring
      exact int_dvd_mul_sub_mul ih hfactor

lemma shiftedDerivProd_congr_derivProd (n i m : ℕ) (hbn : ((2 : ℤ) ^ m) ∣ b n) :
    ((2 : ℤ) ^ (m + 2)) ∣ shiftedDerivProd n i - derivProd i := by
  induction i with
  | zero =>
      simp [shiftedDerivProd, derivProd]
  | succ i ih =>
      have hdelta : ((2 : ℤ) ^ m) ∣ b (n + i) - b i := by
        rw [b_add_sub n i]
        exact dvd_mul_of_dvd_left hbn _
      have hfactor :
          ((2 : ℤ) ^ (m + 2)) ∣
            (4 * b (n + i) + 1) - (4 * b i + 1) := by
        have h4 := pow_two_add_two_dvd_four_mul (m := m) hdelta
        convert h4 using 1
        ring
      exact int_dvd_mul_sub_mul ih hfactor

lemma derivProd_two_mul_congr_sq (n m : ℕ) (hbn : ((2 : ℤ) ^ m) ∣ b n) :
    ((2 : ℤ) ^ (m + 2)) ∣ derivProd (2 * n) - derivProd n ^ 2 := by
  have hshift := shiftedDerivProd_congr_derivProd n n m hbn
  have hadd := derivProd_add n n
  rcases hshift with ⟨u, hu⟩
  rw [two_mul, hadd]
  rw [sq]
  refine ⟨derivProd n * u, ?_⟩
  calc
    derivProd n * shiftedDerivProd n n - derivProd n * derivProd n =
        derivProd n * (shiftedDerivProd n n - derivProd n) := by ring
    _ = derivProd n * ((2 : ℤ) ^ (m + 2) * u) := by rw [hu]
    _ = (2 : ℤ) ^ (m + 2) * (derivProd n * u) := by ring

lemma pow_two_state (k : ℕ) :
    ((2 : ℤ) ^ (k + 3)) ∣ b (2 ^ (k + 1)) - (2 : ℤ) ^ (k + 2) ∧
    ((2 : ℤ) ^ (k + 3)) ∣
      derivProd (2 ^ (k + 1)) - (1 + (2 : ℤ) ^ (k + 2)) := by
  induction k with
  | zero =>
      constructor <;> norm_num [b, derivProd]
  | succ k ih =>
      rcases ih with ⟨hb, hR⟩
      let n : ℕ := 2 ^ (k + 1)
      let P : ℤ := diffProd n n
      have hbn_dvd : ((2 : ℤ) ^ (k + 2)) ∣ b n := by
        simpa [n] using pow_two_dvd_of_congr (m := k + 2) hb
      have hP_deriv :
          ((2 : ℤ) ^ (k + 3)) ∣ P - derivProd n := by
        simpa [P] using diffProd_congr_derivProd n n (k + 2) hbn_dvd
      have hP :
          ((2 : ℤ) ^ (k + 3)) ∣ P - (1 + (2 : ℤ) ^ (k + 2)) := by
        exact int_dvd_sub_trans hP_deriv (by simpa [n] using hR)
      have hP_four : (4 : ℤ) ∣ P - 1 := by
        rcases hP with ⟨u, hu⟩
        refine ⟨(2 : ℤ) ^ k + (2 : ℤ) ^ (k + 1) * u, ?_⟩
        calc
          P - 1 = (P - (1 + (2 : ℤ) ^ (k + 2))) + (2 : ℤ) ^ (k + 2) := by ring
          _ = (2 : ℤ) ^ (k + 3) * u + (2 : ℤ) ^ (k + 2) := by rw [hu]
          _ = 4 * ((2 : ℤ) ^ k + (2 : ℤ) ^ (k + 1) * u) := by
            ring_nf
      rcases hb with ⟨a, ha⟩
      rcases hP_four with ⟨s, hs⟩
      have hb_form : b n = (2 : ℤ) ^ (k + 2) * (1 + 2 * a) := by
        calc
          b n = (b n - (2 : ℤ) ^ (k + 2)) + (2 : ℤ) ^ (k + 2) := by ring
          _ = (2 : ℤ) ^ (k + 3) * a + (2 : ℤ) ^ (k + 2) := by
            rw [show b n - (2 : ℤ) ^ (k + 2) = (2 : ℤ) ^ (k + 3) * a by
              simpa [n] using ha]
          _ = (2 : ℤ) ^ (k + 2) * (1 + 2 * a) := by
            rw [show k + 3 = k + 2 + 1 by omega, pow_succ]
            ring
      have hP_plus : P + 1 = 2 * (1 + 2 * s) := by
        calc
          P + 1 = (P - 1) + 2 := by ring
          _ = 4 * s + 2 := by rw [hs]
          _ = 2 * (1 + 2 * s) := by ring
      have hpow_two_n : 2 * n = 2 ^ (k + 2) := by
        simp [n, show k + 2 = k + 1 + 1 by omega, pow_succ, Nat.mul_comm]
      have hb_two : b (2 * n) = b n * (P + 1) := by
        simpa [P] using b_two_mul_eq n
      constructor
      · refine ⟨a + s + 2 * a * s, ?_⟩
        calc
          b (2 ^ (k + 2)) - (2 : ℤ) ^ (k + 3)
              = b (2 * n) - (2 : ℤ) ^ (k + 3) := by rw [hpow_two_n]
          _ = (2 : ℤ) ^ (k + 2) * (1 + 2 * a) * (2 * (1 + 2 * s)) -
                (2 : ℤ) ^ (k + 3) := by rw [hb_two, hb_form, hP_plus]
          _ = (2 : ℤ) ^ (k + 4) * (a + s + 2 * a * s) := by
            rw [show k + 3 = k + 2 + 1 by omega, pow_succ]
            rw [show k + 4 = k + 3 + 1 by omega, pow_succ]
            ring
      · have hR_two_sq :
            ((2 : ℤ) ^ (k + 4)) ∣ derivProd (2 * n) - derivProd n ^ 2 := by
          simpa using derivProd_two_mul_congr_sq n (k + 2) hbn_dvd
        rcases hR with ⟨r, hr⟩
        have hR_sq :
            ((2 : ℤ) ^ (k + 4)) ∣
              derivProd n ^ 2 - (1 + (2 : ℤ) ^ (k + 3)) := by
          refine ⟨r + (2 : ℤ) ^ k * (1 + 2 * r) ^ 2, ?_⟩
          have hR_form :
              derivProd n = 1 + (2 : ℤ) ^ (k + 2) * (1 + 2 * r) := by
            calc
              derivProd n =
                  (derivProd n - (1 + (2 : ℤ) ^ (k + 2))) +
                    (1 + (2 : ℤ) ^ (k + 2)) := by ring
              _ = (2 : ℤ) ^ (k + 3) * r + (1 + (2 : ℤ) ^ (k + 2)) := by
                rw [show derivProd n - (1 + (2 : ℤ) ^ (k + 2)) =
                    (2 : ℤ) ^ (k + 3) * r by
                  simpa [n] using hr]
              _ = 1 + (2 : ℤ) ^ (k + 2) * (1 + 2 * r) := by
                rw [show k + 3 = k + 2 + 1 by omega, pow_succ]
                ring
          rw [hR_form]
          rw [show k + 3 = k + 2 + 1 by omega, pow_succ]
          rw [show k + 4 = k + 3 + 1 by omega, pow_succ]
          ring_nf
        have hR_two :
            ((2 : ℤ) ^ (k + 4)) ∣
              derivProd (2 * n) - (1 + (2 : ℤ) ^ (k + 3)) :=
          int_dvd_sub_trans hR_two_sq hR_sq
        simpa [hpow_two_n] using hR_two

/--
Let $b_0 = 0$ and, for $n \ge 0$, define $b_{n+1} = 2b_n^2 + b_n + 1$.
For each $k \ge 1$, show that $b_{2^{k+1}} - 2b_{2^k}$ is divisible by $2^{2k+2}$
but not by $2^{2k+3}$.
-/
theorem putnam_2025_a6 (k : ℕ) (hk : 1 ≤ k) :
    (2 ^ (2 * k + 2) : ℤ) ∣ (b (2 ^ (k + 1)) - 2 * b (2 ^ k)) ∧
    ¬((2 ^ (2 * k + 3) : ℤ) ∣ (b (2 ^ (k + 1)) - 2 * b (2 ^ k))) := by
  rcases k with _ | j
  · omega
  · let n : ℕ := 2 ^ (j + 1)
    let P : ℤ := diffProd n n
    rcases pow_two_state j with ⟨hb, hR⟩
    have hbn_dvd : ((2 : ℤ) ^ (j + 2)) ∣ b n := by
      simpa [n] using pow_two_dvd_of_congr (m := j + 2) hb
    have hP_deriv :
        ((2 : ℤ) ^ (j + 3)) ∣ P - derivProd n := by
      simpa [P] using diffProd_congr_derivProd n n (j + 2) hbn_dvd
    have hP :
        ((2 : ℤ) ^ (j + 3)) ∣ P - (1 + (2 : ℤ) ^ (j + 2)) := by
      exact int_dvd_sub_trans hP_deriv (by simpa [n] using hR)
    rcases hb with ⟨a, ha⟩
    rcases hP with ⟨c, hc⟩
    have hb_form : b n = (2 : ℤ) ^ (j + 2) * (1 + 2 * a) := by
      calc
        b n = (b n - (2 : ℤ) ^ (j + 2)) + (2 : ℤ) ^ (j + 2) := by ring
        _ = (2 : ℤ) ^ (j + 3) * a + (2 : ℤ) ^ (j + 2) := by
          rw [show b n - (2 : ℤ) ^ (j + 2) = (2 : ℤ) ^ (j + 3) * a by
            simpa [n] using ha]
        _ = (2 : ℤ) ^ (j + 2) * (1 + 2 * a) := by
          rw [show j + 3 = j + 2 + 1 by omega, pow_succ]
          ring
    have hPm1_form : P - 1 = (2 : ℤ) ^ (j + 2) * (1 + 2 * c) := by
      calc
        P - 1 = (P - (1 + (2 : ℤ) ^ (j + 2))) + (2 : ℤ) ^ (j + 2) := by ring
        _ = (2 : ℤ) ^ (j + 3) * c + (2 : ℤ) ^ (j + 2) := by rw [hc]
        _ = (2 : ℤ) ^ (j + 2) * (1 + 2 * c) := by
          rw [show j + 3 = j + 2 + 1 by omega, pow_succ]
          ring
    have hpow_n : 2 ^ (j + 1) = n := rfl
    have hpow_two_n : 2 * n = 2 ^ (j + 2) := by
      simp [n, show j + 2 = j + 1 + 1 by omega, pow_succ, Nat.mul_comm]
    have hD : b (2 * n) - 2 * b n = b n * (P - 1) := by
      have h := b_two_mul_sub n
      calc
        b (2 * n) - 2 * b n = (b (2 * n) - b n) - b n := by ring
        _ = b n * P - b n := by
          rw [h]
        _ = b n * (P - 1) := by ring
    have hA_sq :
        ((2 : ℤ) ^ (j + 2)) ^ 2 = (2 : ℤ) ^ (2 * (j + 1) + 2) := by
      rw [← pow_mul]
      congr 1
      omega
    have htwo_A_sq :
        2 * ((2 : ℤ) ^ (j + 2)) ^ 2 = (2 : ℤ) ^ (2 * (j + 1) + 3) := by
      rw [hA_sq]
      rw [show 2 * (j + 1) + 3 = 2 * (j + 1) + 2 + 1 by omega, pow_succ]
      ring
    have hcong :
        ((2 : ℤ) ^ (2 * (j + 1) + 3)) ∣
          (b (2 ^ ((j + 1) + 1)) - 2 * b (2 ^ (j + 1))) -
            (2 : ℤ) ^ (2 * (j + 1) + 2) := by
      refine ⟨a + c + 2 * a * c, ?_⟩
      calc
        (b (2 ^ ((j + 1) + 1)) - 2 * b (2 ^ (j + 1))) -
            (2 : ℤ) ^ (2 * (j + 1) + 2)
            = (b (2 * n) - 2 * b n) - (2 : ℤ) ^ (2 * (j + 1) + 2) := by
              rw [hpow_n, show 2 ^ ((j + 1) + 1) = 2 * n by
                rw [show (j + 1) + 1 = j + 2 by omega, ← hpow_two_n]]
        _ = ((2 : ℤ) ^ (j + 2) * (1 + 2 * a)) *
              ((2 : ℤ) ^ (j + 2) * (1 + 2 * c)) -
              (2 : ℤ) ^ (2 * (j + 1) + 2) := by
              rw [hD, hb_form, hPm1_form]
        _ = 2 * ((2 : ℤ) ^ (j + 2)) ^ 2 * (a + c + 2 * a * c) := by
              rw [← hA_sq]
              ring
        _ = (2 : ℤ) ^ (2 * (j + 1) + 3) * (a + c + 2 * a * c) := by
              rw [htwo_A_sq]
    simpa using exact_pow_two_from_congr (2 * (j + 1) + 2)
      (b (2 ^ ((j + 1) + 1)) - 2 * b (2 ^ (j + 1))) hcong
