import Mathlib

private lemma putnam_2014_a1_dvd_pred_factorial_of_not_prime_ne_four {n : ℕ} (hn2 : 2 ≤ n)
    (hnp : ¬ Nat.Prime n) (hn4 : n ≠ 4) : n ∣ (n - 1).factorial := by
  rcases (Nat.not_prime_iff_exists_mul_eq hn2).1 hnp with ⟨a, b, ha_lt, hb_lt, hab⟩
  have ha2 : 2 ≤ a := by
    by_contra h
    have ha1 : a ≤ 1 := by omega
    interval_cases a
    · omega
    · omega
  have hb2 : 2 ≤ b := by
    by_contra h
    have hb1 : b ≤ 1 := by omega
    interval_cases b
    · omega
    · omega
  have hne : a ≠ 2 ∨ b ≠ 2 := by
    by_contra h
    rw [not_or] at h
    have ha : a = 2 := by omega
    have hb : b = 2 := by omega
    apply hn4
    rw [← hab, ha, hb]
  have hab_le : a + b ≤ n - 1 := by
    have hle : a + b + 1 ≤ a * b := by
      rcases lt_or_eq_of_le ha2 with ha3 | haeq
      · nlinarith
      · rcases lt_or_eq_of_le hb2 with hb3 | hbeq
        · nlinarith
        · exfalso
          exact hne.elim (fun h => h haeq.symm) (fun h => h hbeq.symm)
    omega
  have hdiv1 : a * b ∣ (a + b).factorial := by
    have ha_dvd : a ∣ a.factorial := Nat.dvd_factorial (by omega) le_rfl
    have hb_dvd : b ∣ b.factorial := Nat.dvd_factorial (by omega) le_rfl
    exact (mul_dvd_mul ha_dvd hb_dvd).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add a b)
  have hdiv1n : n ∣ (a + b).factorial := by
    rw [← hab]
    exact hdiv1
  have hdiv2 : (a + b).factorial ∣ (n - 1).factorial :=
    Nat.factorial_dvd_factorial hab_le
  exact hdiv1n.trans hdiv2

private lemma putnam_2014_a1_rat_coeff_of_pos (m : ℕ) (hm : 0 < m) :
    ∃ q : ℚ, ((m : ℝ)^2 / ((m + 1).factorial : ℝ) = (q : ℝ)) ∧
      (q.num = 1 ∨ Prime q.num.natAbs) := by
  rcases eq_or_ne m 1 with rfl | hm1
  · refine ⟨Rat.mk' 1 2 (by decide) (by decide), ?_, ?_⟩
    · norm_num [Rat.cast_def]
    · left
      rfl
  by_cases hp : Nat.Prime m
  · let d : ℕ := (m + 1) * (m - 1).factorial
    have hd : d ≠ 0 := by positivity
    have hcop1 : m.Coprime (m + 1) := by
      simp only [add_comm m 1]
      exact Nat.coprime_add_self_right.mpr (by simp)
    have hcop2 : m.Coprime (m - 1).factorial := hp.coprime_factorial_of_lt (by omega)
    have hcopNat : m.Coprime d := by
      dsimp [d]
      exact (Nat.coprime_mul_iff_right).2 ⟨hcop1, hcop2⟩
    have hcop : (m : ℤ).natAbs.Coprime d := by simpa using hcopNat
    refine ⟨Rat.mk' (m : ℤ) d hd hcop, ?_, ?_⟩
    · simp only [Rat.cast_def]
      have hfac : ((m + 1).factorial : ℝ) = (m : ℝ) * (d : ℝ) := by
        dsimp [d]
        rw [Nat.factorial_succ]
        norm_cast
        rw [← Nat.mul_factorial_pred hm.ne']
        ring
      rw [hfac]
      field_simp [hm.ne']
      norm_num
    · right
      simpa using hp.prime
  by_cases hm4 : m = 4
  · subst m
    refine ⟨Rat.mk' 2 15 (by decide) (by decide), ?_, ?_⟩
    · norm_num [Rat.cast_def]
    · right
      exact Nat.prime_two.prime
  · have hm2 : 2 ≤ m := by omega
    have hdiv : m ∣ (m - 1).factorial :=
      putnam_2014_a1_dvd_pred_factorial_of_not_prime_ne_four hm2 hp hm4
    let t : ℕ := (m - 1).factorial / m
    let d : ℕ := (m + 1) * t
    have htpos : 0 < t := by
      dsimp [t]
      exact Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hdiv) hm
    have hd : d ≠ 0 := by positivity
    refine ⟨Rat.mk' 1 d hd (by simp), ?_, ?_⟩
    · simp only [Rat.cast_def]
      have ht : m * t = (m - 1).factorial := by
        dsimp [t]
        exact Nat.mul_div_cancel' hdiv
      have hfac : ((m + 1).factorial : ℝ) = (m : ℝ)^2 * (d : ℝ) := by
        dsimp [d]
        rw [Nat.factorial_succ]
        norm_cast
        rw [← Nat.mul_factorial_pred hm.ne']
        rw [← ht]
        ring
      rw [hfac]
      field_simp [hm.ne']
      norm_num
    · left
      rfl

private noncomputable def putnam_2014_a1_poly (k : ℕ) (x : ℝ) : ℝ :=
  x ^ 2 + ((2 : ℝ) * k - 1) * x + ((k : ℝ) - 1) ^ 2

private noncomputable def putnam_2014_a1_fun (x : ℝ) : ℝ :=
  (1 - x + x ^ 2) * Real.exp x

private lemma putnam_2014_a1_iteratedDeriv (k : ℕ) :
    iteratedDeriv k putnam_2014_a1_fun = fun x => putnam_2014_a1_poly k x * Real.exp x := by
  induction k with
  | zero =>
      funext x
      simp [putnam_2014_a1_fun, putnam_2014_a1_poly, iteratedDeriv_zero]
      ring
  | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      unfold putnam_2014_a1_poly
      simp (discharger := fun_prop) [deriv_fun_add, deriv_fun_sub]
      rw [show deriv (HMul.hMul (2 * (↑k : ℝ) - 1)) x = (2 * (↑k : ℝ) - 1) by
        simpa only [deriv_id'', mul_one] using
          (deriv_const_mul_field (x := x) (v := fun y : ℝ => y) (2 * (↑k : ℝ) - 1))]
      ring_nf

private lemma putnam_2014_a1_taylorCoeff (k : ℕ) :
    taylorCoeffWithin putnam_2014_a1_fun k Set.univ 0 =
      (((k : ℝ) - 1) ^ 2) / (k.factorial : ℝ) := by
  rw [taylorCoeffWithin, iteratedDerivWithin_univ]
  have h := congrFun (putnam_2014_a1_iteratedDeriv k) 0
  simp [putnam_2014_a1_poly] at h
  rw [h]
  simp [div_eq_mul_inv, mul_comm]

/--
Prove that every nonzero coefficient of the Taylor series of \[(1 - x + x^2)e^x\] about $x=0$ is a rational number whose numerator (in lowest terms) is either $1$ or a prime number.
-/
theorem putnam_2014_a1
(f : ℝ → ℝ)
(hf : ∀ x : ℝ, f x = (1 - x + x ^ 2) * Real.exp x)
(hfdiff : ContDiff ℝ ⊤ f)
(c : ℕ → ℝ)
(hc : ∀ k : ℕ, c k = taylorCoeffWithin f k Set.univ 0)
: ∀ k : ℕ, c k ≠ 0 → ∃ q : ℚ, c k = q ∧ (q.num = 1 ∨ Prime q.num.natAbs) :=
by
  intro k hk
  have _ : Continuous f := hfdiff.continuous
  have hf_eq : f = putnam_2014_a1_fun := by
    funext x
    exact hf x
  have hcoeff : c k = (((k : ℝ) - 1) ^ 2) / (k.factorial : ℝ) := by
    rw [hc k, hf_eq]
    exact putnam_2014_a1_taylorCoeff k
  rcases k with _ | k
  · refine ⟨1, ?_, ?_⟩
    · norm_num [hcoeff]
    · left
      rfl
  rcases k with _ | m
  · exfalso
    apply hk
    norm_num [hcoeff]
  · rcases putnam_2014_a1_rat_coeff_of_pos (m + 1) (Nat.succ_pos _) with ⟨q, hq, hqnum⟩
    refine ⟨q, ?_, hqnum⟩
    rw [hcoeff]
    have hnum : (((m + 1 + 1 : ℕ) : ℝ) - 1) ^ 2 = ((m + 1 : ℕ) : ℝ) ^ 2 := by
      norm_num
    rw [hnum]
    exact hq
