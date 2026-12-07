import Mathlib

open Set Nat Polynomial

abbrev putnam_1974_a6_solution : ℕ := 25
-- 25

private lemma putnam_1974_a6_dvd_fwdDiff_iter {N : ℤ} {g : ℤ → ℤ}
    (hg : ∀ x, N ∣ g x) (k : ℕ) :
    ∀ x, N ∣ (((fwdDiff (1 : ℤ))^[k]) g) x := by
  induction k with
  | zero =>
      intro x
      simpa using hg x
  | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply']
      dsimp [fwdDiff]
      exact dvd_sub (ih (x + 1)) (ih x)

private lemma putnam_1974_a6_modulus_dvd_factorial {f : Polynomial ℤ}
    (hfmonic : f.Monic) (hfvals : ∀ x : ℤ, (10 ^ 6 : ℤ) ∣ f.eval x) :
    (10 ^ 6 : ℤ) ∣ (Nat.factorial f.natDegree : ℤ) := by
  have hdiff_dvd := putnam_1974_a6_dvd_fwdDiff_iter hfvals f.natDegree (0 : ℤ)
  have hdiff_eq : (((fwdDiff (1 : ℤ))^[f.natDegree]) f.eval) 0 =
      (Nat.factorial f.natDegree : ℤ) := by
    have h := congr_fun (Polynomial.fwdDiff_iter_degree_eq_factorial (P := f)) (0 : ℤ)
    simpa [hfmonic.leadingCoeff, nsmul_eq_mul, smul_eq_mul] using h
  simpa [hdiff_eq] using hdiff_dvd

private lemma putnam_1974_a6_not_five_pow_six_dvd_factorial_of_lt_25 {n : ℕ}
    (hn : n < 25) : ¬ 5 ^ 6 ∣ Nat.factorial n := by
  intro h
  have hlog : Nat.log 5 n < 3 := by
    apply Nat.log_lt_of_lt_pow' (by decide : (3 : ℕ) ≠ 0)
    nlinarith [hn]
  have hp : Nat.Prime 5 := by norm_num
  have hle : 6 ≤ n / 5 + n / 25 := by
    simpa [Finset.sum_Ico_succ_top] using (hp.pow_dvd_factorial_iff hlog).mp h
  have hdiv5 : n / 5 ≤ 4 := by
    exact Nat.div_le_of_le_mul (by omega)
  have hdiv25 : n / 25 = 0 := Nat.div_eq_of_lt hn
  omega

/--
Given $n$, let $k(n)$ be the minimal degree of any monic integral polynomial $f$ such that the value of $f(x)$ is divisible by $n$ for every integer $x$. Find the value of $k(1000000)$.
-/
theorem putnam_1974_a6
(hdivnallx : Polynomial ℤ → Prop)
(hdivnallx_def : hdivnallx = fun f => Monic f ∧ (∀ x : ℤ, (10^6 : ℤ) ∣ f.eval x))
: sInf {d : ℕ | ∃ f : Polynomial ℤ, hdivnallx f ∧ d = f.natDegree} = putnam_1974_a6_solution :=
by
  classical
  let S : Set ℕ := {d : ℕ | ∃ f : Polynomial ℤ, hdivnallx f ∧ d = f.natDegree}
  have h25mem : 25 ∈ S := by
    refine ⟨descPochhammer ℤ 25, ?_, ?_⟩
    · rw [hdivnallx_def]
      refine ⟨monic_descPochhammer ℤ 25, ?_⟩
      intro x
      have hfac : (10 ^ 6 : ℤ) ∣ (Nat.factorial 25 : ℤ) := by
        norm_num [Nat.factorial]
      have hchoose := Ring.descPochhammer_eq_factorial_smul_choose (r := x) (n := 25)
      have heval : (descPochhammer ℤ 25).eval x =
          (Nat.factorial 25 : ℤ) * Ring.choose x 25 := by
        rw [Polynomial.eval_eq_smeval]
        simpa [nsmul_eq_mul, smul_eq_mul] using hchoose
      rw [heval]
      exact dvd_mul_of_dvd_left hfac _
    · exact (descPochhammer_natDegree ℤ 25).symm
  have hlower : ∀ d ∈ S, 25 ≤ d := by
    intro d hd
    rcases hd with ⟨f, hf, hddeg⟩
    subst d
    rw [hdivnallx_def] at hf
    rcases hf with ⟨hfmonic, hfvals⟩
    have hfacZ := putnam_1974_a6_modulus_dvd_factorial hfmonic hfvals
    have hfiveZ : (5 ^ 6 : ℤ) ∣ (Nat.factorial f.natDegree : ℤ) := by
      exact dvd_trans (by norm_num : (5 ^ 6 : ℤ) ∣ (10 ^ 6 : ℤ)) hfacZ
    have hfiveNat : 5 ^ 6 ∣ Nat.factorial f.natDegree := by
      exact Int.ofNat_dvd.mp hfiveZ
    exact le_of_not_gt fun hlt =>
      putnam_1974_a6_not_five_pow_six_dvd_factorial_of_lt_25 hlt hfiveNat
  have hne : S.Nonempty := ⟨25, h25mem⟩
  have hle25 : sInf S ≤ 25 := csInf_le (OrderBot.bddBelow S) h25mem
  have hge25 : 25 ≤ sInf S := le_csInf hne hlower
  have hsInf : sInf S = 25 := le_antisymm hle25 hge25
  simpa [S, putnam_1974_a6_solution] using hsInf
