import Mathlib

open Matrix Filter Topology Set Nat

private lemma putnam_1969_b1_sum_zmod_zero
    (m n : ℕ) [NeZero m]
    (hn0 : n ≠ 0)
    (hnmod : (n : ZMod m) = -1)
    (hone : (1 : ZMod m) ≠ -1)
    (hsq : ∀ d ∈ divisors n, (d : ZMod m) * (d : ZMod m) = 1) :
    (∑ d ∈ divisors n, (d : ZMod m)) = 0 := by
  classical
  refine Finset.sum_involution (s := divisors n) (f := fun d => (d : ZMod m))
    (g := fun d _ => n / d) ?hpair ?hfixed ?hmem ?hinvol
  · intro d hd
    have hddvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hmul_nat : d * (n / d) = n := Nat.mul_div_cancel' hddvd
    have hmul : (d : ZMod m) * (n / d : ZMod m) = (n : ZMod m) := by
      rw [← Nat.cast_mul]
      simpa using congrArg (fun x : ℕ => (x : ZMod m)) hmul_nat
    have hd2 := hsq d hd
    have hdiv : (n / d : ZMod m) = -(d : ZMod m) := by
      calc
        (n / d : ZMod m) = 1 * (n / d : ZMod m) := by ring
        _ = ((d : ZMod m) * (d : ZMod m)) * (n / d : ZMod m) := by rw [hd2]
        _ = (d : ZMod m) * ((d : ZMod m) * (n / d : ZMod m)) := by ring
        _ = (d : ZMod m) * (n : ZMod m) := by rw [hmul]
        _ = (d : ZMod m) * (-1) := by rw [hnmod]
        _ = -(d : ZMod m) := by ring
    change (d : ZMod m) + (n / d : ZMod m) = 0
    rw [hdiv]
    ring
  · intro d hd _hdne hfix
    change n / d = d at hfix
    have hddvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hmul_nat : d * (n / d) = n := Nat.mul_div_cancel' hddvd
    have hmul : (d : ZMod m) * (n / d : ZMod m) = (n : ZMod m) := by
      rw [← Nat.cast_mul]
      simpa using congrArg (fun x : ℕ => (x : ZMod m)) hmul_nat
    have hd2 := hsq d hd
    have hone_eq : (1 : ZMod m) = -1 := by
      calc
        (1 : ZMod m) = (d : ZMod m) * (d : ZMod m) := hd2.symm
        _ = (d : ZMod m) * (n / d : ZMod m) := by rw [hfix]
        _ = (n : ZMod m) := hmul
        _ = -1 := hnmod
    exact hone hone_eq
  · intro d hd
    have hddvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hddvd, hn0⟩
  · intro d hd
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn0

private lemma putnam_1969_b1_dvd_sum
    (m n : ℕ) [NeZero m]
    (hn0 : n ≠ 0)
    (hnmod : (n : ZMod m) = -1)
    (hone : (1 : ZMod m) ≠ -1)
    (hsq : ∀ d ∈ divisors n, (d : ZMod m) * (d : ZMod m) = 1) :
    m ∣ ∑ d ∈ divisors n, d := by
  have hz := putnam_1969_b1_sum_zmod_zero m n hn0 hnmod hone hsq
  exact (ZMod.natCast_eq_zero_iff (∑ d ∈ divisors n, d) m).mp (by
    simpa using hz)

private lemma putnam_1969_b1_zmod_eq_neg_one
    (m n : ℕ) [NeZero m] (hm : m ∣ 24) (hn : 24 ∣ n + 1) :
    (n : ZMod m) = -1 := by
  have hm1 : m ∣ n + 1 := hm.trans hn
  have hzero : ((n + 1 : ℕ) : ZMod m) = 0 :=
    (ZMod.natCast_eq_zero_iff (n + 1) m).2 hm1
  have hzero' : (n : ZMod m) + 1 = 0 := by simpa using hzero
  have hsub : (n : ZMod m) + 1 - 1 = 0 - 1 := by rw [hzero']
  simpa using hsub

private lemma putnam_1969_b1_sq_zmod8 {d : ℕ} (hodd : Odd d) :
    (d : ZMod 8) * (d : ZMod 8) = 1 := by
  rw [← Nat.cast_mul]
  apply (ZMod.natCast_eq_natCast_iff (d * d) 1 8).2
  have hres : d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 5 ∨ d % 8 = 7 := by
    have h2 : d % 2 = 1 := Nat.odd_iff.mp hodd
    have hlt : d % 8 < 8 := Nat.mod_lt d (by norm_num)
    omega
  rcases hres with hres | hres | hres | hres
  · have hd : d ≡ 1 [MOD 8] := by
      have h : 1 ≡ d [MOD 8] := by simpa [hres] using Nat.mod_modEq d 8
      exact h.symm
    exact (hd.mul hd).trans (by norm_num)
  · have hd : d ≡ 3 [MOD 8] := by
      have h : 3 ≡ d [MOD 8] := by simpa [hres] using Nat.mod_modEq d 8
      exact h.symm
    exact (hd.mul hd).trans (by norm_num)
  · have hd : d ≡ 5 [MOD 8] := by
      have h : 5 ≡ d [MOD 8] := by simpa [hres] using Nat.mod_modEq d 8
      exact h.symm
    exact (hd.mul hd).trans (by norm_num)
  · have hd : d ≡ 7 [MOD 8] := by
      have h : 7 ≡ d [MOD 8] := by simpa [hres] using Nat.mod_modEq d 8
      exact h.symm
    exact (hd.mul hd).trans (by norm_num)

private lemma putnam_1969_b1_sq_zmod3 {d : ℕ} (h : ¬ 3 ∣ d) :
    (d : ZMod 3) * (d : ZMod 3) = 1 := by
  rw [← Nat.cast_mul]
  apply (ZMod.natCast_eq_natCast_iff (d * d) 1 3).2
  have hres : d % 3 = 1 ∨ d % 3 = 2 := by
    have hlt : d % 3 < 3 := Nat.mod_lt d (by norm_num)
    have hnot0 : d % 3 ≠ 0 := by
      intro h0
      exact h ((Nat.dvd_iff_mod_eq_zero).2 h0)
    omega
  rcases hres with hres | hres
  · have hd : d ≡ 1 [MOD 3] := by
      have hmod : 1 ≡ d [MOD 3] := by simpa [hres] using Nat.mod_modEq d 3
      exact hmod.symm
    exact (hd.mul hd).trans (by norm_num)
  · have hd : d ≡ 2 [MOD 3] := by
      have hmod : 2 ≡ d [MOD 3] := by simpa [hres] using Nat.mod_modEq d 3
      exact hmod.symm
    exact (hd.mul hd).trans (by norm_num)

/--
Let $n$ be a positive integer such that $n+1$ is divisible by $24$. Prove that the sum of all the divisors of $n$ is divisible by $24$.
-/
theorem putnam_1969_b1
(n : ℕ)
(hnpos : n > 0)
(hn : 24 ∣ n + 1)
: 24 ∣ ∑ d ∈ divisors n, d :=
by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hnpos
  have hnodd : Odd n := by
    rw [Nat.odd_iff]
    rcases hn with ⟨k, hk⟩
    omega
  have hn8 : (n : ZMod 8) = -1 :=
    putnam_1969_b1_zmod_eq_neg_one 8 n (by norm_num) hn
  have hn3 : (n : ZMod 3) = -1 :=
    putnam_1969_b1_zmod_eq_neg_one 3 n (by norm_num) hn
  have h8dvd : 8 ∣ ∑ d ∈ divisors n, d := by
    refine putnam_1969_b1_dvd_sum 8 n hn0 hn8 (by decide) ?_
    intro d hd
    exact putnam_1969_b1_sq_zmod8 (Odd.of_dvd_nat hnodd (Nat.dvd_of_mem_divisors hd))
  have h3dvd : 3 ∣ ∑ d ∈ divisors n, d := by
    refine putnam_1969_b1_dvd_sum 3 n hn0 hn3 (by decide) ?_
    intro d hd
    apply putnam_1969_b1_sq_zmod3
    intro h3d
    have h3n : 3 ∣ n := h3d.trans (Nat.dvd_of_mem_divisors hd)
    rcases hn with ⟨k, hk⟩
    rcases h3n with ⟨j, hj⟩
    omega
  have h24 : 8 * 3 ∣ ∑ d ∈ divisors n, d :=
    (by norm_num : Nat.Coprime 8 3).mul_dvd_of_dvd_of_dvd h8dvd h3dvd
  simpa [show 8 * 3 = 24 by norm_num] using h24
