import Mathlib

open Filter Topology

set_option maxRecDepth 100000

abbrev putnam_2021_a5_solution : Set ℕ := {j : ℕ | ¬(42 ∣ j) ∧ ¬(46 ∣ j)}
-- {j : ℕ | ¬(42 ∣ j) ∧ ¬(46 ∣ j)}

private noncomputable def putnam_2021_a5_crtUnits :
    (ZMod (43 * 47))ˣ ≃* (ZMod 43)ˣ × (ZMod 47)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder (by norm_num : Nat.Coprime 43 47)).toMulEquiv).trans
    (@MulEquiv.prodUnits (ZMod 43) (ZMod 47) _ _)

private lemma putnam_2021_a5_mem_A {A : Finset ℕ}
    (hA : (A : Set ℕ) = {n | 1 ≤ n ∧ n ≤ 2021 ∧ Nat.gcd n 2021 = 1}) (n : ℕ) :
    n ∈ A ↔ 1 ≤ n ∧ n ≤ 2021 ∧ Nat.gcd n 2021 = 1 := by
  simpa using congrArg (fun s : Set ℕ => n ∈ s) hA

private lemma putnam_2021_a5_coprime_of_mem {A : Finset ℕ}
    (hA : (A : Set ℕ) = {n | 1 ≤ n ∧ n ≤ 2021 ∧ Nat.gcd n 2021 = 1})
    {n : ℕ} (hn : n ∈ A) : Nat.Coprime n (43 * 47) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  simpa using ((putnam_2021_a5_mem_A hA n).1 hn).2.2

private lemma putnam_2021_a5_lt_modulus_of_mem {A : Finset ℕ}
    (hA : (A : Set ℕ) = {n | 1 ≤ n ∧ n ≤ 2021 ∧ Nat.gcd n 2021 = 1})
    {n : ℕ} (hn : n ∈ A) : n < 43 * 47 := by
  have hmem := (putnam_2021_a5_mem_A hA n).1 hn
  have hne : n ≠ 2021 := by
    intro h
    rw [h] at hmem
    norm_num at hmem
  omega

private lemma putnam_2021_a5_crtUnits_fst_unitOf (n : ℕ)
    (h : Nat.Coprime n (43 * 47)) :
    ((putnam_2021_a5_crtUnits (ZMod.unitOfCoprime n h)).1 : ZMod 43) = n := by
  change (ZMod.cast ((ZMod.unitOfCoprime n h : ZMod (43 * 47))) : ZMod 43) = n
  simp [ZMod.coe_unitOfCoprime]

private lemma putnam_2021_a5_crtUnits_snd_unitOf (n : ℕ)
    (h : Nat.Coprime n (43 * 47)) :
    ((putnam_2021_a5_crtUnits (ZMod.unitOfCoprime n h)).2 : ZMod 47) = n := by
  change (ZMod.cast ((ZMod.unitOfCoprime n h : ZMod (43 * 47))) : ZMod 47) = n
  simp [ZMod.coe_unitOfCoprime]

private lemma putnam_2021_a5_sum_A_units_common {R : Type*} [AddCommMonoid R]
    {A : Finset ℕ}
    (hA : (A : Set ℕ) = {n | 1 ≤ n ∧ n ≤ 2021 ∧ Nat.gcd n 2021 = 1})
    (f : (ZMod (43 * 47))ˣ → R) (g : ℕ → R)
    (hfg : ∀ n (hn : n ∈ A),
      g n = f (ZMod.unitOfCoprime n (putnam_2021_a5_coprime_of_mem hA hn))) :
    (∑ n ∈ A, g n) = ∑ u : (ZMod (43 * 47))ˣ, f u := by
  classical
  apply Finset.sum_bij (fun n hn => ZMod.unitOfCoprime n (putnam_2021_a5_coprime_of_mem hA hn))
  · intro n hn
    exact Finset.mem_univ _
  · intro n hn m hm hunit
    have hcast0 := congrArg (fun u : (ZMod (43 * 47))ˣ => (u : ZMod (43 * 47))) hunit
    change
      ((ZMod.unitOfCoprime n (putnam_2021_a5_coprime_of_mem hA hn) : (ZMod (43 * 47))ˣ) :
          ZMod (43 * 47)) =
        ((ZMod.unitOfCoprime m (putnam_2021_a5_coprime_of_mem hA hm) : (ZMod (43 * 47))ˣ) :
          ZMod (43 * 47)) at hcast0
    have hcast : (n : ZMod (43 * 47)) = m := by
      rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime] at hcast0
      exact hcast0
    have hmod : n % (43 * 47) = m % (43 * 47) := by
      exact (ZMod.natCast_eq_natCast_iff' n m (43 * 47)).1 hcast
    rw [Nat.mod_eq_of_lt (putnam_2021_a5_lt_modulus_of_mem hA hn),
      Nat.mod_eq_of_lt (putnam_2021_a5_lt_modulus_of_mem hA hm)] at hmod
    exact hmod
  · intro u _
    let n := (u : ZMod (43 * 47)).val
    have hnpos : 1 ≤ n := by
      have hn0 : n ≠ 0 := by
        have hc : Nat.Coprime n (43 * 47) := by
          exact ZMod.val_coe_unit_coprime u
        intro hz
        rw [hz] at hc
        norm_num at hc
      omega
    have hnle : n ≤ 2021 := by
      have hlt : n < 43 * 47 := by
        exact ZMod.val_lt (u : ZMod (43 * 47))
      norm_num at hlt ⊢
      omega
    have hngcd : Nat.gcd n 2021 = 1 := by
      have hc : Nat.Coprime n (43 * 47) := by
        exact ZMod.val_coe_unit_coprime u
      rw [Nat.coprime_iff_gcd_eq_one] at hc
      simpa using hc
    refine ⟨n, ?_, ?_⟩
    · exact (putnam_2021_a5_mem_A hA n).2 ⟨hnpos, hnle, hngcd⟩
    · ext
      rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
  · intro n hn
    exact hfg n hn

private lemma putnam_2021_a5_sum_A_units_43 (j : ℕ) {A : Finset ℕ}
    (hA : (A : Set ℕ) = {n | 1 ≤ n ∧ n ≤ 2021 ∧ Nat.gcd n 2021 = 1}) :
    (∑ n ∈ A, ((n : ZMod 43) ^ j)) =
      ∑ u : (ZMod (43 * 47))ˣ, (((putnam_2021_a5_crtUnits u).1 : ZMod 43) ^ j) := by
  exact putnam_2021_a5_sum_A_units_common hA
    (fun u => (((putnam_2021_a5_crtUnits u).1 : ZMod 43) ^ j))
    (fun n => ((n : ZMod 43) ^ j))
    (by
      intro n hn
      dsimp
      rw [putnam_2021_a5_crtUnits_fst_unitOf])

private lemma putnam_2021_a5_sum_A_units_47 (j : ℕ) {A : Finset ℕ}
    (hA : (A : Set ℕ) = {n | 1 ≤ n ∧ n ≤ 2021 ∧ Nat.gcd n 2021 = 1}) :
    (∑ n ∈ A, ((n : ZMod 47) ^ j)) =
      ∑ u : (ZMod (43 * 47))ˣ, (((putnam_2021_a5_crtUnits u).2 : ZMod 47) ^ j) := by
  exact putnam_2021_a5_sum_A_units_common hA
    (fun u => (((putnam_2021_a5_crtUnits u).2 : ZMod 47) ^ j))
    (fun n => ((n : ZMod 47) ^ j))
    (by
      intro n hn
      dsimp
      rw [putnam_2021_a5_crtUnits_snd_unitOf])

private lemma putnam_2021_a5_sum_product_43 (j : ℕ) :
    (∑ x : (ZMod 43)ˣ × (ZMod 47)ˣ, ((x.1 : ZMod 43) ^ j)) =
      (46 : ZMod 43) * ∑ a : (ZMod 43)ˣ, ((a : ZMod 43) ^ j) := by
  have hcard47 : Fintype.card (ZMod 47)ˣ = 46 := by
    haveI : Fact (Nat.Prime 47) := ⟨by norm_num⟩
    rw [ZMod.card_units]
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_const, Finset.mul_sum, hcard47, mul_comm]

private lemma putnam_2021_a5_sum_product_47 (j : ℕ) :
    (∑ x : (ZMod 43)ˣ × (ZMod 47)ˣ, ((x.2 : ZMod 47) ^ j)) =
      (42 : ZMod 47) * ∑ b : (ZMod 47)ˣ, ((b : ZMod 47) ^ j) := by
  have hcard43 : Fintype.card (ZMod 43)ˣ = 42 := by
    haveI : Fact (Nat.Prime 43) := ⟨by norm_num⟩
    rw [ZMod.card_units]
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_const, Finset.mul_sum, hcard43, mul_comm]

private lemma putnam_2021_a5_46_ne_zero_zmod43 : (46 : ZMod 43) ≠ 0 := by
  decide

private lemma putnam_2021_a5_42_ne_zero_zmod47 : (42 : ZMod 47) ≠ 0 := by
  decide

private lemma putnam_2021_a5_sum_zero_mod_43 (j : ℕ) {A : Finset ℕ}
    (hA : (A : Set ℕ) = {n | 1 ≤ n ∧ n ≤ 2021 ∧ Nat.gcd n 2021 = 1}) :
    (((∑ n ∈ A, n ^ j : ℕ) : ZMod 43) = 0) ↔ ¬ 42 ∣ j := by
  have hsumA : ((∑ n ∈ A, n ^ j : ℕ) : ZMod 43) = ∑ n ∈ A, ((n : ZMod 43) ^ j) := by
    simp
  rw [hsumA, putnam_2021_a5_sum_A_units_43 j hA]
  have hunits :
      (∑ u : (ZMod (43 * 47))ˣ,
          (((putnam_2021_a5_crtUnits u).1 : ZMod 43) ^ j)) =
        ∑ x : (ZMod 43)ˣ × (ZMod 47)ˣ, ((x.1 : ZMod 43) ^ j) := by
    exact Fintype.sum_equiv putnam_2021_a5_crtUnits.toEquiv _ _ (by intro u; rfl)
  rw [hunits, putnam_2021_a5_sum_product_43 j]
  haveI : Fact (Nat.Prime 43) := ⟨by norm_num⟩
  have hfield :
      (∑ a : (ZMod 43)ˣ, ((a : ZMod 43) ^ j)) =
        if 42 ∣ j then (-1 : ZMod 43) else 0 := by
    simpa [ZMod.card] using (FiniteField.sum_pow_units (ZMod 43) j)
  rw [hfield]
  change ((46 : ZMod 43) * (if 42 ∣ j then (-1 : ZMod 43) else 0) = 0) ↔ ¬ 42 ∣ j
  by_cases h : 42 ∣ j
  · simp [h]
    exact putnam_2021_a5_46_ne_zero_zmod43
  · simp [h]

private lemma putnam_2021_a5_sum_zero_mod_47 (j : ℕ) {A : Finset ℕ}
    (hA : (A : Set ℕ) = {n | 1 ≤ n ∧ n ≤ 2021 ∧ Nat.gcd n 2021 = 1}) :
    (((∑ n ∈ A, n ^ j : ℕ) : ZMod 47) = 0) ↔ ¬ 46 ∣ j := by
  have hsumA : ((∑ n ∈ A, n ^ j : ℕ) : ZMod 47) = ∑ n ∈ A, ((n : ZMod 47) ^ j) := by
    simp
  rw [hsumA, putnam_2021_a5_sum_A_units_47 j hA]
  have hunits :
      (∑ u : (ZMod (43 * 47))ˣ,
          (((putnam_2021_a5_crtUnits u).2 : ZMod 47) ^ j)) =
        ∑ x : (ZMod 43)ˣ × (ZMod 47)ˣ, ((x.2 : ZMod 47) ^ j) := by
    exact Fintype.sum_equiv putnam_2021_a5_crtUnits.toEquiv _ _ (by intro u; rfl)
  rw [hunits, putnam_2021_a5_sum_product_47 j]
  haveI : Fact (Nat.Prime 47) := ⟨by norm_num⟩
  have hfield :
      (∑ b : (ZMod 47)ˣ, ((b : ZMod 47) ^ j)) =
        if 46 ∣ j then (-1 : ZMod 47) else 0 := by
    simpa [ZMod.card] using (FiniteField.sum_pow_units (ZMod 47) j)
  rw [hfield]
  change ((42 : ZMod 47) * (if 46 ∣ j then (-1 : ZMod 47) else 0) = 0) ↔ ¬ 46 ∣ j
  by_cases h : 46 ∣ j
  · simp [h]
    exact putnam_2021_a5_42_ne_zero_zmod47
  · simp [h]
/--
Let $A$ be the set of all integers $n$ such that $1 \leq n \leq 2021$ and $\gcd(n,2021)=1$. For every nonnegative integer $j$, let $S(j)=\sum_{n \in A}n^j$. Determine all values of $j$ such that $S(j)$ is a multiple of $2021$.
-/
theorem putnam_2021_a5
  (j : ℕ)
  (A : Finset ℕ)
  (S : ℕ → ℕ)
  (hA : A = {n | 1 ≤ n ∧ n ≤ 2021 ∧ Nat.gcd n 2021 = 1})
  (hS : ∀ j' : ℕ, S j' = ∑ n ∈ A, n ^ j') :
  (2021 ∣ S j) ↔ j ∈ putnam_2021_a5_solution :=
by
  change (2021 ∣ S j) ↔ (¬ 42 ∣ j ∧ ¬ 46 ∣ j)
  constructor
  · intro h2021
    have h43dvd : 43 ∣ S j := dvd_trans (by norm_num : 43 ∣ 2021) h2021
    have h47dvd : 47 ∣ S j := dvd_trans (by norm_num : 47 ∣ 2021) h2021
    have h43zero : (((∑ n ∈ A, n ^ j : ℕ) : ZMod 43) = 0) := by
      rw [← hS j]
      exact (ZMod.natCast_eq_zero_iff (S j) 43).2 h43dvd
    have h47zero : (((∑ n ∈ A, n ^ j : ℕ) : ZMod 47) = 0) := by
      rw [← hS j]
      exact (ZMod.natCast_eq_zero_iff (S j) 47).2 h47dvd
    exact ⟨(putnam_2021_a5_sum_zero_mod_43 j hA).1 h43zero,
      (putnam_2021_a5_sum_zero_mod_47 j hA).1 h47zero⟩
  · intro h
    have h43zero : (((∑ n ∈ A, n ^ j : ℕ) : ZMod 43) = 0) :=
      (putnam_2021_a5_sum_zero_mod_43 j hA).2 h.1
    have h47zero : (((∑ n ∈ A, n ^ j : ℕ) : ZMod 47) = 0) :=
      (putnam_2021_a5_sum_zero_mod_47 j hA).2 h.2
    have h43dvd : 43 ∣ S j := by
      rw [hS j]
      exact (ZMod.natCast_eq_zero_iff (∑ n ∈ A, n ^ j) 43).1 h43zero
    have h47dvd : 47 ∣ S j := by
      rw [hS j]
      exact (ZMod.natCast_eq_zero_iff (∑ n ∈ A, n ^ j) 47).1 h47zero
    have hprod : 43 * 47 ∣ S j :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 43 47) h43dvd h47dvd
    simpa using hprod
