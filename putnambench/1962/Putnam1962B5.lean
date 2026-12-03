import Mathlib

open scoped BigOperators

private lemma putnam_1962_b5_pair_scaled {a b : ℝ} {p j : ℕ}
    (_hb0 : 0 ≤ b) (hba : b ≤ a) (hj : j ≤ p) :
    a ^ j * b ^ (p - j) + a ^ (p - j) * b ^ j ≤ a ^ p + b ^ p := by
  have hbja : b ^ j ≤ a ^ j := by gcongr
  have hbpja : b ^ (p - j) ≤ a ^ (p - j) := by gcongr
  have h1 : 0 ≤ a ^ j - b ^ j := sub_nonneg.mpr hbja
  have h2 : 0 ≤ a ^ (p - j) - b ^ (p - j) := sub_nonneg.mpr hbpja
  have hprod : 0 ≤ (a ^ j - b ^ j) * (a ^ (p - j) - b ^ (p - j)) :=
    mul_nonneg h1 h2
  have hapow : a ^ j * a ^ (p - j) = a ^ p := by
    rw [← pow_add]
    exact congrArg (fun q => a ^ q) (Nat.add_sub_of_le hj)
  have hbpow : b ^ j * b ^ (p - j) = b ^ p := by
    rw [← pow_add]
    exact congrArg (fun q => b ^ q) (Nat.add_sub_of_le hj)
  ring_nf at hprod
  rw [hapow, hbpow] at hprod
  nlinarith

private lemma putnam_1962_b5_geom_trap_scaled (p : ℕ) {a b : ℝ}
    (hb0 : 0 ≤ b) (hba : b ≤ a) :
    2 * (∑ j ∈ Finset.range (p + 1), a ^ j * b ^ (p - j)) ≤
      (p + 1 : ℝ) * (a ^ p + b ^ p) := by
  let S : ℝ := ∑ j ∈ Finset.range (p + 1), a ^ j * b ^ (p - j)
  have hterm : ∀ j, j ∈ Finset.range (p + 1) →
      a ^ j * b ^ (p - j) + a ^ (p - j) * b ^ j ≤ a ^ p + b ^ p := by
    intro j hj
    exact putnam_1962_b5_pair_scaled hb0 hba
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib] at hsum
  have hreflect0 :=
    Finset.sum_range_reflect (fun j => a ^ j * b ^ (p - j)) (p + 1)
  have hswap : (∑ j ∈ Finset.range (p + 1), a ^ (p - j) * b ^ j) =
      ∑ j ∈ Finset.range (p + 1), a ^ (p - j) * b ^ (p - (p - j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : p - (p - j) = j := by omega
    rw [hsub]
  have hreflect : (∑ j ∈ Finset.range (p + 1), a ^ (p - j) * b ^ j) =
      ∑ j ∈ Finset.range (p + 1), a ^ j * b ^ (p - j) := by
    rw [hswap]
    simpa [Nat.add_sub_cancel_right] using hreflect0
  have hleft : (∑ j ∈ Finset.range (p + 1), a ^ j * b ^ (p - j)) +
      (∑ j ∈ Finset.range (p + 1), a ^ (p - j) * b ^ j) = 2 * S := by
    dsimp [S]
    rw [hreflect]
    ring
  have hright : (∑ _j ∈ Finset.range (p + 1), (a ^ p + b ^ p)) =
      (p + 1 : ℝ) * (a ^ p + b ^ p) := by
    simp
    ring
  calc
    2 * S =
        (∑ j ∈ Finset.range (p + 1), a ^ j * b ^ (p - j)) +
          (∑ j ∈ Finset.range (p + 1), a ^ (p - j) * b ^ j) := hleft.symm
    _ ≤ ∑ _j ∈ Finset.range (p + 1), (a ^ p + b ^ p) := hsum
    _ = (p + 1 : ℝ) * (a ^ p + b ^ p) := hright

private lemma putnam_1962_b5_unit_power_upper (p k : ℕ) :
    (p + 1 : ℝ) * (k : ℝ) ^ p ≤
      ((k + 1 : ℕ) : ℝ) ^ (p + 1) - (k : ℝ) ^ (p + 1) := by
  have hgeom := geom_sum₂_mul_of_ge
    (x := ((k + 1 : ℕ) : ℝ)) (y := (k : ℝ))
    (by exact_mod_cast Nat.le_succ k : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) (p + 1)
  have hterm : ∀ j, j ∈ Finset.range (p + 1) →
      (k : ℝ) ^ p ≤ ((k + 1 : ℕ) : ℝ) ^ j * (k : ℝ) ^ (p - j) := by
    intro j hj
    have hjle : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc
      (k : ℝ) ^ p = (k : ℝ) ^ j * (k : ℝ) ^ (p - j) := by
        rw [← pow_add]
        exact congrArg (fun q => (k : ℝ) ^ q) (Nat.add_sub_of_le hjle).symm
      _ ≤ ((k + 1 : ℕ) : ℝ) ^ j * (k : ℝ) ^ (p - j) := by
        gcongr
        norm_num
  have hsum := Finset.sum_le_sum hterm
  have hconst : (∑ _j ∈ Finset.range (p + 1), (k : ℝ) ^ p) =
      (p + 1 : ℝ) * (k : ℝ) ^ p := by
    simp
  have hdiff : (∑ j ∈ Finset.range (p + 1),
        ((k + 1 : ℕ) : ℝ) ^ j * (k : ℝ) ^ (p - j)) =
      ((k + 1 : ℕ) : ℝ) ^ (p + 1) - (k : ℝ) ^ (p + 1) := by
    simpa using hgeom
  rwa [hconst, hdiff] at hsum

private lemma putnam_1962_b5_unit_power_trapezoid (p k : ℕ) :
    2 * (((k + 1 : ℕ) : ℝ) ^ (p + 1) - (k : ℝ) ^ (p + 1)) ≤
      (p + 1 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ p + (k : ℝ) ^ p) := by
  have hgeom := geom_sum₂_mul_of_ge
    (x := ((k + 1 : ℕ) : ℝ)) (y := (k : ℝ))
    (by exact_mod_cast Nat.le_succ k : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) (p + 1)
  have hdiff : (∑ j ∈ Finset.range (p + 1),
        ((k + 1 : ℕ) : ℝ) ^ j * (k : ℝ) ^ (p - j)) =
      ((k + 1 : ℕ) : ℝ) ^ (p + 1) - (k : ℝ) ^ (p + 1) := by
    simpa using hgeom
  have hscaled := putnam_1962_b5_geom_trap_scaled (p := p)
    (a := ((k + 1 : ℕ) : ℝ)) (b := (k : ℝ)) (by positivity)
    (by exact_mod_cast Nat.le_succ k : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
  rwa [hdiff] at hscaled

private lemma putnam_1962_b5_power_sum_upper (p m : ℕ) :
    (∑ j ∈ Finset.range m, (j : ℝ) ^ p) ≤ (m : ℝ) ^ (p + 1) / (p + 1) := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have hstep := putnam_1962_b5_unit_power_upper p m
      have hp1pos : 0 < (p + 1 : ℝ) := by positivity
      calc
        (∑ j ∈ Finset.range m, (j : ℝ) ^ p) + (m : ℝ) ^ p
            ≤ (m : ℝ) ^ (p + 1) / (p + 1) + (m : ℝ) ^ p := by
              exact add_le_add ih (le_refl _)
        _ ≤ ((m + 1 : ℕ) : ℝ) ^ (p + 1) / (p + 1) := by
              field_simp [hp1pos.ne']
              ring_nf at hstep ⊢
              nlinarith [hstep]

private lemma putnam_1962_b5_power_sum_lower (p m : ℕ) (hp : 2 ≤ p) (hm : 1 ≤ m) :
    (m : ℝ) ^ (p + 1) / (p + 1) + (m : ℝ) ^ p / 2 <
      ∑ j ∈ Finset.range (m + 1), (j : ℝ) ^ p := by
  refine Nat.le_induction ?base ?step m hm
  · have hp0 : p ≠ 0 := by omega
    have hp1gt : (2 : ℝ) < (p + 1 : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hp
    have hfrac : (1 : ℝ) / (p + 1) < 1 / 2 := by
      have hp1pos : 0 < (p + 1 : ℝ) := by positivity
      field_simp [hp1pos.ne']
      linarith
    have hbase : (1 : ℝ) / (p + 1) + 1 / 2 < 1 := by linarith
    have hsum_base : (∑ j ∈ Finset.range (1 + 1), (j : ℝ) ^ p) = 1 := by
      rw [show (1 + 1 : ℕ) = 1 + 1 by norm_num, Finset.sum_range_succ]
      rw [show (1 : ℕ) = 0 + 1 by norm_num, Finset.sum_range_succ]
      simp [hp0]
    rw [hsum_base]
    simpa [hp0] using hbase
  · intro k hk ih
    rw [Finset.sum_range_succ]
    have hstep := putnam_1962_b5_unit_power_trapezoid p k
    have hp1pos : 0 < (p + 1 : ℝ) := by positivity
    have hLstep :
        ((k + 1 : ℕ) : ℝ) ^ (p + 1) / (p + 1) +
            ((k + 1 : ℕ) : ℝ) ^ p / 2 ≤
          (k : ℝ) ^ (p + 1) / (p + 1) + (k : ℝ) ^ p / 2 +
            ((k + 1 : ℕ) : ℝ) ^ p := by
      field_simp [hp1pos.ne']
      ring_nf at hstep ⊢
      nlinarith [hstep]
    calc
      ((k + 1 : ℕ) : ℝ) ^ (p + 1) / (p + 1) +
          ((k + 1 : ℕ) : ℝ) ^ p / 2
          ≤ (k : ℝ) ^ (p + 1) / (p + 1) + (k : ℝ) ^ p / 2 +
              ((k + 1 : ℕ) : ℝ) ^ p := hLstep
      _ < (∑ j ∈ Finset.range (k + 1), (j : ℝ) ^ p) +
              ((k + 1 : ℕ) : ℝ) ^ p := by
            simpa [add_comm, add_left_comm, add_assoc] using
              add_lt_add_right ih (((k + 1 : ℕ) : ℝ) ^ p)
      _ = (∑ j ∈ Finset.range (k + 1), (j : ℝ) ^ p) +
              ((k + 1 : ℕ) : ℝ) ^ p := rfl

private lemma putnam_1962_b5_shifted_power_sum (m : ℕ) (hm0 : m ≠ 0) :
    (∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ) ^ m)) =
      ∑ j ∈ Finset.range (m + 1), (j : ℝ) ^ m := by
  rw [Finset.sum_range_succ']
  simp [hm0]

private lemma putnam_1962_b5_nat (m : ℕ) (hm2 : 2 ≤ m) :
    (3 * (m : ℝ) + 1) / (2 * m + 2) <
        ∑ k ∈ Finset.range m, ((((k + 1 : ℕ) : ℝ) / m) ^ m) ∧
      ∑ k ∈ Finset.range m, ((((k + 1 : ℕ) : ℝ) / m) ^ m) < 2 := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : 1 ≤ m := by omega
  have hmpos : 0 < (m : ℝ) := by positivity
  have hmpowpos : 0 < (m : ℝ) ^ m := by positivity
  let P : ℝ := ∑ j ∈ Finset.range (m + 1), (j : ℝ) ^ m
  let S : ℝ := ∑ k ∈ Finset.range m, ((((k + 1 : ℕ) : ℝ) / m) ^ m)
  have hshift := putnam_1962_b5_shifted_power_sum m hm0
  have hS : S = P / (m : ℝ) ^ m := by
    dsimp [S, P]
    calc
      (∑ k ∈ Finset.range m, ((((k + 1 : ℕ) : ℝ) / m) ^ m))
          = ∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ) ^ m / (m : ℝ) ^ m) := by
              apply Finset.sum_congr rfl
              intro k _hk
              rw [div_pow]
      _ = (∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ) ^ m)) / (m : ℝ) ^ m := by
              rw [Finset.sum_div]
      _ = (∑ j ∈ Finset.range (m + 1), (j : ℝ) ^ m) / (m : ℝ) ^ m := by
              rw [hshift]
  have hlowerP := putnam_1962_b5_power_sum_lower m m hm2 hm1
  have hupperRange := putnam_1962_b5_power_sum_upper m m
  have hupperP : P ≤ (m : ℝ) ^ (m + 1) / (m + 1) + (m : ℝ) ^ m := by
    dsimp [P]
    rw [Finset.sum_range_succ]
    exact add_le_add hupperRange (le_refl _)
  have htarget :
      (3 * (m : ℝ) + 1) / (2 * m + 2) =
        (m : ℝ) / (m + 1) + 1 / 2 := by
    have hm1ne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm1ne]
    ring
  have hlowerScale :
      ((m : ℝ) / (m + 1) + 1 / 2) * (m : ℝ) ^ m =
        (m : ℝ) ^ (m + 1) / (m + 1) + (m : ℝ) ^ m / 2 := by
    rw [pow_succ]
    ring_nf
  have hupperScale :
      (1 + (m : ℝ) / (m + 1)) * (m : ℝ) ^ m =
        (m : ℝ) ^ (m + 1) / (m + 1) + (m : ℝ) ^ m := by
    rw [pow_succ]
    ring_nf
  have hlower : (3 * (m : ℝ) + 1) / (2 * m + 2) < S := by
    rw [htarget, hS]
    rw [lt_div_iff₀ hmpowpos]
    rw [hlowerScale]
    exact hlowerP
  have hupper_le : S ≤ 1 + (m : ℝ) / (m + 1) := by
    rw [hS]
    rw [div_le_iff₀ hmpowpos]
    rw [hupperScale]
    exact hupperP
  have hupper_bound : 1 + (m : ℝ) / (m + 1) < 2 := by
    have hm1pos : 0 < (m : ℝ) + 1 := by positivity
    field_simp [hm1pos.ne']
    nlinarith [hmpos]
  exact ⟨hlower, lt_of_le_of_lt hupper_le hupper_bound⟩

/--
Prove that for every integer $n$ greater than 1: \[ \frac{3n+1}{2n+2} < \left( \frac{1}{n} \right)^n + \left(\frac{2}{n} \right)^n + \cdots + \left(\frac{n}{n} \right)^n < 2. \]
-/
theorem putnam_1962_b5
(n : ℤ)
(ng1 : n > 1)
: (3 * (n : ℝ) + 1) / (2 * n + 2) < ∑ i : Finset.Icc 1 n, ((i : ℝ) / n) ^ (n : ℝ) ∧ ∑ i : Finset.Icc 1 n, ((i : ℝ) / n) ^ (n : ℝ) < 2 :=
by
  have hnnonneg : 0 ≤ n := by omega
  let m : ℕ := n.toNat
  have hm_int : (m : ℤ) = n := by
    dsimp [m]
    exact Int.toNat_of_nonneg hnnonneg
  have hm2 : 2 ≤ m := by
    have : (2 : ℤ) ≤ n := by omega
    omega
  have hn_real : (n : ℝ) = (m : ℝ) := by
    rw [← hm_int]
    norm_num
  have hsum :
      (∑ i : Finset.Icc 1 n, ((i : ℝ) / n) ^ (n : ℝ)) =
        ∑ k ∈ Finset.range m, ((((k + 1 : ℕ) : ℝ) / m) ^ m) := by
    rw [Finset.univ_eq_attach]
    symm
    refine Finset.sum_bij
      (fun k hk => (⟨((k : ℤ) + 1), by
        rw [Finset.mem_Icc]
        constructor
        · omega
        · have hklt : k < m := Finset.mem_range.mp hk
          have : (k : ℤ) + 1 ≤ (m : ℤ) := by omega
          rwa [hm_int] at this⟩ : Finset.Icc (1 : ℤ) n))
      ?mem ?inj ?surj ?term
    · intro k hk
      simp
    · intro k₁ hk₁ k₂ hk₂ hmap
      have hvals := congrArg Subtype.val hmap
      change (k₁ : ℤ) + 1 = (k₂ : ℤ) + 1 at hvals
      omega
    · intro i hi
      rcases i with ⟨z, hz⟩
      have hz1 : 1 ≤ z := (Finset.mem_Icc.mp hz).1
      have hzn : z ≤ n := (Finset.mem_Icc.mp hz).2
      let k : ℕ := (z - 1).toNat
      have hk_int : (k : ℤ) = z - 1 := by
        dsimp [k]
        exact Int.toNat_of_nonneg (by omega)
      have hklt_int : (k : ℤ) < (m : ℤ) := by
        rw [hk_int, hm_int]
        omega
      have hklt : k < m := by exact_mod_cast hklt_int
      refine ⟨k, Finset.mem_range.mpr hklt, ?_⟩
      apply Subtype.ext
      dsimp [k]
      rw [hk_int]
      omega
    · intro k hk
      have hkcast : (((k : ℤ) + 1 : ℤ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
        norm_num
      simp [hn_real, Real.rpow_natCast, hkcast]
  have hnat := putnam_1962_b5_nat m hm2
  have hnat' :
      (3 * (n : ℝ) + 1) / (2 * n + 2) <
          ∑ k ∈ Finset.range m, ((((k + 1 : ℕ) : ℝ) / m) ^ m) ∧
        ∑ k ∈ Finset.range m, ((((k + 1 : ℕ) : ℝ) / m) ^ m) < 2 := by
    simpa [← hn_real] using hnat
  change (3 * (n : ℝ) + 1) / (2 * n + 2) <
      (∑ i : Finset.Icc 1 n, ((i : ℝ) / n) ^ (n : ℝ)) ∧
    (∑ i : Finset.Icc 1 n, ((i : ℝ) / n) ^ (n : ℝ)) < 2
  constructor
  · rw [hsum]
    exact hnat'.1
  · rw [hsum]
    exact hnat'.2
