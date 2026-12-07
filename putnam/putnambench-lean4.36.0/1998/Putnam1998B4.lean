import Mathlib

open Set Function Metric

lemma putnam_1998_b4_sum_range_mul_block {α : Type*} [AddCommMonoid α] (A B : ℕ)
    (f : ℕ → α) :
    (∑ i ∈ Finset.range (A * B), f i) =
      ∑ q ∈ Finset.range A, ∑ r ∈ Finset.range B, f (q * B + r) := by
  induction A with
  | zero => simp
  | succ A ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma putnam_1998_b4_block_div (d b q r : ℕ) (hd : 0 < d) (hb : 0 < b)
    (hr : r < d) :
    (q * d + r) / (d * b) = q / b := by
  let t := q / b
  let s := q % b
  have hs : s < b := Nat.mod_lt q hb
  have hqeq : q = b * t + s := by
    simpa [t, s] using (Nat.div_add_mod q b).symm
  have hnum : q * d + r = (s * d + r) + (d * b) * t := by
    rw [hqeq]
    ring
  have hrem : s * d + r < d * b := by
    nlinarith [hs, hr, hd]
  rw [hnum, Nat.add_mul_div_left _ _ (Nat.mul_pos hd hb)]
  rw [Nat.div_eq_of_lt hrem]
  simp [t]

lemma putnam_1998_b4_mirror_div (A B q : ℕ) (hA : 0 < A) (hq : q < A * B) :
    (A * B - 1 - q) / A = B - 1 - q / A := by
  let t := q / A
  let r := q % A
  let K := B - 1 - t
  have hr : r < A := Nat.mod_lt q hA
  have ht : t < B := by
    simpa [t, Nat.mul_comm] using Nat.div_lt_of_lt_mul hq
  have hqeq : q = A * t + r := by
    simpa [t, r] using (Nat.div_add_mod q A).symm
  have hK : K + (t + 1) = B := by
    dsimp [K]
    omega
  have hqle : q + 1 ≤ A * B := Nat.succ_le_of_lt hq
  have hx : A * B - 1 - q = A * B - (q + 1) := by
    rw [Nat.sub_sub]
    congr 1
    omega
  have hdiv : (A * B - 1 - q) / A = K := by
    apply Nat.div_eq_of_lt_le
    · rw [hx]
      apply (Nat.le_sub_iff_add_le hqle).2
      rw [hqeq]
      nlinarith [hr, hK]
    · rw [hx]
      apply (Nat.sub_lt_iff_lt_add hqle).2
      rw [hqeq]
      nlinarith [hA, hK]
  simpa [K, t] using hdiv

lemma putnam_1998_b4_neg_one_pow_eq_neg_of_add_odd {r e c : ℕ} (h : r + e = c)
    (hc : Odd c) :
    (-1 : ℤ) ^ r = -((-1 : ℤ) ^ e) := by
  have hpar : Even r ↔ Even (e + 1) := by
    rw [Nat.even_iff, Nat.even_iff]
    rw [Nat.odd_iff] at hc
    omega
  calc
    (-1 : ℤ) ^ r = (-1 : ℤ) ^ (e + 1) := neg_one_pow_congr hpar
    _ = -((-1 : ℤ) ^ e) := by
      rw [pow_succ]
      ring

lemma putnam_1998_b4_mirror_term_neg (a b q : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hq : q < a * b) (habodd : Odd (a + b)) :
    (-1 : ℤ) ^ ((a * b - 1 - q) / b + (a * b - 1 - q) / a) =
      -((-1 : ℤ) ^ (q / b + q / a)) := by
  have hqb : q / b < a := by
    simpa [Nat.mul_comm] using
      Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hq : q < b * a)
  have hqa : q / a < b := by
    simpa using Nat.div_lt_of_lt_mul hq
  have hbdiv : (a * b - 1 - q) / b = a - 1 - q / b := by
    simpa [Nat.mul_comm] using
      putnam_1998_b4_mirror_div b a q hb (by simpa [Nat.mul_comm] using hq : q < b * a)
  have hadiv : (a * b - 1 - q) / a = b - 1 - q / a := by
    simpa using putnam_1998_b4_mirror_div a b q ha hq
  have hsum :
      ((a * b - 1 - q) / b + (a * b - 1 - q) / a) + (q / b + q / a) =
        a + b - 2 := by
    rw [hbdiv, hadiv]
    omega
  have hcodd : Odd (a + b - 2) := by
    rw [Nat.odd_iff] at habodd ⊢
    omega
  exact putnam_1998_b4_neg_one_pow_eq_neg_of_add_odd hsum hcodd

lemma putnam_1998_b4_base_sum_zero_of_odd_add (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (habodd : Odd (a + b)) :
    (∑ q ∈ Finset.range (a * b), (-1 : ℤ) ^ (q / b + q / a)) = 0 := by
  let f : ℕ → ℤ := fun q => (-1 : ℤ) ^ (q / b + q / a)
  have hSneg :
      (∑ q ∈ Finset.range (a * b), f q) = -(∑ q ∈ Finset.range (a * b), f q) := by
    calc
      (∑ q ∈ Finset.range (a * b), f q)
          = ∑ q ∈ Finset.range (a * b), f (a * b - 1 - q) := by
            exact (Finset.sum_range_reflect f (a * b)).symm
      _ = ∑ q ∈ Finset.range (a * b), -f q := by
            refine Finset.sum_congr rfl ?_
            intro q hq
            dsimp [f]
            exact putnam_1998_b4_mirror_term_neg a b q ha hb (Finset.mem_range.mp hq) habodd
      _ = -(∑ q ∈ Finset.range (a * b), f q) := by
            simp
  have : (∑ q ∈ Finset.range (a * b), f q) = 0 := by
    linarith
  simpa [f] using this

lemma putnam_1998_b4_shift_div_right (a b k r : ℕ) (hb : 0 < b) :
    (k * (a * b) + r) / b = k * a + r / b := by
  have h : k * (a * b) + r = r + b * (k * a) := by
    ring
  rw [h, Nat.add_mul_div_left _ _ hb]
  ring

lemma putnam_1998_b4_shift_div_left (a b k r : ℕ) (ha : 0 < a) :
    (k * (a * b) + r) / a = k * b + r / a := by
  have h : k * (a * b) + r = r + a * (k * b) := by
    ring
  rw [h, Nat.add_mul_div_left _ _ ha]
  ring

lemma putnam_1998_b4_reduced_sum_zero_of_odd_add (d a b : ℕ) (ha : 0 < a)
    (hb : 0 < b) (habodd : Odd (a + b)) :
    (∑ q ∈ Finset.range (d * a * b), (-1 : ℤ) ^ (q / b + q / a)) = 0 := by
  have hlen : d * a * b = d * (a * b) := by
    ring
  rw [hlen, putnam_1998_b4_sum_range_mul_block d (a * b)]
  refine Finset.sum_eq_zero ?_
  intro k hk
  calc
    (∑ r ∈ Finset.range (a * b),
        (-1 : ℤ) ^ ((k * (a * b) + r) / b + (k * (a * b) + r) / a))
        = ∑ r ∈ Finset.range (a * b),
            (-1 : ℤ) ^ (k * (a + b)) * ((-1 : ℤ) ^ (r / b + r / a)) := by
          refine Finset.sum_congr rfl ?_
          intro r hr
          rw [putnam_1998_b4_shift_div_right a b k r hb,
              putnam_1998_b4_shift_div_left a b k r ha]
          have hexp :
              k * a + r / b + (k * b + r / a) = k * (a + b) + (r / b + r / a) := by
            ring
          rw [hexp, pow_add]
    _ = (-1 : ℤ) ^ (k * (a + b)) *
          (∑ r ∈ Finset.range (a * b), (-1 : ℤ) ^ (r / b + r / a)) := by
          rw [Finset.mul_sum]
    _ = 0 := by
          rw [putnam_1998_b4_base_sum_zero_of_odd_add a b ha hb habodd, mul_zero]

lemma putnam_1998_b4_reduced_sum_eq_mul_base_of_even_add (d a b : ℕ) (ha : 0 < a)
    (hb : 0 < b) (habeven : Even (a + b)) :
    (∑ q ∈ Finset.range (d * a * b), (-1 : ℤ) ^ (q / b + q / a)) =
      (d : ℤ) * ∑ r ∈ Finset.range (a * b), (-1 : ℤ) ^ (r / b + r / a) := by
  have hlen : d * a * b = d * (a * b) := by
    ring
  rw [hlen, putnam_1998_b4_sum_range_mul_block d (a * b)]
  calc
    (∑ k ∈ Finset.range d, ∑ r ∈ Finset.range (a * b),
        (-1 : ℤ) ^ ((k * (a * b) + r) / b + (k * (a * b) + r) / a))
        = ∑ k ∈ Finset.range d, ∑ r ∈ Finset.range (a * b),
            (-1 : ℤ) ^ (r / b + r / a) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          refine Finset.sum_congr rfl ?_
          intro r hr
          rw [putnam_1998_b4_shift_div_right a b k r hb,
              putnam_1998_b4_shift_div_left a b k r ha]
          have hexp :
              k * a + r / b + (k * b + r / a) = k * (a + b) + (r / b + r / a) := by
            ring
          rw [hexp, pow_add]
          rw [Even.neg_one_pow (habeven.mul_left k)]
          simp
    _ = (d : ℤ) * ∑ r ∈ Finset.range (a * b), (-1 : ℤ) ^ (r / b + r / a) := by
          simp

lemma putnam_1998_b4_original_sum_blocks (d a b : ℕ) (hd : 0 < d) (ha : 0 < a)
    (hb : 0 < b) :
    (∑ i ∈ Finset.range ((d * b) * (d * a)), (-1 : ℤ) ^ (i / (d * b) + i / (d * a))) =
      (d : ℤ) * ∑ q ∈ Finset.range (d * a * b), (-1 : ℤ) ^ (q / b + q / a) := by
  have hlen : (d * b) * (d * a) = (d * a * b) * d := by
    ring
  rw [hlen]
  rw [putnam_1998_b4_sum_range_mul_block (d * a * b) d]
  calc
    (∑ q ∈ Finset.range (d * a * b), ∑ r ∈ Finset.range d,
        (-1 : ℤ) ^ ((q * d + r) / (d * b) + (q * d + r) / (d * a)))
        = ∑ q ∈ Finset.range (d * a * b), ∑ r ∈ Finset.range d,
            (-1 : ℤ) ^ (q / b + q / a) := by
          refine Finset.sum_congr rfl ?_
          intro q hq
          refine Finset.sum_congr rfl ?_
          intro r hr
          rw [putnam_1998_b4_block_div d b q r hd hb (Finset.mem_range.mp hr),
              putnam_1998_b4_block_div d a q r hd ha (Finset.mem_range.mp hr)]
    _ = ∑ q ∈ Finset.range (d * a * b), (d : ℤ) * ((-1 : ℤ) ^ (q / b + q / a)) := by
          simp
    _ = (d : ℤ) * ∑ q ∈ Finset.range (d * a * b), (-1 : ℤ) ^ (q / b + q / a) := by
          rw [Finset.mul_sum]

lemma putnam_1998_b4_neg_one_pow_sum_ne_zero_of_odd (N : ℕ) (e : ℕ → ℕ)
    (hN : Odd N) :
    (∑ q ∈ Finset.range N, (-1 : ℤ) ^ e q) ≠ 0 := by
  intro h
  have hcast : ((∑ q ∈ Finset.range N, (-1 : ℤ) ^ e q : ℤ) : ZMod 2) = (N : ZMod 2) := by
    simp
  rw [h] at hcast
  have hN1 : (N : ZMod 2) = 1 := (ZMod.natCast_eq_one_iff_odd).2 hN
  rw [hN1] at hcast
  norm_num at hcast

lemma putnam_1998_b4_odd_mul_of_coprime_of_even_add {a b : ℕ} (hcop : a.Coprime b)
    (heven : Even (a + b)) :
    Odd (a * b) := by
  have haodd : Odd a := by
    rcases Nat.even_or_odd a with haeven | haodd
    · rcases Nat.even_or_odd b with hbeven | hbodd
      · have htwo : (2 : ℕ) = 1 :=
          Nat.eq_one_of_dvd_coprimes hcop ((even_iff_two_dvd).1 haeven) ((even_iff_two_dvd).1 hbeven)
        norm_num at htwo
      · have hsumodd : Odd (a + b) := Even.add_odd haeven hbodd
        exact False.elim ((Nat.not_even_iff_odd.2 hsumodd) heven)
    · exact haodd
  have hbodd : Odd b := by
    rcases Nat.even_or_odd b with hbeven | hbodd
    · have hsumodd : Odd (a + b) := haodd.add_even hbeven
      exact False.elim ((Nat.not_even_iff_odd.2 hsumodd) heven)
    · exact hbodd
  exact Odd.mul haodd hbodd

lemma putnam_1998_b4_odd_iff_factorization_two_eq_zero {x : ℕ} (hx : x ≠ 0) :
    Odd x ↔ x.factorization 2 = 0 := by
  have hfac : x.factorization 2 = 0 ↔ ¬ 2 ∣ x := by
    rw [Nat.factorization_eq_zero_iff]
    simp [Nat.prime_two, hx]
  constructor
  · intro hodd
    exact hfac.2 (by
      intro hdiv
      exact (Nat.not_even_iff_odd.2 hodd) ((even_iff_two_dvd).2 hdiv))
  · intro hzero
    exact Nat.not_even_iff_odd.1 (by
      intro heven
      exact hfac.1 hzero ((even_iff_two_dvd).1 heven))

lemma putnam_1998_b4_multiplicity_eq_iff_even_quotient_sum (n m : ℕ) (hn : 0 < n)
    (hm : 0 < m) :
    multiplicity 2 n = multiplicity 2 m ↔ Even (n / n.gcd m + m / n.gcd m) := by
  let d := n.gcd m
  let a := n / d
  let b := m / d
  have hn0 : n ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  have hd : 0 < d := by simpa [d] using Nat.gcd_pos_of_pos_left m hn
  have ha : 0 < a := by
    dsimp [a, d]
    exact Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n m)) (by simpa [d] using hd)
  have hb : 0 < b := by
    dsimp [b, d]
    exact Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right n m)) (by simpa [d] using hd)
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hcop : a.Coprime b := by
    dsimp [a, b, d]
    exact Nat.coprime_div_gcd_div_gcd (by simpa [d] using hd)
  let vn := n.factorization 2
  let vm := m.factorization 2
  have hmult : multiplicity 2 n = multiplicity 2 m ↔ vn = vm := by
    dsimp [vn, vm]
    rw [Nat.multiplicity_eq_factorization (n := n) Nat.prime_two,
        Nat.multiplicity_eq_factorization (n := m) Nat.prime_two]
  have hfa : a.factorization 2 = vn - Nat.min vn vm := by
    dsimp [a, d, vn, vm]
    have hdiv0 :=
      congrArg (fun f : ℕ →₀ ℕ => f 2) (Nat.factorization_div (Nat.gcd_dvd_left n m))
    have hgcd0 :=
      congrArg (fun f : ℕ →₀ ℕ => f 2) (Nat.factorization_gcd hn0 hm0)
    have hdiv : (n / n.gcd m).factorization 2 = n.factorization 2 - (n.gcd m).factorization 2 := by
      simpa using hdiv0
    have hgcd : (n.gcd m).factorization 2 =
        Nat.min (n.factorization 2) (m.factorization 2) := by
      simpa using hgcd0
    rw [hdiv, hgcd]
  have hfb : b.factorization 2 = vm - Nat.min vn vm := by
    dsimp [b, d, vn, vm]
    have hdiv0 :=
      congrArg (fun f : ℕ →₀ ℕ => f 2) (Nat.factorization_div (Nat.gcd_dvd_right n m))
    have hgcd0 :=
      congrArg (fun f : ℕ →₀ ℕ => f 2) (Nat.factorization_gcd hn0 hm0)
    have hdiv : (m / n.gcd m).factorization 2 = m.factorization 2 - (n.gcd m).factorization 2 := by
      simpa using hdiv0
    have hgcd : (n.gcd m).factorization 2 =
        Nat.min (n.factorization 2) (m.factorization 2) := by
      simpa using hgcd0
    rw [hdiv, hgcd]
  constructor
  · intro hEqMult
    have hv : vn = vm := hmult.1 hEqMult
    have hfa0 : a.factorization 2 = 0 := by
      rw [hfa]
      simp [hv]
    have hfb0 : b.factorization 2 = 0 := by
      rw [hfb]
      simp [hv]
    have haodd : Odd a := (putnam_1998_b4_odd_iff_factorization_two_eq_zero ha0).2 hfa0
    have hbodd : Odd b := (putnam_1998_b4_odd_iff_factorization_two_eq_zero hb0).2 hfb0
    have : Even (a + b) := Odd.add_odd haodd hbodd
    simpa [a, b, d] using this
  · intro hEvenSum
    have hEvenAB : Even (a + b) := by
      simpa [a, b, d] using hEvenSum
    have haodd : Odd a := by
      rcases Nat.even_or_odd a with haeven | haodd
      · rcases Nat.even_or_odd b with hbeven | hbodd
        · have htwo : (2 : ℕ) = 1 :=
            Nat.eq_one_of_dvd_coprimes hcop ((even_iff_two_dvd).1 haeven)
              ((even_iff_two_dvd).1 hbeven)
          norm_num at htwo
        · have hsumodd : Odd (a + b) := Even.add_odd haeven hbodd
          exact False.elim ((Nat.not_even_iff_odd.2 hsumodd) hEvenAB)
      · exact haodd
    have hbodd : Odd b := by
      rcases Nat.even_or_odd b with hbeven | hbodd
      · have hsumodd : Odd (a + b) := haodd.add_even hbeven
        exact False.elim ((Nat.not_even_iff_odd.2 hsumodd) hEvenAB)
      · exact hbodd
    have hfa0 : a.factorization 2 = 0 :=
      (putnam_1998_b4_odd_iff_factorization_two_eq_zero ha0).1 haodd
    have hfb0 : b.factorization 2 = 0 :=
      (putnam_1998_b4_odd_iff_factorization_two_eq_zero hb0).1 hbodd
    rw [hfa] at hfa0
    rw [hfb] at hfb0
    have hle1 : vn ≤ vm := by
      by_contra hle
      have hlt : vm < vn := Nat.lt_of_not_ge hle
      have hmin : vn.min vm = vm := Nat.min_eq_right hlt.le
      rw [hmin] at hfa0
      omega
    have hle2 : vm ≤ vn := by
      by_contra hle
      have hlt : vn < vm := Nat.lt_of_not_ge hle
      have hmin : vn.min vm = vn := Nat.min_eq_left hlt.le
      rw [hmin] at hfb0
      omega
    exact hmult.2 (le_antisymm hle1 hle2)

-- {nm | let ⟨n,m⟩ := nm; multiplicity 2 n ≠ multiplicity 2 m}
/--
Find necessary and sufficient conditions on positive integers $m$ and $n$ so that \[\sum_{i=0}^{mn-1} (-1)^{\lfloor i/m \rfloor +\lfloor i/n\rfloor}=0.\]
-/
theorem putnam_1998_b4
  (quantity : ℕ → ℕ → ℤ)
  (hquantity : quantity = fun n m => ∑ i ∈ Finset.range (m * n), (-1)^(i/m + i/n))
  (n m : ℕ)
  (hnm : n > 0 ∧ m > 0) :
  quantity n m = 0 ↔ ⟨n, m⟩ ∈ (({nm | let ⟨n,m⟩ := nm; multiplicity 2 n ≠ multiplicity 2 m}) : Set (ℕ × ℕ) ) := by
  subst quantity
  change (∑ i ∈ Finset.range (m * n), (-1 : ℤ) ^ (i / m + i / n)) = 0 ↔
    multiplicity 2 n ≠ multiplicity 2 m
  let d := n.gcd m
  let a := n / d
  let b := m / d
  have hn : 0 < n := hnm.1
  have hm : 0 < m := hnm.2
  have hd : 0 < d := by
    simpa [d] using Nat.gcd_pos_of_pos_left m hn
  have ha : 0 < a := by
    dsimp [a, d]
    exact Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n m)) (by simpa [d] using hd)
  have hb : 0 < b := by
    dsimp [b, d]
    exact Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right n m)) (by simpa [d] using hd)
  have hn_eq : d * a = n := by
    dsimp [a, d]
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left n m)
  have hm_eq : d * b = m := by
    dsimp [b, d]
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_right n m)
  have hcop : a.Coprime b := by
    dsimp [a, b, d]
    exact Nat.coprime_div_gcd_div_gcd (by simpa [d] using hd)
  have hsum_blocks :
      (∑ i ∈ Finset.range (m * n), (-1 : ℤ) ^ (i / m + i / n)) =
        (d : ℤ) * ∑ q ∈ Finset.range (d * a * b), (-1 : ℤ) ^ (q / b + q / a) := by
    rw [← hm_eq, ← hn_eq]
    exact putnam_1998_b4_original_sum_blocks d a b hd ha hb
  have hval_even :
      multiplicity 2 n = multiplicity 2 m ↔ Even (a + b) := by
    simpa [a, b, d] using putnam_1998_b4_multiplicity_eq_iff_even_quotient_sum n m hn hm
  have hval_odd :
      multiplicity 2 n ≠ multiplicity 2 m ↔ Odd (a + b) := by
    change ¬multiplicity 2 n = multiplicity 2 m ↔ Odd (a + b)
    rw [hval_even, Nat.not_even_iff_odd]
  have hsum_odd :
      (∑ i ∈ Finset.range (m * n), (-1 : ℤ) ^ (i / m + i / n)) = 0 ↔ Odd (a + b) := by
    constructor
    · intro hzero
      by_contra hnotodd
      have heven : Even (a + b) := Nat.not_odd_iff_even.1 hnotodd
      have hbase_ne :
          (∑ q ∈ Finset.range (a * b), (-1 : ℤ) ^ (q / b + q / a)) ≠ 0 :=
        putnam_1998_b4_neg_one_pow_sum_ne_zero_of_odd (a * b) (fun q => q / b + q / a)
          (putnam_1998_b4_odd_mul_of_coprime_of_even_add hcop heven)
      have hred :
          (∑ q ∈ Finset.range (d * a * b), (-1 : ℤ) ^ (q / b + q / a)) =
            (d : ℤ) * ∑ q ∈ Finset.range (a * b), (-1 : ℤ) ^ (q / b + q / a) :=
        putnam_1998_b4_reduced_sum_eq_mul_base_of_even_add d a b ha hb heven
      have hdZ : (d : ℤ) ≠ 0 := by
        exact_mod_cast (ne_of_gt hd)
      have hred_ne :
          (∑ q ∈ Finset.range (d * a * b), (-1 : ℤ) ^ (q / b + q / a)) ≠ 0 := by
        rw [hred]
        exact mul_ne_zero hdZ hbase_ne
      have horig_ne :
          (∑ i ∈ Finset.range (m * n), (-1 : ℤ) ^ (i / m + i / n)) ≠ 0 := by
        rw [hsum_blocks]
        exact mul_ne_zero hdZ hred_ne
      exact horig_ne hzero
    · intro hodd
      rw [hsum_blocks]
      rw [putnam_1998_b4_reduced_sum_zero_of_odd_add d a b ha hb hodd, mul_zero]
  exact hsum_odd.trans hval_odd.symm
