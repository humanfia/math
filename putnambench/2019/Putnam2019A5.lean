import Mathlib

open Topology Filter

open Polynomial Finset

abbrev putnam_2019_a5_solution : ℕ → ℕ := fun p : ℕ => (p - 1) / 2
-- (fun p : ℕ => (p - 1) / 2)

noncomputable section

private def putnam_2019_a5_eulerShift (R : Type*) [CommSemiring R] : R[X] →ₗ[R] R[X] where
  toFun f := (Polynomial.X + Polynomial.C 1) * derivative f
  map_add' f g := by
    simp [derivative_add, left_distrib]
  map_smul' c f := by
    simp [smul_eq_C_mul]
    ring

private lemma putnam_2019_a5_eulerShift_X_add_one_pow
    (R : Type*) [CommSemiring R] (k : ℕ) :
    putnam_2019_a5_eulerShift R ((Polynomial.X + Polynomial.C 1 : R[X]) ^ k) =
      (k : R) • ((Polynomial.X + Polynomial.C 1 : R[X]) ^ k) := by
  dsimp [putnam_2019_a5_eulerShift]
  rw [derivative_X_add_C_pow]
  cases k with
  | zero => simp
  | succ k =>
      simp [pow_succ, smul_eq_C_mul]
      ring

private lemma putnam_2019_a5_eulerShift_iterate_geom
    (R : Type*) [CommSemiring R] (m N : ℕ) :
    ((putnam_2019_a5_eulerShift R)^[m])
        (∑ k ∈ Finset.range N, ((Polynomial.X + Polynomial.C 1 : R[X]) ^ k)) =
      ∑ k ∈ Finset.range N,
        ((k : R) ^ m) • ((Polynomial.X + Polynomial.C 1 : R[X]) ^ k) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [LinearMap.map_smul]
      rw [putnam_2019_a5_eulerShift_X_add_one_pow]
      rw [smul_smul]
      congr 1
      rw [pow_succ', mul_comm]

private lemma putnam_2019_a5_geom_X_add_one_eq_X_pow (p : ℕ) [Fact p.Prime] :
    (∑ k ∈ Finset.range p, ((Polynomial.X + Polynomial.C 1 : (ZMod p)[X]) ^ k)) =
      (Polynomial.X : (ZMod p)[X]) ^ (p - 1) := by
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hp_one : 1 ≤ p := Nat.succ_le_of_lt hp_pos
  have hgeom := geom_sum_mul_add (Polynomial.X : (ZMod p)[X]) p
  have hmul :
      (∑ k ∈ Finset.range p, ((Polynomial.X + Polynomial.C 1 : (ZMod p)[X]) ^ k)) *
          Polynomial.X =
        (Polynomial.X : (ZMod p)[X]) ^ p := by
    apply add_right_cancel (b := (1 : (ZMod p)[X]))
    calc
      (∑ k ∈ Finset.range p, ((Polynomial.X + Polynomial.C 1 : (ZMod p)[X]) ^ k)) *
            Polynomial.X + 1 =
          (Polynomial.X + 1 : (ZMod p)[X]) ^ p := hgeom
      _ = (Polynomial.X : (ZMod p)[X]) ^ p + 1 := by
          rw [add_pow_char]
          simp
  apply mul_right_cancel₀ (Polynomial.X_ne_zero : (Polynomial.X : (ZMod p)[X]) ≠ 0)
  calc
    (∑ k ∈ Finset.range p, ((Polynomial.X + Polynomial.C 1 : (ZMod p)[X]) ^ k)) *
        Polynomial.X =
        (Polynomial.X : (ZMod p)[X]) ^ p := hmul
    _ = (Polynomial.X : (ZMod p)[X]) ^ (p - 1) * Polynomial.X := by
        rw [← pow_succ, Nat.sub_add_cancel hp_one]

private lemma putnam_2019_a5_q_eq_sum
    (p m : ℕ)
    (q : Polynomial (ZMod p))
    (a : ℕ → ZMod p)
    (hq : ∀ k : ℕ, q.coeff k = a k)
    (ha0 : a 0 = 0 ∧ ∀ k > p - 1, a k = 0)
    (haother : ∀ k : Set.Icc 1 (p - 1),
      a k = ((((k : ℕ) ^ m) % p : ℕ) : ZMod p))
    (hp_pos : 0 < p)
    (hmpos : 0 < m) :
    q = ∑ k ∈ Finset.range p, Polynomial.C ((k : ZMod p) ^ m) * Polynomial.X ^ k := by
  ext j
  rw [hq j]
  rw [finset_sum_coeff]
  by_cases hjp : j < p
  · rw [Finset.sum_eq_single j]
    · rw [coeff_C_mul_X_pow, if_pos rfl]
      by_cases hj0 : j = 0
      · subst j
        simp [ha0.1, hmpos.ne']
      · have hj1 : 1 ≤ j := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hj0)
        have hjle : j ≤ p - 1 := Nat.le_pred_of_lt hjp
        have hmem : j ∈ Set.Icc 1 (p - 1) := ⟨hj1, hjle⟩
        have haj := haother ⟨j, hmem⟩
        simpa [ZMod.natCast_mod, Nat.cast_pow] using haj
    · intro k hk hkj
      rw [coeff_C_mul_X_pow]
      exact if_neg (Ne.symm hkj)
    · intro hjnot
      exact False.elim (hjnot (Finset.mem_range.mpr hjp))
  · have hjgt : j > p - 1 := by omega
    rw [ha0.2 j hjgt]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    have hkj : j ≠ k := by
      intro h
      subst j
      exact hjp (Finset.mem_range.mp hk)
    rw [coeff_C_mul_X_pow]
    exact if_neg hkj

private lemma putnam_2019_a5_eulerShift_coeff
    (R : Type*) [CommSemiring R] (f : R[X]) (d : ℕ) :
    (putnam_2019_a5_eulerShift R f).coeff d =
      (if 1 ≤ d then (derivative f).coeff (d - 1) else 0) + (derivative f).coeff d := by
  dsimp [putnam_2019_a5_eulerShift]
  rw [add_mul, coeff_add]
  have hx := coeff_X_pow_mul' (derivative f) 1 d
  simp only [pow_one] at hx
  rw [hx]
  simp

private lemma putnam_2019_a5_eulerShift_iterate_X_pow_coeff_eq_zero_of_lt
    (R : Type*) [CommSemiring R] (N t d : ℕ) (hdt : d < N - t) :
    (((putnam_2019_a5_eulerShift R)^[t]) ((Polynomial.X : R[X]) ^ N)).coeff d = 0 := by
  induction t generalizing d with
  | zero =>
      simp only [Function.iterate_zero_apply]
      rw [coeff_X_pow]
      exact if_neg (ne_of_lt hdt)
  | succ t ih =>
      rw [Function.iterate_succ_apply']
      rw [putnam_2019_a5_eulerShift_coeff]
      have hderiv_d :
          (derivative (((putnam_2019_a5_eulerShift R)^[t]) ((Polynomial.X : R[X]) ^ N))).coeff d =
            0 := by
        rw [coeff_derivative]
        have hd1 : d + 1 < N - t := by omega
        rw [ih (d + 1) hd1]
        simp
      by_cases hdpos : 1 ≤ d
      · have hderiv_pred :
            (derivative (((putnam_2019_a5_eulerShift R)^[t]) ((Polynomial.X : R[X]) ^ N))).coeff
                (d - 1) = 0 := by
          rw [coeff_derivative]
          have hds : d - 1 + 1 = d := Nat.sub_add_cancel hdpos
          rw [hds]
          have hd0 : d < N - t := by omega
          rw [ih d hd0]
          simp
        simp [hdpos, hderiv_d, hderiv_pred]
      · simp [hdpos, hderiv_d]

private lemma putnam_2019_a5_eulerShift_iterate_X_pow_coeff_descFactorial
    (R : Type*) [CommSemiring R] (N t : ℕ) (ht : t ≤ N) :
    (((putnam_2019_a5_eulerShift R)^[t]) ((Polynomial.X : R[X]) ^ N)).coeff (N - t) =
      (N.descFactorial t : R) := by
  induction t with
  | zero => simp
  | succ t ih =>
      have htN : t ≤ N := Nat.le_trans (Nat.le_succ t) ht
      rw [Function.iterate_succ_apply']
      rw [putnam_2019_a5_eulerShift_coeff]
      let d := N - (t + 1)
      have hd_succ : d + 1 = N - t := by omega
      have hderiv_d :
          (derivative (((putnam_2019_a5_eulerShift R)^[t]) ((Polynomial.X : R[X]) ^ N))).coeff d =
            (N.descFactorial t : R) * (d + 1) := by
        rw [coeff_derivative, hd_succ, ih htN]
      have hderiv_pred :
          (if 1 ≤ d then
              (derivative (((putnam_2019_a5_eulerShift R)^[t]) ((Polynomial.X : R[X]) ^ N))).coeff
                (d - 1)
            else 0) = 0 := by
        by_cases hdpos : 1 ≤ d
        · simp only [hdpos, if_true]
          rw [coeff_derivative]
          have hds : d - 1 + 1 = d := Nat.sub_add_cancel hdpos
          rw [hds]
          have hdlt : d < N - t := by omega
          rw [putnam_2019_a5_eulerShift_iterate_X_pow_coeff_eq_zero_of_lt R N t d hdlt]
          simp
        · simp [hdpos]
      rw [hderiv_pred, hderiv_d, zero_add]
      rw [Nat.descFactorial_succ, Nat.cast_mul]
      have hcast : ((d + 1 : ℕ) : R) = (d : R) + 1 := by norm_num
      rw [← hcast, hd_succ]
      ring

/--
Let $p$ be an odd prime number, and let $\mathbb{F}_p$ denote the field of integers modulo $p$. Let $\mathbb{F}_p[x]$ be the ring of polynomials over $\mathbb{F}_p$, and let $q(x) \in \mathbb{F}_p[x]$ be given by $q(x)=\sum_{k=1}^{p-1} a_kx^k$, where $a_k=k^{(p-1)/2}\mod{p}$. Find the greatest nonnegative integer $n$ such that $(x-1)^n$ divides $q(x)$ in $\mathbb{F}_p[x]$.
-/
theorem putnam_2019_a5
  (p : ℕ)
  (q : Polynomial (ZMod p))
  (a : ℕ → ZMod p)
  (npoly : ℕ → Polynomial (ZMod p))
  (podd : Odd p)
  (pprime : p.Prime)
  (hq : ∀ k : ℕ, q.coeff k = a k)
  (ha0 : a 0 = 0 ∧ ∀ k > p - 1, a k = 0)
  (haother : ∀ k : Set.Icc 1 (p - 1), a k = ((k : ℕ) ^ ((p - 1) / 2)) % p)
  (hnpoly : ∀ n : ℕ, npoly n = (Polynomial.X - 1) ^ n) :
  IsGreatest {n | npoly n ∣ q} (putnam_2019_a5_solution p) :=
by
  letI : Fact p.Prime := ⟨pprime⟩
  let m := (p - 1) / 2
  change IsGreatest {n | npoly n ∣ q} m
  rcases podd with ⟨r, hr⟩
  have hrpos : 0 < r := by
    by_contra h
    have hr0 : r = 0 := Nat.eq_zero_of_not_pos h
    subst r
    exact pprime.ne_one (by omega)
  have hm_eq : m = r := by
    dsimp [m]
    rw [hr]
    omega
  have hmpos : 0 < m := by omega
  have hp_pos : 0 < p := pprime.pos
  have hmle : m ≤ p - 1 := by omega
  have hp_pred_lt : p - 1 < p := by omega
  have haother_m : ∀ k : Set.Icc 1 (p - 1),
      a k = ((((k : ℕ) ^ m) % p : ℕ) : ZMod p) := by
    simpa [m] using haother
  have hq_poly :
      q = ∑ k ∈ Finset.range p, Polynomial.C ((k : ZMod p) ^ m) * Polynomial.X ^ k :=
    putnam_2019_a5_q_eq_sum p m q a hq ha0 haother_m hp_pos hmpos
  have hq_comp :
      q.comp (Polynomial.X + Polynomial.C 1) =
        ∑ k ∈ Finset.range p,
          ((k : ZMod p) ^ m) • ((Polynomial.X + Polynomial.C 1 : (ZMod p)[X]) ^ k) := by
    have h := congrArg
      (fun f : (ZMod p)[X] => f.comp (Polynomial.X + Polynomial.C 1)) hq_poly
    simpa [smul_eq_C_mul] using h
  have hshift_sum := putnam_2019_a5_eulerShift_iterate_geom (ZMod p) m p
  rw [putnam_2019_a5_geom_X_add_one_eq_X_pow p] at hshift_sum
  have hcomp_shift :
      q.comp (Polynomial.X + Polynomial.C 1) =
        ((putnam_2019_a5_eulerShift (ZMod p))^[m])
          ((Polynomial.X : (ZMod p)[X]) ^ (p - 1)) :=
    hq_comp.trans hshift_sum.symm
  have hdvd_iff (n : ℕ) :
      npoly n ∣ q ↔
        (Polynomial.X : (ZMod p)[X]) ^ n ∣ q.comp (Polynomial.X + Polynomial.C 1) := by
    rw [hnpoly n]
    simpa [sub_eq_add_neg] using
      (Polynomial.X_sub_C_pow_dvd_iff (p := q) (t := (1 : ZMod p)) (n := n))
  have hlow :
      ∀ d < m, (q.comp (Polynomial.X + Polynomial.C 1)).coeff d = 0 := by
    intro d hd
    rw [hcomp_shift]
    exact putnam_2019_a5_eulerShift_iterate_X_pow_coeff_eq_zero_of_lt
      (ZMod p) (p - 1) m d (by omega)
  have hX_dvd_m :
      (Polynomial.X : (ZMod p)[X]) ^ m ∣ q.comp (Polynomial.X + Polynomial.C 1) := by
    rw [Polynomial.X_pow_dvd_iff]
    exact hlow
  have hcoeff_m_ne :
      (q.comp (Polynomial.X + Polynomial.C 1)).coeff m ≠ 0 := by
    rw [hcomp_shift]
    have hcoeff_at_m :
        (((putnam_2019_a5_eulerShift (ZMod p))^[m])
            ((Polynomial.X : (ZMod p)[X]) ^ (p - 1))).coeff m =
          ((p - 1).descFactorial m : ZMod p) := by
      simpa [show p - 1 - m = m by omega] using
        putnam_2019_a5_eulerShift_iterate_X_pow_coeff_descFactorial (ZMod p) (p - 1) m hmle
    rw [hcoeff_at_m]
    intro hzero
    rw [ZMod.natCast_eq_zero_iff] at hzero
    exact ((pprime.coprime_iff_not_dvd).mp
      (pprime.coprime_descFactorial_of_lt_of_le hp_pred_lt hmle)) hzero
  have hnot_X_dvd_succ :
      ¬ (Polynomial.X : (ZMod p)[X]) ^ (m + 1) ∣ q.comp (Polynomial.X + Polynomial.C 1) := by
    intro hdvd
    have hzero := (Polynomial.X_pow_dvd_iff.mp hdvd) m (Nat.lt_succ_self m)
    exact hcoeff_m_ne hzero
  constructor
  · exact (hdvd_iff m).mpr hX_dvd_m
  · intro n hn
    by_contra hnle
    have hm_succ_le_n : m + 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnle)
    have hX_dvd_n := (hdvd_iff n).mp hn
    have hX_dvd_succ :
        (Polynomial.X : (ZMod p)[X]) ^ (m + 1) ∣ q.comp (Polynomial.X + Polynomial.C 1) :=
      (pow_dvd_pow (Polynomial.X : (ZMod p)[X]) hm_succ_le_n).trans hX_dvd_n
    exact hnot_X_dvd_succ hX_dvd_succ
