import Mathlib

open Polynomial
open scoped BigOperators

noncomputable section

def putnam1980B6Poly (R : Type*) [CommSemiring R] (n : ℕ) : R[X] :=
  ∏ i ∈ Finset.Ico 1 n, (X + C (i : R))

def putnam1980B6Coeff (n d : ℕ) : ℤ :=
  (putnam1980B6Poly ℤ n).coeff (d - 1)

def putnam1980B6Value (d n : ℕ) : ℚ :=
  (Nat.factorial d : ℚ) * (putnam1980B6Coeff n d : ℚ) / (Nat.factorial n : ℚ)

lemma putnam1980B6Poly_succ (R : Type*) [CommSemiring R] {n : ℕ} (hn : 1 ≤ n) :
    putnam1980B6Poly R (n + 1) =
      putnam1980B6Poly R n * (X + C (n : R)) := by
  unfold putnam1980B6Poly
  rw [Finset.prod_Ico_succ_top hn]

lemma putnam1980B6Coeff_succ_succ_succ (n k : ℕ) (hn : 1 ≤ n) :
    putnam1980B6Coeff (n + 1) (k + 2) =
      putnam1980B6Coeff n (k + 1) + (n : ℤ) * putnam1980B6Coeff n (k + 2) := by
  unfold putnam1980B6Coeff
  rw [putnam1980B6Poly_succ ℤ hn]
  simp [mul_add, coeff_add, coeff_mul_X, mul_comm]

lemma putnam1980B6Coeff_one (n : ℕ) :
    putnam1980B6Coeff (n + 1) 1 = (Nat.factorial n : ℤ) := by
  induction n with
  | zero =>
      simp [putnam1980B6Coeff, putnam1980B6Poly]
  | succ n ih =>
      have ih' : (putnam1980B6Poly ℤ (n + 1)).coeff 0 = (Nat.factorial n : ℤ) := by
        simpa [putnam1980B6Coeff] using ih
      simp [putnam1980B6Coeff, putnam1980B6Poly_succ ℤ (Nat.succ_pos n), ih',
        Nat.factorial_succ, mul_comm]

lemma putnam1980B6Value_one_succ (n : ℕ) :
    putnam1980B6Value 1 (n + 1) = 1 / (n + 1 : ℚ) := by
  unfold putnam1980B6Value
  rw [putnam1980B6Coeff_one n]
  rw [Nat.factorial_succ]
  norm_num
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  simp [Nat.factorial_succ, mul_comm]

lemma putnam1980B6Poly_monic (R : Type*) [CommSemiring R] (n : ℕ) :
    (putnam1980B6Poly R n).Monic := by
  unfold putnam1980B6Poly
  exact monic_prod_of_monic _ _ fun i _ => monic_X_add_C (i : R)

lemma putnam1980B6Poly_natDegree_succ (R : Type*) [CommSemiring R] [Nontrivial R]
    (n : ℕ) :
    (putnam1980B6Poly R (n + 1)).natDegree = n := by
  unfold putnam1980B6Poly
  rw [natDegree_prod_of_monic]
  · calc
      ∑ i ∈ Finset.Ico 1 (n + 1), (X + C (i : R)).natDegree =
          ∑ i ∈ Finset.Ico 1 (n + 1), (1 : ℕ) := by
            apply Finset.sum_congr rfl
            intro i _
            exact natDegree_X_add_C (i : R)
      _ = n := by simp
  · intro i _
    exact monic_X_add_C (i : R)

lemma putnam1980B6Coeff_self {d : ℕ} (hd : 1 ≤ d) :
    putnam1980B6Coeff d d = 1 := by
  rcases d with _ | d
  · omega
  · have hmonic := putnam1980B6Poly_monic ℤ (d + 1)
    have hdeg : (putnam1980B6Poly ℤ (d + 1)).natDegree = d := by
      simpa using putnam1980B6Poly_natDegree_succ ℤ d
    unfold putnam1980B6Coeff
    simpa [hdeg] using hmonic.coeff_natDegree

lemma putnam1980B6Coeff_eq_zero_of_lt {n d : ℕ} (hn : 1 ≤ n) (hnd : n < d) :
    putnam1980B6Coeff n d = 0 := by
  unfold putnam1980B6Coeff
  rcases n with _ | n
  · omega
  · have hdeg : (putnam1980B6Poly ℤ (n + 1)).natDegree = n := by
      simpa using putnam1980B6Poly_natDegree_succ ℤ n
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt]
    omega

lemma putnam1980B6Value_one {n : ℕ} (hn : 1 ≤ n) :
    putnam1980B6Value 1 n = 1 / (n : ℚ) := by
  rcases n with _ | n
  · omega
  · simpa using putnam1980B6Value_one_succ n

lemma putnam1980B6Value_self {d : ℕ} (hd : 1 ≤ d) :
    putnam1980B6Value d d = 1 := by
  unfold putnam1980B6Value
  rw [putnam1980B6Coeff_self hd]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)]
  norm_num

lemma putnam1980B6Value_succ (d n : ℕ) (hd : 1 < d) (hdn : d ≤ n) :
    putnam1980B6Value d (n + 1) =
      (n : ℚ) / (n + 1 : ℚ) * putnam1980B6Value d n +
        (d : ℚ) / (n + 1 : ℚ) * putnam1980B6Value (d - 1) n := by
  have hn1 : 1 ≤ n := by omega
  have hcoeff := putnam1980B6Coeff_succ_succ_succ n (d - 2) hn1
  have hdsub1 : d - 2 + 1 = d - 1 := by omega
  have hdsub2 : d - 2 + 2 = d := by omega
  unfold putnam1980B6Value
  rw [← hdsub2, hcoeff, hdsub1, hdsub2]
  rw [Nat.factorial_succ]
  have hnf : ((Nat.factorial n : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hnp1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp [hnf, hnp1]
  have hdf : ((Nat.factorial (d - 1) : ℕ) : ℚ) * (d : ℚ) =
      (Nat.factorial d : ℕ) := by
    rw [show d = d - 1 + 1 by omega, Nat.factorial_succ]
    norm_num
    ring
  rw [← hdf]
  norm_num [Nat.cast_add, Nat.cast_mul]
  ring_nf

lemma putnam1980B6Value_rec (d n : ℕ) (hd : 1 < d) (hdn : d ≤ n) :
    putnam1980B6Value d n =
      (d / (n : ℚ)) *
        ∑ i ∈ Finset.Icc d n, putnam1980B6Value (d - 1) (i - 1) := by
  refine Nat.le_induction (m := d) ?base ?step n hdn
  · rw [Finset.Icc_self, Finset.sum_singleton]
    rw [putnam1980B6Value_self (le_of_lt hd),
      putnam1980B6Value_self (by omega : 1 ≤ d - 1)]
    field_simp [(show (d : ℚ) ≠ 0 by positivity)]
  · intro n hdn ih
    rw [Finset.sum_Icc_succ_top (by omega : d ≤ n + 1)]
    rw [putnam1980B6Value_succ d n hd hdn, ih]
    simp only [Nat.add_sub_cancel]
    have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : n ≠ 0)
    have hnp1q : (n + 1 : ℚ) ≠ 0 := by positivity
    field_simp [hnq, hnp1q]
    norm_num [Nat.cast_add]
    ring

lemma putnam1980B6Poly_zmod_prime {p : ℕ} (hp : Nat.Prime p) :
    putnam1980B6Poly (ZMod p) p = (X ^ (p - 1) - 1 : (ZMod p)[X]) := by
  classical
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq' _ _ Finset.univ ?heval ?hcard
  · intro x _
    by_cases hx : x = 0
    · subst x
      have hp_pred_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
      simp [putnam1980B6Poly, eval_prod, ZMod.prod_Ico_one_prime]
      rw [zero_pow (Nat.ne_of_gt hp_pred_pos)]
      simp
    · have hprod : (∏ i ∈ Finset.Ico 1 p, (x + (i : ZMod p))) = 0 := by
        let i := (-x).val
        have hi0 : i ≠ 0 := by
          dsimp [i]
          exact (ZMod.val_ne_zero (-x)).mpr (neg_ne_zero.mpr hx)
        have hip : i < p := by
          dsimp [i]
          exact ZMod.val_lt (-x)
        have himem : i ∈ Finset.Ico 1 p := by
          rw [Finset.mem_Ico]
          exact ⟨Nat.succ_le_of_lt (Nat.pos_of_ne_zero hi0), hip⟩
        have hfac : x + (i : ZMod p) = 0 := by
          dsimp [i]
          have hcast : (((-x).val : ℕ) : ZMod p) = -x := by
            simp
          rw [hcast]
          simp
        exact Finset.prod_eq_zero himem hfac
      have hpow : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
      simp [putnam1980B6Poly, eval_prod, hprod, hpow]
  · have hdegL : (putnam1980B6Poly (ZMod p) p).natDegree ≤ p - 1 := by
      rcases p with _ | p
      · exact (hp.ne_zero rfl).elim
      · rw [putnam1980B6Poly_natDegree_succ (ZMod (p + 1)) p]
        simp
    have hdegR : (X ^ (p - 1) - 1 : (ZMod p)[X]).natDegree ≤ p - 1 := by
      refine le_trans (natDegree_sub_le _ _) ?_
      rw [max_le_iff]
      constructor
      · simp
      · simp
    simp only [Finset.card_univ, ZMod.card]
    exact lt_of_le_of_lt (max_le hdegL hdegR) (Nat.sub_one_lt hp.ne_zero)

lemma putnam1980B6Coeff_prime_dvd {p d : ℕ} (hp : Nat.Prime p)
    (hd1 : 1 < d) (hdp : d < p) :
    (p : ℤ) ∣ putnam1980B6Coeff p d := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hmap :
      (putnam1980B6Poly ℤ p).map (Int.castRingHom (ZMod p)) =
        putnam1980B6Poly (ZMod p) p := by
    unfold putnam1980B6Poly
    calc
      map (Int.castRingHom (ZMod p)) (∏ i ∈ Finset.Ico 1 p, (X + C (i : ℤ))) =
          ∏ i ∈ Finset.Ico 1 p,
            map (Int.castRingHom (ZMod p)) (X + C (i : ℤ)) := by
            rw [Polynomial.map_prod]
      _ = ∏ i ∈ Finset.Ico 1 p, (X + C (i : ZMod p)) := by
            apply Finset.prod_congr rfl
            intro i _
            simp
  have hcoeff_cast :
      ((putnam1980B6Coeff p d : ℤ) : ZMod p) =
        (putnam1980B6Poly (ZMod p) p).coeff (d - 1) := by
    unfold putnam1980B6Coeff
    rw [← hmap, coeff_map]
    simp
  have hcoeff_poly := congrArg (fun P : (ZMod p)[X] => P.coeff (d - 1))
    (putnam1980B6Poly_zmod_prime hp)
  have hrhs : (X ^ (p - 1) - 1 : (ZMod p)[X]).coeff (d - 1) = 0 := by
    rw [coeff_sub, coeff_X_pow, coeff_one]
    have hne_top : d - 1 ≠ p - 1 := by omega
    have hne_zero : d - 1 ≠ 0 := by omega
    simp [hne_top, hne_zero]
  have hzero : ((putnam1980B6Coeff p d : ℤ) : ZMod p) = 0 := by
    rw [hcoeff_cast]
    exact hcoeff_poly.trans hrhs
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (putnam1980B6Coeff p d) p).mp hzero

lemma putnam1980B6_G_eq_value
    (G : ℤ × ℤ → ℚ)
    (hG : ∀ d n : ℕ, d ≤ n →
      (d = 1 → G (d, n) = 1 / (n : ℚ)) ∧
      (d > 1 →
        G (d, n) =
          (d / (n : ℚ)) *
            ∑ i ∈ Finset.Icc d n, G ((d : ℤ) - 1, (i : ℤ) - 1)))
    {d n : ℕ} (hdn : d ≤ n) (hdpos : 1 ≤ d) :
    G (d, n) = putnam1980B6Value d n := by
  revert d
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro d hdn hdpos
      by_cases hd1 : d = 1
      · subst d
        rw [(hG 1 n hdn).1 rfl, putnam1980B6Value_one hdn]
      · have hdgt : d > 1 := by omega
        rw [(hG d n hdn).2 hdgt, putnam1980B6Value_rec d n hdgt hdn]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        have ⟨hdi, hin⟩ := Finset.mem_Icc.mp hi
        have hlt : i - 1 < n := by omega
        have hle : d - 1 ≤ i - 1 := by omega
        have hpos : 1 ≤ d - 1 := by omega
        have hterm := ih (i - 1) hlt hle hpos
        have hdcast : ((d : ℤ) - 1) = ((d - 1 : ℕ) : ℤ) := by omega
        have hicast : ((i : ℤ) - 1) = ((i - 1 : ℕ) : ℤ) := by omega
        simpa [hdcast, hicast] using hterm

lemma putnam1980B6_den_dvd_of_eq_div {q : ℚ} {a b : ℤ}
    (hq : q = (a : ℚ) / (b : ℚ)) :
    (q.den : ℤ) ∣ b := by
  subst q
  rw [← Rat.divInt_eq_div]
  exact Rat.den_dvd a b

lemma putnam1980B6Value_eq_div_factorial_pred {p d : ℕ} (hp : Nat.Prime p)
    (hdiv : (p : ℤ) ∣ putnam1980B6Coeff p d) :
    ∃ a : ℤ,
      putnam1980B6Value d p =
        (a : ℚ) / ((Nat.factorial (p - 1) : ℤ) : ℚ) := by
  rcases hdiv with ⟨m, hm⟩
  refine ⟨(Nat.factorial d : ℤ) * m, ?_⟩
  unfold putnam1980B6Value
  rw [hm]
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hfpred : (((Nat.factorial (p - 1) : ℕ) : ℚ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - 1))
  have hfact : ((Nat.factorial p : ℕ) : ℚ) =
      (p : ℚ) * ((Nat.factorial (p - 1) : ℕ) : ℚ) := by
    calc
      ((Nat.factorial p : ℕ) : ℚ) =
          ((Nat.factorial (p - 1 + 1) : ℕ) : ℚ) := by
            rw [Nat.sub_one_add_one hp.ne_zero]
      _ = ((p - 1 + 1 : ℕ) : ℚ) *
          ((Nat.factorial (p - 1) : ℕ) : ℚ) := by
            rw [Nat.factorial_succ]
            norm_num [Nat.cast_mul]
      _ = (p : ℚ) * ((Nat.factorial (p - 1) : ℕ) : ℚ) := by
            rw [Nat.sub_one_add_one hp.ne_zero]
  rw [hfact]
  norm_num [Int.cast_mul, Nat.cast_mul]
  field_simp [hpq, hfpred]

/--
For integers $d, n$ with $1 \le d \le n$, let $G(1, n) = \frac{1}{n}$ and $G(d, n) = \frac{d}{n}\sum_{i=d}^{n}G(d - 1, i - 1)$ for all $d > 1$. If $1 < d \le p$ for some prime $p$, prove that the reduced denominator of $G(d, p)$ is not divisible by $p$.
-/
theorem putnam_1980_b6
(G : ℤ × ℤ → ℚ)
(hG : ∀ d n : ℕ, d ≤ n → (d = 1 → G (d, n) = 1/(n : ℚ)) ∧ (d > 1 → G (d, n) = (d/(n : ℚ))*∑ i ∈ Finset.Icc d n, G ((d : ℤ) - 1, (i : ℤ) - 1)))
: ∀ d p : ℕ, 1 < d ∧ d ≤ p ∧ Prime p → ¬p ∣ (G (d, p)).den :=
by
  intro d p h
  rcases h with ⟨hd1, hdp, hpPrime⟩
  have hp : Nat.Prime p := Prime.nat_prime hpPrime
  have hGval : G (d, p) = putnam1980B6Value d p :=
    putnam1980B6_G_eq_value G hG hdp (by omega)
  by_cases hdp_eq : d = p
  · subst d
    rw [hGval, putnam1980B6Value_self (by omega : 1 ≤ p)]
    exact hp.not_dvd_one
  · have hdlt : d < p := by omega
    have hcoeffdvd : (p : ℤ) ∣ putnam1980B6Coeff p d :=
      putnam1980B6Coeff_prime_dvd hp hd1 hdlt
    obtain ⟨_, hvalue_div⟩ := putnam1980B6Value_eq_div_factorial_pred hp hcoeffdvd
    rw [hGval]
    intro hden
    have hden_int : (p : ℤ) ∣ ((putnam1980B6Value d p).den : ℤ) :=
      Int.natCast_dvd_natCast.mpr hden
    have hden_fact : ((putnam1980B6Value d p).den : ℤ) ∣
        (Nat.factorial (p - 1) : ℤ) :=
      putnam1980B6_den_dvd_of_eq_div hvalue_div
    have hp_fact_int : (p : ℤ) ∣ (Nat.factorial (p - 1) : ℤ) :=
      hden_int.trans hden_fact
    have hp_fact_nat : p ∣ Nat.factorial (p - 1) :=
      Int.natCast_dvd_natCast.mp hp_fact_int
    have hle : p ≤ p - 1 := (Nat.Prime.dvd_factorial hp).mp hp_fact_nat
    omega
