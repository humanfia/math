import Mathlib

open Topology Filter Matrix Set Polynomial

private lemma putnam_2011_b6_two_le_rootMultiplicity_of_eval_derivative_eq_zero
    {K : Type*} [Field K] {P : Polynomial K} {z : K} (hP : P ≠ 0)
    (hPz : P.eval z = 0) (hDz : P.derivative.eval z = 0) :
    2 ≤ P.rootMultiplicity z := by
  have hlt : 1 < P.rootMultiplicity z := by
    exact (Polynomial.one_lt_rootMultiplicity_iff_isRoot (p := P) (t := z) hP).2
      ⟨hPz, hDz⟩
  omega

private lemma putnam_2011_b6_two_mul_card_le_natDegree_of_double_roots
    {K : Type*} [Field K] [DecidableEq K] {P : Polynomial K} (s : Finset K)
    (hroot : ∀ z ∈ s, 2 ≤ P.rootMultiplicity z) :
    2 * s.card ≤ P.natDegree := by
  calc
    2 * s.card = ∑ _z ∈ s, 2 := by simp [mul_comm]
    _ ≤ ∑ z ∈ s, P.roots.count z := by
      refine Finset.sum_le_sum ?_
      intro z hz
      simpa [Polynomial.count_roots] using hroot z hz
    _ ≤ ∑ z ∈ P.roots.toFinset, P.roots.count z := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro z hz
        rw [Multiset.mem_toFinset]
        rw [← Multiset.count_pos]
        exact lt_of_lt_of_le (by norm_num : 0 < 2) (by
          simpa [Polynomial.count_roots] using hroot z hz)
      · intro z _hzroot _hznot
        exact Nat.zero_le _
    _ = P.roots.card := by
      exact Multiset.toFinset_sum_count_eq P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P

private noncomputable def putnam_2011_b6_poly (p : ℕ) : Polynomial (ZMod p) :=
  ∑ k ∈ Finset.range p, Polynomial.C (Nat.factorial k : ZMod p) * Polynomial.X ^ k

private noncomputable def putnam_2011_b6_aux (p : ℕ) : Polynomial (ZMod p) :=
  Polynomial.X ^ (p - 1) - 1 - Polynomial.X * putnam_2011_b6_poly p

private lemma putnam_2011_b6_poly_eval_nat (p n : ℕ) :
    (putnam_2011_b6_poly p).eval (n : ZMod p) =
      (∑ k : Finset.range p, Nat.factorial (k : ℕ) * n ^ (k : ℕ) : ZMod p) := by
  rw [putnam_2011_b6_poly]
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [← (Finset.range p).sum_attach]
  simp [Finset.univ_eq_attach]

private lemma putnam_2011_b6_poly_coeff (p m : ℕ) :
    (putnam_2011_b6_poly p).coeff m =
      if m < p then (Nat.factorial m : ZMod p) else 0 := by
  simp [putnam_2011_b6_poly]

private lemma putnam_2011_b6_poly_differential (p : ℕ) [Fact p.Prime] :
    Polynomial.X *
        (Polynomial.X * (putnam_2011_b6_poly p).derivative + putnam_2011_b6_poly p) =
      putnam_2011_b6_poly p - 1 := by
  apply Polynomial.ext
  intro m
  rcases m with _ | m
  · have hp0 : 0 < p := (Fact.out : Nat.Prime p).pos
    simp [putnam_2011_b6_poly_coeff, hp0]
  · rw [Polynomial.coeff_X_mul]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one]
    rcases m with _ | m
    · have hp1 : 1 < p := (Fact.out : Nat.Prime p).one_lt
      have hpne : p ≠ 0 := (Fact.out : Nat.Prime p).ne_zero
      simp [putnam_2011_b6_poly_coeff, hp1, hpne]
    · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      by_cases hm : m + 2 < p
      · have hm1 : m + 1 < p := Nat.lt_of_succ_lt hm
        have hfac : (Nat.factorial (m + 2) : ZMod p) =
            (Nat.factorial (m + 1) : ZMod p) * (m + 2 : ZMod p) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          norm_num [Nat.cast_add, Nat.cast_ofNat, mul_add, add_mul, mul_comm, mul_left_comm,
            mul_assoc]
          ring
        simp [putnam_2011_b6_poly_coeff, hm, hm1, hfac]
        ring_nf
      · have hm1 : ¬ m + 1 < p ∨ m + 1 = p - 1 := by
          by_cases hle : m + 1 < p
          · right
            omega
          · left
            exact hle
        rcases hm1 with hm1 | hm1
        · simp [putnam_2011_b6_poly_coeff, hm, hm1]
        · have hm1lt : m + 1 < p := by
            rw [hm1]
            have hp0 : 0 < p := (Fact.out : Nat.Prime p).pos
            omega
          have hmp : m + 2 = p := by omega
          have hmcast : ((m + 2 : ℕ) : ZMod p) = 0 := by
            rw [hmp, ZMod.natCast_self]
          have hmcast' : (m : ZMod p) + 2 = 0 := by
            simpa [Nat.cast_add, Nat.cast_ofNat] using hmcast
          simp [putnam_2011_b6_poly_coeff, hm, hm1lt]
          calc
            (Nat.factorial (m + 1) : ZMod p) * ((m : ZMod p) + 1) +
                (Nat.factorial (m + 1) : ZMod p) =
                (Nat.factorial (m + 1) : ZMod p) * ((m : ZMod p) + 2) := by ring
            _ = 0 := by
              rw [hmcast', mul_zero]

private lemma putnam_2011_b6_poly_natDegree_le (p : ℕ) [Fact p.Prime] :
    (putnam_2011_b6_poly p).natDegree ≤ p - 1 := by
  rw [putnam_2011_b6_poly]
  refine Polynomial.natDegree_sum_le_of_forall_le (Finset.range p)
    (f := fun k => Polynomial.C (Nat.factorial k : ZMod p) * Polynomial.X ^ k) ?_
  intro k hk
  exact (Polynomial.natDegree_C_mul_X_pow_le (Nat.factorial k : ZMod p) k).trans (by
    have hp0 : 0 < p := (Fact.out : Nat.Prime p).pos
    have hklt : k < p := Finset.mem_range.mp hk
    omega)

private lemma putnam_2011_b6_aux_natDegree_le (p : ℕ) [Fact p.Prime] :
    (putnam_2011_b6_aux p).natDegree ≤ p := by
  have hF := putnam_2011_b6_poly_natDegree_le p
  have hXF : (Polynomial.X * putnam_2011_b6_poly p).natDegree ≤ p := by
    calc
      (Polynomial.X * putnam_2011_b6_poly p).natDegree
          ≤ Polynomial.X.natDegree + (putnam_2011_b6_poly p).natDegree :=
            Polynomial.natDegree_mul_le
      _ ≤ 1 + (p - 1) := by
        simpa using Nat.add_le_add_left hF 1
      _ = p := by
        have hp0 : 0 < p := (Fact.out : Nat.Prime p).pos
        omega
  have hleft : (Polynomial.X ^ (p - 1) - 1 : Polynomial (ZMod p)).natDegree ≤ p := by
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_X_pow_le (R := ZMod p) (p - 1)).trans
        (Nat.sub_le p 1)) (by simp))
  rw [putnam_2011_b6_aux]
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le hleft hXF)

private lemma putnam_2011_b6_aux_ne_zero (p : ℕ) [Fact p.Prime] :
    putnam_2011_b6_aux p ≠ 0 := by
  intro hzero
  have h := congrArg (fun Q : Polynomial (ZMod p) => Q.eval 0) hzero
  have hp1 : 0 < p - 1 := by
    exact Nat.sub_pos_of_lt (Fact.out : Nat.Prime p).one_lt
  have hp1ne : p - 1 ≠ 0 := Nat.ne_of_gt hp1
  have h0 : (putnam_2011_b6_aux p).eval (0 : ZMod p) = 0 := by
    simpa using h
  have hEval : (putnam_2011_b6_aux p).eval (0 : ZMod p) = -1 := by
    simp [putnam_2011_b6_aux, putnam_2011_b6_poly, hp1ne]
  have hneg : (-1 : ZMod p) = 0 := hEval.symm.trans h0
  exact (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)) hneg

private lemma putnam_2011_b6_pred_cast (p : ℕ) [Fact p.Prime] :
    ((p - 1 : ℕ) : ZMod p) = -1 := by
  have hp0 : 0 < p := (Fact.out : Nat.Prime p).pos
  have h : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
    have hself : (((p - 1) + 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.sub_add_cancel hp0]
      exact ZMod.natCast_self p
    simpa [Nat.cast_add, Nat.cast_one] using hself
  exact eq_neg_of_add_eq_zero_right (by simpa [add_comm] using h)

private lemma putnam_2011_b6_aux_double_root (p : ℕ) [Fact p.Prime] {z : ZMod p}
    (hz : (putnam_2011_b6_poly p).eval z = 0) :
    2 ≤ (putnam_2011_b6_aux p).rootMultiplicity z := by
  let F := putnam_2011_b6_poly p
  let H := putnam_2011_b6_aux p
  have hF0 : F.eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    have hp0 : 0 < p := (Fact.out : Nat.Prime p).pos
    simp [F, putnam_2011_b6_poly_coeff, hp0]
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hbad : (1 : ZMod p) = 0 := by
      calc
        (1 : ZMod p) = F.eval 0 := hF0.symm
        _ = F.eval z := by rw [hz0]
        _ = 0 := hz
    exact one_ne_zero hbad
  have hzpow : z ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hz_ne
  have hH_eval : H.eval z = 0 := by
    simp [H, putnam_2011_b6_aux, hz, hzpow]
  have hdiff_eval :
      z * (z * F.derivative.eval z + F.eval z) = F.eval z - 1 := by
    simpa [F, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X] using
      congrArg (fun Q : Polynomial (ZMod p) => Q.eval z)
        (putnam_2011_b6_poly_differential p)
  have hzderiv : z * (z * F.derivative.eval z) = -1 := by
    simpa [hz, F] using hdiff_eval
  have hmul_deriv : z * H.derivative.eval z = 0 := by
    have hpred := putnam_2011_b6_pred_cast p
    have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : Nat.Prime p).one_lt
    have hsub : p - 1 - 1 = p - 2 := by omega
    have hpowpred : z * z ^ (p - 2) = z ^ (p - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hD : H.derivative.eval z =
        ((p - 1 : ℕ) : ZMod p) * z ^ (p - 2) -
          (F.eval z + z * F.derivative.eval z) := by
      simp [H, putnam_2011_b6_aux, F, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_pow, hsub]
    calc
      z * H.derivative.eval z =
          z * (((p - 1 : ℕ) : ZMod p) * z ^ (p - 2) -
            (F.eval z + z * F.derivative.eval z)) := by rw [hD]
      _ = ((p - 1 : ℕ) : ZMod p) * (z * z ^ (p - 2)) -
            (z * F.eval z + z * (z * F.derivative.eval z)) := by ring
      _ = (-1 : ZMod p) * 1 - (0 + (-1)) := by
        rw [hpred, hpowpred, hzpow, hz, mul_zero, hzderiv]
      _ = 0 := by ring
  have hH_deriv : H.derivative.eval z = 0 := by
    exact mul_left_cancel₀ hz_ne (by simpa using hmul_deriv)
  exact putnam_2011_b6_two_le_rootMultiplicity_of_eval_derivative_eq_zero
    (putnam_2011_b6_aux_ne_zero p) hH_eval hH_deriv

/--
Let $p$ be an odd prime. Show that for at least $(p+1)/2$ values of $n$ in $\{0,1,2,\dots,p-1\}$,
\[
\sum_{k=0}^{p-1} k! n^k \qquad \mbox{is not divisible by $p$.}
\]
-/
theorem putnam_2011_b6
(p : ℕ)
(hp : Odd p ∧ Nat.Prime p)
: {n ∈ Finset.range p | ¬ p ∣ ∑ k : Finset.range p, Nat.factorial k * n^(k : ℕ)}.card ≥ (p + 1)/2 :=
by
  classical
  letI : Fact p.Prime := ⟨hp.2⟩
  let P : ℕ → Prop :=
    fun n => p ∣ ∑ k : Finset.range p, Nat.factorial (k : ℕ) * n ^ (k : ℕ)
  let bad : Finset ℕ := (Finset.range p).filter P
  let roots : Finset (ZMod p) :=
    Finset.univ.filter fun z => (putnam_2011_b6_poly p).eval z = 0
  have hbad_le_roots : bad.card ≤ roots.card := by
    refine Finset.card_le_card_of_injOn (fun n : ℕ => (n : ZMod p)) ?maps ?inj
    · intro n hn
      have hnmem : n ∈ bad := by simpa using hn
      have hn' := Finset.mem_filter.mp hnmem
      have hcast :
          ((∑ k : Finset.range p, Nat.factorial (k : ℕ) * n ^ (k : ℕ) : ℕ) :
              ZMod p) = 0 := by
        exact (ZMod.natCast_eq_zero_iff _ p).2 hn'.2
      have hrootmem : (n : ZMod p) ∈ roots := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [putnam_2011_b6_poly_eval_nat p n]
        simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using hcast
      simpa using hrootmem
    · intro a ha b hb hab
      have hamem : a ∈ bad := by simpa using ha
      have hbmem : b ∈ bad := by simpa using hb
      have ha' := Finset.mem_filter.mp hamem
      have hb' := Finset.mem_filter.mp hbmem
      have hmod := (ZMod.natCast_eq_natCast_iff' a b p).1 hab
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp ha'.1),
        Nat.mod_eq_of_lt (Finset.mem_range.mp hb'.1)] at hmod
      exact hmod
  have hroots_twice : 2 * roots.card ≤ p := by
    have hdouble :
        ∀ z ∈ roots, 2 ≤ (putnam_2011_b6_aux p).rootMultiplicity z := by
      intro z hz
      exact putnam_2011_b6_aux_double_root p (by
        simpa [roots] using (Finset.mem_filter.mp hz).2)
    exact (putnam_2011_b6_two_mul_card_le_natDegree_of_double_roots
        (P := putnam_2011_b6_aux p) roots hdouble).trans
          (putnam_2011_b6_aux_natDegree_le p)
  obtain ⟨q, hpodd⟩ := hp.1
  have hbad_good :
      bad.card + ((Finset.range p).filter fun n => ¬ P n).card = p := by
    simpa [bad] using Finset.card_filter_add_card_filter_not (s := Finset.range p) P
  have htarget : (p + 1) / 2 = q + 1 := by
    calc
      (p + 1) / 2 = (2 * (q + 1)) / 2 := by
        rw [hpodd]
        ring_nf
      _ = q + 1 := by
        exact Nat.mul_div_cancel_left (q + 1) (by norm_num : 0 < 2)
  change ((Finset.range p).filter fun n => ¬ P n).card ≥ (p + 1) / 2
  rw [htarget]
  omega
