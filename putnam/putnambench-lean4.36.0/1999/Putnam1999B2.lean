import Mathlib

private lemma putnam_1999_b2_derivative_taylor (p : Polynomial ℂ) (a : ℂ) :
    (Polynomial.taylor a p).derivative = Polynomial.taylor a p.derivative := by
  rw [Polynomial.taylor_apply, Polynomial.taylor_apply, Polynomial.derivative_comp]
  simp

private lemma putnam_1999_b2_iterate_derivative_two_taylor (p : Polynomial ℂ) (a : ℂ) :
    (Polynomial.derivative^[2] (Polynomial.taylor a p)) =
      Polynomial.taylor a ((Polynomial.derivative^[2]) p) := by
  rw [show (Polynomial.derivative^[2] (Polynomial.taylor a p)) =
      (Polynomial.taylor a p).derivative.derivative by rfl]
  rw [putnam_1999_b2_derivative_taylor, putnam_1999_b2_derivative_taylor]
  rfl

private lemma putnam_1999_b2_natTrailingDegree_derivative_two
    (p : Polynomial ℂ) (hp : p ≠ 0) (h2 : 2 ≤ p.natTrailingDegree) :
    (Polynomial.derivative^[2] p).natTrailingDegree = p.natTrailingDegree - 2 := by
  let m := p.natTrailingDegree
  have hcoeff_m : p.coeff m ≠ 0 := by
    simpa [m] using (Polynomial.coeff_natTrailingDegree_ne_zero (p := p)).2 hp
  have hdf_ne : (Polynomial.derivative^[2] p).coeff (m - 2) ≠ 0 := by
    rw [Polynomial.coeff_iterate_derivative]
    have hm_add : m - 2 + 2 = m := Nat.sub_add_cancel h2
    rw [hm_add]
    exact smul_ne_zero (Nat.ne_of_gt ((Nat.descFactorial_pos).2 h2)) hcoeff_m
  have hle1 : (Polynomial.derivative^[2] p).natTrailingDegree ≤ m - 2 :=
    Polynomial.natTrailingDegree_le_of_ne_zero hdf_ne
  have hdf_ne_zero : Polynomial.derivative^[2] p ≠ 0 := by
    intro hzero
    rw [hzero, Polynomial.coeff_zero] at hdf_ne
    exact hdf_ne rfl
  have hle2 : m - 2 ≤ (Polynomial.derivative^[2] p).natTrailingDegree := by
    apply Polynomial.le_natTrailingDegree hdf_ne_zero
    intro k hk
    rw [Polynomial.coeff_iterate_derivative]
    have hklt : k + 2 < m := by omega
    rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hklt]
    simp
  exact le_antisymm hle1 hle2

private lemma putnam_1999_b2_quad_trailing_two_of_multiple_root
    (P Q : Polynomial ℂ)
    (hpoly : P = Q * (Polynomial.derivative^[2] P))
    (hP0 : P ≠ 0) {a : ℂ}
    (hmult : 2 ≤ P.rootMultiplicity a) :
    (Polynomial.taylor a Q).natTrailingDegree = 2 := by
  let p := Polynomial.taylor a P
  let q := Polynomial.taylor a Q
  have hp0 : p ≠ 0 := by
    simpa [p] using (Polynomial.taylor_eq_zero a P).not.2 hP0
  have hroot_eq : P.rootMultiplicity a = p.natTrailingDegree := by
    simpa [p, Polynomial.taylor_apply] using
      (Polynomial.rootMultiplicity_eq_natTrailingDegree (p := P) (t := a))
  have hp_trailing : 2 ≤ p.natTrailingDegree := by
    simpa [hroot_eq] using hmult
  have hpeq : p = q * (Polynomial.derivative^[2] p) := by
    have ht := congrArg (Polynomial.taylor a) hpoly
    simpa [p, q, Polynomial.taylor_mul, putnam_1999_b2_iterate_derivative_two_taylor] using ht
  have hq0 : q ≠ 0 := by
    intro hq
    rw [hq, zero_mul] at hpeq
    exact hp0 hpeq
  have hd0 : Polynomial.derivative^[2] p ≠ 0 := by
    intro hd
    rw [hd, mul_zero] at hpeq
    exact hp0 hpeq
  have htrail_mul :
      p.natTrailingDegree = q.natTrailingDegree + (Polynomial.derivative^[2] p).natTrailingDegree := by
    calc
      p.natTrailingDegree = (q * (Polynomial.derivative^[2] p)).natTrailingDegree := by
        exact congrArg Polynomial.natTrailingDegree hpeq
      _ = q.natTrailingDegree + (Polynomial.derivative^[2] p).natTrailingDegree :=
        Polynomial.natTrailingDegree_mul hq0 hd0
  have hder : (Polynomial.derivative^[2] p).natTrailingDegree = p.natTrailingDegree - 2 :=
    putnam_1999_b2_natTrailingDegree_derivative_two p hp0 hp_trailing
  have htrail' : p.natTrailingDegree = q.natTrailingDegree + (p.natTrailingDegree - 2) := by
    calc
      p.natTrailingDegree = q.natTrailingDegree + (Polynomial.derivative^[2] p).natTrailingDegree :=
        htrail_mul
      _ = q.natTrailingDegree + (p.natTrailingDegree - 2) := by rw [hder]
  have hplus : p.natTrailingDegree + 2 = q.natTrailingDegree + p.natTrailingDegree := by
    calc
      p.natTrailingDegree + 2 = (q.natTrailingDegree + (p.natTrailingDegree - 2)) + 2 := by
        exact congrArg (fun n => n + 2) htrail'
      _ = q.natTrailingDegree + p.natTrailingDegree := by
        have hsubadd : p.natTrailingDegree - 2 + 2 = p.natTrailingDegree :=
          Nat.sub_add_cancel hp_trailing
        omega
  have hqtd : q.natTrailingDegree = 2 := by omega
  simpa [q] using hqtd

private lemma putnam_1999_b2_descFactorial_two_injective_of_le {k m : ℕ}
    (hmk : m ≤ k) (hm2 : 2 ≤ m) (h : k.descFactorial 2 = m.descFactorial 2) :
    k = m := by
  have hkmul : k * (k - 1) = m * (m - 1) := by
    simpa [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.mul_assoc,
      Nat.mul_comm, Nat.mul_left_comm] using h
  by_contra hne
  have hlt : m < k := lt_of_le_of_ne hmk (Ne.symm hne)
  have hk1 : 1 ≤ k := by omega
  have hm1 : 1 ≤ m := by omega
  have hkmulZ : (k : ℤ) * ((k : ℤ) - 1) = (m : ℤ) * ((m : ℤ) - 1) := by
    have hcast := congrArg (fun n : ℕ => (n : ℤ)) hkmul
    norm_num [Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_sub hm1] at hcast
    exact hcast
  have hltZ : (m : ℤ) < k := by exact_mod_cast hlt
  have hm2Z : (2 : ℤ) ≤ m := by exact_mod_cast hm2
  nlinarith

private lemma putnam_1999_b2_quadratic_eq_C_mul_X_sq_of_natDegree_trailing
    (q : Polynomial ℂ) (hdeg : q.natDegree = 2) (htrail : q.natTrailingDegree = 2) :
    q = Polynomial.C (q.coeff 2) * Polynomial.X ^ 2 := by
  ext k
  by_cases hk : k = 2
  · subst k
    simp
  · have hklt_or : k < 2 ∨ 2 < k := by omega
    cases hklt_or with
    | inl hklt =>
        have hzq : q.coeff k = 0 := by
          exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by simpa [htrail] using hklt)
        rw [hzq]
        simp [hk]
    | inr hkgt =>
        have hzq : q.coeff k = 0 := by
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [hdeg] using hkgt)
        rw [hzq]
        simp [hk]

private lemma putnam_1999_b2_monomial_of_quadratic_trailing_equation
    (p q : Polynomial ℂ) (hp0 : p ≠ 0) (hp2 : 2 ≤ p.natTrailingDegree)
    (hqdeg : q.natDegree = 2) (hqtrail : q.natTrailingDegree = 2)
    (hpeq : p = q * (Polynomial.derivative^[2] p)) :
    p = Polynomial.C (p.coeff p.natTrailingDegree) * Polynomial.X ^ p.natTrailingDegree := by
  let m := p.natTrailingDegree
  let c := q.coeff 2
  have hqeq : q = Polynomial.C c * Polynomial.X ^ 2 := by
    simpa [c] using
      putnam_1999_b2_quadratic_eq_C_mul_X_sq_of_natDegree_trailing q hqdeg hqtrail
  have hpeq' : p = Polynomial.C c * Polynomial.X ^ 2 * (Polynomial.derivative^[2] p) := by
    simpa [hqeq, mul_assoc] using hpeq
  have hmcoeff : p.coeff m ≠ 0 := by
    simpa [m] using (Polynomial.coeff_natTrailingDegree_ne_zero (p := p)).2 hp0
  have scale_of_coeff_ne_zero :
      ∀ {k : ℕ}, p.coeff k ≠ 0 → c * ((k.descFactorial 2 : ℕ) : ℂ) = 1 := by
    intro k hkcoeff
    have hmk : m ≤ k := by
      by_contra hnot
      have hklt : k < m := Nat.lt_of_not_ge hnot
      exact hkcoeff (Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (p := p) hklt)
    have hk2 : 2 ≤ k := le_trans hp2 hmk
    have hcoeff := congrArg (fun r : Polynomial ℂ => r.coeff k) hpeq'
    have hright :
        (Polynomial.C c * Polynomial.X ^ 2 * (Polynomial.derivative^[2] p)).coeff k =
          c * (Polynomial.derivative^[2] p).coeff (k - 2) := by
      rw [show k = (k - 2) + 2 by omega]
      rw [Polynomial.C_mul_X_pow_eq_monomial]
      exact Polynomial.coeff_monomial_mul (Polynomial.derivative^[2] p) 2 (k - 2) c
    have hdercoeff :
        (Polynomial.derivative^[2] p).coeff (k - 2) = k.descFactorial 2 • p.coeff k := by
      rw [Polynomial.coeff_iterate_derivative]
      have hkadd : k - 2 + 2 = k := Nat.sub_add_cancel hk2
      rw [hkadd]
    have hscale : p.coeff k = (c * ((k.descFactorial 2 : ℕ) : ℂ)) * p.coeff k := by
      calc
        p.coeff k =
            (Polynomial.C c * Polynomial.X ^ 2 * (Polynomial.derivative^[2] p)).coeff k :=
          hcoeff
        _ = c * (Polynomial.derivative^[2] p).coeff (k - 2) := hright
        _ = c * (k.descFactorial 2 • p.coeff k) := by rw [hdercoeff]
        _ = (c * ((k.descFactorial 2 : ℕ) : ℂ)) * p.coeff k := by
          simp [nsmul_eq_mul, mul_assoc]
    have hscale' :
        (1 : ℂ) * p.coeff k = (c * ((k.descFactorial 2 : ℕ) : ℂ)) * p.coeff k := by
      simpa using hscale
    exact mul_right_cancel₀ hkcoeff hscale'.symm
  have hmscale : c * ((m.descFactorial 2 : ℕ) : ℂ) = 1 :=
    scale_of_coeff_ne_zero hmcoeff
  have hc0 : c ≠ 0 := by
    intro hc
    rw [hc, zero_mul] at hmscale
    norm_num at hmscale
  ext k
  by_cases hk : k = m
  · subst k
    simp [m]
  · have hpkzero : p.coeff k = 0 := by
      by_contra hkcoeff_zero
      have hkcoeff : p.coeff k ≠ 0 := hkcoeff_zero
      have hmk : m ≤ k := by
        by_contra hnot
        have hklt : k < m := Nat.lt_of_not_ge hnot
        exact hkcoeff (Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (p := p) hklt)
      have hkscale : c * ((k.descFactorial 2 : ℕ) : ℂ) = 1 :=
        scale_of_coeff_ne_zero hkcoeff
      have hdescC : ((k.descFactorial 2 : ℕ) : ℂ) = ((m.descFactorial 2 : ℕ) : ℂ) := by
        apply mul_left_cancel₀ hc0
        rw [hkscale, hmscale]
      have hdescNat : k.descFactorial 2 = m.descFactorial 2 := by
        exact_mod_cast hdescC
      have hkm : k = m :=
        putnam_1999_b2_descFactorial_two_injective_of_le hmk hp2 hdescNat
      exact hk hkm
    rw [hpkzero]
    have hk' : k ≠ p.natTrailingDegree := by simpa [m] using hk
    simp [hk']

private lemma putnam_1999_b2_root_eq_center_of_shifted_monomial
    (P : Polynomial ℂ) {a y b : ℂ} {m : ℕ}
    (hmono : Polynomial.taylor a P = Polynomial.C b * Polynomial.X ^ m)
    (hb : b ≠ 0) (hm : 0 < m) (hy : P.eval y = 0) :
    y = a := by
  have hshift : (Polynomial.taylor a P).eval (y - a) = 0 := by
    rw [Polynomial.taylor_eval]
    simpa [sub_add_cancel] using hy
  rw [hmono] at hshift
  simp [hb, hm.ne'] at hshift
  exact sub_eq_zero.mp hshift

private lemma putnam_1999_b2_exists_distinct_root_enumeration_of_roots_nodup
    (P : Polynomial ℂ) (hP0 : P ≠ 0) (hnodup : P.roots.Nodup) :
    ∃ f : Fin P.natDegree → ℂ,
      (∀ i j, i ≠ j → f i ≠ f j) ∧
      (∀ i, P.eval (f i) = 0) := by
  let S : Finset ℂ := P.roots.toFinset
  have hcardS : Fintype.card S = P.natDegree := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hnodup]
    exact IsAlgClosed.card_roots_eq_natDegree
  let e : S ≃ Fin P.natDegree := Fintype.equivFinOfCardEq hcardS
  refine ⟨fun i => ((e.symm i : S) : ℂ), ?_, ?_⟩
  · intro i j hij hval
    apply hij
    apply e.symm.injective
    apply Subtype.ext
    exact hval
  · intro i
    have hmemS : ((e.symm i : S) : ℂ) ∈ S := (e.symm i).property
    have hmemFin : ((e.symm i : S) : ℂ) ∈ P.roots.toFinset := by
      change ((e.symm i : S) : ℂ) ∈ P.roots.toFinset
      exact hmemS
    have hmemRoots : ((e.symm i : S) : ℂ) ∈ P.roots :=
      Multiset.mem_toFinset.mp hmemFin
    exact (Polynomial.mem_roots hP0).mp hmemRoots

/--
Let $P(x)$ be a polynomial of degree $n$ such that $P(x)=Q(x)P''(x)$, where $Q(x)$ is a quadratic polynomial and $P''(x)$ is the second derivative of $P(x)$.  Show that if $P(x)$ has at least two distinct roots then it must have $n$ distinct roots.
-/
theorem putnam_1999_b2
  (P Q : Polynomial ℂ)
  (hQ : Q.natDegree = 2)
  (hP : ∀ x : ℂ, P.eval x = (Q.eval x) * (Polynomial.derivative^[2] P).eval x) :
  (∃ x1 x2, x1 ≠ x2 ∧ P.eval x1 = 0 ∧ P.eval x2 = 0) →
  (∃ f : Fin (P.natDegree) → ℂ,
    (∀ i j, i ≠ j → f i ≠ f j) ∧
    (∀ i, P.eval (f i) = 0)) :=
by
  intro htwo
  by_cases hP0 : P = 0
  · subst P
    refine ⟨fun i => i.elim0, ?_, ?_⟩
    · intro i
      exact i.elim0
    · intro i
      exact i.elim0
  have hpoly : P = Q * (Polynomial.derivative^[2] P) := by
    apply Polynomial.funext
    intro x
    simpa [Polynomial.eval_mul] using hP x
  obtain ⟨x1, x2, hxne, hx1, hx2⟩ := htwo
  have hrootMultiplicity_le_one : ∀ a : ℂ, P.rootMultiplicity a ≤ 1 := by
    intro a
    by_contra hnot
    have hmult : 2 ≤ P.rootMultiplicity a := by omega
    let p := Polynomial.taylor a P
    let q := Polynomial.taylor a Q
    have hp0 : p ≠ 0 := by
      simpa [p] using (Polynomial.taylor_eq_zero a P).not.2 hP0
    have hp2 : 2 ≤ p.natTrailingDegree := by
      have hroot_eq : P.rootMultiplicity a = p.natTrailingDegree := by
        simpa [p, Polynomial.taylor_apply] using
          (Polynomial.rootMultiplicity_eq_natTrailingDegree (p := P) (t := a))
      simpa [hroot_eq] using hmult
    have hpeq : p = q * (Polynomial.derivative^[2] p) := by
      have ht := congrArg (Polynomial.taylor a) hpoly
      simpa [p, q, Polynomial.taylor_mul, putnam_1999_b2_iterate_derivative_two_taylor] using ht
    have hqdeg : q.natDegree = 2 := by
      simpa [q, Polynomial.natDegree_taylor] using hQ
    have hqtrail : q.natTrailingDegree = 2 := by
      simpa [q] using putnam_1999_b2_quad_trailing_two_of_multiple_root P Q hpoly hP0 hmult
    have hmono : p = Polynomial.C (p.coeff p.natTrailingDegree) * Polynomial.X ^ p.natTrailingDegree :=
      putnam_1999_b2_monomial_of_quadratic_trailing_equation p q hp0 hp2 hqdeg hqtrail hpeq
    have hb : p.coeff p.natTrailingDegree ≠ 0 :=
      (Polynomial.coeff_natTrailingDegree_ne_zero (p := p)).2 hp0
    have hmpos : 0 < p.natTrailingDegree := by omega
    have hx1eq : x1 = a := by
      exact putnam_1999_b2_root_eq_center_of_shifted_monomial P hmono hb hmpos hx1
    have hx2eq : x2 = a := by
      exact putnam_1999_b2_root_eq_center_of_shifted_monomial P hmono hb hmpos hx2
    exact hxne (hx1eq.trans hx2eq.symm)
  have hnodup : P.roots.Nodup := by
    classical
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    rw [Polynomial.count_roots]
    exact hrootMultiplicity_le_one a
  exact putnam_1999_b2_exists_distinct_root_enumeration_of_roots_nodup P hP0 hnodup
