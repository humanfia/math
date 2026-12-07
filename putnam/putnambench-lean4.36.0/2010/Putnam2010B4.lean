import Mathlib

open Filter Topology Set

noncomputable section

private def putnam_2010_b4_shift (r : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.taylor (1 : ℝ) r

private def putnam_2010_b4_delta (r : Polynomial ℝ) : Polynomial ℝ :=
  putnam_2010_b4_shift r - r

private def putnam_2010_b4_cas (a b : Polynomial ℝ) : Polynomial ℝ :=
  a * putnam_2010_b4_shift b - putnam_2010_b4_shift a * b

private lemma putnam_2010_b4_delta_coeff_pred
    (r : Polynomial ℝ) (hrpos : 0 < r.natDegree) :
    (putnam_2010_b4_delta r).coeff (r.natDegree - 1) =
      (r.natDegree : ℝ) * r.leadingCoeff := by
  unfold putnam_2010_b4_delta putnam_2010_b4_shift
  rw [Polynomial.coeff_sub, Polynomial.taylor_coeff]
  let H : Polynomial ℝ := (Polynomial.hasseDeriv (r.natDegree - 1)) r
  have hHdeg : H.degree ≤ (1 : WithBot ℕ) := by
    have hnat : H.natDegree ≤ 1 := by
      unfold H
      rw [Polynomial.natDegree_hasseDeriv]
      omega
    exact Polynomial.natDegree_le_iff_degree_le.mp hnat
  have hEval : Polynomial.eval (1 : ℝ) H = H.coeff 1 + H.coeff 0 := by
    have hHform := Polynomial.eq_X_add_C_of_degree_le_one hHdeg
    rw [hHform]
    simp
  have hH1 : H.coeff 1 = (r.natDegree : ℝ) * r.leadingCoeff := by
    unfold H
    rw [Polynomial.hasseDeriv_coeff]
    have hadd : 1 + (r.natDegree - 1) = r.natDegree := by omega
    rw [hadd, Polynomial.coeff_natDegree]
    have hchoose : r.natDegree.choose (r.natDegree - 1) = r.natDegree := by
      let k := r.natDegree - 1
      have hn : r.natDegree = k + 1 := by
        dsimp [k]
        omega
      calc
        r.natDegree.choose (r.natDegree - 1) = (k + 1).choose k := by
          rw [hn]
          simp
        _ = k + 1 := Nat.choose_succ_self_right k
        _ = r.natDegree := by rw [hn]
    rw [hchoose]
  have hH0 : H.coeff 0 = r.coeff (r.natDegree - 1) := by
    unfold H
    rw [Polynomial.hasseDeriv_coeff]
    have hadd : 0 + (r.natDegree - 1) = r.natDegree - 1 := by omega
    rw [hadd, Nat.choose_self]
    simp
  rw [hEval, hH1, hH0]
  ring

private lemma putnam_2010_b4_delta_natDegree
    (r : Polynomial ℝ) (hrpos : 0 < r.natDegree) :
    (putnam_2010_b4_delta r).natDegree = r.natDegree - 1 := by
  have hr : r ≠ 0 := by
    intro hz
    rw [hz] at hrpos
    simp at hrpos
  have hcoeff : (putnam_2010_b4_delta r).coeff (r.natDegree - 1) =
      (r.natDegree : ℝ) * r.leadingCoeff :=
    putnam_2010_b4_delta_coeff_pred r hrpos
  have hcoeff_ne : (putnam_2010_b4_delta r).coeff (r.natDegree - 1) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt hrpos))
      (Polynomial.leadingCoeff_ne_zero.mpr hr)
  have hdeltanz : putnam_2010_b4_delta r ≠ 0 := by
    intro hz
    exact hcoeff_ne (by simp [hz])
  have hshiftdeg : (putnam_2010_b4_shift r).degree = r.degree := by
    unfold putnam_2010_b4_shift
    exact Polynomial.degree_taylor r (1 : ℝ)
  have hshiftnz : putnam_2010_b4_shift r ≠ 0 := by
    unfold putnam_2010_b4_shift
    intro hzero
    exact hr ((Polynomial.taylor_eq_zero (1 : ℝ) r).mp hzero)
  have hshiftlc : (putnam_2010_b4_shift r).leadingCoeff = r.leadingCoeff := by
    unfold putnam_2010_b4_shift
    exact Polynomial.leadingCoeff_taylor (1 : ℝ) r
  have hdeglt : (putnam_2010_b4_delta r).degree < r.degree := by
    unfold putnam_2010_b4_delta
    simpa [hshiftdeg] using Polynomial.degree_sub_lt hshiftdeg hshiftnz hshiftlc
  have hnatlt : (putnam_2010_b4_delta r).natDegree < r.natDegree := by
    have hrdeg : r.degree = (r.natDegree : WithBot ℕ) :=
      Polynomial.degree_eq_natDegree hr
    rw [hrdeg] at hdeglt
    exact (Polynomial.natDegree_lt_iff_degree_lt hdeltanz).2 hdeglt
  have hnotlt : ¬ (putnam_2010_b4_delta r).natDegree < r.natDegree - 1 := by
    intro hlt
    exact hcoeff_ne (Polynomial.coeff_eq_zero_of_natDegree_lt hlt)
  omega

private lemma putnam_2010_b4_delta_leadingCoeff
    (r : Polynomial ℝ) (hrpos : 0 < r.natDegree) :
    (putnam_2010_b4_delta r).leadingCoeff =
      (r.natDegree : ℝ) * r.leadingCoeff := by
  rw [← Polynomial.coeff_natDegree]
  rw [putnam_2010_b4_delta_natDegree r hrpos]
  exact putnam_2010_b4_delta_coeff_pred r hrpos

private lemma putnam_2010_b4_cas_eq_delta (a b : Polynomial ℝ) :
    putnam_2010_b4_cas a b =
      a * putnam_2010_b4_delta b - putnam_2010_b4_delta a * b := by
  unfold putnam_2010_b4_cas putnam_2010_b4_delta
  ring

private lemma putnam_2010_b4_cas_swap (a b : Polynomial ℝ) :
    putnam_2010_b4_cas b a = -putnam_2010_b4_cas a b := by
  unfold putnam_2010_b4_cas
  ring

private lemma putnam_2010_b4_delta_eq_zero_of_natDegree_zero
    (r : Polynomial ℝ) (hr : r.natDegree = 0) :
    putnam_2010_b4_delta r = 0 := by
  have hrC : r = Polynomial.C (r.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hr
  unfold putnam_2010_b4_delta putnam_2010_b4_shift
  rw [hrC, Polynomial.taylor_C]
  ring

private lemma putnam_2010_b4_cas_coeff_ne_of_natDegree_lt
    (a b : Polynomial ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hlt : a.natDegree < b.natDegree) (hbgt : 1 < b.natDegree) :
    (putnam_2010_b4_cas a b).coeff (a.natDegree + b.natDegree - 1) ≠ 0 := by
  let k := a.natDegree + b.natDegree - 1
  have hbpos : 0 < b.natDegree := by omega
  have hAcoeff : (a * putnam_2010_b4_delta b).coeff k =
      a.leadingCoeff * ((b.natDegree : ℝ) * b.leadingCoeff) := by
    have hdegB := putnam_2010_b4_delta_natDegree b hbpos
    have hk : a.natDegree + (putnam_2010_b4_delta b).natDegree = k := by
      dsimp [k]
      rw [hdegB]
      omega
    rw [← hk]
    rw [Polynomial.coeff_mul_degree_add_degree]
    rw [putnam_2010_b4_delta_leadingCoeff b hbpos]
  by_cases hapos : 0 < a.natDegree
  · have hBcoeff : (putnam_2010_b4_delta a * b).coeff k =
        ((a.natDegree : ℝ) * a.leadingCoeff) * b.leadingCoeff := by
      have hdegA := putnam_2010_b4_delta_natDegree a hapos
      have hk : (putnam_2010_b4_delta a).natDegree + b.natDegree = k := by
        dsimp [k]
        rw [hdegA]
        omega
      rw [← hk]
      rw [Polynomial.coeff_mul_degree_add_degree]
      rw [putnam_2010_b4_delta_leadingCoeff a hapos]
    have hcoeff : (putnam_2010_b4_cas a b).coeff k =
        a.leadingCoeff * ((b.natDegree : ℝ) * b.leadingCoeff) -
          ((a.natDegree : ℝ) * a.leadingCoeff) * b.leadingCoeff := by
      rw [putnam_2010_b4_cas_eq_delta, Polynomial.coeff_sub, hAcoeff, hBcoeff]
    rw [hcoeff]
    have hdiff : ((b.natDegree : ℝ) - (a.natDegree : ℝ)) ≠ 0 := by
      have hneq : (b.natDegree : ℝ) ≠ (a.natDegree : ℝ) := by
        exact_mod_cast (ne_of_gt hlt)
      exact sub_ne_zero.mpr hneq
    have hlca : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha
    have hlcb : b.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hb
    intro hz
    apply mul_ne_zero (mul_ne_zero hdiff hlca) hlcb
    have hfactor : ((b.natDegree : ℝ) - (a.natDegree : ℝ)) *
          a.leadingCoeff * b.leadingCoeff =
        a.leadingCoeff * ((b.natDegree : ℝ) * b.leadingCoeff) -
          ((a.natDegree : ℝ) * a.leadingCoeff) * b.leadingCoeff := by
      ring
    rwa [hfactor]
  · have haNat : a.natDegree = 0 := by omega
    have hBzero : putnam_2010_b4_delta a * b = 0 := by
      rw [putnam_2010_b4_delta_eq_zero_of_natDegree_zero a haNat]
      simp
    have hcoeff : (putnam_2010_b4_cas a b).coeff k =
        a.leadingCoeff * ((b.natDegree : ℝ) * b.leadingCoeff) := by
      rw [putnam_2010_b4_cas_eq_delta, Polynomial.coeff_sub, hAcoeff, hBzero]
      simp
    rw [hcoeff]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha)
      (mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt hbpos))
        (Polynomial.leadingCoeff_ne_zero.mpr hb))

private lemma putnam_2010_b4_cas_ne_const_of_natDegree_lt
    (a b : Polynomial ℝ) (c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hlt : a.natDegree < b.natDegree) (hbgt : 1 < b.natDegree) :
    putnam_2010_b4_cas a b ≠ Polynomial.C c := by
  intro hcas
  let k := a.natDegree + b.natDegree - 1
  have hne : (putnam_2010_b4_cas a b).coeff k ≠ 0 :=
    putnam_2010_b4_cas_coeff_ne_of_natDegree_lt a b ha hb hlt hbgt
  have hkpos : 0 < k := by
    dsimp [k]
    omega
  have hzero : (putnam_2010_b4_cas a b).coeff k = 0 := by
    rw [hcas, Polynomial.coeff_C]
    simp [Nat.ne_of_gt hkpos]
  exact hne hzero

private lemma putnam_2010_b4_cas_ne_const_of_natDegree_eq
    (p q : Polynomial ℝ) (c : ℝ) (hp : p ≠ 0) (hq : q ≠ 0)
    (heq : p.natDegree = q.natDegree) (hgt : 1 < q.natDegree) (hc : c ≠ 0) :
    putnam_2010_b4_cas p q ≠ Polynomial.C c := by
  intro hcas
  let α : ℝ := p.leadingCoeff / q.leadingCoeff
  let r : Polynomial ℝ := p - Polynomial.C α * q
  have hqlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
  have hplc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hα : α ≠ 0 := by
    dsimp [α]
    exact div_ne_zero hplc hqlc
  have hCα : (Polynomial.C α : Polynomial ℝ) ≠ 0 := by
    intro hzero
    exact hα (Polynomial.C_eq_zero.mp hzero)
  have hterm : (Polynomial.C α : Polynomial ℝ) * q ≠ 0 := mul_ne_zero hCα hq
  have htermNat : ((Polynomial.C α : Polynomial ℝ) * q).natDegree = q.natDegree := by
    rw [Polynomial.natDegree_mul hCα hq, Polynomial.natDegree_C]
    simp
  have hdeg : p.degree = ((Polynomial.C α : Polynomial ℝ) * q).degree := by
    calc
      p.degree = (p.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hp
      _ = (q.natDegree : WithBot ℕ) := by rw [heq]
      _ = (((Polynomial.C α : Polynomial ℝ) * q).natDegree : WithBot ℕ) := by
        rw [htermNat]
      _ = ((Polynomial.C α : Polynomial ℝ) * q).degree := by
        rw [Polynomial.degree_eq_natDegree hterm]
  have hlc : p.leadingCoeff = ((Polynomial.C α : Polynomial ℝ) * q).leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    dsimp [α]
    field_simp [hqlc]
  have hrdeglt : r.degree < q.degree := by
    have hsub := Polynomial.degree_sub_lt hdeg hp hlc
    dsimp [r]
    have hqdeg : ((Polynomial.C α : Polynomial ℝ) * q).degree = q.degree := by
      rw [Polynomial.degree_eq_natDegree hterm, Polynomial.degree_eq_natDegree hq]
      exact congrArg (fun n : ℕ => (n : WithBot ℕ)) htermNat
    rw [hdeg, hqdeg] at hsub
    exact hsub
  have hrcas : putnam_2010_b4_cas r q = Polynomial.C c := by
    dsimp [r]
    rw [show putnam_2010_b4_cas (p - Polynomial.C α * q) q =
        putnam_2010_b4_cas p q by
      unfold putnam_2010_b4_cas putnam_2010_b4_shift
      simp [Polynomial.taylor_mul, Polynomial.taylor_C]
      ring]
    exact hcas
  have hr : r ≠ 0 := by
    intro hz
    have hCzero : Polynomial.C c = (0 : Polynomial ℝ) := by
      rw [← hrcas, hz]
      unfold putnam_2010_b4_cas putnam_2010_b4_shift
      simp
    exact hc (Polynomial.C_eq_zero.mp hCzero)
  have hrlt : r.natDegree < q.natDegree := by
    have hrdeg : r.degree = (r.natDegree : WithBot ℕ) :=
      Polynomial.degree_eq_natDegree hr
    have hqdeg : q.degree = (q.natDegree : WithBot ℕ) :=
      Polynomial.degree_eq_natDegree hq
    rw [hrdeg, hqdeg] at hrdeglt
    exact WithBot.coe_lt_coe.mp hrdeglt
  exact putnam_2010_b4_cas_ne_const_of_natDegree_lt r q c hr hq hrlt hgt hrcas

-- {(p, q) : Polynomial ℝ × Polynomial ℝ | p.degree ≤ 1 ∧ q.degree ≤ 1 ∧ p.coeff 0 * q.coeff 1 - p.coeff 1 * q.coeff 0 = 1}
/--
Find all pairs of polynomials $p(x)$ and $q(x)$ with real coefficients for which $p(x)q(x+1)-p(x+1)q(x)=1$.
-/
theorem putnam_2010_b4
(p q : Polynomial ℝ)
: (∀ x : ℝ, p.eval x * q.eval (x + 1) - p.eval (x + 1) * q.eval x = 1) ↔ (p, q) ∈ (({(p, q) : Polynomial ℝ × Polynomial ℝ | p.degree ≤ 1 ∧ q.degree ≤ 1 ∧ p.coeff 0 * q.coeff 1 - p.coeff 1 * q.coeff 0 = 1}) : Set (Polynomial ℝ × Polynomial ℝ) ) := by
  constructor
  · intro h
    have hpoly : putnam_2010_b4_cas p q = Polynomial.C (1 : ℝ) := by
      unfold putnam_2010_b4_cas putnam_2010_b4_shift
      apply Polynomial.funext
      intro x
      simp [Polynomial.taylor_eval, h x]
    have hp0 : p ≠ 0 := by
      intro hpz
      have h0 := h 0
      rw [hpz] at h0
      norm_num at h0
    have hq0 : q ≠ 0 := by
      intro hqz
      have h0 := h 0
      rw [hqz] at h0
      norm_num at h0
    have hqNat : q.natDegree ≤ 1 := by
      by_contra hnot
      have hqgt : 1 < q.natDegree := by omega
      rcases lt_trichotomy p.natDegree q.natDegree with hpq | hpq | hpq
      · exact (putnam_2010_b4_cas_ne_const_of_natDegree_lt
          p q (1 : ℝ) hp0 hq0 hpq hqgt) hpoly
      · exact (putnam_2010_b4_cas_ne_const_of_natDegree_eq
          p q (1 : ℝ) hp0 hq0 hpq hqgt (by norm_num)) hpoly
      · have hpgt : 1 < p.natDegree := by omega
        have hswap : putnam_2010_b4_cas q p = Polynomial.C (-1 : ℝ) := by
          rw [putnam_2010_b4_cas_swap, hpoly]
          simp
        exact (putnam_2010_b4_cas_ne_const_of_natDegree_lt
          q p (-1 : ℝ) hq0 hp0 hpq hpgt) hswap
    have hpNat : p.natDegree ≤ 1 := by
      by_contra hnot
      have hpgt : 1 < p.natDegree := by omega
      have hq_lt_p : q.natDegree < p.natDegree := by omega
      have hswap : putnam_2010_b4_cas q p = Polynomial.C (-1 : ℝ) := by
        rw [putnam_2010_b4_cas_swap, hpoly]
        simp
      exact (putnam_2010_b4_cas_ne_const_of_natDegree_lt
        q p (-1 : ℝ) hq0 hp0 hq_lt_p hpgt) hswap
    have hpdeg : p.degree ≤ (1 : WithBot ℕ) :=
      Polynomial.natDegree_le_iff_degree_le.mp hpNat
    have hqdeg : q.degree ≤ (1 : WithBot ℕ) :=
      Polynomial.natDegree_le_iff_degree_le.mp hqNat
    have hdet : p.coeff 0 * q.coeff 1 - p.coeff 1 * q.coeff 0 = 1 := by
      have hpform := Polynomial.eq_X_add_C_of_degree_le_one hpdeg
      have hqform := Polynomial.eq_X_add_C_of_degree_le_one hqdeg
      have h0 := h 0
      rw [hpform, hqform] at h0
      norm_num at h0
      ring_nf at h0
      simpa [mul_comm, mul_left_comm, mul_assoc] using h0
    exact ⟨hpdeg, hqdeg, hdet⟩
  · rintro ⟨hpdeg, hqdeg, hdet⟩ x
    have hpform := Polynomial.eq_X_add_C_of_degree_le_one hpdeg
    have hqform := Polynomial.eq_X_add_C_of_degree_le_one hqdeg
    rw [hpform, hqform]
    norm_num
    ring_nf at hdet ⊢
    exact hdet

end
