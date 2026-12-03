import Mathlib

open Filter Topology Set
open Polynomial

abbrev putnam_2010_b4_solution : Set (Polynomial ℝ × Polynomial ℝ) :=
  {pair : Polynomial ℝ × Polynomial ℝ |
    pair.1.degree ≤ 1 ∧ pair.2.degree ≤ 1 ∧
      pair.1.coeff 0 * pair.2.coeff 1 - pair.1.coeff 1 * pair.2.coeff 0 = 1}
-- {(p, q) : Polynomial ℝ × Polynomial ℝ | p.degree ≤ 1 ∧ q.degree ≤ 1 ∧ p.coeff 0 * q.coeff 1 - p.coeff 1 * q.coeff 0 = 1}

private noncomputable abbrev putnam_2010_b4_shift (r : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.taylor (1 : ℝ) r

private lemma putnam_2010_b4_coeff_shift_sub_self_pred
    (r : Polynomial ℝ) (hpos : 0 < r.natDegree) :
    ((putnam_2010_b4_shift r - r).coeff (r.natDegree - 1)) =
      (r.natDegree : ℝ) * r.leadingCoeff := by
  rw [Polynomial.coeff_sub, Polynomial.taylor_coeff]
  have hsub : r.natDegree - (r.natDegree - 1) = 1 := by omega
  have hdeg_le : ((Polynomial.hasseDeriv (r.natDegree - 1)) r).natDegree ≤ 1 := by
    simpa [putnam_2010_b4_shift, hsub] using
      (Polynomial.natDegree_hasseDeriv_le r (r.natDegree - 1))
  have hdeg_lt : ((Polynomial.hasseDeriv (r.natDegree - 1)) r).natDegree < 2 := by
    omega
  rw [Polynomial.eval_eq_sum_range' hdeg_lt]
  have hchoose_top : r.natDegree.choose (r.natDegree - 1) = r.natDegree := by
    have hle : r.natDegree - 1 ≤ r.natDegree := Nat.sub_le _ _
    rw [← Nat.choose_symm hle, hsub, Nat.choose_one_right]
  have h0 :
      ((Polynomial.hasseDeriv (r.natDegree - 1)) r).coeff 0 =
        r.coeff (r.natDegree - 1) := by
    rw [Polynomial.hasseDeriv_coeff]
    norm_num
  have h1 :
      ((Polynomial.hasseDeriv (r.natDegree - 1)) r).coeff 1 =
        (r.natDegree : ℝ) * r.leadingCoeff := by
    rw [Polynomial.hasseDeriv_coeff]
    have hone : 1 + (r.natDegree - 1) = r.natDegree := by omega
    rw [hone, hchoose_top]
    rfl
  norm_num [Finset.sum_range_succ, h0, h1]

private lemma putnam_2010_b4_natDegree_shift_sub_self_le (r : Polynomial ℝ) :
    (putnam_2010_b4_shift r - r).natDegree ≤ r.natDegree - 1 := by
  by_cases hpos : 0 < r.natDegree
  · have hr : r ≠ 0 := by
      intro hr
      rw [hr, Polynomial.natDegree_zero] at hpos
      omega
    by_cases hδ : putnam_2010_b4_shift r - r = 0
    · rw [hδ, Polynomial.natDegree_zero]
      omega
    · have hdeg_lt : (putnam_2010_b4_shift r - r).degree < r.degree := by
        have hlt :
            (putnam_2010_b4_shift r - r).degree <
              (putnam_2010_b4_shift r).degree := by
          refine Polynomial.degree_sub_lt (p := putnam_2010_b4_shift r) (q := r) ?_ ?_ ?_
          · rw [putnam_2010_b4_shift, Polynomial.degree_taylor]
          · intro hsh
            exact hr ((Polynomial.taylor_eq_zero (1 : ℝ) r).mp
              (by simpa [putnam_2010_b4_shift] using hsh))
          · rw [putnam_2010_b4_shift, Polynomial.leadingCoeff_taylor]
        simpa [putnam_2010_b4_shift, Polynomial.degree_taylor] using hlt
      have hnat_lt : (putnam_2010_b4_shift r - r).natDegree < r.natDegree := by
        rw [Polynomial.natDegree_lt_iff_degree_lt hδ]
        simpa [Polynomial.degree_eq_natDegree hr] using hdeg_lt
      omega
  · have h0 : r.natDegree = 0 := Nat.eq_zero_of_not_pos hpos
    have hrC : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hrC]
    simp [putnam_2010_b4_shift]

private lemma putnam_2010_b4_coeff_mul_shift_sub (p q : Polynomial ℝ) :
    (p * (putnam_2010_b4_shift q - q)).coeff (p.natDegree + q.natDegree - 1) =
      p.leadingCoeff * ((q.natDegree : ℝ) * q.leadingCoeff) := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hqpos : 0 < q.natDegree
  · have hδ_le :
        (putnam_2010_b4_shift q - q).natDegree ≤ q.natDegree - 1 :=
      putnam_2010_b4_natDegree_shift_sub_self_le q
    have hδ_coeff :
        (putnam_2010_b4_shift q - q).coeff (q.natDegree - 1) =
          (q.natDegree : ℝ) * q.leadingCoeff :=
      putnam_2010_b4_coeff_shift_sub_self_pred q hqpos
    have hq_ne : q ≠ 0 := by
      intro hq
      rw [hq, Polynomial.natDegree_zero] at hqpos
      omega
    have hq_lc_ne : q.leadingCoeff ≠ 0 := by
      intro h
      exact hq_ne (Polynomial.leadingCoeff_eq_zero.mp h)
    have hδ_coeff_ne :
        (putnam_2010_b4_shift q - q).coeff (q.natDegree - 1) ≠ 0 := by
      rw [hδ_coeff]
      exact mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt hqpos)) hq_lc_ne
    have hδ_ne : putnam_2010_b4_shift q - q ≠ 0 := by
      intro hδ
      exact hδ_coeff_ne (by rw [hδ, Polynomial.coeff_zero])
    have hδ_nat :
        (putnam_2010_b4_shift q - q).natDegree = q.natDegree - 1 :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hδ_le hδ_coeff_ne
    have hδ_lc :
        (putnam_2010_b4_shift q - q).leadingCoeff =
          (q.natDegree : ℝ) * q.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hδ_nat, hδ_coeff]
    have hk : p.natDegree + q.natDegree - 1 = p.natDegree + (q.natDegree - 1) := by
      omega
    rw [hk, ← hδ_nat, ← Polynomial.natDegree_mul hp hδ_ne, Polynomial.coeff_natDegree,
      Polynomial.leadingCoeff_mul, hδ_lc]
  · have hq0 : q.natDegree = 0 := Nat.eq_zero_of_not_pos hqpos
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq0
    rw [hqC]
    simp [putnam_2010_b4_shift]

private lemma putnam_2010_b4_coeff_shift_sub_mul (p q : Polynomial ℝ) :
    ((putnam_2010_b4_shift p - p) * q).coeff (p.natDegree + q.natDegree - 1) =
      ((p.natDegree : ℝ) * p.leadingCoeff) * q.leadingCoeff := by
  have h := putnam_2010_b4_coeff_mul_shift_sub q p
  simpa [mul_comm, mul_left_comm, mul_assoc, add_comm] using h

private lemma putnam_2010_b4_coeff_cas_top (p q : Polynomial ℝ) :
    (p * putnam_2010_b4_shift q - putnam_2010_b4_shift p * q).coeff
        (p.natDegree + q.natDegree - 1) =
      ((q.natDegree : ℝ) - (p.natDegree : ℝ)) * p.leadingCoeff * q.leadingCoeff := by
  have hpoly :
      p * putnam_2010_b4_shift q - putnam_2010_b4_shift p * q =
        p * (putnam_2010_b4_shift q - q) -
          (putnam_2010_b4_shift p - p) * q := by
    ring
  rw [hpoly, Polynomial.coeff_sub, putnam_2010_b4_coeff_mul_shift_sub,
    putnam_2010_b4_coeff_shift_sub_mul]
  ring

private lemma putnam_2010_b4_nonzero_of_cas_eq_one
    {p q : Polynomial ℝ}
    (hcas : p * putnam_2010_b4_shift q - putnam_2010_b4_shift p * q = 1) :
    p ≠ 0 ∧ q ≠ 0 := by
  constructor
  · intro hp0
    have hzero : (0 : Polynomial ℝ) = 1 := by
      rw [hp0] at hcas
      simp [putnam_2010_b4_shift] at hcas
    have hcoeff := congrArg (fun r : Polynomial ℝ => r.coeff 0) hzero
    norm_num at hcoeff
  · intro hq0
    have hzero : (0 : Polynomial ℝ) = 1 := by
      rw [hq0] at hcas
      simp [putnam_2010_b4_shift] at hcas
    have hcoeff := congrArg (fun r : Polynomial ℝ => r.coeff 0) hzero
    norm_num at hcoeff

private lemma putnam_2010_b4_natDegree_le_one_of_cas_eq_one_unequal
    (p q : Polynomial ℝ)
    (hcas : p * putnam_2010_b4_shift q - putnam_2010_b4_shift p * q = 1)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (hne : p.natDegree ≠ q.natDegree) :
    p.natDegree ≤ 1 ∧ q.natDegree ≤ 1 := by
  have hp_lc_ne : p.leadingCoeff ≠ 0 := by
    intro h
    exact hp (Polynomial.leadingCoeff_eq_zero.mp h)
  have hq_lc_ne : q.leadingCoeff ≠ 0 := by
    intro h
    exact hq (Polynomial.leadingCoeff_eq_zero.mp h)
  have hdiff_ne : ((q.natDegree : ℝ) - (p.natDegree : ℝ)) ≠ 0 := by
    intro h
    apply hne
    exact_mod_cast (sub_eq_zero.mp h).symm
  have htop_ne :
      ((q.natDegree : ℝ) - (p.natDegree : ℝ)) * p.leadingCoeff * q.leadingCoeff ≠ 0 :=
    mul_ne_zero (mul_ne_zero hdiff_ne hp_lc_ne) hq_lc_ne
  let k := p.natDegree + q.natDegree - 1
  have hk_not_pos : ¬ 0 < k := by
    intro hkpos
    have hcoeff0 :
        ((q.natDegree : ℝ) - (p.natDegree : ℝ)) *
            p.leadingCoeff * q.leadingCoeff = 0 := by
      have hcoeff := congrArg (fun r : Polynomial ℝ => r.coeff k) hcas
      have hcoeff' :
          (p * putnam_2010_b4_shift q - putnam_2010_b4_shift p * q).coeff k = 0 := by
        simpa [Polynomial.coeff_one, Nat.ne_of_gt hkpos] using hcoeff
      change
        (p * putnam_2010_b4_shift q - putnam_2010_b4_shift p * q).coeff
          (p.natDegree + q.natDegree - 1) = 0 at hcoeff'
      rw [putnam_2010_b4_coeff_cas_top] at hcoeff'
      exact hcoeff'
    exact htop_ne hcoeff0
  have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk_not_pos
  constructor <;> omega

private lemma putnam_2010_b4_natDegree_le_one_of_cas_eq_one
    (p q : Polynomial ℝ)
    (hcas : p * putnam_2010_b4_shift q - putnam_2010_b4_shift p * q = 1) :
    p.natDegree ≤ 1 ∧ q.natDegree ≤ 1 := by
  have hp : p ≠ 0 := (putnam_2010_b4_nonzero_of_cas_eq_one hcas).1
  have hq : q ≠ 0 := (putnam_2010_b4_nonzero_of_cas_eq_one hcas).2
  by_cases hne : p.natDegree ≠ q.natDegree
  · exact putnam_2010_b4_natDegree_le_one_of_cas_eq_one_unequal p q hcas hp hq hne
  · have heq : p.natDegree = q.natDegree := not_not.mp hne
    by_cases hdle : p.natDegree ≤ 1
    · exact ⟨hdle, by omega⟩
    · let c : ℝ := p.leadingCoeff / q.leadingCoeff
      let r : Polynomial ℝ := p - Polynomial.C c * q
      have hq_lc_ne : q.leadingCoeff ≠ 0 := by
        intro h
        exact hq (Polynomial.leadingCoeff_eq_zero.mp h)
      have hp_lc_ne : p.leadingCoeff ≠ 0 := by
        intro h
        exact hp (Polynomial.leadingCoeff_eq_zero.mp h)
      have hc_ne : c ≠ 0 := div_ne_zero hp_lc_ne hq_lc_ne
      have hsh_r :
          putnam_2010_b4_shift r =
            putnam_2010_b4_shift p - Polynomial.C c * putnam_2010_b4_shift q := by
        simp [r, putnam_2010_b4_shift, Polynomial.taylor_mul]
      have hcas_r :
          r * putnam_2010_b4_shift q - putnam_2010_b4_shift r * q = 1 := by
        rw [hsh_r]
        change
          (p - Polynomial.C c * q) * putnam_2010_b4_shift q -
              (putnam_2010_b4_shift p - Polynomial.C c * putnam_2010_b4_shift q) * q = 1
        rw [← hcas]
        ring
      have hr_ne : r ≠ 0 := (putnam_2010_b4_nonzero_of_cas_eq_one hcas_r).1
      have hdeg_Ccq : (Polynomial.C c * q).degree = q.degree :=
        Polynomial.degree_C_mul hc_ne
      have hdeg_eq : p.degree = (Polynomial.C c * q).degree := by
        rw [hdeg_Ccq]
        rw [Polynomial.degree_eq_natDegree hp, Polynomial.degree_eq_natDegree hq, heq]
      have hlc_eq : p.leadingCoeff = (Polynomial.C c * q).leadingCoeff := by
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        change p.leadingCoeff = (p.leadingCoeff / q.leadingCoeff) * q.leadingCoeff
        field_simp [hq_lc_ne]
      have hr_deg_lt : r.degree < p.degree := by
        simpa [r] using
          Polynomial.degree_sub_lt (p := p) (q := Polynomial.C c * q) hdeg_eq hp hlc_eq
      have hr_nat_lt : r.natDegree < p.natDegree := by
        rw [Polynomial.natDegree_lt_iff_degree_lt hr_ne]
        simpa [Polynomial.degree_eq_natDegree hp] using hr_deg_lt
      have hrq_ne : r.natDegree ≠ q.natDegree := by omega
      have hsmall :=
        putnam_2010_b4_natDegree_le_one_of_cas_eq_one_unequal r q hcas_r hr_ne hq hrq_ne
      have hq_le : q.natDegree ≤ 1 := hsmall.2
      have hr_le : r.natDegree ≤ 1 := hsmall.1
      have hp_eq : p = r + Polynomial.C c * q := by
        simp [r]
      have hp_le : p.natDegree ≤ 1 := by
        rw [hp_eq]
        exact (Polynomial.natDegree_add_le r (Polynomial.C c * q)).trans
          (max_le hr_le ((Polynomial.natDegree_C_mul_le c q).trans hq_le))
      exact ⟨hp_le, hq_le⟩

/--
Find all pairs of polynomials $p(x)$ and $q(x)$ with real coefficients for which $p(x)q(x+1)-p(x+1)q(x)=1$.
-/
theorem putnam_2010_b4
(p q : Polynomial ℝ)
: (∀ x : ℝ, p.eval x * q.eval (x + 1) - p.eval (x + 1) * q.eval x = 1) ↔ (p, q) ∈ putnam_2010_b4_solution :=
by
  constructor
  · intro h
    have hcas : p * putnam_2010_b4_shift q - putnam_2010_b4_shift p * q = 1 := by
      refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
      refine Set.infinite_univ.mono ?_
      intro x _
      simp [putnam_2010_b4_shift, Polynomial.taylor_eval, h x]
    have hdeg := putnam_2010_b4_natDegree_le_one_of_cas_eq_one p q hcas
    have hpdeg : p.degree ≤ 1 := Polynomial.degree_le_of_natDegree_le hdeg.1
    have hqdeg : q.degree ≤ 1 := Polynomial.degree_le_of_natDegree_le hdeg.2
    have hdet : p.coeff 0 * q.coeff 1 - p.coeff 1 * q.coeff 0 = 1 := by
      have hp_eq := Polynomial.eq_X_add_C_of_degree_le_one (p := p) hpdeg
      have hq_eq := Polynomial.eq_X_add_C_of_degree_le_one (p := q) hqdeg
      have h0 := h 0
      rw [hp_eq, hq_eq] at h0
      norm_num at h0
      ring_nf at h0
      nlinarith [h0]
    exact ⟨hpdeg, hqdeg, hdet⟩
  · intro hmem x
    rcases hmem with ⟨hpdeg, hqdeg, hdet⟩
    have hp_eq := Polynomial.eq_X_add_C_of_degree_le_one (p := p) hpdeg
    have hq_eq := Polynomial.eq_X_add_C_of_degree_le_one (p := q) hqdeg
    rw [hp_eq, hq_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring_nf
    nlinarith [hdet]
