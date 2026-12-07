import Submission.FiniteAsymptoticAlgebra

set_option warningAsError false

noncomputable section

open Asymptotics Complex Filter
open scoped BigOperators Topology

namespace Degree41TaylorKernel

open FiniteAsymptoticAlgebra

theorem complexPrefixPolynomial_eval_zero :
    Polynomial.eval 0 complexPrefixPolynomial = 1 := by
  rw [← complexOddPrefix_71_eq, complexOddPrefix_eval]
  simp [oddPartial]

theorem tendsto_pow_zero (n : Nat) (hn : 0 < n) :
    Tendsto (fun t : ℂ ↦ t ^ n) (𝓝 0) (𝓝 0) := by
  have hbase : Tendsto (fun t : ℂ ↦ t) (𝓝 0) (𝓝 0) := tendsto_id
  simpa only [zero_pow hn.ne'] using hbase.pow n

theorem oddProduct_tendsto_one :
    Tendsto Degree41Analytic.oddProduct (𝓝 0) (𝓝 1) := by
  have herr : Tendsto
      (fun t : ℂ ↦ Degree41Analytic.oddProduct t -
        Polynomial.eval t complexPrefixPolynomial)
      (𝓝 0) (𝓝 0) :=
    oddProduct_sub_complexPrefix_isBigO.trans_tendsto
      (tendsto_pow_zero 141 (by omega))
  have hp : Tendsto (fun t : ℂ ↦ Polynomial.eval t complexPrefixPolynomial)
      (𝓝 0) (𝓝 1) := by
    rw [← complexPrefixPolynomial_eval_zero]
    exact complexPrefixPolynomial.continuousAt
  have hs : Tendsto
      (fun t : ℂ ↦ (Degree41Analytic.oddProduct t -
        Polynomial.eval t complexPrefixPolynomial) +
          Polynomial.eval t complexPrefixPolynomial)
      (𝓝 0) (𝓝 1) := by simpa using herr.add hp
  exact hs.congr' (Filter.Eventually.of_forall fun t ↦ sub_add_cancel _ _)

theorem oddProduct_isBigO_one :
    Degree41Analytic.oddProduct =O[𝓝 0] (fun _t : ℂ ↦ (1 : ℂ)) :=
  oddProduct_tendsto_one.isBigO_one ℂ

theorem complexPrefix_eval_isBigO_one :
    (fun t : ℂ ↦ Polynomial.eval t complexPrefixPolynomial) =O[𝓝 0]
      (fun _t : ℂ ↦ (1 : ℂ)) :=
  polynomial_eval_isBigO_one complexPrefixPolynomial

theorem oddProduct_sub_one_isBigO :
    (fun t : ℂ ↦ Degree41Analytic.oddProduct t - 1) =O[𝓝 0]
      (fun t : ℂ ↦ t) := by
  have hpcoeff :
      (complexPrefixPolynomial - 1).coeff 0 = 0 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_one_zero,
      Polynomial.coeff_zero_eq_eval_zero, complexPrefixPolynomial_eval_zero]
    simp
  have hpdvd : Polynomial.X ∣ complexPrefixPolynomial - 1 :=
    Polynomial.X_dvd_iff.mpr hpcoeff
  have hpO :
      (fun t : ℂ ↦ Polynomial.eval t (complexPrefixPolynomial - 1)) =O[𝓝 0]
        (fun t : ℂ ↦ t) := by
    have hpdvd' : Polynomial.X ^ 1 ∣ complexPrefixPolynomial - 1 := by
      simpa only [pow_one] using hpdvd
    simpa only [pow_one] using polynomial_eval_isBigO_pow hpdvd'
  have herrO :
      (fun t : ℂ ↦ Degree41Analytic.oddProduct t -
        Polynomial.eval t complexPrefixPolynomial) =O[𝓝 0]
          (fun t : ℂ ↦ t) := by
    simpa only [pow_one] using oddProduct_sub_complexPrefix_isBigO.trans
      (pow_isBigO_pow (m := 1) (n := 141) (by omega))
  have hsum := herrO.add hpO
  exact hsum.congr_left fun t ↦ by
    simp [Polynomial.eval_sub]

def fullTranslatedRootValue (nu : Fin 41) (t : ℂ) : ℂ :=
  zeta41 ^ (40 * (nu : Nat)) *
    Degree41Analytic.oddProduct (zeta41 ^ (24 * (nu : Nat)) * t)

def prefixTranslatedRootValue (nu : Fin 41) (t : ℂ) : ℂ :=
  Polynomial.eval t (translatedRootPolynomial nu)

theorem prefixTranslatedRootValue_eq (nu : Fin 41) (t : ℂ) :
    prefixTranslatedRootValue nu t =
      zeta41 ^ (40 * (nu : Nat)) *
        Polynomial.eval (zeta41 ^ (24 * (nu : Nat)) * t)
          complexPrefixPolynomial := by
  simp [prefixTranslatedRootValue, translatedRootPolynomial,
    translatedPowerPolynomial, Polynomial.eval_comp]

theorem zeta41_norm : ‖zeta41‖ = 1 := by
  simp [zeta41, Complex.norm_exp]

theorem zeta_mul_t_tendsto_zero (e : Nat) :
    Tendsto (fun t : ℂ ↦ zeta41 ^ e * t) (𝓝 0) (𝓝 0) := by
  have hc : Tendsto (fun _t : ℂ ↦ zeta41 ^ e) (𝓝 0) (𝓝 (zeta41 ^ e)) :=
    tendsto_const_nhds
  have ht : Tendsto (fun t : ℂ ↦ t) (𝓝 0) (𝓝 0) := tendsto_id
  simpa using hc.mul ht

theorem zeta_mul_pow_isBigO (e n : Nat) :
    (fun t : ℂ ↦ (zeta41 ^ e * t) ^ n) =O[𝓝 0]
      (fun t : ℂ ↦ t ^ n) := by
  have h := isBigO_const_mul_self (zeta41 ^ (e * n))
    (fun t : ℂ ↦ t ^ n) (𝓝 0)
  exact h.congr_left fun t ↦ by
    rw [mul_pow, ← pow_mul]

theorem fullTranslatedRoot_sub_prefix_isBigO (nu : Fin 41) :
    (fun t : ℂ ↦ fullTranslatedRootValue nu t -
      prefixTranslatedRootValue nu t) =O[𝓝 0]
        (fun t : ℂ ↦ t ^ 141) := by
  let phase : ℂ := zeta41 ^ (40 * (nu : Nat))
  let twist : ℂ := zeta41 ^ (24 * (nu : Nat))
  have hcomp := oddProduct_sub_complexPrefix_isBigO.comp_tendsto
    (zeta_mul_t_tendsto_zero (24 * (nu : Nat)))
  have htwist := zeta_mul_pow_isBigO (24 * (nu : Nat)) 141
  have hmain := (hcomp.trans htwist).const_mul_left phase
  exact hmain.congr_left fun t ↦ by
    rw [fullTranslatedRootValue, prefixTranslatedRootValue_eq]
    dsimp [phase, twist]
    ring

theorem prefixTranslatedRoot_isBigO_one (nu : Fin 41) :
    prefixTranslatedRootValue nu =O[𝓝 0]
      (fun _t : ℂ ↦ (1 : ℂ)) :=
  polynomial_eval_isBigO_one (translatedRootPolynomial nu)

theorem fullTranslatedRoot_isBigO_one (nu : Fin 41) :
    fullTranslatedRootValue nu =O[𝓝 0]
      (fun _t : ℂ ↦ (1 : ℂ)) := by
  have hpow : (fun t : ℂ ↦ t ^ 141) =O[𝓝 0]
      (fun _t : ℂ ↦ (1 : ℂ)) :=
    (tendsto_pow_zero 141 (by omega)).isBigO_one ℂ
  have hdiff := (fullTranslatedRoot_sub_prefix_isBigO nu).trans hpow
  have hsum := hdiff.add (prefixTranslatedRoot_isBigO_one nu)
  exact hsum.congr_left fun t ↦ by ring

def fullElementaryValue (k : Nat) (t : ℂ) : ℂ :=
  ((Finset.univ : Finset (Fin 41)).val.map
    (fun nu ↦ fullTranslatedRootValue nu t)).esymm k

theorem eval_analyticElementary (k : Nat) (t : ℂ) :
    Polynomial.eval t (analyticElementary k) =
      ((Finset.univ : Finset (Fin 41)).val.map
        (fun nu ↦ prefixTranslatedRootValue nu t)).esymm k := by
  simp only [analyticElementary, Finset.esymm_map_val,
    prefixTranslatedRootValue]
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro u hu
  change (Polynomial.evalRingHom t) (u.prod translatedRootPolynomial) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro nu _hnu
  rfl

theorem fullElementary_sub_prefix_isBigO (k : Nat) :
    (fun t : ℂ ↦ fullElementaryValue k t -
      Polynomial.eval t (analyticElementary k)) =O[𝓝 0]
        (fun t : ℂ ↦ t ^ 141) := by
  have h := FiniteAsymptoticAlgebra.esymm_sub_esymm_isBigO
    (s := (Finset.univ : Finset (Fin 41)))
    (f := fullTranslatedRootValue) (g := prefixTranslatedRootValue) k
    (fun nu _hnu ↦ fullTranslatedRoot_isBigO_one nu)
    (fun nu _hnu ↦ prefixTranslatedRoot_isBigO_one nu)
    (fun nu _hnu ↦ fullTranslatedRoot_sub_prefix_isBigO nu)
  exact h.congr_left fun t ↦ by
    rw [fullElementaryValue, eval_analyticElementary]

def fullTranslationValue (j : Nat) (t : ℂ) : ℂ :=
  if j ≤ 41 then
    complexAlternatingSign (41 - j) * fullElementaryValue (41 - j) t
  else 0

theorem eval_prefixTranslationPolynomial (j : Nat) (t : ℂ) :
    Polynomial.eval t (prefixTranslationPolynomial j) =
      if j ≤ 41 then
        complexAlternatingSign (41 - j) * fullElementaryValue (41 - j) t -
          complexAlternatingSign (41 - j) *
            (fullElementaryValue (41 - j) t -
              Polynomial.eval t (analyticElementary (41 - j)))
      else 0 := by
  by_cases hj : j ≤ 41
  · rw [prefixTranslationPolynomial, ite_eq_left hj, Polynomial.eval_mul,
      Polynomial.eval_C, ite_eq_left hj]
    ring
  · simp [prefixTranslationPolynomial, hj]

theorem fullTranslation_sub_prefix_isBigO (j : Nat) :
    (fun t : ℂ ↦ fullTranslationValue j t -
      Polynomial.eval t (prefixTranslationPolynomial j)) =O[𝓝 0]
        (fun t : ℂ ↦ t ^ 141) := by
  by_cases hj : j ≤ 41
  · have h := (fullElementary_sub_prefix_isBigO (41 - j)).const_mul_left
        (complexAlternatingSign (41 - j))
    exact h.congr_left fun t ↦ by
      simp only [fullTranslationValue, prefixTranslationPolynomial,
        ite_eq_left hj, Polynomial.eval_mul, Polynomial.eval_C]
      ring
  · simp only [fullTranslationValue, prefixTranslationPolynomial, ite_eq_right hj,
      Polynomial.eval_zero, sub_zero]
    exact isBigO_zero _ _

theorem prefixTranslation_isBigO_one (j : Nat) :
    (fun t : ℂ ↦ Polynomial.eval t (prefixTranslationPolynomial j)) =O[𝓝 0]
      (fun _t : ℂ ↦ (1 : ℂ)) :=
  polynomial_eval_isBigO_one (prefixTranslationPolynomial j)

theorem fullTranslation_isBigO_one (j : Nat) :
    fullTranslationValue j =O[𝓝 0] (fun _t : ℂ ↦ (1 : ℂ)) := by
  have hpow : (fun t : ℂ ↦ t ^ 141) =O[𝓝 0]
      (fun _t : ℂ ↦ (1 : ℂ)) :=
    (tendsto_pow_zero 141 (by omega)).isBigO_one ℂ
  have hdiff := (fullTranslation_sub_prefix_isBigO j).trans hpow
  have hsum := hdiff.add (prefixTranslation_isBigO_one j)
  exact hsum.congr_left fun t ↦ by ring

def fullBasePowerValue (k : Nat) (t : ℂ) : ℂ :=
  Degree41Analytic.oddProduct (t ^ 41) ^ k

def prefixBasePowerValue (k : Nat) (t : ℂ) : ℂ :=
  Polynomial.eval (t ^ 41) complexPrefixPolynomial ^ k

set_option maxRecDepth 100000 in
theorem oddProduct_power41_sub_prefix_isBigO (k : Nat) :
    (fun t : ℂ ↦ fullBasePowerValue k t - prefixBasePowerValue k t) =O[𝓝 0]
      (fun t : ℂ ↦ t ^ 141) := by
  have hbase := oddProduct_sub_complexPrefix_isBigO.comp_tendsto
    (tendsto_pow_zero 41 (by omega))
  have hpowRhs : (fun t : ℂ ↦ (t ^ 41) ^ 141) =O[𝓝 0]
      (fun t : ℂ ↦ t ^ 141) := by
    have h := pow_isBigO_pow (m := 141) (n := 41 * 141) (by omega)
    exact h.congr_left fun t ↦ by rw [pow_mul]
  have hdiff :
      (fun t : ℂ ↦ Degree41Analytic.oddProduct (t ^ 41) -
        Polynomial.eval (t ^ 41) complexPrefixPolynomial) =O[𝓝 0]
          (fun t : ℂ ↦ t ^ 141) := hbase.trans hpowRhs
  have hfull :
      (fun t : ℂ ↦ Degree41Analytic.oddProduct (t ^ 41)) =O[𝓝 0]
        (fun _t : ℂ ↦ (1 : ℂ)) :=
    (oddProduct_tendsto_one.comp (tendsto_pow_zero 41 (by omega))).isBigO_one ℂ
  have hprefix :
      (fun t : ℂ ↦ Polynomial.eval (t ^ 41) complexPrefixPolynomial) =O[𝓝 0]
        (fun _t : ℂ ↦ (1 : ℂ)) :=
    ((complexPrefixPolynomial.continuousAt (a := (0 : ℂ))).comp_of_eq
      (continuousAt_id.pow 41) (by simp)).isBigO_one ℂ
  exact FiniteAsymptoticAlgebra.pow_sub_pow_isBigO k hfull hprefix hdiff

def fullCandidateTermValue (j : Nat)
    (r : Degree41Certificate.WeberRecord) (t : ℂ) : ℂ :=
  if r.2.1 = j then
    (r.2.2 : ℂ) * t ^ Degree41Finite.sourceExponent r *
      fullBasePowerValue r.1 t
  else 0

theorem eval_prefixCandidateTerm (j : Nat)
    (r : Degree41Certificate.WeberRecord) (t : ℂ) :
    Polynomial.eval t (prefixCandidateTerm j r) =
      if r.2.1 = j then
        (r.2.2 : ℂ) * t ^ Degree41Finite.sourceExponent r *
          prefixBasePowerValue r.1 t
      else 0 := by
  by_cases hy : r.2.1 = j
  · simp only [prefixCandidateTerm, ite_eq_left hy, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.expand_eq_comp_X_pow, Polynomial.eval_comp,
      prefixBasePowerValue]
    ring
  · simp [prefixCandidateTerm, hy]

theorem fullCandidateTerm_sub_prefix_isBigO (j : Nat)
    (r : Degree41Certificate.WeberRecord) :
    (fun t : ℂ ↦ fullCandidateTermValue j r t -
      Polynomial.eval t (prefixCandidateTerm j r)) =O[𝓝 0]
        (fun t : ℂ ↦ t ^ 141) := by
  by_cases hy : r.2.1 = j
  · have ht : (fun t : ℂ ↦ t ^ Degree41Finite.sourceExponent r) =O[𝓝 0]
        (fun _t : ℂ ↦ (1 : ℂ)) :=
      (tendsto_id.pow (Degree41Finite.sourceExponent r)).isBigO_one ℂ
    have hmul := ht.mul (oddProduct_power41_sub_prefix_isBigO r.1)
    have h := hmul.const_mul_left (r.2.2 : ℂ)
    have h' :
        (fun t : ℂ ↦ (r.2.2 : ℂ) *
          (t ^ Degree41Finite.sourceExponent r *
            (fullBasePowerValue r.1 t - prefixBasePowerValue r.1 t))) =O[𝓝 0]
          (fun t : ℂ ↦ t ^ 141) := by simpa only [one_mul] using h
    exact h'.congr_left fun t ↦ by
      simp only [fullCandidateTermValue, ite_eq_left hy]
      rw [eval_prefixCandidateTerm, ite_eq_left hy]
      ring
  · simp only [fullCandidateTermValue, ite_eq_right hy, eval_prefixCandidateTerm,
      sub_zero]
    exact isBigO_zero _ _

def fullCandidateValue (j : Nat) (t : ℂ) : ℂ :=
  (Degree41Certificate.phi41ExpandedRecords.map
    (fun r ↦ fullCandidateTermValue j r t)).sum

theorem fullCandidate_sub_prefix_isBigO (j : Nat) :
    (fun t : ℂ ↦ fullCandidateValue j t -
      Polynomial.eval t (prefixCandidatePolynomial j)) =O[𝓝 0]
        (fun t : ℂ ↦ t ^ 141) := by
  let rs := Degree41Certificate.phi41ExpandedRecords
  have hsum := FiniteAsymptoticAlgebra.list_sum_isBigO
    (xs := rs)
    (f := fun r t ↦ fullCandidateTermValue j r t -
      Polynomial.eval t (prefixCandidateTerm j r))
    (fun r _hr ↦ fullCandidateTerm_sub_prefix_isBigO j r)
  exact hsum.congr_left fun t ↦ by
    rw [fullCandidateValue, prefixCandidatePolynomial,
      Polynomial.eval_listSum]
    change
      (rs.map (fun r ↦ fullCandidateTermValue j r t -
        Polynomial.eval t (prefixCandidateTerm j r))).sum =
      (rs.map (fun r ↦ fullCandidateTermValue j r t)).sum -
        (rs.map (fun r ↦ Polynomial.eval t (prefixCandidateTerm j r))).sum
    exact (FiniteAsymptoticAlgebra.list_sum_sub_sum rs
      (fun r ↦ fullCandidateTermValue j r t)
      (fun r ↦ Polynomial.eval t (prefixCandidateTerm j r))).symm

theorem exceptionalOddProduct_sub_one_isBigO :
    (fun t : ℂ ↦ Degree41Analytic.oddProduct (t ^ 1681) - 1) =O[𝓝 0]
      (fun t : ℂ ↦ t ^ 141) := by
  have hcomp := oddProduct_sub_one_isBigO.comp_tendsto
    (tendsto_pow_zero 1681 (by omega))
  exact hcomp.trans (pow_isBigO_pow (m := 141) (n := 1681) (by omega))

theorem exceptionalOddProduct_isBigO_one :
    (fun t : ℂ ↦ Degree41Analytic.oddProduct (t ^ 1681)) =O[𝓝 0]
      (fun _t : ℂ ↦ (1 : ℂ)) :=
  (oddProduct_tendsto_one.comp (tendsto_pow_zero 1681 (by omega))).isBigO_one ℂ

def fullScaledRootValue (j : Nat) (t : ℂ) : ℂ :=
  -Degree41Analytic.oddProduct (t ^ 1681) * fullTranslationValue j t +
    if 0 < j then t ^ 70 * fullTranslationValue (j - 1) t else 0

theorem eval_prefixRootPolynomial (j : Nat) (t : ℂ) :
    Polynomial.eval t (prefixRootPolynomial j) =
      -Polynomial.eval t (prefixTranslationPolynomial j) +
        if 0 < j then
          t ^ 70 * Polynomial.eval t (prefixTranslationPolynomial (j - 1))
        else 0 := by
  by_cases hj : 0 < j <;> simp [prefixRootPolynomial, hj]

theorem exceptional_mul_translation_sub_prefix_isBigO (j : Nat) :
    (fun t : ℂ ↦
      Degree41Analytic.oddProduct (t ^ 1681) * fullTranslationValue j t -
        Polynomial.eval t (prefixTranslationPolynomial j)) =O[𝓝 0]
      (fun t : ℂ ↦ t ^ 141) := by
  have hterm1 := exceptionalOddProduct_isBigO_one.mul
    (fullTranslation_sub_prefix_isBigO j)
  have hterm1' :
      (fun t : ℂ ↦ Degree41Analytic.oddProduct (t ^ 1681) *
        (fullTranslationValue j t -
          Polynomial.eval t (prefixTranslationPolynomial j))) =O[𝓝 0]
        (fun t : ℂ ↦ t ^ 141) := by simpa only [one_mul] using hterm1
  have hterm2 := exceptionalOddProduct_sub_one_isBigO.mul
    (prefixTranslation_isBigO_one j)
  have hterm2' :
      (fun t : ℂ ↦ (Degree41Analytic.oddProduct (t ^ 1681) - 1) *
        Polynomial.eval t (prefixTranslationPolynomial j)) =O[𝓝 0]
        (fun t : ℂ ↦ t ^ 141) := by simpa only [mul_one] using hterm2
  exact (hterm1'.add hterm2').congr_left fun t ↦ by ring

theorem fullScaledRoot_sub_prefix_isBigO (j : Nat) :
    (fun t : ℂ ↦ fullScaledRootValue j t -
      Polynomial.eval t (prefixRootPolynomial j)) =O[𝓝 0]
        (fun t : ℂ ↦ t ^ 141) := by
  have hfirst :=
    (exceptional_mul_translation_sub_prefix_isBigO j).const_mul_left (-1 : ℂ)
  have hfirst' :
      (fun t : ℂ ↦
        -Degree41Analytic.oddProduct (t ^ 1681) * fullTranslationValue j t -
          (-Polynomial.eval t (prefixTranslationPolynomial j))) =O[𝓝 0]
        (fun t : ℂ ↦ t ^ 141) := by
    exact hfirst.congr_left fun t ↦ by ring
  by_cases hj : 0 < j
  · have ht : (fun t : ℂ ↦ t ^ 70) =O[𝓝 0]
        (fun _t : ℂ ↦ (1 : ℂ)) :=
      (tendsto_pow_zero 70 (by omega)).isBigO_one ℂ
    have hsecond := ht.mul (fullTranslation_sub_prefix_isBigO (j - 1))
    have hsecondBase :
        (fun t : ℂ ↦ t ^ 70 *
          (fullTranslationValue (j - 1) t -
            Polynomial.eval t (prefixTranslationPolynomial (j - 1))))
          =O[𝓝 0] (fun t : ℂ ↦ t ^ 141) := by
      simpa only [one_mul] using hsecond
    have hsecond' :
        (fun t : ℂ ↦ t ^ 70 * fullTranslationValue (j - 1) t -
          t ^ 70 * Polynomial.eval t (prefixTranslationPolynomial (j - 1)))
          =O[𝓝 0] (fun t : ℂ ↦ t ^ 141) := by
      exact hsecondBase.congr_left fun t ↦ by ring
    have hsum := hfirst'.add hsecond'
    exact hsum.congr_left fun t ↦ by
      rw [fullScaledRootValue, ite_eq_left hj, eval_prefixRootPolynomial, ite_eq_left hj]
      ring
  · exact hfirst'.congr_left fun t ↦ by
      rw [fullScaledRootValue, ite_eq_right hj, eval_prefixRootPolynomial, ite_eq_right hj]
      ring

theorem prefixDifference_eval_isBigO (j : Nat) (hj : j ≤ 42) :
    (fun t : ℂ ↦ Polynomial.eval t
      (prefixCandidatePolynomial j - prefixRootPolynomial j)) =O[𝓝 0]
        (fun t : ℂ ↦ t ^ 141) :=
  polynomial_eval_isBigO_pow (X_pow_141_dvd_prefixDifference j hj)

def fullScaledDifferenceValue (j : Nat) (t : ℂ) : ℂ :=
  fullCandidateValue j t - fullScaledRootValue j t

theorem fullScaledDifference_isBigO (j : Nat) (hj : j ≤ 42) :
    fullScaledDifferenceValue j =O[𝓝 0] (fun t : ℂ ↦ t ^ 141) := by
  have hc := fullCandidate_sub_prefix_isBigO j
  have hp := prefixDifference_eval_isBigO j hj
  have hr := fullScaledRoot_sub_prefix_isBigO j
  have h := (hc.add hp).sub hr
  exact h.congr_left fun t ↦ by
    rw [fullScaledDifferenceValue, Polynomial.eval_sub]
    ring

end Degree41TaylorKernel
