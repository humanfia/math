import Submission.QCertificate41AuxDelta
import Submission.QRamanujanEarly41
import Mathlib.RingTheory.PowerSeries.Derivative

namespace Submission.Helpers

open Complex Filter Function PowerSeries UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm Real Topology

local notation "D" => Derivative.normalizedDerivOfComplex
local notation "q" => Function.Periodic.qParam

noncomputable def auxEulerDerivInt (f : PowerSeries Int) : PowerSeries Int :=
  X * PowerSeries.derivative Int f

lemma coeff_auxEulerDerivInt (f : PowerSeries Int) (n : Nat) :
    coeff n (auxEulerDerivInt f) = (n : Int) * coeff n f := by
  cases n with
  | zero => simp [auxEulerDerivInt, PowerSeries.coeff_zero_X_mul]
  | succ n =>
      rw [auxEulerDerivInt, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative]
      push_cast
      ring

lemma auxEulerDerivInt_add (f g : PowerSeries Int) :
    auxEulerDerivInt (f + g) = auxEulerDerivInt f + auxEulerDerivInt g := by
  simp [auxEulerDerivInt, mul_add]

lemma auxEulerDerivInt_sub (f g : PowerSeries Int) :
    auxEulerDerivInt (f - g) = auxEulerDerivInt f - auxEulerDerivInt g := by
  simp [auxEulerDerivInt, mul_sub]

lemma auxEulerDerivInt_mul (f g : PowerSeries Int) :
    auxEulerDerivInt (f * g) =
      auxEulerDerivInt f * g + f * auxEulerDerivInt g := by
  simp only [auxEulerDerivInt, Derivation.leibniz, smul_eq_mul]
  ring

lemma auxEulerDerivInt_pow (f : PowerSeries Int) (n : Nat) :
    auxEulerDerivInt (f ^ n) =
      n * f ^ (n - 1) * auxEulerDerivInt f := by
  unfold auxEulerDerivInt
  rw [PowerSeries.derivative_pow]
  ring

@[simp] lemma auxEulerDerivInt_ofNat (n : Nat) :
    auxEulerDerivInt (n : PowerSeries Int) = 0 := by
  simp [auxEulerDerivInt]

lemma auxEulerDerivInt_X :
    auxEulerDerivInt (X : PowerSeries Int) = X := by
  simp [auxEulerDerivInt]

/-- Equality of the coefficients whose indices are below `n`. -/
def PrefixEqInt (n : Nat) (f g : PowerSeries Int) : Prop :=
  ∀ i, i < n → coeff i f = coeff i g

/-- A first-order Euler equation, interpreted only through coefficient `n - 1`. -/
def SatisfiesEulerODEInt (n : Nat)
    (a b f : PowerSeries Int) : Prop :=
  PrefixEqInt n (auxEulerDerivInt f * a) (f * b)

lemma PrefixEqInt.mul_left {n : Nat} {f g : PowerSeries Int}
    (a : PowerSeries Int) (h : PrefixEqInt n f g) :
    PrefixEqInt n (a * f) (a * g) := by
  intro i hi
  simp only [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [h (i - k) (by omega)]

/--
Coefficientwise uniqueness for `θf · a = f · b`.  The hypotheses `a₀ = 1`
and `b₀ = 0` make the coefficient of `f n` equal to the nonzero integer `n`.
The statement is deliberately prefix-local, so it applies to finite certificates.
-/
theorem satisfiesEulerODEInt_unique_prefix {n : Nat}
    {a b f g : PowerSeries Int}
    (ha0 : coeff 0 a = 1) (hb0 : coeff 0 b = 0)
    (hfg0 : coeff 0 f = coeff 0 g)
    (hf : SatisfiesEulerODEInt n a b f)
    (hg : SatisfiesEulerODEInt n a b g) :
    PrefixEqInt n f g := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
      cases i with
      | zero => exact hfg0
      | succ i =>
          have hfi := hf (i + 1) hi
          have hgi := hg (i + 1) hi
          simp only [PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
            coeff_auxEulerDerivInt] at hfi hgi
          have splitSum (u : Nat → Int) :
              (∑ k ∈ Finset.range (i + 1 + 1), u k) =
                (∑ k ∈ Finset.range (i + 1), u k) + u (i + 1) := by
            rw [Finset.sum_range_succ]
          have hleft :
              ∑ k ∈ Finset.range (i + 1),
                  ((k : Int) * coeff k f) * coeff (i + 1 - k) a =
                ∑ k ∈ Finset.range (i + 1),
                  ((k : Int) * coeff k g) * coeff (i + 1 - k) a := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.mem_range] at hk
            rw [ih k (by omega) (by omega)]
          have hright :
              ∑ k ∈ Finset.range (i + 1),
                  coeff k f * coeff (i + 1 - k) b =
                ∑ k ∈ Finset.range (i + 1),
                  coeff k g * coeff (i + 1 - k) b := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.mem_range] at hk
            rw [ih k (by omega) (by omega)]
          simp only [splitSum] at hfi hgi
          rw [hleft, hright, Nat.sub_self, ha0, hb0,
            mul_one, mul_zero, add_zero] at hfi
          rw [Nat.sub_self, ha0, hb0,
            mul_one, mul_zero, add_zero] at hgi
          have hmul :
              ((i + 1 : Nat) : Int) * coeff (i + 1) f =
                ((i + 1 : Nat) : Int) * coeff (i + 1) g := by
            exact add_left_cancel (hfi.trans hgi.symm)
          exact mul_left_cancel₀ (by omega : ((i + 1 : Nat) : Int) ≠ 0) hmul

noncomputable def auxE2FormalInt : PowerSeries Int :=
  PowerSeries.mk fun i =>
    if i = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 i : Int)

noncomputable def auxDeltaUnitFormalInt : PowerSeries Int :=
  PowerSeries.mk fun i =>
    coeff (i + 1) deltaNumeratorFormalInt / 1728

noncomputable def positiveJRegularFormalInt : PowerSeries Int :=
  PowerSeries.mk fun i => (powerDigits1.getD i 0 : Int)

noncomputable def auxEulerDerivComplex
    (f : PowerSeries ℂ) : PowerSeries ℂ :=
  X * PowerSeries.derivative ℂ f

lemma coeff_auxEulerDerivComplex (f : PowerSeries ℂ) (n : Nat) :
    coeff n (auxEulerDerivComplex f) = (n : ℂ) * coeff n f := by
  cases n with
  | zero => simp [auxEulerDerivComplex, PowerSeries.coeff_zero_X_mul]
  | succ n =>
      rw [auxEulerDerivComplex, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative]
      push_cast
      ring

lemma auxEulerDerivComplex_sub (f g : PowerSeries ℂ) :
    auxEulerDerivComplex (f - g) =
      auxEulerDerivComplex f - auxEulerDerivComplex g := by
  simp [auxEulerDerivComplex, mul_sub]

lemma auxEulerDerivComplex_mul (f g : PowerSeries ℂ) :
    auxEulerDerivComplex (f * g) =
      auxEulerDerivComplex f * g + f * auxEulerDerivComplex g := by
  simp only [auxEulerDerivComplex, Derivation.leibniz, smul_eq_mul]
  ring

lemma auxEulerDerivComplex_pow (f : PowerSeries ℂ) (n : Nat) :
    auxEulerDerivComplex (f ^ n) =
      n * f ^ (n - 1) * auxEulerDerivComplex f := by
  unfold auxEulerDerivComplex
  rw [PowerSeries.derivative_pow]
  ring

lemma auxEulerDerivComplex_X :
    auxEulerDerivComplex (X : PowerSeries ℂ) = X := by
  simp [auxEulerDerivComplex]

lemma auxNormalizedDeriv_periodic {f : ℍ → ℂ}
    (hper : Periodic (f ∘ ofComplex) 1) :
    Periodic (D f ∘ ofComplex) 1 := by
  have hderivPer : Periodic (deriv (f ∘ ofComplex)) 1 := by
    intro w
    have hfun : (fun z : ℂ => (f ∘ ofComplex) (z + 1)) = f ∘ ofComplex :=
      funext hper
    have h := congrArg deriv hfun
    have hw := congrFun h w
    rw [deriv_comp_add_const] at hw
    exact hw
  intro w
  by_cases hw : 0 < w.im
  · have hw' : 0 < (w + 1).im := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw,
      ofComplex_apply_of_im_pos hw', Derivative.normalizedDerivOfComplex]
    exact congrArg ((2 * Real.pi * Complex.I)⁻¹ * ·) (hderivPer w)
  · have hw0 : w.im ≤ 0 := le_of_not_gt hw
    have hw0' : (w + 1).im ≤ 0 := by simpa using hw0
    simp [Function.comp_apply, ofComplex_apply_of_im_nonpos hw0,
      ofComplex_apply_of_im_nonpos hw0']

lemma auxCuspFunction_normalizedDeriv_eventually
    {f : ℍ → ℂ} (hper : Periodic (f ∘ ofComplex) 1)
    (hf : MDiff f) (hbdd : IsBoundedAtImInfty f) :
    cuspFunction 1 (D f) =ᶠ[nhds 0]
      fun x => x * deriv (cuspFunction 1 f) x := by
  have hDper := auxNormalizedDeriv_periodic hper
  have hDholo := Derivative.normalizedDerivOfComplex_mdifferentiable hf
  have hDzero := tendsto_normalizedDeriv_atImInfty_zero hper hf hbdd
  have hDbdd : IsBoundedAtImInfty (D f) := by
    exact (show ZeroAtFilter atImInfty (D f) from hDzero).boundedAtFilter
  have hFanal := analyticAt_cuspFunction_zero one_pos hper hf hbdd
  have hDanal := analyticAt_cuspFunction_zero one_pos hDper hDholo hDbdd
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with x hx
  have hxnorm : ‖x‖ < 1 := by simpa [Metric.mem_ball] using hx
  by_cases hx0 : x = 0
  · subst x
    rw [cuspFunction_apply_zero one_pos hDanal hDper]
    have hvalue : valueAtInfty (D f) = 0 :=
      IsZeroAtImInfty.valueAtInfty_eq_zero hDzero
    simp [hvalue]
  · let τ : ℍ := ⟨Function.Periodic.invQParam 1 x,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hxnorm hx0⟩
    have hqτ : q 1 (τ : ℂ) = x :=
      Function.Periodic.qParam_right_inv one_ne_zero hx0
    change Function.Periodic.cuspFunction 1 ((D f) ∘ ofComplex) x = _
    rw [Function.Periodic.cuspFunction_eq_of_nonzero 1 _ hx0]
    change D f (ofComplex (Function.Periodic.invQParam 1 x)) = _
    rw [show ofComplex (Function.Periodic.invQParam 1 x) = τ by
      apply UpperHalfPlane.ext
      simp [τ, ofComplex_apply_of_im_pos τ.im_pos]]
    rw [normalizedDeriv_eq_q_mul_deriv_cuspFunction hper hf τ, hqτ]

lemma auxQExpansion_normalizedDeriv
    {f : ℍ → ℂ} (hper : Periodic (f ∘ ofComplex) 1)
    (hf : MDiff f) (hbdd : IsBoundedAtImInfty f) :
    qExpansion 1 (D f) =
      auxEulerDerivComplex (qExpansion 1 f) := by
  have heq := auxCuspFunction_normalizedDeriv_eventually hper hf hbdd
  have hFanal := analyticAt_cuspFunction_zero one_pos hper hf hbdd
  ext n
  rw [qExpansion_coeff, coeff_auxEulerDerivComplex, qExpansion_coeff]
  rw [heq.iteratedDeriv_eq n]
  cases n with
  | zero => simp
  | succ n =>
      have hid : ContDiffAt ℂ (n + 1) (fun x : ℂ => x) 0 := contDiffAt_id
      have hder : ContDiffAt ℂ (n + 1)
          (deriv (cuspFunction 1 f)) 0 := hFanal.deriv.contDiffAt
      change (↑(n + 1).factorial)⁻¹ *
        iteratedDeriv (n + 1)
          ((fun x : ℂ => x) * deriv (cuspFunction 1 f)) 0 = _
      rw [iteratedDeriv_mul hid hder]
      rw [Finset.sum_eq_single 1]
      · rw [iteratedDeriv_fun_id_zero, if_pos rfl, iteratedDeriv_succ']
        simp only [Nat.choose_one_right, Nat.cast_succ, Nat.factorial_succ]
        field_simp
        push_cast
        ring
      · intro i hi hi1
        rw [iteratedDeriv_fun_id_zero, if_neg hi1]
        simp
      · simp

noncomputable def auxE2FormalComplex : PowerSeries ℂ :=
  qExpansion 1 EisensteinSeries.E2

noncomputable def auxE4FormalComplex : PowerSeries ℂ :=
  qExpansion 1 ModularForm.E₄

noncomputable def auxE6FormalComplex : PowerSeries ℂ :=
  qExpansion 1 ModularForm.E₆

lemma auxAnalyticAt_cuspFunction_E2 :
    AnalyticAt ℂ (cuspFunction 1 EisensteinSeries.E2) 0 :=
  analyticAt_cuspFunction_zero one_pos E2_periodic_comp_ofComplex
    E2_mdifferentiable E2_isBoundedAtImInfty

lemma auxRamanujanFormal_E4 :
    auxEulerDerivComplex auxE4FormalComplex =
      PowerSeries.C (1 / 3 : ℂ) *
        (auxE2FormalComplex * auxE4FormalComplex - auxE6FormalComplex) := by
  have hqD := auxQExpansion_normalizedDeriv
    (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄
      one_mem_strictPeriods_SL) ModularForm.E₄.holo'
    (ModularFormClass.bdd_at_infty ModularForm.E₄)
  have hfun : D ModularForm.E₄ =
      (1 / 3 : ℂ) •
        (EisensteinSeries.E2 * ModularForm.E₄ - ModularForm.E₆) := by
    funext z
    rw [Pi.smul_apply]
    change D ModularForm.E₄ z = (1 / 3 : ℂ) *
      (EisensteinSeries.E2 z * ModularForm.E₄ z - ModularForm.E₆ z)
    rw [ramanujan_E4]
    ring
  have hq := congrArg (qExpansion 1) hfun
  have hE4anal := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄
    one_pos one_mem_strictPeriods_SL
  have hE6anal := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₆
    one_pos one_mem_strictPeriods_SL
  have hmulAnal : AnalyticAt ℂ
      (cuspFunction 1 (EisensteinSeries.E2 * ModularForm.E₄)) 0 := by
    rw [cuspFunction_mul auxAnalyticAt_cuspFunction_E2.continuousAt
      hE4anal.continuousAt]
    exact auxAnalyticAt_cuspFunction_E2.mul hE4anal
  have hsubAnal : AnalyticAt ℂ
      (cuspFunction 1 (EisensteinSeries.E2 * ModularForm.E₄ -
        ModularForm.E₆)) 0 := by
    rw [cuspFunction_sub hmulAnal.continuousAt hE6anal.continuousAt]
    exact hmulAnal.sub hE6anal
  change qExpansion 1 (D ModularForm.E₄) = qExpansion 1
    ((1 / 3 : ℂ) • (EisensteinSeries.E2 * ModularForm.E₄ -
      ModularForm.E₆)) at hq
  rw [qExpansion_smul hsubAnal, qExpansion_sub hmulAnal hE6anal,
    qExpansion_mul auxAnalyticAt_cuspFunction_E2 hE4anal] at hq
  change qExpansion 1 (D ModularForm.E₄) =
    (1 / 3 : ℂ) •
      (auxE2FormalComplex * auxE4FormalComplex - auxE6FormalComplex) at hq
  rw [hqD] at hq
  simpa [auxE4FormalComplex, PowerSeries.smul_eq_C_mul] using hq

lemma auxRamanujanFormal_E6 :
    auxEulerDerivComplex auxE6FormalComplex =
      PowerSeries.C (1 / 2 : ℂ) *
        (auxE2FormalComplex * auxE6FormalComplex - auxE4FormalComplex ^ 2) := by
  have hqD := auxQExpansion_normalizedDeriv
    (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₆
      one_mem_strictPeriods_SL) ModularForm.E₆.holo'
    (ModularFormClass.bdd_at_infty ModularForm.E₆)
  have hfun : D ModularForm.E₆ =
      (1 / 2 : ℂ) • (EisensteinSeries.E2 * ModularForm.E₆ -
        (ModularForm.E₄ : ℍ → ℂ) ^ 2) := by
    funext z
    rw [Pi.smul_apply]
    change D ModularForm.E₆ z = (1 / 2 : ℂ) *
      (EisensteinSeries.E2 z * ModularForm.E₆ z - ModularForm.E₄ z ^ 2)
    rw [ramanujan_E6]
    ring
  have hq := congrArg (qExpansion 1) hfun
  have hE4anal := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄
    one_pos one_mem_strictPeriods_SL
  have hE6anal := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₆
    one_pos one_mem_strictPeriods_SL
  have hmulAnal : AnalyticAt ℂ
      (cuspFunction 1 (EisensteinSeries.E2 * ModularForm.E₆)) 0 := by
    rw [cuspFunction_mul auxAnalyticAt_cuspFunction_E2.continuousAt
      hE6anal.continuousAt]
    exact auxAnalyticAt_cuspFunction_E2.mul hE6anal
  have hpowAnal : AnalyticAt ℂ
      (cuspFunction 1 ((ModularForm.E₄ : ℍ → ℂ) ^ 2)) 0 := by
    rw [show ((ModularForm.E₄ : ℍ → ℂ) ^ 2) =
      (ModularForm.E₄ : ℍ → ℂ) * ModularForm.E₄ by
        funext z; simp [pow_two]]
    rw [cuspFunction_mul hE4anal.continuousAt hE4anal.continuousAt]
    simpa [pow_two] using hE4anal.mul hE4anal
  have hsubAnal : AnalyticAt ℂ
      (cuspFunction 1 (EisensteinSeries.E2 * ModularForm.E₆ -
        (ModularForm.E₄ : ℍ → ℂ) ^ 2)) 0 := by
    rw [cuspFunction_sub hmulAnal.continuousAt hpowAnal.continuousAt]
    exact hmulAnal.sub hpowAnal
  change qExpansion 1 (D ModularForm.E₆) = qExpansion 1
    ((1 / 2 : ℂ) • (EisensteinSeries.E2 * ModularForm.E₆ -
      (ModularForm.E₄ : ℍ → ℂ) ^ 2)) at hq
  rw [qExpansion_smul hsubAnal, qExpansion_sub hmulAnal hpowAnal,
    qExpansion_mul auxAnalyticAt_cuspFunction_E2 hE6anal] at hq
  have hqpow : qExpansion 1 ((ModularForm.E₄ : ℍ → ℂ) ^ 2) =
      qExpansion 1 (ModularForm.E₄ : ℍ → ℂ) ^ 2 := by
    rw [show ((ModularForm.E₄ : ℍ → ℂ) ^ 2) =
      (ModularForm.E₄ : ℍ → ℂ) * ModularForm.E₄ by
        funext z; simp [pow_two]]
    rw [qExpansion_mul hE4anal hE4anal]
    simp [pow_two]
  rw [hqpow] at hq
  change qExpansion 1 (D ModularForm.E₆) =
    (1 / 2 : ℂ) •
      (auxE2FormalComplex * auxE6FormalComplex - auxE4FormalComplex ^ 2) at hq
  rw [hqD] at hq
  simpa [auxE6FormalComplex, PowerSeries.smul_eq_C_mul] using hq

lemma auxE4FormalInt_map :
    PowerSeries.map (Int.castRingHom ℂ) e4FormalInt =
      auxE4FormalComplex := by
  ext n
  rw [PowerSeries.coeff_map, auxE4FormalComplex,
    EisensteinSeries.E_qExpansion_coeff (by norm_num) ⟨2, rfl⟩]
  by_cases hn : n = 0
  · simp [hn, e4FormalInt]
  · simp [hn, e4FormalInt,
      show bernoulli 4 = -1 / 30 by decide +kernel]
    norm_num

lemma auxE6FormalInt_map :
    PowerSeries.map (Int.castRingHom ℂ) e6FormalInt =
      auxE6FormalComplex := by
  ext n
  rw [PowerSeries.coeff_map, auxE6FormalComplex,
    EisensteinSeries.E_qExpansion_coeff (by norm_num) ⟨3, rfl⟩]
  by_cases hn : n = 0
  · simp [hn, e6FormalInt]
  · simp [hn, e6FormalInt,
      show bernoulli 6 = 1 / 42 by decide +kernel]
    norm_num

lemma auxEulerDerivInt_map (f : PowerSeries Int) :
    PowerSeries.map (Int.castRingHom ℂ) (auxEulerDerivInt f) =
      auxEulerDerivComplex
        (PowerSeries.map (Int.castRingHom ℂ) f) := by
  ext n
  simp [coeff_auxEulerDerivInt, coeff_auxEulerDerivComplex,
    PowerSeries.coeff_map]

lemma auxRamanujanFormal_E4_mul_three :
    3 * auxEulerDerivComplex auxE4FormalComplex =
      auxE2FormalComplex * auxE4FormalComplex - auxE6FormalComplex := by
  rw [auxRamanujanFormal_E4]
  have hthird :
      (3 : PowerSeries ℂ) * PowerSeries.C (1 / 3 : ℂ) = 1 := by
    rw [show (3 : PowerSeries ℂ) = PowerSeries.C (3 : ℂ) by
      exact (map_natCast (PowerSeries.C : ℂ →+* PowerSeries ℂ) 3).symm,
      ← map_mul]
    norm_num
  calc
    3 * (PowerSeries.C (1 / 3 : ℂ) *
        (auxE2FormalComplex * auxE4FormalComplex - auxE6FormalComplex)) =
      (3 * PowerSeries.C (1 / 3 : ℂ)) *
        (auxE2FormalComplex * auxE4FormalComplex - auxE6FormalComplex) := by
        ring
    _ = _ := by rw [hthird, one_mul]

lemma auxRamanujanFormal_E6_mul_two :
    2 * auxEulerDerivComplex auxE6FormalComplex =
      auxE2FormalComplex * auxE6FormalComplex - auxE4FormalComplex ^ 2 := by
  rw [auxRamanujanFormal_E6]
  have hhalf :
      (2 : PowerSeries ℂ) * PowerSeries.C (1 / 2 : ℂ) = 1 := by
    rw [show (2 : PowerSeries ℂ) = PowerSeries.C (2 : ℂ) by
      exact (map_natCast (PowerSeries.C : ℂ →+* PowerSeries ℂ) 2).symm,
      ← map_mul]
    norm_num
  calc
    2 * (PowerSeries.C (1 / 2 : ℂ) *
        (auxE2FormalComplex * auxE6FormalComplex - auxE4FormalComplex ^ 2)) =
      (2 * PowerSeries.C (1 / 2 : ℂ)) *
        (auxE2FormalComplex * auxE6FormalComplex - auxE4FormalComplex ^ 2) := by
        ring
    _ = _ := by rw [hhalf, one_mul]

/-- Equality of complex power-series coefficients below `n`. -/
def PrefixEqComplex (n : Nat) (f g : PowerSeries ℂ) : Prop :=
  ∀ i, i < n → coeff i f = coeff i g

def SatisfiesEulerODEComplex (n : Nat)
    (a b f : PowerSeries ℂ) : Prop :=
  PrefixEqComplex n (auxEulerDerivComplex f * a) (f * b)

lemma PrefixEqComplex.mul_left {n : Nat} {f g : PowerSeries ℂ}
    (a : PowerSeries ℂ) (h : PrefixEqComplex n f g) :
    PrefixEqComplex n (a * f) (a * g) := by
  intro i hi
  simp only [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [h (i - k) (by omega)]

/-- Prefix-local uniqueness for `θf · a = f · b` over `ℂ`. -/
theorem satisfiesEulerODEComplex_unique_prefix {n : Nat}
    {a b f g : PowerSeries ℂ}
    (ha0 : coeff 0 a = 1) (hb0 : coeff 0 b = 0)
    (hfg0 : coeff 0 f = coeff 0 g)
    (hf : SatisfiesEulerODEComplex n a b f)
    (hg : SatisfiesEulerODEComplex n a b g) :
    PrefixEqComplex n f g := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
      cases i with
      | zero => exact hfg0
      | succ i =>
          have hfi := hf (i + 1) hi
          have hgi := hg (i + 1) hi
          simp only [PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
            coeff_auxEulerDerivComplex] at hfi hgi
          have splitSum (u : Nat → ℂ) :
              (∑ k ∈ Finset.range (i + 1 + 1), u k) =
                (∑ k ∈ Finset.range (i + 1), u k) + u (i + 1) := by
            rw [Finset.sum_range_succ]
          have hleft :
              ∑ k ∈ Finset.range (i + 1),
                  ((k : ℂ) * coeff k f) * coeff (i + 1 - k) a =
                ∑ k ∈ Finset.range (i + 1),
                  ((k : ℂ) * coeff k g) * coeff (i + 1 - k) a := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.mem_range] at hk
            rw [ih k (by omega) (by omega)]
          have hright :
              ∑ k ∈ Finset.range (i + 1),
                  coeff k f * coeff (i + 1 - k) b =
                ∑ k ∈ Finset.range (i + 1),
                  coeff k g * coeff (i + 1 - k) b := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.mem_range] at hk
            rw [ih k (by omega) (by omega)]
          simp only [splitSum] at hfi hgi
          rw [hleft, hright, Nat.sub_self, ha0, hb0,
            mul_one, mul_zero, add_zero] at hfi
          rw [Nat.sub_self, ha0, hb0,
            mul_one, mul_zero, add_zero] at hgi
          have hmul :
              ((i + 1 : Nat) : ℂ) * coeff (i + 1) f =
                ((i + 1 : Nat) : ℂ) * coeff (i + 1) g := by
            exact add_left_cancel (hfi.trans hgi.symm)
          have hne : ((i + 1 : Nat) : ℂ) ≠ 0 := by
            exact_mod_cast (by omega : i + 1 ≠ 0)
          exact mul_left_cancel₀ hne hmul

lemma auxDeltaUnitFormalInt_constantCoeff :
    coeff 0 auxDeltaUnitFormalInt = 1 := by
  norm_num [auxDeltaUnitFormalInt, deltaNumeratorFormalInt, e4FormalInt,
    e6FormalInt, pow_succ, pow_two, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, ArithmeticFunction.sigma]

lemma positiveJRegularFormalInt_constantCoeff :
    coeff 0 positiveJRegularFormalInt = 1 := by
  simp only [positiveJRegularFormalInt, PowerSeries.coeff_mk]
  unfold powerDigits1
  rfl

lemma auxDeltaUnitFormalInt_mul_X :
    (1728 : PowerSeries Int) * X * auxDeltaUnitFormalInt =
      deltaNumeratorFormalInt := by
  ext (_ | i)
  · simp [deltaNumeratorFormalInt, e4FormalInt, e6FormalInt]
  · rw [show (1728 : PowerSeries Int) * X * auxDeltaUnitFormalInt =
          X * (PowerSeries.C 1728 * auxDeltaUnitFormalInt) by
        change PowerSeries.C 1728 * X * auxDeltaUnitFormalInt = _
        ring,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    rw [show coeff i auxDeltaUnitFormalInt =
        coeff (i + 1) deltaNumeratorFormalInt / 1728 by
      simp [auxDeltaUnitFormalInt]]
    rw [mul_comm]
    exact Int.ediv_mul_cancel (deltaNumeratorFormalInt_coeff_dvd i)

noncomputable def auxDeltaUnitFormalComplex : PowerSeries ℂ :=
  PowerSeries.map (Int.castRingHom ℂ) auxDeltaUnitFormalInt

noncomputable def positiveJRegularFormalComplex : PowerSeries ℂ :=
  PowerSeries.map (Int.castRingHom ℂ) positiveJRegularFormalInt

lemma auxDeltaUnitFormalComplex_mul_X :
    (1728 : PowerSeries ℂ) * X * auxDeltaUnitFormalComplex =
      auxE4FormalComplex ^ 3 - auxE6FormalComplex ^ 2 := by
  have hmap := congrArg (PowerSeries.map (Int.castRingHom ℂ))
    auxDeltaUnitFormalInt_mul_X
  simp only [map_mul, map_sub, map_pow, map_ofNat, PowerSeries.map_X,
    deltaNumeratorFormalInt] at hmap
  simpa [auxDeltaUnitFormalComplex, auxE4FormalInt_map,
    auxE6FormalInt_map] using hmap

lemma auxDeltaUnitFormalComplex_euler :
    auxEulerDerivComplex auxDeltaUnitFormalComplex =
      (auxE2FormalComplex - 1) * auxDeltaUnitFormalComplex := by
  have hnum :
      auxEulerDerivComplex
          (auxE4FormalComplex ^ 3 - auxE6FormalComplex ^ 2) =
        auxE2FormalComplex *
          (auxE4FormalComplex ^ 3 - auxE6FormalComplex ^ 2) := by
    rw [auxEulerDerivComplex_sub, auxEulerDerivComplex_pow,
      auxEulerDerivComplex_pow]
    norm_num
    calc
      3 * auxE4FormalComplex ^ 2 *
            auxEulerDerivComplex auxE4FormalComplex -
          2 * auxE6FormalComplex *
            auxEulerDerivComplex auxE6FormalComplex =
        auxE4FormalComplex ^ 2 *
            (3 * auxEulerDerivComplex auxE4FormalComplex) -
          auxE6FormalComplex *
            (2 * auxEulerDerivComplex auxE6FormalComplex) := by ring
      _ = auxE4FormalComplex ^ 2 *
            (auxE2FormalComplex * auxE4FormalComplex - auxE6FormalComplex) -
          auxE6FormalComplex *
            (auxE2FormalComplex * auxE6FormalComplex -
              auxE4FormalComplex ^ 2) := by
        rw [auxRamanujanFormal_E4_mul_three,
          auxRamanujanFormal_E6_mul_two]
      _ = auxE2FormalComplex *
          (auxE4FormalComplex ^ 3 - auxE6FormalComplex ^ 2) := by ring
  have hderiv := congrArg auxEulerDerivComplex
    auxDeltaUnitFormalComplex_mul_X
  have h1728 :
      auxEulerDerivComplex (1728 : PowerSeries ℂ) = 0 := by
    change auxEulerDerivComplex (PowerSeries.C 1728) = 0
    rw [auxEulerDerivComplex, PowerSeries.derivative_C]
    simp
  rw [auxEulerDerivComplex_mul, auxEulerDerivComplex_mul,
    h1728, auxEulerDerivComplex_X, hnum] at hderiv
  simp only [zero_mul, zero_add] at hderiv
  rw [auxDeltaUnitFormalComplex_mul_X] at hderiv
  have hcancel :
      ((1728 : PowerSeries ℂ) * X) *
          auxEulerDerivComplex auxDeltaUnitFormalComplex =
        ((1728 : PowerSeries ℂ) * X) *
          ((auxE2FormalComplex - 1) * auxDeltaUnitFormalComplex) := by
    calc
      ((1728 : PowerSeries ℂ) * X) *
          auxEulerDerivComplex auxDeltaUnitFormalComplex =
        auxE2FormalComplex *
            (auxE4FormalComplex ^ 3 - auxE6FormalComplex ^ 2) -
          (auxE4FormalComplex ^ 3 - auxE6FormalComplex ^ 2) := by
        linear_combination hderiv
      _ = ((1728 : PowerSeries ℂ) * X) *
          ((auxE2FormalComplex - 1) * auxDeltaUnitFormalComplex) := by
        rw [← auxDeltaUnitFormalComplex_mul_X]
        ring
  have h1728ne : (1728 : PowerSeries ℂ) ≠ 0 := by
    intro h
    have hcoeff := congrArg PowerSeries.constantCoeff h
    rw [show (1728 : PowerSeries ℂ) = PowerSeries.C 1728 by rfl,
      PowerSeries.constantCoeff_C, map_zero] at hcoeff
    norm_num at hcoeff
  exact mul_left_cancel₀ (mul_ne_zero h1728ne (by simp)) hcancel

lemma e4CubeFormalComplex_euler :
    SatisfiesEulerODEComplex 1765 auxE4FormalComplex
      (auxE2FormalComplex * auxE4FormalComplex - auxE6FormalComplex)
      (auxE4FormalComplex ^ 3) := by
  intro i hi
  have hglobal :
      auxEulerDerivComplex (auxE4FormalComplex ^ 3) *
          auxE4FormalComplex =
        auxE4FormalComplex ^ 3 *
          (auxE2FormalComplex * auxE4FormalComplex - auxE6FormalComplex) := by
    rw [auxEulerDerivComplex_pow]
    norm_num
    calc
      3 * auxE4FormalComplex ^ 2 *
            auxEulerDerivComplex auxE4FormalComplex * auxE4FormalComplex =
          auxE4FormalComplex ^ 3 *
            (3 * auxEulerDerivComplex auxE4FormalComplex) := by ring
      _ = _ := by rw [auxRamanujanFormal_E4_mul_three]
  exact congrArg (coeff i) hglobal

lemma positiveRecurrenceComplex_of_int
    (hC : PrefixEqInt 1765
      (e4FormalInt * auxEulerDerivInt positiveJRegularFormalInt)
      ((e4FormalInt - e6FormalInt) * positiveJRegularFormalInt)) :
    PrefixEqComplex 1765
      (auxE4FormalComplex *
        auxEulerDerivComplex positiveJRegularFormalComplex)
      ((auxE4FormalComplex - auxE6FormalComplex) *
        positiveJRegularFormalComplex) := by
  intro i hi
  have hcast := congrArg (fun z : Int => (z : ℂ)) (hC i hi)
  have hleft :
      auxE4FormalComplex *
          auxEulerDerivComplex positiveJRegularFormalComplex =
        PowerSeries.map (Int.castRingHom ℂ)
          (e4FormalInt *
            auxEulerDerivInt positiveJRegularFormalInt) := by
    rw [map_mul, auxEulerDerivInt_map, auxE4FormalInt_map]
    rfl
  have hright :
      (auxE4FormalComplex - auxE6FormalComplex) *
          positiveJRegularFormalComplex =
        PowerSeries.map (Int.castRingHom ℂ)
          ((e4FormalInt - e6FormalInt) *
            positiveJRegularFormalInt) := by
    rw [map_mul, map_sub, auxE4FormalInt_map, auxE6FormalInt_map]
    rfl
  rw [hleft, hright, PowerSeries.coeff_map, PowerSeries.coeff_map]
  exact hcast

lemma deltaMulFormalComplex_euler
    (hC : PrefixEqComplex 1765
      (auxE4FormalComplex *
        auxEulerDerivComplex positiveJRegularFormalComplex)
      ((auxE4FormalComplex - auxE6FormalComplex) *
        positiveJRegularFormalComplex)) :
    SatisfiesEulerODEComplex 1765 auxE4FormalComplex
      (auxE2FormalComplex * auxE4FormalComplex - auxE6FormalComplex)
      (auxDeltaUnitFormalComplex * positiveJRegularFormalComplex) := by
  intro i hi
  have hCi := hC.mul_left auxDeltaUnitFormalComplex i hi
  have hleft :
      auxEulerDerivComplex
            (auxDeltaUnitFormalComplex * positiveJRegularFormalComplex) *
          auxE4FormalComplex =
        auxDeltaUnitFormalComplex *
            (auxE4FormalComplex *
              auxEulerDerivComplex positiveJRegularFormalComplex) +
          (auxE2FormalComplex - 1) * auxDeltaUnitFormalComplex *
            positiveJRegularFormalComplex * auxE4FormalComplex := by
    rw [auxEulerDerivComplex_mul, auxDeltaUnitFormalComplex_euler]
    ring
  have hright :
      auxDeltaUnitFormalComplex * positiveJRegularFormalComplex *
          (auxE2FormalComplex * auxE4FormalComplex - auxE6FormalComplex) =
        auxDeltaUnitFormalComplex *
            ((auxE4FormalComplex - auxE6FormalComplex) *
              positiveJRegularFormalComplex) +
          (auxE2FormalComplex - 1) * auxDeltaUnitFormalComplex *
            positiveJRegularFormalComplex * auxE4FormalComplex := by
    ring
  rw [congrArg (coeff i) hleft, congrArg (coeff i) hright]
  exact congrArg (fun z => z + coeff i
      ((auxE2FormalComplex - 1) * auxDeltaUnitFormalComplex *
        positiveJRegularFormalComplex * auxE4FormalComplex)) hCi

lemma auxDeltaUnitFormalInt_euler
    (hE4 : 3 * auxEulerDerivInt e4FormalInt =
      auxE2FormalInt * e4FormalInt - e6FormalInt)
    (hE6 : 2 * auxEulerDerivInt e6FormalInt =
      auxE2FormalInt * e6FormalInt - e4FormalInt ^ 2) :
    auxEulerDerivInt auxDeltaUnitFormalInt =
      (auxE2FormalInt - 1) * auxDeltaUnitFormalInt := by
  have hnum :
      auxEulerDerivInt deltaNumeratorFormalInt =
        auxE2FormalInt * deltaNumeratorFormalInt := by
    rw [deltaNumeratorFormalInt, auxEulerDerivInt_sub,
      auxEulerDerivInt_pow, auxEulerDerivInt_pow]
    norm_num
    calc
      3 * e4FormalInt ^ 2 * auxEulerDerivInt e4FormalInt -
          2 * e6FormalInt * auxEulerDerivInt e6FormalInt =
        e4FormalInt ^ 2 *
            (3 * auxEulerDerivInt e4FormalInt) -
          e6FormalInt * (2 * auxEulerDerivInt e6FormalInt) := by ring
      _ = e4FormalInt ^ 2 *
            (auxE2FormalInt * e4FormalInt - e6FormalInt) -
          e6FormalInt *
            (auxE2FormalInt * e6FormalInt - e4FormalInt ^ 2) := by
        rw [hE4, hE6]
      _ = auxE2FormalInt *
          (e4FormalInt ^ 3 - e6FormalInt ^ 2) := by ring
  have hderiv := congrArg auxEulerDerivInt auxDeltaUnitFormalInt_mul_X
  have h1728 :
      auxEulerDerivInt (1728 : PowerSeries Int) = 0 := by
    change auxEulerDerivInt (PowerSeries.C 1728) = 0
    rw [auxEulerDerivInt, PowerSeries.derivative_C]
    simp
  rw [auxEulerDerivInt_mul, auxEulerDerivInt_mul,
    h1728, auxEulerDerivInt_X, hnum] at hderiv
  simp only [zero_mul, zero_add] at hderiv
  rw [auxDeltaUnitFormalInt_mul_X] at hderiv
  have hcancel :
      ((1728 : PowerSeries Int) * X) *
          auxEulerDerivInt auxDeltaUnitFormalInt =
        ((1728 : PowerSeries Int) * X) *
          ((auxE2FormalInt - 1) * auxDeltaUnitFormalInt) := by
    calc
      ((1728 : PowerSeries Int) * X) *
          auxEulerDerivInt auxDeltaUnitFormalInt =
        auxE2FormalInt * deltaNumeratorFormalInt -
          deltaNumeratorFormalInt := by
        linear_combination hderiv
      _ = ((1728 : PowerSeries Int) * X) *
          ((auxE2FormalInt - 1) * auxDeltaUnitFormalInt) := by
        rw [← auxDeltaUnitFormalInt_mul_X]
        ring
  have h1728ne : (1728 : PowerSeries Int) ≠ 0 := by
    intro h
    have hcoeff := congrArg PowerSeries.constantCoeff h
    rw [show (1728 : PowerSeries Int) = PowerSeries.C 1728 by rfl,
      PowerSeries.constantCoeff_C, map_zero] at hcoeff
    norm_num at hcoeff
  exact mul_left_cancel₀ (mul_ne_zero h1728ne (by simp)) hcancel

lemma e4CubeFormalInt_euler
    (hE4 : 3 * auxEulerDerivInt e4FormalInt =
      auxE2FormalInt * e4FormalInt - e6FormalInt) :
    SatisfiesEulerODEInt 1765 e4FormalInt
      (auxE2FormalInt * e4FormalInt - e6FormalInt)
      (e4FormalInt ^ 3) := by
  intro i hi
  have hglobal :
      auxEulerDerivInt (e4FormalInt ^ 3) * e4FormalInt =
        e4FormalInt ^ 3 *
          (auxE2FormalInt * e4FormalInt - e6FormalInt) := by
    rw [auxEulerDerivInt_pow]
    norm_num
    calc
      3 * e4FormalInt ^ 2 * auxEulerDerivInt e4FormalInt * e4FormalInt =
          e4FormalInt ^ 3 *
            (3 * auxEulerDerivInt e4FormalInt) := by ring
      _ = _ := by rw [hE4]
  exact congrArg (coeff i) hglobal

lemma deltaMulFormalInt_euler
    (hE4 : 3 * auxEulerDerivInt e4FormalInt =
      auxE2FormalInt * e4FormalInt - e6FormalInt)
    (hE6 : 2 * auxEulerDerivInt e6FormalInt =
      auxE2FormalInt * e6FormalInt - e4FormalInt ^ 2)
    (hC : PrefixEqInt 1765
      (e4FormalInt * auxEulerDerivInt positiveJRegularFormalInt)
      ((e4FormalInt - e6FormalInt) * positiveJRegularFormalInt)) :
    SatisfiesEulerODEInt 1765 e4FormalInt
      (auxE2FormalInt * e4FormalInt - e6FormalInt)
      (auxDeltaUnitFormalInt * positiveJRegularFormalInt) := by
  have hD := auxDeltaUnitFormalInt_euler hE4 hE6
  intro i hi
  have hCi := hC.mul_left auxDeltaUnitFormalInt i hi
  have hleft :
      auxEulerDerivInt
            (auxDeltaUnitFormalInt * positiveJRegularFormalInt) *
          e4FormalInt =
        auxDeltaUnitFormalInt *
            (e4FormalInt *
              auxEulerDerivInt positiveJRegularFormalInt) +
          (auxE2FormalInt - 1) * auxDeltaUnitFormalInt *
            positiveJRegularFormalInt * e4FormalInt := by
    rw [auxEulerDerivInt_mul, hD]
    ring
  have hright :
      auxDeltaUnitFormalInt * positiveJRegularFormalInt *
          (auxE2FormalInt * e4FormalInt - e6FormalInt) =
        auxDeltaUnitFormalInt *
            ((e4FormalInt - e6FormalInt) *
              positiveJRegularFormalInt) +
          (auxE2FormalInt - 1) * auxDeltaUnitFormalInt *
            positiveJRegularFormalInt * e4FormalInt := by
    ring
  rw [congrArg (coeff i) hleft, congrArg (coeff i) hright]
  exact congrArg (fun z => z + coeff i
      ((auxE2FormalInt - 1) * auxDeltaUnitFormalInt *
        positiveJRegularFormalInt * e4FormalInt)) hCi

lemma representsInt_auxDeltaUnitSeries (n : Nat) :
    RepresentsInt n (deltaUnitSeries n) auxDeltaUnitFormalInt := by
  refine ⟨by simp [deltaUnitSeries], ?_⟩
  intro i hi
  rw [aux_deltaUnit_get n i hi]
  simp [auxDeltaUnitFormalInt]

lemma representsInt_positiveJRegularSeries (n : Nat) :
    RepresentsInt n (jRegularSeries n) positiveJRegularFormalInt := by
  refine ⟨by simp [jRegularSeries, tsOfNatDigits], ?_⟩
  intro i hi
  simp [positiveJRegularFormalInt, jRegularSeries, tsOfNatDigits, tsGet, hi]

lemma representsInt_e4CubeSeries (n : Nat) :
    RepresentsInt n (e4CubeSeries n) (e4FormalInt ^ 3) := by
  have he4 := representsInt_e4Series n
  simpa [e4CubeSeries, pow_succ, pow_two] using
    representsInt_mul (representsInt_mul he4 he4) he4

/--
The structural replacement for the 1765-term product computation.  Once the
positive coefficient list satisfies the first-order recurrence, uniqueness of
that recurrence forces its product with `Δ/q` to be `E₄³`.

The two Ramanujan identities are kept explicit here so this lemma can live on
the early (certificate) side of the import graph.  They are independent of the
1765 positive coefficients.
-/
theorem qCertificate41_auxiliary_product_of_positive_recurrence
    (hE4 : 3 * auxEulerDerivInt e4FormalInt =
      auxE2FormalInt * e4FormalInt - e6FormalInt)
    (hE6 : 2 * auxEulerDerivInt e6FormalInt =
      auxE2FormalInt * e6FormalInt - e4FormalInt ^ 2)
    (hC : PrefixEqInt 1765
      (e4FormalInt * auxEulerDerivInt positiveJRegularFormalInt)
      ((e4FormalInt - e6FormalInt) * positiveJRegularFormalInt)) :
    tsMul 1765 (deltaUnitSeries 1765) (jRegularSeries 1765) =
      e4CubeSeries 1765 := by
  have hprodODE := deltaMulFormalInt_euler hE4 hE6 hC
  have he4ODE := e4CubeFormalInt_euler hE4
  have ha0 : coeff 0 e4FormalInt = 1 := by
    simp [e4FormalInt]
  have hb0 :
      coeff 0 (auxE2FormalInt * e4FormalInt - e6FormalInt) = 0 := by
    simp [auxE2FormalInt, e4FormalInt, e6FormalInt]
  have hinitial :
      coeff 0 (auxDeltaUnitFormalInt * positiveJRegularFormalInt) =
        coeff 0 (e4FormalInt ^ 3) := by
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      auxDeltaUnitFormalInt_constantCoeff,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      positiveJRegularFormalInt_constantCoeff]
    simp [e4FormalInt]
  have hunique : PrefixEqInt 1765
      (auxDeltaUnitFormalInt * positiveJRegularFormalInt)
      (e4FormalInt ^ 3) :=
    satisfiesEulerODEInt_unique_prefix ha0 hb0 hinitial hprodODE he4ODE
  have hprodRep := representsInt_mul
    (representsInt_auxDeltaUnitSeries 1765)
    (representsInt_positiveJRegularSeries 1765)
  have he4Rep := representsInt_e4CubeSeries 1765
  apply Array.ext
  · exact hprodRep.1.trans he4Rep.1.symm
  · intro i hleft hright
    have hi : i < 1765 := by simpa [hprodRep.1] using hleft
    have hcoeff := hunique i hi
    rw [hprodRep.2 i hi, he4Rep.2 i hi] at hcoeff
    simpa [tsGet, hleft, hright] using hcoeff

/-- The product certificate follows from the positive recurrence alone. -/
theorem qCertificate41_auxiliary_product_of_positive_recurrence_complex
    (hC : PrefixEqInt 1765
      (e4FormalInt * auxEulerDerivInt positiveJRegularFormalInt)
      ((e4FormalInt - e6FormalInt) * positiveJRegularFormalInt)) :
    tsMul 1765 (deltaUnitSeries 1765) (jRegularSeries 1765) =
      e4CubeSeries 1765 := by
  have hCcomplex := positiveRecurrenceComplex_of_int hC
  have hprodODE := deltaMulFormalComplex_euler hCcomplex
  have he4ODE := e4CubeFormalComplex_euler
  have ha0 : coeff 0 auxE4FormalComplex = 1 := by
    rw [← auxE4FormalInt_map, PowerSeries.coeff_map]
    simp [e4FormalInt]
  have hb0 :
      coeff 0
        (auxE2FormalComplex * auxE4FormalComplex - auxE6FormalComplex) = 0 := by
    rw [← auxRamanujanFormal_E4_mul_three]
    rw [show (3 : PowerSeries ℂ) = PowerSeries.C (3 : ℂ) by
      exact (map_natCast (PowerSeries.C : ℂ →+* PowerSeries ℂ) 3).symm,
      PowerSeries.coeff_C_mul]
    simp [coeff_auxEulerDerivComplex]
  have hD0 : coeff 0 auxDeltaUnitFormalComplex = 1 := by
    rw [auxDeltaUnitFormalComplex, PowerSeries.coeff_map,
      auxDeltaUnitFormalInt_constantCoeff]
    simp
  have hC0 : coeff 0 positiveJRegularFormalComplex = 1 := by
    rw [positiveJRegularFormalComplex, PowerSeries.coeff_map,
      positiveJRegularFormalInt_constantCoeff]
    simp
  have hinitial :
      coeff 0
          (auxDeltaUnitFormalComplex * positiveJRegularFormalComplex) =
        coeff 0 (auxE4FormalComplex ^ 3) := by
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hD0,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hC0,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ha0]
    norm_num
  have hunique : PrefixEqComplex 1765
      (auxDeltaUnitFormalComplex * positiveJRegularFormalComplex)
      (auxE4FormalComplex ^ 3) :=
    satisfiesEulerODEComplex_unique_prefix ha0 hb0 hinitial hprodODE he4ODE
  have huniqueInt : PrefixEqInt 1765
      (auxDeltaUnitFormalInt * positiveJRegularFormalInt)
      (e4FormalInt ^ 3) := by
    intro i hi
    have hcoeff := hunique i hi
    rw [auxDeltaUnitFormalComplex, positiveJRegularFormalComplex,
      ← auxE4FormalInt_map, ← map_mul, ← map_pow,
      PowerSeries.coeff_map, PowerSeries.coeff_map] at hcoeff
    exact Int.cast_injective hcoeff
  have hprodRep := representsInt_mul
    (representsInt_auxDeltaUnitSeries 1765)
    (representsInt_positiveJRegularSeries 1765)
  have he4Rep := representsInt_e4CubeSeries 1765
  apply Array.ext
  · exact hprodRep.1.trans he4Rep.1.symm
  · intro i hleft hright
    have hi : i < 1765 := by simpa [hprodRep.1] using hleft
    have hcoeff := huniqueInt i hi
    rw [hprodRep.2 i hi, he4Rep.2 i hi] at hcoeff
    simpa [tsGet, hleft, hright] using hcoeff

end Submission.Helpers
