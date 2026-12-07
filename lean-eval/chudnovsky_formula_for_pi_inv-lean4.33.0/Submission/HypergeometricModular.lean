import Submission.Ramanujan
import Submission.Clausen

namespace Submission.Helpers

open Complex Filter Function PowerSeries UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm Real Topology

local notation "D" => Derivative.normalizedDerivOfComplex
local notation "q" => Function.Periodic.qParam

noncomputable def qEulerDeriv (f : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  PowerSeries.X * PowerSeries.derivative ℂ f

lemma coeff_qEulerDeriv (f : ℂ⟦X⟧) (n : ℕ) :
    coeff n (qEulerDeriv f) = (n : ℂ) * coeff n f := by
  cases n with
  | zero => simp [qEulerDeriv, PowerSeries.coeff_zero_X_mul]
  | succ n =>
      rw [qEulerDeriv, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative]
      push_cast
      ring

lemma normalizedDeriv_periodic {f : ℍ → ℂ}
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

lemma cuspFunction_normalizedDeriv_eventually
    {f : ℍ → ℂ} (hper : Periodic (f ∘ ofComplex) 1)
    (hf : MDiff f) (hbdd : IsBoundedAtImInfty f) :
    cuspFunction 1 (D f) =ᶠ[𝓝 (0 : ℂ)]
      fun x => x * deriv (cuspFunction 1 f) x := by
  have hDper := normalizedDeriv_periodic hper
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

lemma qExpansion_normalizedDeriv
    {f : ℍ → ℂ} (hper : Periodic (f ∘ ofComplex) 1)
    (hf : MDiff f) (hbdd : IsBoundedAtImInfty f) :
    qExpansion 1 (D f) = qEulerDeriv (qExpansion 1 f) := by
  have heq := cuspFunction_normalizedDeriv_eventually hper hf hbdd
  have hFanal := analyticAt_cuspFunction_zero one_pos hper hf hbdd
  ext n
  rw [qExpansion_coeff, coeff_qEulerDeriv, qExpansion_coeff]
  rw [heq.iteratedDeriv_eq n]
  cases n with
  | zero => simp
  | succ n =>
      have hid : ContDiffAt ℂ (n + 1) (fun x : ℂ => x) 0 := contDiffAt_id
      have hder : ContDiffAt ℂ (n + 1) (deriv (cuspFunction 1 f)) 0 :=
        hFanal.deriv.contDiffAt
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

noncomputable def e2Formal : ℂ⟦X⟧ :=
  qExpansion 1 EisensteinSeries.E2

lemma analyticAt_cuspFunction_E2 :
    AnalyticAt ℂ (cuspFunction 1 EisensteinSeries.E2) 0 :=
  analyticAt_cuspFunction_zero one_pos E2_periodic_comp_ofComplex
    E2_mdifferentiable E2_isBoundedAtImInfty

lemma qEulerDeriv_add (f g : ℂ⟦X⟧) :
    qEulerDeriv (f + g) = qEulerDeriv f + qEulerDeriv g := by
  simp [qEulerDeriv, mul_add]

lemma qEulerDeriv_sub (f g : ℂ⟦X⟧) :
    qEulerDeriv (f - g) = qEulerDeriv f - qEulerDeriv g := by
  simp [qEulerDeriv, mul_sub]

lemma qEulerDeriv_mul (f g : ℂ⟦X⟧) :
    qEulerDeriv (f * g) = qEulerDeriv f * g + f * qEulerDeriv g := by
  simp only [qEulerDeriv, Derivation.leibniz, smul_eq_mul]
  ring

lemma qEulerDeriv_pow (f : ℂ⟦X⟧) (n : ℕ) :
    qEulerDeriv (f ^ n) = n * f ^ (n - 1) * qEulerDeriv f := by
  unfold qEulerDeriv
  rw [PowerSeries.derivative_pow]
  ring

@[simp] lemma qEulerDeriv_C (c : ℂ) :
    qEulerDeriv (PowerSeries.C c) = 0 := by
  simp [qEulerDeriv]

lemma qEulerDeriv_X : qEulerDeriv (PowerSeries.X : ℂ⟦X⟧) = PowerSeries.X := by
  simp [qEulerDeriv]

lemma ramanujanFormal_E4 :
    qEulerDeriv e4Formal =
      PowerSeries.C (1 / 3 : ℂ) * (e2Formal * e4Formal - e6Formal) := by
  have hqD := qExpansion_normalizedDeriv
    (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄
      one_mem_strictPeriods_SL) ModularForm.E₄.holo'
    (ModularFormClass.bdd_at_infty ModularForm.E₄)
  rw [qExpansion_E4_eq_e4Formal] at hqD
  have hfun : D ModularForm.E₄ =
      (1 / 3 : ℂ) • (EisensteinSeries.E2 * ModularForm.E₄ - ModularForm.E₆) := by
    funext z
    rw [Pi.smul_apply]
    change D ModularForm.E₄ z =
      (1 / 3 : ℂ) * (EisensteinSeries.E2 z * ModularForm.E₄ z - ModularForm.E₆ z)
    rw [ramanujan_E4]
    ring
  have hq := congrArg (qExpansion 1) hfun
  have hE4anal := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄
    one_pos one_mem_strictPeriods_SL
  have hE6anal := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₆
    one_pos one_mem_strictPeriods_SL
  have hmulAnal : AnalyticAt ℂ
      (cuspFunction 1 (EisensteinSeries.E2 * ModularForm.E₄)) 0 := by
    rw [cuspFunction_mul analyticAt_cuspFunction_E2.continuousAt hE4anal.continuousAt]
    exact analyticAt_cuspFunction_E2.mul hE4anal
  have hsubAnal : AnalyticAt ℂ
      (cuspFunction 1 (EisensteinSeries.E2 * ModularForm.E₄ - ModularForm.E₆)) 0 := by
    rw [cuspFunction_sub hmulAnal.continuousAt hE6anal.continuousAt]
    exact hmulAnal.sub hE6anal
  change qExpansion 1 (D ModularForm.E₄) = qExpansion 1
    ((1 / 3 : ℂ) • (EisensteinSeries.E2 * ModularForm.E₄ - ModularForm.E₆)) at hq
  rw [qExpansion_smul hsubAnal, qExpansion_sub hmulAnal hE6anal,
    qExpansion_mul analyticAt_cuspFunction_E2 hE4anal,
    qExpansion_E4_eq_e4Formal, qExpansion_E6_eq_e6Formal] at hq
  change qExpansion 1 (D ModularForm.E₄) =
    (1 / 3 : ℂ) • (e2Formal * e4Formal - e6Formal) at hq
  rw [hqD] at hq
  simpa [PowerSeries.smul_eq_C_mul] using hq

lemma ramanujanFormal_E6 :
    qEulerDeriv e6Formal =
      PowerSeries.C (1 / 2 : ℂ) * (e2Formal * e6Formal - e4Formal ^ 2) := by
  have hqD := qExpansion_normalizedDeriv
    (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₆
      one_mem_strictPeriods_SL) ModularForm.E₆.holo'
    (ModularFormClass.bdd_at_infty ModularForm.E₆)
  rw [qExpansion_E6_eq_e6Formal] at hqD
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
    rw [cuspFunction_mul analyticAt_cuspFunction_E2.continuousAt hE6anal.continuousAt]
    exact analyticAt_cuspFunction_E2.mul hE6anal
  have hpowAnal : AnalyticAt ℂ
      (cuspFunction 1 ((ModularForm.E₄ : ℍ → ℂ) ^ 2)) 0 := by
    rw [show ((ModularForm.E₄ : ℍ → ℂ) ^ 2) =
      (ModularForm.E₄ : ℍ → ℂ) * ModularForm.E₄ by funext z; simp [pow_two]]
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
    qExpansion_mul analyticAt_cuspFunction_E2 hE6anal] at hq
  have hqpow : qExpansion 1 ((ModularForm.E₄ : ℍ → ℂ) ^ 2) =
      qExpansion 1 (ModularForm.E₄ : ℍ → ℂ) ^ 2 := by
    rw [show ((ModularForm.E₄ : ℍ → ℂ) ^ 2) =
      (ModularForm.E₄ : ℍ → ℂ) * ModularForm.E₄ by funext z; simp [pow_two]]
    rw [qExpansion_mul hE4anal hE4anal]
    simp [pow_two]
  rw [hqpow, qExpansion_E4_eq_e4Formal, qExpansion_E6_eq_e6Formal] at hq
  change qExpansion 1 (D ModularForm.E₆) =
    (1 / 2 : ℂ) • (e2Formal * e6Formal - e4Formal ^ 2) at hq
  rw [hqD] at hq
  simpa [PowerSeries.smul_eq_C_mul] using hq

lemma ramanujanFormal_E2 :
    qEulerDeriv e2Formal =
      PowerSeries.C (1 / 12 : ℂ) * (e2Formal ^ 2 - e4Formal) := by
  have hqD := qExpansion_normalizedDeriv E2_periodic_comp_ofComplex
    E2_mdifferentiable E2_isBoundedAtImInfty
  change qExpansion 1 (D EisensteinSeries.E2) = qEulerDeriv e2Formal at hqD
  have hfun : D EisensteinSeries.E2 =
      (1 / 12 : ℂ) • (EisensteinSeries.E2 ^ 2 - ModularForm.E₄) := by
    funext z
    rw [Pi.smul_apply]
    change D EisensteinSeries.E2 z =
      (1 / 12 : ℂ) * (EisensteinSeries.E2 z ^ 2 - ModularForm.E₄ z)
    rw [ramanujan_E2]
    ring
  have hq := congrArg (qExpansion 1) hfun
  have hE4anal := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄
    one_pos one_mem_strictPeriods_SL
  have hpowAnal : AnalyticAt ℂ
      (cuspFunction 1 (EisensteinSeries.E2 ^ 2)) 0 := by
    rw [show (EisensteinSeries.E2 ^ 2 : ℍ → ℂ) =
      EisensteinSeries.E2 * EisensteinSeries.E2 by funext z; simp [pow_two]]
    rw [cuspFunction_mul analyticAt_cuspFunction_E2.continuousAt
      analyticAt_cuspFunction_E2.continuousAt]
    simpa [pow_two] using analyticAt_cuspFunction_E2.mul analyticAt_cuspFunction_E2
  have hsubAnal : AnalyticAt ℂ
      (cuspFunction 1 (EisensteinSeries.E2 ^ 2 - ModularForm.E₄)) 0 := by
    rw [cuspFunction_sub hpowAnal.continuousAt hE4anal.continuousAt]
    exact hpowAnal.sub hE4anal
  change qExpansion 1 (D EisensteinSeries.E2) = qExpansion 1
    ((1 / 12 : ℂ) • (EisensteinSeries.E2 ^ 2 - ModularForm.E₄)) at hq
  rw [qExpansion_smul hsubAnal, qExpansion_sub hpowAnal hE4anal] at hq
  rw [show qExpansion 1 (EisensteinSeries.E2 ^ 2) = e2Formal ^ 2 by
    rw [show (EisensteinSeries.E2 ^ 2 : ℍ → ℂ) =
      EisensteinSeries.E2 * EisensteinSeries.E2 by funext z; simp [pow_two]]
    rw [qExpansion_mul analyticAt_cuspFunction_E2 analyticAt_cuspFunction_E2]
    simp [e2Formal, pow_two], qExpansion_E4_eq_e4Formal] at hq
  rw [hqD] at hq
  simpa [PowerSeries.smul_eq_C_mul] using hq

@[simp] lemma constantCoeff_e4Formal :
    PowerSeries.constantCoeff e4Formal = 1 := by
  simp [e4Formal]

@[simp] lemma constantCoeff_e6Formal :
    PowerSeries.constantCoeff e6Formal = 1 := by
  simp [e6Formal]

noncomputable def deltaFormal : ℂ⟦X⟧ :=
  PowerSeries.X * deltaUnitFormal

lemma deltaFormal_eq :
    deltaFormal = PowerSeries.C (1728 : ℂ)⁻¹ *
      (e4Formal ^ 3 - e6Formal ^ 2) := by
  rw [deltaFormal, X_mul_deltaUnitFormal, PowerSeries.smul_eq_C_mul]
  simp [deltaNumeratorFormal, e4CubeFormal]

@[simp] lemma constantCoeff_deltaFormal :
    PowerSeries.constantCoeff deltaFormal = 0 := by
  simp [deltaFormal]

lemma coeff_one_deltaFormal : PowerSeries.coeff 1 deltaFormal = 1 := by
  rw [deltaFormal, PowerSeries.coeff_succ_X_mul]
  simpa [PowerSeries.coeff_zero_eq_constantCoeff] using
    deltaUnitFormal_constantCoeff

noncomputable def oneOverJFormal : ℂ⟦X⟧ :=
  deltaFormal * e4Formal⁻¹ ^ 3

@[simp] lemma constantCoeff_oneOverJFormal :
    PowerSeries.constantCoeff oneOverJFormal = 0 := by
  simp [oneOverJFormal]

lemma coeff_one_oneOverJFormal : PowerSeries.coeff 1 oneOverJFormal = 1 := by
  rw [oneOverJFormal, PowerSeries.coeff_one_mul]
  simp [coeff_one_deltaFormal]

lemma e4Formal_mul_inv : e4Formal * e4Formal⁻¹ = 1 := by
  exact PowerSeries.mul_inv_cancel e4Formal (by simp)

lemma e6Formal_mul_inv : e6Formal * e6Formal⁻¹ = 1 := by
  exact PowerSeries.mul_inv_cancel e6Formal (by simp)

lemma qEulerDeriv_inv (f : ℂ⟦X⟧) :
    qEulerDeriv f⁻¹ = -f⁻¹ ^ 2 * qEulerDeriv f := by
  rw [qEulerDeriv, PowerSeries.derivative_inv', qEulerDeriv]
  ring

lemma qEulerDeriv_deltaFormal :
    qEulerDeriv deltaFormal = e2Formal * deltaFormal := by
  rw [deltaFormal_eq, qEulerDeriv_mul, qEulerDeriv_C,
    zero_mul, zero_add, qEulerDeriv_sub, qEulerDeriv_pow,
    qEulerDeriv_pow, ramanujanFormal_E4, ramanujanFormal_E6]
  norm_num [← map_mul]
  have hthird :
      PowerSeries.C (1 / 3 : ℂ) * (3 : ℂ⟦X⟧) = 1 := by
    rw [show (3 : ℂ⟦X⟧) = PowerSeries.C (3 : ℂ) by
      exact (map_natCast (PowerSeries.C : ℂ →+* ℂ⟦X⟧) 3).symm, ← map_mul]
    norm_num
  have hhalf :
      PowerSeries.C (1 / 2 : ℂ) * (2 : ℂ⟦X⟧) = 1 := by
    rw [show (2 : ℂ⟦X⟧) = PowerSeries.C (2 : ℂ) by
      exact (map_natCast (PowerSeries.C : ℂ →+* ℂ⟦X⟧) 2).symm, ← map_mul]
    norm_num
  calc
    _ = -(PowerSeries.C (1 / 1728 : ℂ) * e4Formal ^ 2 * e6Formal *
          (PowerSeries.C (1 / 3 : ℂ) * 3)) +
        PowerSeries.C (1 / 1728 : ℂ) * e4Formal ^ 2 * e6Formal *
          (PowerSeries.C (1 / 2 : ℂ) * 2) +
        PowerSeries.C (1 / 1728 : ℂ) * e4Formal ^ 3 * e2Formal *
          (PowerSeries.C (1 / 3 : ℂ) * 3) -
        PowerSeries.C (1 / 1728 : ℂ) * e2Formal * e6Formal ^ 2 *
          (PowerSeries.C (1 / 2 : ℂ) * 2) := by ring
    _ = _ := by rw [hthird, hhalf]; ring

lemma qEulerDeriv_oneOverJFormal :
    qEulerDeriv oneOverJFormal =
      oneOverJFormal * e6Formal * e4Formal⁻¹ := by
  rw [oneOverJFormal, qEulerDeriv_mul, qEulerDeriv_pow,
    qEulerDeriv_inv, qEulerDeriv_deltaFormal, ramanujanFormal_E4]
  norm_num
  have hcancel : e4Formal * e4Formal⁻¹ ^ 4 = e4Formal⁻¹ ^ 3 := by
    calc
      e4Formal * e4Formal⁻¹ ^ 4 =
          (e4Formal * e4Formal⁻¹) * e4Formal⁻¹ ^ 3 := by ring
      _ = e4Formal⁻¹ ^ 3 := by rw [e4Formal_mul_inv]; simp
  calc
    e2Formal * deltaFormal * e4Formal⁻¹ ^ 3 +
          -(deltaFormal *
            (3 * e4Formal⁻¹ ^ 2 *
              (e4Formal⁻¹ ^ 2 *
                (PowerSeries.C (1 / 3 : ℂ) *
                  (e2Formal * e4Formal - e6Formal))))) =
        deltaFormal *
          (e2Formal * e4Formal⁻¹ ^ 3 -
            e2Formal * (e4Formal * e4Formal⁻¹ ^ 4) +
            e6Formal * e4Formal⁻¹ ^ 4) := by
              norm_num
              have hthird :
                  PowerSeries.C (1 / 3 : ℂ) * (3 : ℂ⟦X⟧) = 1 := by
                rw [show (3 : ℂ⟦X⟧) = PowerSeries.C (3 : ℂ) by
                  exact (map_natCast (PowerSeries.C : ℂ →+* ℂ⟦X⟧) 3).symm,
                    ← map_mul]
                norm_num
              calc
                _ = e2Formal * deltaFormal * e4Formal⁻¹ ^ 3 -
                      e2Formal * deltaFormal * e4Formal⁻¹ ^ 4 * e4Formal *
                        (PowerSeries.C (1 / 3 : ℂ) * 3) +
                      deltaFormal * e4Formal⁻¹ ^ 4 * e6Formal *
                        (PowerSeries.C (1 / 3 : ℂ) * 3) := by ring
                _ = _ := by rw [hthird]; ring
    _ = deltaFormal * e4Formal⁻¹ ^ 3 * e6Formal * e4Formal⁻¹ := by
      rw [hcancel]
      ring

end Submission.Helpers
