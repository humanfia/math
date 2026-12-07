import Mathlib
import Mathlib.NumberTheory.ModularForms.Derivative

namespace Submission.Helpers

open Complex Filter Function UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm Real Topology

local notation "D" => Derivative.normalizedDerivOfComplex
local notation "q" => Function.Periodic.qParam

lemma deriv_qParam_one (z : ℂ) :
    deriv (q 1) z = 2 * Real.pi * Complex.I * q 1 z := by
  change deriv (fun w : ℂ => exp (2 * Real.pi * Complex.I * w / 1)) z = _
  have hinner : HasDerivAt (fun w : ℂ => 2 * Real.pi * Complex.I * w / 1)
      (2 * Real.pi * Complex.I / 1) z := by
    simpa [id_eq, mul_assoc] using
      (hasDerivAt_id z).const_mul (2 * (Real.pi : ℂ) * Complex.I)
  have h := (Complex.hasDerivAt_exp (2 * Real.pi * Complex.I * z / 1)).comp z hinner
  rw [show deriv (fun w : ℂ => exp (2 * Real.pi * Complex.I * w / 1)) z =
      exp (2 * Real.pi * Complex.I * z / 1) *
        (2 * Real.pi * Complex.I / 1) by exact h.deriv]
  simp [Function.Periodic.qParam]
  ring

lemma normalizedDeriv_eq_q_mul_deriv_cuspFunction
    {f : ℍ → ℂ} (hper : Periodic (f ∘ ofComplex) 1) (hf : MDiff f) (z : ℍ) :
    D f z = q 1 (z : ℂ) * deriv (cuspFunction 1 f) (q 1 (z : ℂ)) := by
  have hzDiff : DifferentiableAt ℂ (f ∘ ofComplex) (z : ℂ) :=
    mdifferentiableAt_iff.mp (hf z)
  have hcusp : DifferentiableAt ℂ (cuspFunction 1 f) (q 1 (z : ℂ)) :=
    hper.differentiableAt_cuspFunction one_ne_zero hzDiff
  have heq :
      (f ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)]
        cuspFunction 1 f ∘ q 1 := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    change f (ofComplex w) = cuspFunction 1 f (q 1 w)
    rw [ofComplex_apply_of_im_pos hw]
    exact (eq_cuspFunction ⟨w, hw⟩ one_ne_zero hper).symm
  rw [Derivative.normalizedDerivOfComplex, heq.deriv_eq,
    deriv_comp (x := (z : ℂ)) hcusp (by fun_prop), deriv_qParam_one]
  simp [Function.Periodic.qParam]
  field_simp [Real.pi_ne_zero]
  rw [Complex.I_sq]
  ring

lemma tendsto_normalizedDeriv_atImInfty_zero
    {f : ℍ → ℂ} (hper : Periodic (f ∘ ofComplex) 1)
    (hf : MDiff f) (hbdd : IsBoundedAtImInfty f) :
    Tendsto (D f) atImInfty (𝓝 0) := by
  have hanal := analyticAt_cuspFunction_zero one_pos hper hf hbdd
  have hderiv :
      Tendsto (fun z : ℍ => deriv (cuspFunction 1 f) (q 1 (z : ℂ)))
        atImInfty (𝓝 (deriv (cuspFunction 1 f) 0)) :=
    hanal.deriv.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)
  convert (qParam_tendsto_atImInfty one_pos).mul hderiv using 1
  · funext z
    exact normalizedDeriv_eq_q_mul_deriv_cuspFunction hper hf z
  · simp

lemma tendsto_modularForm_atImInfty
    {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    Tendsto f atImInfty (𝓝 (valueAtInfty f)) := by
  have hanal := ModularFormClass.analyticAt_cuspFunction_zero f one_pos
    one_mem_strictPeriods_SL
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex f
    one_mem_strictPeriods_SL
  have h := hanal.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)
  rw [cuspFunction_apply_zero one_pos hanal hper] at h
  refine h.congr' ?_
  filter_upwards with z
  exact SlashInvariantFormClass.eq_cuspFunction f z
    one_mem_strictPeriods_SL one_ne_zero

lemma sigma_one_pnat_le_sq (n : ℕ+) :
    (ArithmeticFunction.sigma 1 n : ℝ) ≤ (n : ℝ) ^ 2 := by
  exact_mod_cast ArithmeticFunction.sigma_le_pow_succ 1 n

lemma summable_sigma_one_geometric :
    Summable (fun n : ℕ+ => (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (n : ℕ)) := by
  exact (summable_pow_mul_geometric_of_norm_lt_one 2
    (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).subtype _

lemma tendsto_E2_atImInfty :
    Tendsto EisensteinSeries.E2 atImInfty (𝓝 1) := by
  let Q : ℍ → ℂ := fun z => q 1 (z : ℂ)
  have hQ : Tendsto Q atImInfty (𝓝 0) := qParam_tendsto_atImInfty one_pos
  have hQnorm : Tendsto (fun z => ‖Q z‖) atImInfty (𝓝 0) :=
    by simpa [Function.comp_def] using (continuous_norm.tendsto 0).comp hQ
  have hsmall : ∀ᶠ z in atImInfty, ‖Q z‖ ≤ (1 / 2 : ℝ) :=
    ((tendsto_order.1 hQnorm).2 (1 / 2 : ℝ) (by norm_num)).mono fun _ hz => hz.le
  have hterm (n : ℕ+) :
      Tendsto (fun z : ℍ => (ArithmeticFunction.sigma 1 n : ℂ) * Q z ^ (n : ℕ))
        atImInfty (𝓝 0) := by
    convert tendsto_const_nhds.mul (hQ.pow (n : ℕ)) using 1
    all_goals simp
  have hbound : ∀ᶠ z in atImInfty, ∀ n : ℕ+,
      ‖(ArithmeticFunction.sigma 1 n : ℂ) * Q z ^ (n : ℕ)‖ ≤
        (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (n : ℕ) := by
    filter_upwards [hsmall] with z hz n
    simp only [norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul (sigma_one_pnat_le_sq n)
      (pow_le_pow_left₀ (norm_nonneg _) hz _) (pow_nonneg (by norm_num) _) (by positivity)
  have hsum := tendsto_tsum_of_dominated_convergence summable_sigma_one_geometric hterm hbound
  simp only [tsum_zero] at hsum
  have hout :
      Tendsto (fun z : ℍ => (1 : ℂ) - 24 *
        ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℂ) * Q z ^ (n : ℕ))
        atImInfty (𝓝 ((1 : ℂ) - 24 * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hsum)
  convert hout using 1
  · funext z
    rw [EisensteinSeries.E2_eq_tsum_cexp]
    simp [Q, Function.Periodic.qParam]
  · norm_num

lemma E2_isBoundedAtImInfty : IsBoundedAtImInfty EisensteinSeries.E2 := by
  have hzero : ZeroAtFilter atImInfty (fun z => EisensteinSeries.E2 z - 1) :=
    by simpa [ZeroAtFilter] using tendsto_E2_atImInfty.sub_const 1
  have hb := hzero.boundedAtFilter.add (const_boundedAtFilter atImInfty (1 : ℂ))
  rw [show EisensteinSeries.E2 =
      (fun z => EisensteinSeries.E2 z - 1) + (fun _ => (1 : ℂ)) by
    funext z
    simp]
  exact hb

lemma qParam_one_add_one (w : ℂ) : q 1 (w + 1) = q 1 w := by
  rw [Function.Periodic.qParam, Function.Periodic.qParam]
  norm_num
  rw [show 2 * Real.pi * Complex.I * (w + 1) =
      2 * Real.pi * Complex.I * w + 2 * Real.pi * Complex.I by ring]
  rw [Complex.exp_add, Complex.exp_two_pi_mul_I]
  simp

lemma E2_periodic_comp_ofComplex :
    Periodic (EisensteinSeries.E2 ∘ ofComplex) 1 := by
  intro w
  by_cases hw : 0 < w.im
  · have hw' : 0 < (w + 1).im := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw,
      ofComplex_apply_of_im_pos hw']
    rw [EisensteinSeries.E2_eq_tsum_cexp, EisensteinSeries.E2_eq_tsum_cexp]
    have hq : q 1 ((⟨w + 1, hw'⟩ : ℍ) : ℂ) =
        q 1 ((⟨w, hw⟩ : ℍ) : ℂ) := by
      simpa using qParam_one_add_one w
    simp [Function.Periodic.qParam] at hq
    rw [hq]
  · have hw0 : w.im ≤ 0 := le_of_not_gt hw
    have hw0' : (w + 1).im ≤ 0 := by simpa using hw0
    simp [Function.comp_apply, ofComplex_apply_of_im_nonpos hw0,
      ofComplex_apply_of_im_nonpos hw0']

lemma boundedAtFilter_of_tendsto {α β : Type*} [NormedAddCommGroup β]
    {l : Filter α} {f : α → β} {c : β} (h : Tendsto f l (𝓝 c)) :
    BoundedAtFilter l f := by
  have hzero : ZeroAtFilter l (fun x => f x - c) := by
    simpa [ZeroAtFilter] using h.sub_const c
  rw [show f = (fun x => f x - c) + (fun _ => c) by
    funext x
    simp]
  exact hzero.boundedAtFilter.add (const_boundedAtFilter l c)

lemma valueAtInfty_E4 : valueAtInfty ModularForm.E₄ = 1 := by
  have h := qExpansion_coeff_zero (f := (ModularForm.E₄ : ℍ → ℂ)) one_pos
    (ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄ one_pos
      one_mem_strictPeriods_SL)
    (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄
      one_mem_strictPeriods_SL)
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num) ⟨2, rfl⟩] at h
  simpa using h.symm

lemma valueAtInfty_E6 : valueAtInfty ModularForm.E₆ = 1 := by
  have h := qExpansion_coeff_zero (f := (ModularForm.E₆ : ℍ → ℂ)) one_pos
    (ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₆ one_pos
      one_mem_strictPeriods_SL)
    (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₆
      one_mem_strictPeriods_SL)
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num) ⟨3, rfl⟩] at h
  simpa using h.symm

lemma normalizedDeriv_transform_nat (n : ℕ) (f : ModularForm 𝒮ℒ (n : ℤ))
    (γ : SL(2, ℤ)) (z : ℍ) :
    D f (γ • z) / UpperHalfPlane.denom γ z ^ (n + 2) =
      D f z - (n : ℂ) * Complex.I * (γ 1 0 : ℂ) /
        (2 * Real.pi * UpperHalfPlane.denom γ z) * f z := by
  let g : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ
  let m : ℂ → ℂ := fun w => ((g • ofComplex w : ℍ) : ℂ)
  have hgdet_eq : g.val.det = 1 := by
    change g.det.val = 1
    rw [show g.det = 1 by simp [g]]
    rfl
  have hgdet : 0 < g.val.det := by
    rw [hgdet_eq]
    norm_num
  have houter : DifferentiableAt ℂ (f ∘ ofComplex) (m z) := by
    simpa [m] using mdifferentiableAt_iff.mp (f.holo' (g • z))
  have hinner : DifferentiableAt ℂ m (z : ℂ) := by
    simpa [m] using (UpperHalfPlane.analyticAt_smul hgdet z).differentiableAt
  have hfz : DifferentiableAt ℂ (f ∘ ofComplex) (z : ℂ) :=
    mdifferentiableAt_iff.mp (f.holo' z)
  have hdenom : DifferentiableAt ℂ (fun w : ℂ => UpperHalfPlane.denom g w) (z : ℂ) := by
    change DifferentiableAt ℂ
      (fun w : ℂ => (g 1 0 : ℂ) * w + (g 1 1 : ℂ)) (z : ℂ)
    fun_prop
  have heq :
      ((f ∘ ofComplex) ∘ m) =ᶠ[𝓝 (z : ℂ)]
        fun w => UpperHalfPlane.denom g w ^ n * (f ∘ ofComplex) w := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    change f (ofComplex (m w)) = UpperHalfPlane.denom g w ^ n * f (ofComplex w)
    have hwof : ofComplex w = (⟨w, hw⟩ : ℍ) := by
      apply UpperHalfPlane.ext
      simp [ofComplex_apply_of_im_pos hw]
    rw [hwof]
    have hm : ofComplex (m w) = g • (⟨w, hw⟩ : ℍ) := by
      rw [show m w = ((g • (⟨w, hw⟩ : ℍ) : ℍ) : ℂ) by
        simp [m, hwof]]
      simp
    rw [hm]
    simpa [g, zpow_natCast] using
      (SlashInvariantForm.slash_action_eqn'' f
        (show g ∈ 𝒮ℒ by exact ⟨γ, rfl⟩) (⟨w, hw⟩ : ℍ))
  have hderiv := heq.deriv_eq
  rw [deriv_comp (x := (z : ℂ)) houter hinner] at hderiv
  change deriv (f ∘ ofComplex) (m z) * deriv m z =
    deriv (((fun w : ℂ => UpperHalfPlane.denom g w) ^ n) *
      (f ∘ ofComplex)) z at hderiv
  rw [deriv_mul (hdenom.pow n) hfz, deriv_pow hdenom n] at hderiv
  have hmderiv : deriv m (z : ℂ) =
      1 / UpperHalfPlane.denom g z ^ 2 := by
    have h := UpperHalfPlane.deriv_smul hgdet z
    rw [hgdet_eq] at h
    simpa [m] using h
  rw [hmderiv] at hderiv
  have hdenomDeriv :
      deriv (fun w : ℂ => UpperHalfPlane.denom g w) (z : ℂ) = (g 1 0 : ℂ) := by
    simp [UpperHalfPlane.denom]
  rw [hdenomDeriv] at hderiv
  simp only [Function.comp_apply] at hderiv
  simp [m] at hderiv
  change deriv (f ∘ ofComplex) ((g • z : ℍ) : ℂ) *
      (UpperHalfPlane.denom g z ^ 2)⁻¹ =
    (n : ℂ) * UpperHalfPlane.denom g z ^ (n - 1) * (g 1 0 : ℂ) * f z +
      UpperHalfPlane.denom g z ^ n * deriv (f ∘ ofComplex) z at hderiv
  change (2 * Real.pi * Complex.I)⁻¹ *
      deriv (f ∘ ofComplex) ((g • z : ℍ) : ℂ) /
        UpperHalfPlane.denom g z ^ (n + 2) =
    (2 * Real.pi * Complex.I)⁻¹ * deriv (f ∘ ofComplex) z -
      (n : ℂ) * Complex.I * (g 1 0 : ℂ) /
        (2 * Real.pi * UpperHalfPlane.denom g z) * f z
  have hd : UpperHalfPlane.denom g z ≠ 0 := UpperHalfPlane.denom_ne_zero g z
  cases n with
  | zero =>
      norm_num at hderiv ⊢
      simpa [div_eq_mul_inv, mul_assoc] using
        congrArg (fun u : ℂ => (2 * Real.pi * Complex.I)⁻¹ * u) hderiv
  | succ n =>
      simp only [Nat.cast_succ, Nat.succ_sub_one] at hderiv
      field_simp [hd] at hderiv
      rw [hderiv]
      field_simp [hd, Real.pi_ne_zero]
      rw [Complex.I_sq]
      simp only [pow_add, pow_one]
      push_cast
      ring

lemma E2_transform (γ : SL(2, ℤ)) (z : ℍ) :
    EisensteinSeries.E2 (γ • z) / UpperHalfPlane.denom γ z ^ 2 =
      EisensteinSeries.E2 z - 6 * Complex.I * (γ 1 0 : ℂ) /
        (Real.pi * UpperHalfPlane.denom γ z) := by
  let g : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ
  change EisensteinSeries.E2 (g • z) / UpperHalfPlane.denom g z ^ 2 =
    EisensteinSeries.E2 z - 6 * Complex.I * (g 1 0 : ℂ) /
      (Real.pi * UpperHalfPlane.denom g z)
  have h := congrFun (EisensteinSeries.E2_slash_action γ) z
  rw [ModularForm.SL_slash_apply] at h
  change EisensteinSeries.E2 (g • z) * UpperHalfPlane.denom g z ^ (-2 : ℤ) =
    EisensteinSeries.E2 z -
      (1 / (2 * riemannZeta 2)) *
        ((2 * Real.pi * Complex.I * (g 1 0 : ℂ)) /
          UpperHalfPlane.denom g z) at h
  rw [riemannZeta_two] at h
  rw [show UpperHalfPlane.denom g z ^ (-2 : ℤ) =
      (UpperHalfPlane.denom g z ^ 2)⁻¹ by
    rw [zpow_neg]
    rfl] at h
  change EisensteinSeries.E2 (g • z) / UpperHalfPlane.denom g z ^ 2 = _ at h
  have hd : UpperHalfPlane.denom g z ≠ 0 := UpperHalfPlane.denom_ne_zero g z
  convert h using 1
  field_simp [hd, Real.pi_ne_zero]

lemma serreDerivative_transform_nat (n : ℕ) (f : ModularForm 𝒮ℒ (n : ℤ))
    (γ : SL(2, ℤ)) (z : ℍ) :
    Derivative.serreDerivative (n : ℂ) f (γ • z) /
        UpperHalfPlane.denom γ z ^ (n + 2) =
      Derivative.serreDerivative (n : ℂ) f z := by
  let g : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ
  change Derivative.serreDerivative (n : ℂ) f (g • z) /
      UpperHalfPlane.denom g z ^ (n + 2) =
    Derivative.serreDerivative (n : ℂ) f z
  have hD := normalizedDeriv_transform_nat n f γ z
  have hE2 := E2_transform γ z
  have hF := SlashInvariantForm.slash_action_eqn'' f
    (show g ∈ 𝒮ℒ by exact ⟨γ, rfl⟩) z
  change D f (g • z) / UpperHalfPlane.denom g z ^ (n + 2) =
    D f z - (n : ℂ) * Complex.I * (g 1 0 : ℂ) /
      (2 * Real.pi * UpperHalfPlane.denom g z) * f z at hD
  change EisensteinSeries.E2 (g • z) / UpperHalfPlane.denom g z ^ 2 =
    EisensteinSeries.E2 z - 6 * Complex.I * (g 1 0 : ℂ) /
      (Real.pi * UpperHalfPlane.denom g z) at hE2
  have hd : UpperHalfPlane.denom g z ≠ 0 := UpperHalfPlane.denom_ne_zero g z
  have hE2' : EisensteinSeries.E2 (g • z) =
      UpperHalfPlane.denom g z ^ 2 *
        (EisensteinSeries.E2 z - 6 * Complex.I * (g 1 0 : ℂ) /
          (Real.pi * UpperHalfPlane.denom g z)) := by
    have := (div_eq_iff (pow_ne_zero 2 hd)).mp hE2
    linear_combination this
  have hF' : f (g • z) = UpperHalfPlane.denom g z ^ n * f z := by
    simpa [zpow_natCast] using hF
  have hproduct :
      EisensteinSeries.E2 (g • z) * f (g • z) /
          UpperHalfPlane.denom g z ^ (n + 2) =
        (EisensteinSeries.E2 z - 6 * Complex.I * (g 1 0 : ℂ) /
          (Real.pi * UpperHalfPlane.denom g z)) * f z := by
    rw [hE2', hF']
    field_simp [hd]
    simp only [pow_add]
    ring
  change (D f (g • z) - (n : ℂ) * 12⁻¹ *
      EisensteinSeries.E2 (g • z) * f (g • z)) /
        UpperHalfPlane.denom g z ^ (n + 2) =
    D f z - (n : ℂ) * 12⁻¹ * EisensteinSeries.E2 z * f z
  rw [sub_div, hD]
  rw [show (n : ℂ) * 12⁻¹ * EisensteinSeries.E2 (g • z) * f (g • z) /
      UpperHalfPlane.denom g z ^ (n + 2) =
      (n : ℂ) * 12⁻¹ *
        (EisensteinSeries.E2 (g • z) * f (g • z) /
          UpperHalfPlane.denom g z ^ (n + 2)) by ring]
  rw [hproduct]
  ring

lemma serreDerivative_slash_nat (n : ℕ) (f : ModularForm 𝒮ℒ (n : ℤ))
    (γ : SL(2, ℤ)) :
    Derivative.serreDerivative (n : ℂ) f ∣[((n + 2 : ℕ) : ℤ)] γ =
      Derivative.serreDerivative (n : ℂ) f := by
  ext z
  rw [ModularForm.SL_slash_apply]
  rw [show UpperHalfPlane.denom γ z ^ (-((n + 2 : ℕ) : ℤ)) =
      (UpperHalfPlane.denom γ z ^ (n + 2))⁻¹ by
    rw [zpow_neg, zpow_natCast]]
  simpa [div_eq_mul_inv] using serreDerivative_transform_nat n f γ z

lemma tendsto_serreDerivative_atImInfty (n : ℕ)
    (f : ModularForm 𝒮ℒ (n : ℤ)) :
    Tendsto (Derivative.serreDerivative (n : ℂ) f) atImInfty
      (𝓝 (-(n : ℂ) * 12⁻¹ * valueAtInfty f)) := by
  have hD := tendsto_normalizedDeriv_atImInfty_zero
    (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)
    f.holo' (ModularFormClass.bdd_at_infty f)
  have hf := tendsto_modularForm_atImInfty f
  have hproduct := tendsto_E2_atImInfty.mul hf
  have hscaled : Tendsto
      (fun z => (n : ℂ) * 12⁻¹ * (EisensteinSeries.E2 z * f z)) atImInfty
      (𝓝 ((n : ℂ) * 12⁻¹ * (1 * valueAtInfty f))) :=
    tendsto_const_nhds.mul hproduct
  convert hD.sub hscaled using 1
  · funext z
    simp [Derivative.serreDerivative, mul_assoc]
  · simp

noncomputable def serreDerivativeFormNat (n : ℕ)
    (f : ModularForm 𝒮ℒ (n : ℤ)) : ModularForm 𝒮ℒ ((n + 2 : ℕ) : ℤ) where
  toFun := Derivative.serreDerivative (n : ℂ) f
  slash_action_eq' g hg := by
    obtain ⟨γ, rfl⟩ := hg
    change Derivative.serreDerivative (n : ℂ) f ∣[((n + 2 : ℕ) : ℤ)] γ = _
    exact serreDerivative_slash_nat n f γ
  holo' := Derivative.serreDerivative_mdifferentiable (n : ℂ) f.holo'
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [serreDerivative_slash_nat]
    exact boundedAtFilter_of_tendsto (tendsto_serreDerivative_atImInfty n f)

lemma levelOne_eq_zero_of_valueAtInfty {k : ℕ} (hk : k < 12)
    (f : ModularForm 𝒮ℒ (k : ℤ)) (hvalue : valueAtInfty f = 0) : f = 0 := by
  have hcoeff : (qExpansion 1 f).coeff 0 = 0 := by
    rw [qExpansion_coeff_zero one_pos
      (ModularFormClass.analyticAt_cuspFunction_zero f one_pos
        one_mem_strictPeriods_SL)
      (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)]
    exact hvalue
  let cf : CuspForm 𝒮ℒ (k : ℤ) := ModularForm.toCuspForm f hcoeff
  have hcf : cf = 0 :=
    rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve
      (by exact_mod_cast hk)) cf
  ext z
  have hz := congrArg (fun h : CuspForm 𝒮ℒ (k : ℤ) => h z) hcf
  simpa [cf] using hz

noncomputable def ramanujanE4Error : ModularForm 𝒮ℒ 6 :=
  serreDerivativeFormNat 4 ModularForm.E₄ + (1 / 3 : ℂ) • ModularForm.E₆

lemma valueAtInfty_ramanujanE4Error : valueAtInfty ramanujanE4Error = 0 := by
  have hserre := tendsto_serreDerivative_atImInfty 4 ModularForm.E₄
  rw [valueAtInfty_E4] at hserre
  have hE6 := tendsto_modularForm_atImInfty ModularForm.E₆
  rw [valueAtInfty_E6] at hE6
  have hzero : Tendsto ramanujanE4Error atImInfty (𝓝 0) := by
    convert hserre.add (tendsto_const_nhds.mul hE6) using 1
    · funext z
      rfl
    · norm_num
  exact tendsto_nhds_unique (tendsto_modularForm_atImInfty ramanujanE4Error) hzero

theorem ramanujan_E4 (z : ℍ) :
    D ModularForm.E₄ z =
      (EisensteinSeries.E2 z * ModularForm.E₄ z - ModularForm.E₆ z) / 3 := by
  have hzero := levelOne_eq_zero_of_valueAtInfty (by norm_num)
    ramanujanE4Error valueAtInfty_ramanujanE4Error
  have hz := congrArg (fun h : ModularForm 𝒮ℒ 6 => h z) hzero
  change D ModularForm.E₄ z - 4 * 12⁻¹ * EisensteinSeries.E2 z *
      ModularForm.E₄ z + (1 / 3 : ℂ) * ModularForm.E₆ z = 0 at hz
  norm_num at hz
  linear_combination hz

noncomputable def ramanujanE4Sq : ModularForm 𝒮ℒ 8 :=
  ModularForm.mcast (by norm_num) (ModularForm.E₄.pow 2)

@[simp] lemma ramanujanE4Sq_apply (z : ℍ) :
    ramanujanE4Sq z = ModularForm.E₄ z ^ 2 := rfl

noncomputable def ramanujanE6Error : ModularForm 𝒮ℒ 8 :=
  serreDerivativeFormNat 6 ModularForm.E₆ + (1 / 2 : ℂ) • ramanujanE4Sq

lemma valueAtInfty_ramanujanE6Error : valueAtInfty ramanujanE6Error = 0 := by
  have hserre := tendsto_serreDerivative_atImInfty 6 ModularForm.E₆
  rw [valueAtInfty_E6] at hserre
  have hE4 := tendsto_modularForm_atImInfty ModularForm.E₄
  rw [valueAtInfty_E4] at hE4
  have hE4sq : Tendsto ramanujanE4Sq atImInfty (𝓝 1) := by
    convert hE4.pow 2 using 1
    · funext z
      exact ramanujanE4Sq_apply z
    · norm_num
  have hzero : Tendsto ramanujanE6Error atImInfty (𝓝 0) := by
    convert hserre.add (tendsto_const_nhds.mul hE4sq) using 1
    · funext z
      rfl
    · norm_num
  exact tendsto_nhds_unique (tendsto_modularForm_atImInfty ramanujanE6Error) hzero

theorem ramanujan_E6 (z : ℍ) :
    D ModularForm.E₆ z =
      (EisensteinSeries.E2 z * ModularForm.E₆ z - ModularForm.E₄ z ^ 2) / 2 := by
  have hzero := levelOne_eq_zero_of_valueAtInfty (by norm_num)
    ramanujanE6Error valueAtInfty_ramanujanE6Error
  have hz := congrArg (fun h : ModularForm 𝒮ℒ 8 => h z) hzero
  change D ModularForm.E₆ z - 6 * 12⁻¹ * EisensteinSeries.E2 z *
      ModularForm.E₆ z + (1 / 2 : ℂ) * ModularForm.E₄ z ^ 2 = 0 at hz
  norm_num at hz
  linear_combination hz

lemma normalizedDeriv_E2_transform (γ : SL(2, ℤ)) (z : ℍ) :
    D EisensteinSeries.E2 (γ • z) / UpperHalfPlane.denom γ z ^ 4 =
      D EisensteinSeries.E2 z -
        Complex.I * (γ 1 0 : ℂ) /
          (Real.pi * UpperHalfPlane.denom γ z) * EisensteinSeries.E2 z -
        3 * (γ 1 0 : ℂ) ^ 2 /
          (Real.pi ^ 2 * UpperHalfPlane.denom γ z ^ 2) := by
  let g : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ
  let m : ℂ → ℂ := fun w => ((g • ofComplex w : ℍ) : ℂ)
  change D EisensteinSeries.E2 (g • z) / UpperHalfPlane.denom g z ^ 4 =
    D EisensteinSeries.E2 z -
      Complex.I * (g 1 0 : ℂ) / (Real.pi * UpperHalfPlane.denom g z) *
        EisensteinSeries.E2 z -
      3 * (g 1 0 : ℂ) ^ 2 /
        (Real.pi ^ 2 * UpperHalfPlane.denom g z ^ 2)
  have hgdet_eq : g.val.det = 1 := by
    change g.det.val = 1
    rw [show g.det = 1 by simp [g]]
    rfl
  have hgdet : 0 < g.val.det := by
    rw [hgdet_eq]
    norm_num
  have houter : DifferentiableAt ℂ (EisensteinSeries.E2 ∘ ofComplex) (m z) := by
    simpa [m] using mdifferentiableAt_iff.mp
      (E2_mdifferentiable (g • z))
  have hinner : DifferentiableAt ℂ m (z : ℂ) := by
    simpa [m] using (UpperHalfPlane.analyticAt_smul hgdet z).differentiableAt
  have hE2z : DifferentiableAt ℂ (EisensteinSeries.E2 ∘ ofComplex) (z : ℂ) :=
    mdifferentiableAt_iff.mp (E2_mdifferentiable z)
  have hdenom : DifferentiableAt ℂ
      (fun w : ℂ => UpperHalfPlane.denom g w) (z : ℂ) := by
    change DifferentiableAt ℂ
      (fun w : ℂ => (g 1 0 : ℂ) * w + (g 1 1 : ℂ)) (z : ℂ)
    fun_prop
  have heq :
      ((EisensteinSeries.E2 ∘ ofComplex) ∘ m) =ᶠ[𝓝 (z : ℂ)]
        fun w => UpperHalfPlane.denom g w ^ 2 *
            (EisensteinSeries.E2 ∘ ofComplex) w -
          (6 * Complex.I * (g 1 0 : ℂ) / Real.pi) *
            UpperHalfPlane.denom g w := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    let τ : ℍ := ⟨w, hw⟩
    have hwof : ofComplex w = τ := by
      apply UpperHalfPlane.ext
      simp [τ, ofComplex_apply_of_im_pos hw]
    have hm : ofComplex (m w) = g • τ := by
      rw [show m w = ((g • τ : ℍ) : ℂ) by simp [m, τ, hwof]]
      simp
    change EisensteinSeries.E2 (ofComplex (m w)) =
      UpperHalfPlane.denom g w ^ 2 * EisensteinSeries.E2 (ofComplex w) -
        (6 * Complex.I * (g 1 0 : ℂ) / Real.pi) *
          UpperHalfPlane.denom g w
    rw [hm, hwof]
    have ht := E2_transform γ τ
    change EisensteinSeries.E2 (g • τ) / UpperHalfPlane.denom g τ ^ 2 =
      EisensteinSeries.E2 τ - 6 * Complex.I * (g 1 0 : ℂ) /
        (Real.pi * UpperHalfPlane.denom g τ) at ht
    have hdτ : UpperHalfPlane.denom g τ ≠ 0 :=
      UpperHalfPlane.denom_ne_zero g τ
    field_simp [hdτ, Real.pi_ne_zero] at ht ⊢
    linear_combination ht
  have hderiv := heq.deriv_eq
  rw [deriv_comp (x := (z : ℂ)) houter hinner] at hderiv
  change deriv (EisensteinSeries.E2 ∘ ofComplex) (m z) * deriv m z =
    deriv (((fun w : ℂ => UpperHalfPlane.denom g w) ^ 2) *
      (EisensteinSeries.E2 ∘ ofComplex) -
      (fun w => (6 * Complex.I * (g 1 0 : ℂ) / Real.pi) *
        UpperHalfPlane.denom g w)) (z : ℂ) at hderiv
  have hconstDenom : DifferentiableAt ℂ
      (fun w => (6 * Complex.I * (g 1 0 : ℂ) / Real.pi) *
        UpperHalfPlane.denom g w) (z : ℂ) := hdenom.const_mul _
  rw [deriv_sub ((hdenom.pow 2).mul hE2z) hconstDenom,
    deriv_mul (hdenom.pow 2) hE2z, deriv_pow hdenom 2,
    deriv_const_mul _ hdenom] at hderiv
  have hmderiv : deriv m (z : ℂ) =
      1 / UpperHalfPlane.denom g z ^ 2 := by
    have h := UpperHalfPlane.deriv_smul hgdet z
    rw [hgdet_eq] at h
    simpa [m] using h
  have hdenomDeriv :
      deriv (fun w : ℂ => UpperHalfPlane.denom g w) (z : ℂ) = (g 1 0 : ℂ) := by
    simp [UpperHalfPlane.denom]
  rw [hmderiv, hdenomDeriv] at hderiv
  simp [m] at hderiv
  have hd : UpperHalfPlane.denom g z ≠ 0 := UpperHalfPlane.denom_ne_zero g z
  change (2 * Real.pi * Complex.I)⁻¹ *
      deriv (EisensteinSeries.E2 ∘ ofComplex) ((g • z : ℍ) : ℂ) /
        UpperHalfPlane.denom g z ^ 4 =
    (2 * Real.pi * Complex.I)⁻¹ *
        deriv (EisensteinSeries.E2 ∘ ofComplex) z -
      Complex.I * (g 1 0 : ℂ) / (Real.pi * UpperHalfPlane.denom g z) *
        EisensteinSeries.E2 z -
      3 * (g 1 0 : ℂ) ^ 2 /
        (Real.pi ^ 2 * UpperHalfPlane.denom g z ^ 2)
  field_simp [hd, Real.pi_ne_zero] at hderiv ⊢
  rw [Complex.I_sq]
  ring_nf at hderiv ⊢
  linear_combination hderiv

noncomputable def ramanujanE2ErrorFun : ℍ → ℂ := fun z =>
  D EisensteinSeries.E2 z - EisensteinSeries.E2 z ^ 2 / 12 +
    ModularForm.E₄ z / 12

lemma ramanujanE2Error_transform (γ : SL(2, ℤ)) (z : ℍ) :
    ramanujanE2ErrorFun (γ • z) / UpperHalfPlane.denom γ z ^ 4 =
      ramanujanE2ErrorFun z := by
  let g : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ
  change ramanujanE2ErrorFun (g • z) / UpperHalfPlane.denom g z ^ 4 =
    ramanujanE2ErrorFun z
  have hD := normalizedDeriv_E2_transform γ z
  have hE2 := E2_transform γ z
  have hE4 := SlashInvariantForm.slash_action_eqn'' ModularForm.E₄
    (show g ∈ 𝒮ℒ by exact ⟨γ, rfl⟩) z
  change D EisensteinSeries.E2 (g • z) / UpperHalfPlane.denom g z ^ 4 =
    D EisensteinSeries.E2 z -
      Complex.I * (g 1 0 : ℂ) / (Real.pi * UpperHalfPlane.denom g z) *
        EisensteinSeries.E2 z -
      3 * (g 1 0 : ℂ) ^ 2 /
        (Real.pi ^ 2 * UpperHalfPlane.denom g z ^ 2) at hD
  change EisensteinSeries.E2 (g • z) / UpperHalfPlane.denom g z ^ 2 =
    EisensteinSeries.E2 z - 6 * Complex.I * (g 1 0 : ℂ) /
      (Real.pi * UpperHalfPlane.denom g z) at hE2
  have hd : UpperHalfPlane.denom g z ≠ 0 := UpperHalfPlane.denom_ne_zero g z
  have hE2sq : EisensteinSeries.E2 (g • z) ^ 2 /
      UpperHalfPlane.denom g z ^ 4 =
    (EisensteinSeries.E2 z - 6 * Complex.I * (g 1 0 : ℂ) /
      (Real.pi * UpperHalfPlane.denom g z)) ^ 2 := by
    calc
      _ = (EisensteinSeries.E2 (g • z) /
          UpperHalfPlane.denom g z ^ 2) ^ 2 := by ring
      _ = _ := by rw [hE2]
  have hE4div : ModularForm.E₄ (g • z) /
      UpperHalfPlane.denom g z ^ 4 = ModularForm.E₄ z := by
    rw [hE4]
    field_simp [hd]
  rw [ramanujanE2ErrorFun, ramanujanE2ErrorFun, add_div, sub_div,
    hD]
  rw [show EisensteinSeries.E2 (g • z) ^ 2 / 12 /
      UpperHalfPlane.denom g z ^ 4 =
      (EisensteinSeries.E2 (g • z) ^ 2 /
        UpperHalfPlane.denom g z ^ 4) / 12 by ring, hE2sq]
  rw [show ModularForm.E₄ (g • z) / 12 /
      UpperHalfPlane.denom g z ^ 4 =
      (ModularForm.E₄ (g • z) / UpperHalfPlane.denom g z ^ 4) / 12 by ring,
    hE4div]
  field_simp [hd, Real.pi_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma ramanujanE2Error_slash (γ : SL(2, ℤ)) :
    ramanujanE2ErrorFun ∣[(4 : ℤ)] γ = ramanujanE2ErrorFun := by
  ext z
  rw [ModularForm.SL_slash_apply]
  rw [show UpperHalfPlane.denom γ z ^ (-4 : ℤ) =
      (UpperHalfPlane.denom γ z ^ 4)⁻¹ by
    rw [zpow_neg]
    rfl]
  simpa [div_eq_mul_inv] using ramanujanE2Error_transform γ z

lemma tendsto_ramanujanE2Error_atImInfty :
    Tendsto ramanujanE2ErrorFun atImInfty (𝓝 0) := by
  have hD := tendsto_normalizedDeriv_atImInfty_zero E2_periodic_comp_ofComplex
    E2_mdifferentiable E2_isBoundedAtImInfty
  have hE2sq := tendsto_E2_atImInfty.pow 2
  have hE4 := tendsto_modularForm_atImInfty ModularForm.E₄
  rw [valueAtInfty_E4] at hE4
  convert (hD.sub (hE2sq.div_const 12)).add (hE4.div_const 12) using 1
  · funext z
    rfl
  · norm_num

noncomputable def ramanujanE2Error : ModularForm 𝒮ℒ 4 where
  toFun := ramanujanE2ErrorFun
  slash_action_eq' g hg := by
    obtain ⟨γ, rfl⟩ := hg
    change ramanujanE2ErrorFun ∣[(4 : ℤ)] γ = ramanujanE2ErrorFun
    exact ramanujanE2Error_slash γ
  holo' := by
    have hsquare : MDiff
        (fun z : ℍ => EisensteinSeries.E2 z ^ 2 / (12 : ℂ)) := by
      exact (E2_mdifferentiable.pow 2).div mdifferentiable_const
        (fun _ => by norm_num)
    have hE4div : MDiff (fun z : ℍ => ModularForm.E₄ z / (12 : ℂ)) := by
      exact ModularForm.E₄.holo'.div mdifferentiable_const (fun _ => by norm_num)
    exact ((Derivative.normalizedDerivOfComplex_mdifferentiable
      E2_mdifferentiable).sub hsquare).add hE4div
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [ramanujanE2Error_slash]
    exact boundedAtFilter_of_tendsto tendsto_ramanujanE2Error_atImInfty

lemma valueAtInfty_ramanujanE2Error : valueAtInfty ramanujanE2Error = 0 :=
  tendsto_nhds_unique (tendsto_modularForm_atImInfty ramanujanE2Error)
    tendsto_ramanujanE2Error_atImInfty

theorem ramanujan_E2 (z : ℍ) :
    D EisensteinSeries.E2 z =
      (EisensteinSeries.E2 z ^ 2 - ModularForm.E₄ z) / 12 := by
  have hzero := levelOne_eq_zero_of_valueAtInfty (by norm_num)
    ramanujanE2Error valueAtInfty_ramanujanE2Error
  have hz := congrArg (fun h : ModularForm 𝒮ℒ 4 => h z) hzero
  change D EisensteinSeries.E2 z - EisensteinSeries.E2 z ^ 2 / 12 +
    ModularForm.E₄ z / 12 = 0 at hz
  linear_combination hz

end Submission.Helpers
