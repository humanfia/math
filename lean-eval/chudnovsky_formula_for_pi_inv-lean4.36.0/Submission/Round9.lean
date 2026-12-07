import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.Tactic

set_option warningAsError false

noncomputable section

open Complex EisensteinSeries Function Filter Manifold MatrixGroups ModularForm UpperHalfPlane
open scoped ComplexConjugate ModularForm Real Topology

namespace WeberSystemCertificate

local notation "eta" => ModularForm.eta

def etaTPhase : ℂ := Complex.exp (π * Complex.I / 12)

def weberPhase : ℂ := Complex.exp (-π * Complex.I / 24)

def weberSqrtTwo : ℂ := (Real.sqrt 2 : ℝ)

def halfArg (z : ℍ) : ℂ := (z : ℂ) / 2

def halfShiftArg (z : ℍ) : ℂ := ((z : ℂ) + 1) / 2

def twiceArg (z : ℍ) : ℂ := 2 * (z : ℂ)

lemma halfArg_mem (z : ℍ) : halfArg z ∈ upperHalfPlaneSet := by
  simp [halfArg]
  positivity

lemma halfShiftArg_mem (z : ℍ) : halfShiftArg z ∈ upperHalfPlaneSet := by
  simp [halfShiftArg]
  positivity

lemma twiceArg_mem (z : ℍ) : twiceArg z ∈ upperHalfPlaneSet := by
  simp [twiceArg]
  positivity

def halfPoint (z : ℍ) : ℍ := ⟨halfArg z, halfArg_mem z⟩

def halfShiftPoint (z : ℍ) : ℍ := ⟨halfShiftArg z, halfShiftArg_mem z⟩

def twicePoint (z : ℍ) : ℍ := ⟨twiceArg z, twiceArg_mem z⟩

@[simp] lemma coe_halfPoint (z : ℍ) : (halfPoint z : ℂ) = halfArg z := rfl

@[simp] lemma coe_halfShiftPoint (z : ℍ) : (halfShiftPoint z : ℂ) = halfShiftArg z := rfl

@[simp] lemma coe_twicePoint (z : ℍ) : (twicePoint z : ℂ) = twiceArg z := rfl

def weberF (z : ℍ) : ℂ :=
  weberPhase * eta (halfShiftArg z) / eta z

def weberF1 (z : ℍ) : ℂ :=
  eta (halfArg z) / eta z

def weberF2 (z : ℍ) : ℂ :=
  weberSqrtTwo * eta (twiceArg z) / eta z

lemma eta_halfArg_ne_zero (z : ℍ) : eta (halfArg z) ≠ 0 :=
  ModularForm.eta_ne_zero (halfArg_mem z)

lemma eta_halfShiftArg_ne_zero (z : ℍ) : eta (halfShiftArg z) ≠ 0 :=
  ModularForm.eta_ne_zero (halfShiftArg_mem z)

lemma eta_twiceArg_ne_zero (z : ℍ) : eta (twiceArg z) ≠ 0 :=
  ModularForm.eta_ne_zero (twiceArg_mem z)

lemma etaTPhase_ne_zero : etaTPhase ≠ 0 := by
  simp [etaTPhase]

lemma weberPhase_ne_zero : weberPhase ≠ 0 := by
  simp [weberPhase]

lemma weberSqrtTwo_ne_zero : weberSqrtTwo ≠ 0 := by
  simp [weberSqrtTwo]

lemma weberF_ne_zero (z : ℍ) : weberF z ≠ 0 := by
  exact div_ne_zero (mul_ne_zero weberPhase_ne_zero (eta_halfShiftArg_ne_zero z))
    (ModularForm.eta_ne_zero z.2)

lemma weberF1_ne_zero (z : ℍ) : weberF1 z ≠ 0 := by
  exact div_ne_zero (eta_halfArg_ne_zero z) (ModularForm.eta_ne_zero z.2)

lemma weberF2_ne_zero (z : ℍ) : weberF2 z ≠ 0 := by
  exact div_ne_zero (mul_ne_zero weberSqrtTwo_ne_zero (eta_twiceArg_ne_zero z))
    (ModularForm.eta_ne_zero z.2)

lemma differentiableOn_eta_half : DifferentiableOn ℂ
    (fun z : ℂ ↦ eta (z / 2)) upperHalfPlaneSet := by
  intro z hz
  have hmem : z / 2 ∈ upperHalfPlaneSet := by
    simpa [halfArg] using halfArg_mem ⟨z, hz⟩
  exact ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hmem).comp z
    (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ w / 2) z)).differentiableWithinAt

lemma differentiableOn_eta_halfShift : DifferentiableOn ℂ
    (fun z : ℂ ↦ eta ((z + 1) / 2)) upperHalfPlaneSet := by
  intro z hz
  have hmem : (z + 1) / 2 ∈ upperHalfPlaneSet := by
    simpa [halfShiftArg] using halfShiftArg_mem ⟨z, hz⟩
  exact ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hmem).comp z
    (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ (w + 1) / 2) z)).differentiableWithinAt

lemma differentiableOn_eta_twice : DifferentiableOn ℂ
    (fun z : ℂ ↦ eta (2 * z)) upperHalfPlaneSet := by
  intro z hz
  have hmem : 2 * z ∈ upperHalfPlaneSet := by
    simpa [twiceArg] using twiceArg_mem ⟨z, hz⟩
  exact ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hmem).comp z
    (by fun_prop)).differentiableWithinAt

lemma differentiableOn_eta : DifferentiableOn ℂ eta upperHalfPlaneSet :=
  fun _ hz ↦
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).differentiableWithinAt

lemma weberF_mdifferentiable : MDiff weberF := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine ((differentiableOn_eta_halfShift.const_mul weberPhase).div differentiableOn_eta
    (fun _ hz ↦ ModularForm.eta_ne_zero hz)).congr ?_
  intro z hz
  simp [weberF, halfShiftArg, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

lemma weberF1_mdifferentiable : MDiff weberF1 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine (differentiableOn_eta_half.div differentiableOn_eta
    (fun _ hz ↦ ModularForm.eta_ne_zero hz)).congr ?_
  intro z hz
  simp [weberF1, halfArg, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

lemma weberF2_mdifferentiable : MDiff weberF2 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine ((differentiableOn_eta_twice.const_mul weberSqrtTwo).div differentiableOn_eta
    (fun _ hz ↦ ModularForm.eta_ne_zero hz)).congr ?_
  intro z hz
  simp [weberF2, twiceArg, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

lemma eta_add_one (z : ℂ) : eta (z + 1) = etaTPhase * eta z := by
  have hlead : Periodic.qParam 24 (z + 1) =
      etaTPhase * Periodic.qParam 24 z := by
    simp only [Periodic.qParam, etaTPhase, ← Complex.exp_add]
    congr 1
    norm_num
    ring
  have hprod : (∏' n, (1 - ModularForm.eta_q n (z + 1))) =
      ∏' n, (1 - ModularForm.eta_q n z) := by
    have hq : Periodic.qParam 1 (z + 1) = Periodic.qParam 1 z := by
      change Complex.exp (2 * π * Complex.I * (z + 1) / 1) =
        Complex.exp (2 * π * Complex.I * z / 1)
      norm_num
      rw [show 2 * π * Complex.I * (z + 1) =
        2 * π * Complex.I * z + 2 * π * Complex.I by ring]
      exact Complex.exp_periodic (2 * π * Complex.I * z)
    simp only [ModularForm.eta_q, hq]
  rw [ModularForm.eta, ModularForm.eta, hlead, hprod]
  ring

lemma eta_add_two (z : ℂ) : eta (z + 2) = etaTPhase ^ 2 * eta z := by
  rw [show z + 2 = (z + 1) + 1 by ring, eta_add_one, eta_add_one]
  ring

lemma weberPhase_sq_mul_etaTPhase : weberPhase ^ 2 * etaTPhase = 1 := by
  rw [weberPhase, etaTPhase, ← Complex.exp_nat_mul, ← Complex.exp_add]
  convert Complex.exp_zero using 2
  ring_nf

lemma etaTPhase_mul_weberPhase_sq : etaTPhase * weberPhase ^ 2 = 1 := by
  rw [mul_comm]
  exact weberPhase_sq_mul_etaTPhase

lemma weberF_T (z : ℍ) :
    weberF (ModularGroup.T • z) = weberPhase * weberF1 z := by
  rw [weberF, weberF1]
  have hnum : halfShiftArg (ModularGroup.T • z) = halfArg z + 1 := by
    rw [halfShiftArg, halfArg, UpperHalfPlane.modular_T_smul,
      UpperHalfPlane.coe_vadd]
    norm_num
    ring
  have hden : ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
    norm_num
    ring
  rw [hnum, hden, eta_add_one, eta_add_one]
  field_simp [etaTPhase_ne_zero, ModularForm.eta_ne_zero z.2]

lemma weberF1_T (z : ℍ) :
    weberF1 (ModularGroup.T • z) = weberPhase * weberF z := by
  rw [weberF1, weberF]
  have hnum : halfArg (ModularGroup.T • z) = halfShiftArg z := by
    rw [halfArg, halfShiftArg, UpperHalfPlane.modular_T_smul,
      UpperHalfPlane.coe_vadd]
    norm_num
    ring
  have hden : ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
    norm_num
    ring
  rw [hnum, hden, eta_add_one]
  field_simp [etaTPhase_ne_zero, ModularForm.eta_ne_zero z.2]
  rw [mul_assoc, etaTPhase_mul_weberPhase_sq, mul_one]

lemma weberF2_T (z : ℍ) :
    weberF2 (ModularGroup.T • z) = etaTPhase * weberF2 z := by
  simp only [weberF2]
  have hnum : twiceArg (ModularGroup.T • z) = twiceArg z + 2 := by
    rw [twiceArg, twiceArg, UpperHalfPlane.modular_T_smul,
      UpperHalfPlane.coe_vadd]
    norm_num
    ring
  have hden : ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
    norm_num
    ring
  rw [hnum, hden, eta_add_two, eta_add_one]
  field_simp [etaTPhase_ne_zero, ModularForm.eta_ne_zero z.2]

lemma exp_log_two_half :
    Complex.exp ((Real.log 2 : ℂ) / 2) = weberSqrtTwo := by
  rw [show (Real.log 2 : ℂ) / 2 = (Real.log (Real.sqrt 2) : ℂ) by
    norm_cast
    rw [Real.log_sqrt (by positivity)]]
  rw [← Complex.ofReal_exp]
  simp [weberSqrtTwo, Real.exp_log (by positivity : 0 < Real.sqrt 2)]

lemma csqrt_two_mul (z : ℍ) :
    Complex.sqrt (2 * (z : ℂ)) = weberSqrtTwo * Complex.sqrt z := by
  have hlog : Complex.log (2 * (z : ℂ)) =
      (Real.log 2 : ℂ) + Complex.log z := by
    simpa using Complex.log_ofReal_mul (r := 2) (by norm_num) z.ne_zero
  rw [sqrt_eq_exp (mul_ne_zero (by norm_num) z.ne_zero),
    sqrt_eq_exp z.ne_zero, hlog, add_div, Complex.exp_add, exp_log_two_half]

lemma eta_neg_inv (z : ℍ) :
    eta (-(z : ℂ)⁻¹) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt z * eta z) := by
  simpa [neg_div] using ModularForm.eta_comp_eq_csqrt_I_inv z.2

lemma coe_S_smul (z : ℍ) :
    ((ModularGroup.S • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
  rw [UpperHalfPlane.modular_S_smul]
  simp

lemma halfArg_S (z : ℍ) :
    halfArg (ModularGroup.S • z) = -((twicePoint z : ℂ))⁻¹ := by
  rw [halfArg, coe_S_smul, coe_twicePoint, twiceArg]
  field_simp

lemma twiceArg_S (z : ℍ) :
    twiceArg (ModularGroup.S • z) = -((halfPoint z : ℂ))⁻¹ := by
  rw [twiceArg, coe_S_smul, coe_halfPoint, halfArg]
  field_simp

lemma weberF1_S (z : ℍ) :
    weberF1 (ModularGroup.S • z) = weberF2 z := by
  rw [weberF1, weberF2, halfArg_S, coe_S_smul,
    eta_neg_inv (twicePoint z), eta_neg_inv z]
  simp only [coe_twicePoint, twiceArg]
  rw [csqrt_two_mul]
  field_simp [ModularForm.eta_ne_zero z.2, eta_twiceArg_ne_zero z,
    weberSqrtTwo_ne_zero, Complex.sqrt, z.ne_zero]

lemma csqrt_eq_sqrtTwo_mul_csqrt_half (z : ℍ) :
    Complex.sqrt z = weberSqrtTwo * Complex.sqrt (halfPoint z) := by
  have harg : (2 : ℂ) * (halfPoint z : ℂ) = (z : ℂ) := by
    simp only [coe_halfPoint, halfArg]
    ring
  simpa only [harg] using csqrt_two_mul (halfPoint z)

lemma weberF2_S (z : ℍ) :
    weberF2 (ModularGroup.S • z) = weberF1 z := by
  have hsqrt_half : Complex.sqrt (halfPoint z) ≠ 0 := by
    rw [Complex.sqrt, Complex.cpow_ne_zero_iff]
    exact Or.inl (halfPoint z).ne_zero
  have hsqrt_I : Complex.sqrt Complex.I ≠ 0 := by
    rw [Complex.sqrt, Complex.cpow_ne_zero_iff]
    exact Or.inl Complex.I_ne_zero
  rw [weberF2, weberF1, twiceArg_S, coe_S_smul,
    eta_neg_inv (halfPoint z), eta_neg_inv z]
  rw [csqrt_eq_sqrtTwo_mul_csqrt_half z]
  field_simp [ModularForm.eta_ne_zero z.2, eta_halfArg_ne_zero z,
    weberSqrtTwo_ne_zero, hsqrt_half, hsqrt_I]
  rfl

lemma S_eq_TSTST : ModularGroup.S =
    ModularGroup.T * ModularGroup.S * ModularGroup.T * ModularGroup.S * ModularGroup.T := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ModularGroup.coe_S, ModularGroup.coe_T, Matrix.mul_fin_two]

lemma weberF_S (z : ℍ) :
    weberF (ModularGroup.S • z) = weberF z := by
  rw [S_eq_TSTST]
  simp only [mul_smul]
  rw [weberF_T, weberF1_S, weberF2_T, weberF2_S, weberF1_T]
  calc
    weberPhase * (etaTPhase * (weberPhase * weberF z)) =
        (weberPhase ^ 2 * etaTPhase) * weberF z := by ring
    _ = weberF z := by rw [weberPhase_sq_mul_etaTPhase, one_mul]

lemma weberPhase_pow_24 : weberPhase ^ 24 = -1 := by
  rw [weberPhase, ← Complex.exp_nat_mul]
  convert Complex.exp_neg_pi_mul_I using 1
  ring_nf

lemma etaTPhase_pow_24 : etaTPhase ^ 24 = 1 := by
  rw [etaTPhase, ← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 1
  ring_nf

lemma weberSqrtTwo_sq : weberSqrtTwo ^ 2 = 2 := by
  rw [weberSqrtTwo, ← Complex.ofReal_pow]
  norm_num [Real.sq_sqrt]

lemma weberSqrtTwo_pow_24 : weberSqrtTwo ^ 24 = 4096 := by
  rw [show 24 = 2 * 12 by norm_num, pow_mul, weberSqrtTwo_sq]
  norm_num

def signedX (z : ℍ) : ℂ := weberF z ^ 24

def signedY (z : ℍ) : ℂ := -(weberF1 z ^ 24)

def signedZ (z : ℍ) : ℂ := -(weberF2 z ^ 24)

lemma signedX_T (z : ℍ) : signedX (ModularGroup.T • z) = signedY z := by
  rw [signedX, signedY, weberF_T, mul_pow, weberPhase_pow_24]
  ring

lemma signedY_T (z : ℍ) : signedY (ModularGroup.T • z) = signedX z := by
  rw [signedY, signedX, weberF1_T, mul_pow, weberPhase_pow_24]
  ring

lemma signedZ_T (z : ℍ) : signedZ (ModularGroup.T • z) = signedZ z := by
  rw [signedZ, weberF2_T, mul_pow, etaTPhase_pow_24]
  ring_nf
  rfl

lemma signedX_S (z : ℍ) : signedX (ModularGroup.S • z) = signedX z := by
  rw [signedX, weberF_S]
  rfl

lemma signedY_S (z : ℍ) : signedY (ModularGroup.S • z) = signedZ z := by
  rw [signedY, signedZ, weberF1_S]

lemma signedZ_S (z : ℍ) : signedZ (ModularGroup.S • z) = signedY z := by
  rw [signedZ, signedY, weberF2_S]

lemma signedX_mdifferentiable : MDiff signedX := by
  exact weberF_mdifferentiable.pow 24

lemma signedY_mdifferentiable : MDiff signedY := by
  exact (weberF1_mdifferentiable.pow 24).neg

lemma signedZ_mdifferentiable : MDiff signedZ := by
  exact (weberF2_mdifferentiable.pow 24).neg

def deltaFactor (z : ℍ) : ℂ :=
  ∏' n : ℕ, (1 - ModularForm.eta_q n z) ^ 24

lemma discriminant_eq_q_mul_deltaFactor (z : ℍ) :
    ModularForm.discriminant z = Periodic.qParam 1 z * deltaFactor z := by
  exact ModularForm.discriminant_eq_q_prod z

lemma halfPoint_tendsto_atImInfty :
    Tendsto halfPoint atImInfty atImInfty := by
  rw [tendsto_def]
  intro s hs
  rw [UpperHalfPlane.atImInfty_mem] at hs ⊢
  obtain ⟨A, hA⟩ := hs
  refine ⟨2 * A, fun z hz ↦ hA (halfPoint z) ?_⟩
  have : A ≤ z.im / 2 := by linarith
  simpa [halfPoint, halfArg] using this

lemma halfShiftPoint_tendsto_atImInfty :
    Tendsto halfShiftPoint atImInfty atImInfty := by
  rw [tendsto_def]
  intro s hs
  rw [UpperHalfPlane.atImInfty_mem] at hs ⊢
  obtain ⟨A, hA⟩ := hs
  refine ⟨2 * A, fun z hz ↦ hA (halfShiftPoint z) ?_⟩
  have : A ≤ z.im / 2 := by linarith
  simpa [halfShiftPoint, halfShiftArg] using this

lemma twicePoint_tendsto_atImInfty :
    Tendsto twicePoint atImInfty atImInfty := by
  rw [tendsto_def]
  intro s hs
  rw [UpperHalfPlane.atImInfty_mem] at hs ⊢
  obtain ⟨A, hA⟩ := hs
  refine ⟨A / 2, fun z hz ↦ hA (twicePoint z) ?_⟩
  have : A ≤ 2 * z.im := by linarith
  simpa [twicePoint, twiceArg] using this

lemma deltaFactor_tendsto_one :
    Tendsto deltaFactor atImInfty (nhds 1) := by
  exact ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow

lemma deltaFactor_half_tendsto_one :
    Tendsto (fun z ↦ deltaFactor (halfPoint z)) atImInfty (nhds 1) :=
  deltaFactor_tendsto_one.comp halfPoint_tendsto_atImInfty

lemma deltaFactor_halfShift_tendsto_one :
    Tendsto (fun z ↦ deltaFactor (halfShiftPoint z)) atImInfty (nhds 1) :=
  deltaFactor_tendsto_one.comp halfShiftPoint_tendsto_atImInfty

lemma deltaFactor_twice_tendsto_one :
    Tendsto (fun z ↦ deltaFactor (twicePoint z)) atImInfty (nhds 1) :=
  deltaFactor_tendsto_one.comp twicePoint_tendsto_atImInfty

lemma qParam_halfShift_eq_neg_half (z : ℍ) :
    Periodic.qParam 1 (halfShiftPoint z) = -Periodic.qParam 1 (halfPoint z) := by
  simp only [Periodic.qParam, coe_halfShiftPoint, halfShiftArg, coe_halfPoint, halfArg,
    Complex.ofReal_one, div_one]
  rw [show 2 * π * Complex.I * (((z : ℂ) + 1) / 2) =
    2 * π * Complex.I * ((z : ℂ) / 2) + π * Complex.I by ring,
    Complex.exp_add, Complex.exp_pi_mul_I]
  ring

lemma qParam_eq_half_sq (z : ℍ) :
    Periodic.qParam 1 z = Periodic.qParam 1 (halfPoint z) ^ 2 := by
  simp only [Periodic.qParam, coe_halfPoint, halfArg, Complex.ofReal_one, div_one]
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

lemma qParam_twice_eq_sq (z : ℍ) :
    Periodic.qParam 1 (twicePoint z) = Periodic.qParam 1 z ^ 2 := by
  simp only [Periodic.qParam, coe_twicePoint, twiceArg, Complex.ofReal_one, div_one]
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

def signedProduct (z : ℍ) : ℂ := signedX z * signedY z * signedZ z

lemma signedProduct_eq_delta_quotient (z : ℍ) :
    signedProduct z = -4096 *
      (ModularForm.discriminant (halfShiftPoint z) *
        ModularForm.discriminant (halfPoint z) *
      ModularForm.discriminant (twicePoint z)) /
      ModularForm.discriminant z ^ 3 := by
  simp only [signedProduct, signedX, signedY, signedZ, weberF, weberF1, weberF2,
    div_pow, mul_pow, weberPhase_pow_24, weberSqrtTwo_pow_24,
    ModularForm.discriminant, coe_halfShiftPoint, coe_halfPoint, coe_twicePoint]
  field_simp [ModularForm.eta_ne_zero z.2]

lemma signedProduct_eq_factor_quotient (z : ℍ) :
    signedProduct z = 4096 *
      ((deltaFactor (halfShiftPoint z) * deltaFactor (halfPoint z) *
        deltaFactor (twicePoint z)) / deltaFactor z ^ 3) := by
  rw [signedProduct_eq_delta_quotient,
    discriminant_eq_q_mul_deltaFactor (halfShiftPoint z),
    discriminant_eq_q_mul_deltaFactor (halfPoint z),
    discriminant_eq_q_mul_deltaFactor (twicePoint z),
    discriminant_eq_q_mul_deltaFactor z,
    qParam_halfShift_eq_neg_half z, qParam_twice_eq_sq z, qParam_eq_half_sq z]
  have hq : Periodic.qParam 1 (halfPoint z) ≠ 0 := by
    simp [Periodic.qParam]
  field_simp [hq]

lemma signedProduct_tendsto_4096 :
    Tendsto signedProduct atImInfty (nhds 4096) := by
  have hnum := (deltaFactor_halfShift_tendsto_one.mul
    deltaFactor_half_tendsto_one).mul deltaFactor_twice_tendsto_one
  have hden := deltaFactor_tendsto_one.pow 3
  have hquot := hnum.div hden (by norm_num : (1 : ℂ) ^ 3 ≠ 0)
  have hconst : Tendsto (fun _ : ℍ ↦ (4096 : ℂ)) atImInfty (nhds 4096) :=
    tendsto_const_nhds
  have hlim := hconst.mul hquot
  norm_num at hlim
  exact hlim.congr' (Filter.Eventually.of_forall fun z ↦ (signedProduct_eq_factor_quotient z).symm)

lemma signedProduct_T (z : ℍ) :
    signedProduct (ModularGroup.T • z) = signedProduct z := by
  rw [signedProduct, signedProduct, signedX_T, signedY_T, signedZ_T]
  ring

lemma signedProduct_S (z : ℍ) :
    signedProduct (ModularGroup.S • z) = signedProduct z := by
  rw [signedProduct, signedProduct, signedX_S, signedY_S, signedZ_S]
  ring

lemma signedProduct_mdifferentiable : MDiff signedProduct :=
  (signedX_mdifferentiable.mul signedY_mdifferentiable).mul signedZ_mdifferentiable

lemma signedProduct_slash_S :
    signedProduct ∣[(0 : ℤ)] ModularGroup.S = signedProduct := by
  ext z
  rw [SL_slash_apply]
  rw [signedProduct_S]
  norm_num

lemma signedProduct_slash_T :
    signedProduct ∣[(0 : ℤ)] ModularGroup.T = signedProduct := by
  ext z
  rw [SL_slash_apply]
  rw [signedProduct_T]
  norm_num

lemma signedProduct_slash (g : SL(2, ℤ)) :
    signedProduct ∣[(0 : ℤ)] g = signedProduct :=
  SlashInvariantForm.slash_action_generators_SL2Z signedProduct_slash_S
    signedProduct_slash_T g

def signedProductForm : ModularForm 𝒮ℒ 0 where
  toFun := signedProduct
  slash_action_eq' A hA := by
    obtain ⟨g, rfl⟩ := hA
    exact signedProduct_slash g
  holo' := signedProduct_mdifferentiable
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro g _
    exact (signedProduct_slash g).symm ▸ signedProduct_tendsto_4096.isBigO_one ℝ

lemma signedProduct_eq_4096 (z : ℍ) : signedProduct z = 4096 := by
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const signedProductForm
  have hc' : signedProduct = Function.const ℍ c := by
    exact hc
  have hconst : Tendsto signedProduct atImInfty (nhds c) := by
    rw [hc']
    exact tendsto_const_nhds
  have hceq : c = 4096 := tendsto_nhds_unique hconst signedProduct_tendsto_4096
  rw [hc', Function.const_apply, hceq]

def signedSum (z : ℍ) : ℂ := signedX z + signedY z + signedZ z

lemma signedSum_T (z : ℍ) :
    signedSum (ModularGroup.T • z) = signedSum z := by
  rw [signedSum, signedSum, signedX_T, signedY_T, signedZ_T]
  ring

lemma signedSum_S (z : ℍ) :
    signedSum (ModularGroup.S • z) = signedSum z := by
  rw [signedSum, signedSum, signedX_S, signedY_S, signedZ_S]
  ring

lemma signedSum_mdifferentiable : MDiff signedSum :=
  (signedX_mdifferentiable.add signedY_mdifferentiable).add signedZ_mdifferentiable

def signedSumCusp (z : ℍ) : ℂ :=
  ModularForm.discriminant z * signedSum z

lemma signedSumCusp_eq_delta_combination (z : ℍ) :
    signedSumCusp z =
      -ModularForm.discriminant (halfShiftPoint z) -
      ModularForm.discriminant (halfPoint z) -
      4096 * ModularForm.discriminant (twicePoint z) := by
  simp only [signedSumCusp, signedSum, signedX, signedY, signedZ,
    weberF, weberF1, weberF2, div_pow, mul_pow, weberPhase_pow_24,
    weberSqrtTwo_pow_24, ModularForm.discriminant,
    coe_halfShiftPoint, coe_halfPoint, coe_twicePoint]
  field_simp [ModularForm.eta_ne_zero z.2]
  ring

lemma signedSumCusp_isZeroAtImInfty : IsZeroAtImInfty signedSumCusp := by
  have hhalfShift : Tendsto
      (fun z ↦ ModularForm.discriminant (halfShiftPoint z)) atImInfty (nhds 0) :=
    ModularForm.discriminant_isZeroAtImInfty.comp halfShiftPoint_tendsto_atImInfty
  have hhalf : Tendsto
      (fun z ↦ ModularForm.discriminant (halfPoint z)) atImInfty (nhds 0) :=
    ModularForm.discriminant_isZeroAtImInfty.comp halfPoint_tendsto_atImInfty
  have htwice : Tendsto
      (fun z ↦ ModularForm.discriminant (twicePoint z)) atImInfty (nhds 0) :=
    ModularForm.discriminant_isZeroAtImInfty.comp twicePoint_tendsto_atImInfty
  have hconst : Tendsto (fun _ : ℍ ↦ (4096 : ℂ)) atImInfty (nhds 4096) :=
    tendsto_const_nhds
  have hlim := (hhalfShift.neg.sub hhalf).sub (hconst.mul htwice)
  norm_num at hlim
  exact hlim.congr' (Filter.Eventually.of_forall fun z ↦
    (signedSumCusp_eq_delta_combination z).symm)

lemma signedSumCusp_mdifferentiable : MDiff signedSumCusp :=
  CuspForm.discriminant.holo'.mul signedSum_mdifferentiable

lemma signedSumCusp_slash_S :
    signedSumCusp ∣[(12 : ℤ)] ModularGroup.S = signedSumCusp := by
  ext z
  rw [SL_slash_apply, signedSumCusp, signedSumCusp, signedSum_S]
  have hΔ := congrFun ModularForm.discriminant_S_invariant z
  rw [SL_slash_apply] at hΔ
  calc
    ModularForm.discriminant (ModularGroup.S • z) * signedSum z *
        denom ModularGroup.S z ^ (-12 : ℤ) =
      (ModularForm.discriminant (ModularGroup.S • z) *
        denom ModularGroup.S z ^ (-12 : ℤ)) * signedSum z := by ring
    _ = ModularForm.discriminant z * signedSum z := by rw [hΔ]

lemma signedSumCusp_slash_T :
    signedSumCusp ∣[(12 : ℤ)] ModularGroup.T = signedSumCusp := by
  ext z
  rw [SL_slash_apply, signedSumCusp, signedSumCusp, signedSum_T]
  have hΔ := congrFun ModularForm.discriminant_T_invariant z
  rw [SL_slash_apply] at hΔ
  calc
    ModularForm.discriminant (ModularGroup.T • z) * signedSum z *
        denom ModularGroup.T z ^ (-12 : ℤ) =
      (ModularForm.discriminant (ModularGroup.T • z) *
        denom ModularGroup.T z ^ (-12 : ℤ)) * signedSum z := by ring
    _ = ModularForm.discriminant z * signedSum z := by rw [hΔ]

lemma signedSumCusp_slash (g : SL(2, ℤ)) :
    signedSumCusp ∣[(12 : ℤ)] g = signedSumCusp :=
  SlashInvariantForm.slash_action_generators_SL2Z signedSumCusp_slash_S
    signedSumCusp_slash_T g

def signedSumCuspForm : CuspForm 𝒮ℒ 12 where
  toFun := signedSumCusp
  slash_action_eq' A hA := by
    obtain ⟨g, rfl⟩ := hA
    exact signedSumCusp_slash g
  holo' := signedSumCusp_mdifferentiable
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro g _
    exact (signedSumCusp_slash g).symm ▸ signedSumCusp_isZeroAtImInfty

lemma exists_signedSum_constant : ∃ c : ℂ, ∀ z : ℍ, signedSum z = c := by
  obtain ⟨c, hc⟩ :=
    CuspForm.exists_smul_discriminant_of_weight_eq_twelve signedSumCuspForm
  refine ⟨c, fun z ↦ ?_⟩
  have hcfun := congrArg DFunLike.coe hc
  have hcz := congrFun hcfun z
  change c * ModularForm.discriminant z = signedSumCusp z at hcz
  rw [signedSumCusp] at hcz
  have hcz' : ModularForm.discriminant z * c =
      ModularForm.discriminant z * signedSum z := by
    rw [mul_comm]
    exact hcz
  exact (mul_left_cancel₀ (ModularForm.discriminant_ne_zero z) hcz').symm

def reflectPoint (z : ℍ) : ℍ :=
  ⟨-conj (z : ℂ), by simpa using z.im_pos⟩

@[simp] lemma coe_reflectPoint (z : ℍ) :
    (reflectPoint z : ℂ) = -conj (z : ℂ) := rfl

lemma qParam_reflectPoint (z : ℍ) :
    Periodic.qParam 1 (reflectPoint z) =
      conj (Periodic.qParam 1 z) := by
  simp only [Periodic.qParam, coe_reflectPoint, Complex.ofReal_one, div_one,
    ← Complex.exp_conj]
  apply congrArg Complex.exp
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma eta_q_reflectPoint (n : ℕ) (z : ℍ) :
    ModularForm.eta_q n (reflectPoint z) =
      conj (ModularForm.eta_q n z) := by
  rw [ModularForm.eta_q, ModularForm.eta_q, qParam_reflectPoint]
  simp

lemma deltaFactor_reflectPoint (z : ℍ) :
    deltaFactor (reflectPoint z) = conj (deltaFactor z) := by
  have hm : Multipliable (fun n : ℕ ↦ (1 - ModularForm.eta_q n z) ^ 24) :=
    (ModularForm.multipliableLocallyUniformlyOn_eta.multipliable z.2).pow 24
  have hmap := hm.map_tprod Complex.conjAe Complex.continuous_conj
  calc
    deltaFactor (reflectPoint z) =
        ∏' n : ℕ, Complex.conjAe ((1 - ModularForm.eta_q n z) ^ 24) := by
      rw [deltaFactor]
      apply tprod_congr
      intro n
      rw [eta_q_reflectPoint]
      simp
    _ = Complex.conjAe (deltaFactor z) := by
      rw [deltaFactor]
      exact hmap.symm
    _ = conj (deltaFactor z) := rfl

lemma discriminant_reflectPoint (z : ℍ) :
    ModularForm.discriminant (reflectPoint z) =
      conj (ModularForm.discriminant z) := by
  rw [discriminant_eq_q_mul_deltaFactor,
    discriminant_eq_q_mul_deltaFactor, qParam_reflectPoint,
    deltaFactor_reflectPoint]
  simp

lemma discriminant_T (z : ℍ) :
    ModularForm.discriminant (ModularGroup.T • z) =
      ModularForm.discriminant z := by
  have hcoe : ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
    norm_num
    ring
  rw [ModularForm.discriminant, ModularForm.discriminant, hcoe,
    eta_add_one, mul_pow, etaTPhase_pow_24, one_mul]

lemma signedX_eq_delta_quotient (z : ℍ) :
    signedX z = -ModularForm.discriminant (halfShiftPoint z) /
      ModularForm.discriminant z := by
  simp only [signedX, weberF, div_pow, mul_pow, weberPhase_pow_24,
    ModularForm.discriminant, coe_halfShiftPoint]
  ring

lemma signedY_eq_delta_quotient (z : ℍ) :
    signedY z = -ModularForm.discriminant (halfPoint z) /
      ModularForm.discriminant z := by
  simp only [signedY, weberF1, div_pow, ModularForm.discriminant,
    coe_halfPoint]
  ring

lemma signedZ_eq_delta_quotient (z : ℍ) :
    signedZ z = -4096 * ModularForm.discriminant (twicePoint z) /
      ModularForm.discriminant z := by
  simp only [signedZ, weberF2, div_pow, mul_pow, weberSqrtTwo_pow_24,
    ModularForm.discriminant, coe_twicePoint]
  ring

lemma reflectPoint_I : reflectPoint UpperHalfPlane.I = UpperHalfPlane.I := by
  ext
  simp [reflectPoint, UpperHalfPlane.I]

lemma reflectPoint_half_I :
    reflectPoint (halfPoint UpperHalfPlane.I) = halfPoint UpperHalfPlane.I := by
  ext
  simp [reflectPoint, halfPoint, halfArg, UpperHalfPlane.I, map_ofNat]
  ring

lemma reflectPoint_twice_I :
    reflectPoint (twicePoint UpperHalfPlane.I) = twicePoint UpperHalfPlane.I := by
  ext
  simp [reflectPoint, twicePoint, twiceArg, UpperHalfPlane.I, map_ofNat]

lemma T_reflectPoint_halfShift_I :
    ModularGroup.T • reflectPoint (halfShiftPoint UpperHalfPlane.I) =
      halfShiftPoint UpperHalfPlane.I := by
  ext
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
  norm_num [reflectPoint, halfShiftPoint, halfShiftArg, UpperHalfPlane.I, map_ofNat]
  ring

lemma discriminant_I_conj :
    conj (ModularForm.discriminant UpperHalfPlane.I) =
      ModularForm.discriminant UpperHalfPlane.I := by
  rw [← discriminant_reflectPoint, reflectPoint_I]

lemma discriminant_half_I_conj :
    conj (ModularForm.discriminant (halfPoint UpperHalfPlane.I)) =
      ModularForm.discriminant (halfPoint UpperHalfPlane.I) := by
  rw [← discriminant_reflectPoint, reflectPoint_half_I]

lemma discriminant_twice_I_conj :
    conj (ModularForm.discriminant (twicePoint UpperHalfPlane.I)) =
      ModularForm.discriminant (twicePoint UpperHalfPlane.I) := by
  rw [← discriminant_reflectPoint, reflectPoint_twice_I]

lemma discriminant_halfShift_I_conj :
    conj (ModularForm.discriminant (halfShiftPoint UpperHalfPlane.I)) =
      ModularForm.discriminant (halfShiftPoint UpperHalfPlane.I) := by
  rw [← discriminant_reflectPoint]
  calc
    ModularForm.discriminant (reflectPoint (halfShiftPoint UpperHalfPlane.I)) =
        ModularForm.discriminant
          (ModularGroup.T • reflectPoint (halfShiftPoint UpperHalfPlane.I)) :=
      (discriminant_T _).symm
    _ = ModularForm.discriminant (halfShiftPoint UpperHalfPlane.I) := by
      rw [T_reflectPoint_halfShift_I]

lemma signedSum_I_conj :
    conj (signedSum UpperHalfPlane.I) = signedSum UpperHalfPlane.I := by
  rw [signedSum, map_add, map_add,
    signedX_eq_delta_quotient, signedY_eq_delta_quotient,
    signedZ_eq_delta_quotient]
  simp only [map_neg, map_div₀, map_mul, map_ofNat,
    discriminant_halfShift_I_conj, discriminant_half_I_conj,
    discriminant_twice_I_conj, discriminant_I_conj]

lemma ST_rho_fixed :
    (ModularGroup.S * ModularGroup.T) • UpperHalfPlane.ρ = UpperHalfPlane.ρ := by
  rw [mul_smul, ← ModularGroup.SL_neg_smul ModularGroup.S,
    ← ModularGroup.S_inv, inv_smul_eq_iff, eq_comm, UpperHalfPlane.ext_iff,
    UpperHalfPlane.modular_S_smul, UpperHalfPlane.modular_T_smul,
    UpperHalfPlane.coe_mk, UpperHalfPlane.coe_vadd,
    ← mul_one (_ : ℂ)⁻¹,
    inv_mul_eq_iff_eq_mul₀ (neg_ne_zero.mpr UpperHalfPlane.ρ.ne_zero)]
  grind [UpperHalfPlane.ρ_sq, Complex.ofReal_one]

lemma signedRoots_equal_at_rho :
    signedX UpperHalfPlane.ρ = signedY UpperHalfPlane.ρ ∧
      signedY UpperHalfPlane.ρ = signedZ UpperHalfPlane.ρ := by
  constructor
  · calc
      signedX UpperHalfPlane.ρ =
          signedX ((ModularGroup.S * ModularGroup.T) • UpperHalfPlane.ρ) := by
        rw [ST_rho_fixed]
      _ = signedX (ModularGroup.S • (ModularGroup.T • UpperHalfPlane.ρ)) := by
        rw [mul_smul]
      _ = signedX (ModularGroup.T • UpperHalfPlane.ρ) := signedX_S _
      _ = signedY UpperHalfPlane.ρ := signedX_T _
  · calc
      signedY UpperHalfPlane.ρ =
          signedY ((ModularGroup.S * ModularGroup.T) • UpperHalfPlane.ρ) := by
        rw [ST_rho_fixed]
      _ = signedY (ModularGroup.S • (ModularGroup.T • UpperHalfPlane.ρ)) := by
        rw [mul_smul]
      _ = signedZ (ModularGroup.T • UpperHalfPlane.ρ) := signedY_S _
      _ = signedZ UpperHalfPlane.ρ := signedZ_T _

lemma signedSum_eq_48 (z : ℍ) : signedSum z = 48 := by
  obtain ⟨c, hc⟩ := exists_signedSum_constant
  have hcreal : conj c = c := by
    rw [← hc UpperHalfPlane.I]
    exact signedSum_I_conj
  have hc_ofReal : (c.re : ℂ) = c := Complex.conj_eq_iff_re.mp hcreal
  obtain ⟨hxy, hyz⟩ := signedRoots_equal_at_rho
  have hp := signedProduct_eq_4096 UpperHalfPlane.ρ
  rw [signedProduct, ← hyz, ← hxy] at hp
  have hp3 : signedX UpperHalfPlane.ρ ^ 3 = 4096 := by
    simpa [pow_succ] using hp
  have hc3 : c = 3 * signedX UpperHalfPlane.ρ := by
    have hs := hc UpperHalfPlane.ρ
    rw [signedSum, ← hyz, ← hxy] at hs
    calc
      c = signedX UpperHalfPlane.ρ + signedX UpperHalfPlane.ρ +
          signedX UpperHalfPlane.ρ := hs.symm
      _ = 3 * signedX UpperHalfPlane.ρ := by ring
  have hc_pow : c ^ 3 = 110592 := by
    rw [hc3, mul_pow, hp3]
    norm_num
  rw [← hc_ofReal, ← Complex.ofReal_pow] at hc_pow
  replace hc_pow : c.re ^ 3 = 110592 :=
    Complex.ofReal_injective (by rw [hc_pow]; norm_num)
  have hfactor : (c.re - 48) * (c.re ^ 2 + 48 * c.re + 2304) = 0 := by
    nlinarith
  have hreal : c.re = 48 := by
    rcases mul_eq_zero.mp hfactor with h | h
    · linarith
    · nlinarith [sq_nonneg (c.re + 24)]
  have hc48 : c = (48 : ℂ) := by
    rw [← hc_ofReal, hreal]
    norm_num
  rw [hc z, hc48]

def signedPairSum (z : ℍ) : ℂ :=
  signedX z * signedY z + signedX z * signedZ z + signedY z * signedZ z

lemma signedPairSum_T (z : ℍ) :
    signedPairSum (ModularGroup.T • z) = signedPairSum z := by
  rw [signedPairSum, signedPairSum, signedX_T, signedY_T, signedZ_T]
  ring

lemma signedPairSum_S (z : ℍ) :
    signedPairSum (ModularGroup.S • z) = signedPairSum z := by
  rw [signedPairSum, signedPairSum, signedX_S, signedY_S, signedZ_S]
  ring

lemma signedPairSum_mdifferentiable : MDiff signedPairSum :=
  ((signedX_mdifferentiable.mul signedY_mdifferentiable).add
    (signedX_mdifferentiable.mul signedZ_mdifferentiable)).add
    (signedY_mdifferentiable.mul signedZ_mdifferentiable)

def weberH (z : ℍ) : ℂ :=
  ModularForm.discriminant z * (768 - signedPairSum z)

lemma weberH_mdifferentiable : MDiff weberH :=
  CuspForm.discriminant.holo'.mul
    (mdifferentiable_const.sub signedPairSum_mdifferentiable)

lemma weberH_eq_delta_expression (z : ℍ) :
    weberH z = 768 * ModularForm.discriminant z -
      ModularForm.discriminant (halfShiftPoint z) *
          ModularForm.discriminant (halfPoint z) / ModularForm.discriminant z -
      4096 * ModularForm.discriminant (halfShiftPoint z) *
          ModularForm.discriminant (twicePoint z) / ModularForm.discriminant z -
      4096 * ModularForm.discriminant (halfPoint z) *
          ModularForm.discriminant (twicePoint z) / ModularForm.discriminant z := by
  rw [weberH, signedPairSum, signedX_eq_delta_quotient,
    signedY_eq_delta_quotient, signedZ_eq_delta_quotient]
  field_simp [ModularForm.discriminant_ne_zero z]
  ring

lemma deltaFactor_ne_zero (z : ℍ) : deltaFactor z ≠ 0 := by
  intro hz
  have hΔ := ModularForm.discriminant_ne_zero z
  rw [discriminant_eq_q_mul_deltaFactor, hz, mul_zero] at hΔ
  exact hΔ rfl

lemma delta_ratio_halfShift_half (z : ℍ) :
    ModularForm.discriminant (halfShiftPoint z) *
        ModularForm.discriminant (halfPoint z) / ModularForm.discriminant z =
      -(deltaFactor (halfShiftPoint z) * deltaFactor (halfPoint z) /
        deltaFactor z) := by
  rw [discriminant_eq_q_mul_deltaFactor,
    discriminant_eq_q_mul_deltaFactor,
    discriminant_eq_q_mul_deltaFactor,
    qParam_halfShift_eq_neg_half z, qParam_eq_half_sq z]
  have hq : Periodic.qParam 1 (halfPoint z) ≠ 0 := by simp [Periodic.qParam]
  field_simp [hq, deltaFactor_ne_zero z]

lemma delta_ratio_halfShift_twice (z : ℍ) :
    ModularForm.discriminant (halfShiftPoint z) *
        ModularForm.discriminant (twicePoint z) / ModularForm.discriminant z =
      -(Periodic.qParam 1 (halfPoint z) ^ 3) *
        (deltaFactor (halfShiftPoint z) * deltaFactor (twicePoint z) /
          deltaFactor z) := by
  rw [discriminant_eq_q_mul_deltaFactor,
    discriminant_eq_q_mul_deltaFactor,
    discriminant_eq_q_mul_deltaFactor,
    qParam_halfShift_eq_neg_half z, qParam_twice_eq_sq z,
    qParam_eq_half_sq z]
  have hq : Periodic.qParam 1 (halfPoint z) ≠ 0 := by simp [Periodic.qParam]
  field_simp [hq, deltaFactor_ne_zero z]

lemma delta_ratio_half_twice (z : ℍ) :
    ModularForm.discriminant (halfPoint z) *
        ModularForm.discriminant (twicePoint z) / ModularForm.discriminant z =
      Periodic.qParam 1 (halfPoint z) ^ 3 *
        (deltaFactor (halfPoint z) * deltaFactor (twicePoint z) /
          deltaFactor z) := by
  rw [discriminant_eq_q_mul_deltaFactor,
    discriminant_eq_q_mul_deltaFactor,
    discriminant_eq_q_mul_deltaFactor,
    qParam_twice_eq_sq z, qParam_eq_half_sq z]
  have hq : Periodic.qParam 1 (halfPoint z) ≠ 0 := by simp [Periodic.qParam]
  field_simp [hq, deltaFactor_ne_zero z]

lemma qParam_half_tendsto_zero :
    Tendsto (fun z ↦ Periodic.qParam 1 (halfPoint z)) atImInfty (nhds 0) :=
  (UpperHalfPlane.qParam_tendsto_atImInfty zero_lt_one).comp
    halfPoint_tendsto_atImInfty

lemma delta_ratio_halfShift_half_tendsto_neg_one :
    Tendsto (fun z ↦
      ModularForm.discriminant (halfShiftPoint z) *
        ModularForm.discriminant (halfPoint z) / ModularForm.discriminant z)
      atImInfty (nhds (-1)) := by
  have hquot := (deltaFactor_halfShift_tendsto_one.mul
    deltaFactor_half_tendsto_one).div deltaFactor_tendsto_one
      (by norm_num : (1 : ℂ) ≠ 0)
  have hlim : Tendsto (fun z ↦
      -(deltaFactor (halfShiftPoint z) * deltaFactor (halfPoint z) /
        deltaFactor z)) atImInfty (nhds (-1)) := by
    convert hquot.neg using 1; norm_num
  exact hlim.congr' (Filter.Eventually.of_forall fun z ↦
    (delta_ratio_halfShift_half z).symm)

lemma delta_ratio_halfShift_twice_tendsto_zero :
    Tendsto (fun z ↦
      ModularForm.discriminant (halfShiftPoint z) *
        ModularForm.discriminant (twicePoint z) / ModularForm.discriminant z)
      atImInfty (nhds 0) := by
  have hfactor := (deltaFactor_halfShift_tendsto_one.mul
    deltaFactor_twice_tendsto_one).div deltaFactor_tendsto_one
      (by norm_num : (1 : ℂ) ≠ 0)
  have hlim : Tendsto (fun z ↦
      -(Periodic.qParam 1 (halfPoint z) ^ 3) *
        (deltaFactor (halfShiftPoint z) * deltaFactor (twicePoint z) /
          deltaFactor z)) atImInfty (nhds 0) := by
    convert (qParam_half_tendsto_zero.pow 3).neg.mul hfactor using 1; norm_num
  exact hlim.congr' (Filter.Eventually.of_forall fun z ↦
    (delta_ratio_halfShift_twice z).symm)

lemma delta_ratio_half_twice_tendsto_zero :
    Tendsto (fun z ↦
      ModularForm.discriminant (halfPoint z) *
        ModularForm.discriminant (twicePoint z) / ModularForm.discriminant z)
      atImInfty (nhds 0) := by
  have hfactor := (deltaFactor_half_tendsto_one.mul
    deltaFactor_twice_tendsto_one).div deltaFactor_tendsto_one
      (by norm_num : (1 : ℂ) ≠ 0)
  have hlim := (qParam_half_tendsto_zero.pow 3).mul hfactor
  norm_num at hlim
  exact hlim.congr' (Filter.Eventually.of_forall fun z ↦
    (delta_ratio_half_twice z).symm)

lemma weberH_tendsto_one : Tendsto weberH atImInfty (nhds 1) := by
  have h768 : Tendsto (fun _ : ℍ ↦ (768 : ℂ)) atImInfty (nhds 768) :=
    tendsto_const_nhds
  have h4096 : Tendsto (fun _ : ℍ ↦ (4096 : ℂ)) atImInfty (nhds 4096) :=
    tendsto_const_nhds
  have hΔ : Tendsto (ModularForm.discriminant : ℍ → ℂ) atImInfty (nhds 0) :=
    ModularForm.discriminant_isZeroAtImInfty
  have hlim := (((h768.mul hΔ).sub delta_ratio_halfShift_half_tendsto_neg_one).sub
    (h4096.mul delta_ratio_halfShift_twice_tendsto_zero)).sub
    (h4096.mul delta_ratio_half_twice_tendsto_zero)
  norm_num at hlim
  exact hlim.congr' (Filter.Eventually.of_forall fun z ↦ by
    symm
    rw [weberH_eq_delta_expression]
    ring)

lemma weberH_slash_S :
    weberH ∣[(12 : ℤ)] ModularGroup.S = weberH := by
  ext z
  rw [SL_slash_apply, weberH, weberH, signedPairSum_S]
  have hΔ := congrFun ModularForm.discriminant_S_invariant z
  rw [SL_slash_apply] at hΔ
  calc
    ModularForm.discriminant (ModularGroup.S • z) *
        (768 - signedPairSum z) * denom ModularGroup.S z ^ (-12 : ℤ) =
      (ModularForm.discriminant (ModularGroup.S • z) *
        denom ModularGroup.S z ^ (-12 : ℤ)) * (768 - signedPairSum z) := by ring
    _ = ModularForm.discriminant z * (768 - signedPairSum z) := by rw [hΔ]

lemma weberH_slash_T :
    weberH ∣[(12 : ℤ)] ModularGroup.T = weberH := by
  ext z
  rw [SL_slash_apply, weberH, weberH, signedPairSum_T]
  have hΔ := congrFun ModularForm.discriminant_T_invariant z
  rw [SL_slash_apply] at hΔ
  calc
    ModularForm.discriminant (ModularGroup.T • z) *
        (768 - signedPairSum z) * denom ModularGroup.T z ^ (-12 : ℤ) =
      (ModularForm.discriminant (ModularGroup.T • z) *
        denom ModularGroup.T z ^ (-12 : ℤ)) * (768 - signedPairSum z) := by ring
    _ = ModularForm.discriminant z * (768 - signedPairSum z) := by rw [hΔ]

lemma weberH_slash (g : SL(2, ℤ)) :
    weberH ∣[(12 : ℤ)] g = weberH :=
  SlashInvariantForm.slash_action_generators_SL2Z weberH_slash_S weberH_slash_T g

def weberHForm : ModularForm 𝒮ℒ 12 where
  toFun := weberH
  slash_action_eq' A hA := by
    obtain ⟨g, rfl⟩ := hA
    exact weberH_slash g
  holo' := weberH_mdifferentiable
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro g _
    exact (weberH_slash g).symm ▸ weberH_tendsto_one.isBigO_one ℝ

lemma modularForm_tendsto_qExpansion_coeff_zero {k : ℤ}
    (f : ModularForm 𝒮ℒ k) :
    Tendsto (f : ℍ → ℂ) atImInfty (nhds ((qExpansion 1 f).coeff 0)) := by
  have hq : Tendsto (fun z : ℍ ↦ Periodic.qParam (1 : ℝ) (z : ℂ))
      atImInfty (nhds 0) := qParam_tendsto_atImInfty one_pos
  have hana : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero f one_pos
      one_mem_strictPeriods_SL
  have ht := hana.continuousAt.tendsto.comp hq
  have hzero : cuspFunction 1 f 0 = (qExpansion 1 f).coeff 0 := by
    simp [qExpansion_coeff]
  rw [← hzero]
  convert ht using 1
  ext z
  exact (SlashInvariantFormClass.eq_cuspFunction f z
    one_mem_strictPeriods_SL one_ne_zero).symm

lemma E4_tendsto_one :
    Tendsto (E₄ : ℍ → ℂ) atImInfty (nhds 1) := by
  simpa [E_qExpansion_coeff_zero
    (by norm_num : 3 ≤ 4) ⟨2, rfl⟩] using
    modularForm_tendsto_qExpansion_coeff_zero E₄

lemma E4_rho_eq_zero : E₄ UpperHalfPlane.ρ = 0 := by
  have hslash : (E₄ : ℍ → ℂ) ∣[(4 : ℤ)]
      (ModularGroup.S * ModularGroup.T) = E₄ := by
    exact E₄.slash_action_eq' _ ⟨ModularGroup.S * ModularGroup.T, rfl⟩
  have h := congrFun hslash UpperHalfPlane.ρ
  rw [SL_slash_apply, ST_rho_fixed] at h
  have hden : denom
      (Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.S * ModularGroup.T))
      UpperHalfPlane.ρ = (UpperHalfPlane.ρ : ℂ) + 1 := by
    rw [map_mul]
    norm_num [denom, ModularGroup.coe_S, ModularGroup.coe_T,
      Matrix.mul_apply, Fin.sum_univ_two]
  change E₄ UpperHalfPlane.ρ *
      denom (Matrix.SpecialLinearGroup.mapGL ℝ
        (ModularGroup.S * ModularGroup.T)) UpperHalfPlane.ρ ^ (-4 : ℤ) =
    E₄ UpperHalfPlane.ρ at h
  rw [hden] at h
  let r : ℂ := UpperHalfPlane.ρ
  have hr2 : r ^ 2 = -r - 1 := UpperHalfPlane.ρ_sq
  have hr3 : r ^ 3 = 1 := by
    calc
      r ^ 3 = r * r ^ 2 := by ring
      _ = r * (-r - 1) := by rw [hr2]
      _ = -(r ^ 2 + r) := by ring
      _ = 1 := by rw [hr2]; ring
  have hrplus : r + 1 ≠ 0 := by
    intro hz
    have hr : r = -1 := by linear_combination hz
    rw [hr] at hr2
    norm_num at hr2
  have hinv : (r + 1)⁻¹ = -r := by
    apply (mul_eq_one_iff_inv_eq₀ hrplus).mp
    calc
      (r + 1) * -r = -(r ^ 2 + r) := by ring
      _ = 1 := by rw [hr2]; ring
  have hpow : (r + 1) ^ (-4 : ℤ) = r := by
    calc
      (r + 1) ^ (-4 : ℤ) = ((r + 1)⁻¹) ^ 4 := by
        norm_num [zpow_neg]
      _ = (-r) ^ 4 := by rw [hinv]
      _ = r := by rw [Even.neg_pow (by norm_num : Even 4), show r ^ 4 = r * r ^ 3 by ring,
        hr3, mul_one]
  change E₄ UpperHalfPlane.ρ * (r + 1) ^ (-4 : ℤ) =
    E₄ UpperHalfPlane.ρ at h
  rw [hpow] at h
  have hmul : E₄ UpperHalfPlane.ρ * (r - 1) = 0 := by
    rw [mul_sub, mul_one, h, sub_self]
  rcases mul_eq_zero.mp hmul with hzero | hr
  · exact hzero
  · exfalso
    have hrne : r ≠ 1 := by
      intro hr1
      rw [hr1] at hr2
      norm_num at hr2
    exact hrne (sub_eq_zero.mp hr)

lemma signedX_rho_eq_16 : signedX UpperHalfPlane.ρ = 16 := by
  obtain ⟨hxy, hyz⟩ := signedRoots_equal_at_rho
  have hs := signedSum_eq_48 UpperHalfPlane.ρ
  rw [signedSum, ← hyz, ← hxy] at hs
  linear_combination hs / 3

lemma signedPairSum_rho_eq_768 : signedPairSum UpperHalfPlane.ρ = 768 := by
  obtain ⟨hxy, hyz⟩ := signedRoots_equal_at_rho
  rw [signedPairSum, ← hyz, ← hxy, signedX_rho_eq_16]
  norm_num

lemma weberH_rho_eq_zero : weberH UpperHalfPlane.ρ = 0 := by
  rw [weberH, signedPairSum_rho_eq_768]
  ring

def E4CubeForm : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by norm_num) (E₄.pow 3)

@[simp] lemma E4CubeForm_apply (z : ℍ) : E4CubeForm z = E₄ z ^ 3 := by
  simp only [E4CubeForm, ModularForm.coe_mcast, ModularForm.coe_pow, Pi.pow_apply]

@[simp] lemma weberHForm_apply (z : ℍ) : weberHForm z = weberH z := rfl

def weberDifferenceForm : ModularForm 𝒮ℒ 12 :=
  weberHForm - E4CubeForm

@[simp] lemma weberDifferenceForm_apply (z : ℍ) :
    weberDifferenceForm z = weberH z - E₄ z ^ 3 := by
  simp [weberDifferenceForm]

lemma weberDifference_isZeroAtImInfty :
    IsZeroAtImInfty (weberDifferenceForm : ℍ → ℂ) := by
  have hE := E4_tendsto_one.pow 3
  norm_num at hE
  have hlim := weberH_tendsto_one.sub hE
  norm_num at hlim
  exact hlim.congr' (Filter.Eventually.of_forall fun z ↦
    (weberDifferenceForm_apply z).symm)

def weberDifferenceCuspForm : CuspForm 𝒮ℒ 12 where
  toFun := weberDifferenceForm
  slash_action_eq' A hA := weberDifferenceForm.slash_action_eq' A hA
  holo' := weberDifferenceForm.holo'
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro g _
    have hslash : (weberDifferenceForm : ℍ → ℂ) ∣[(12 : ℤ)] g =
        (weberDifferenceForm : ℍ → ℂ) :=
      weberDifferenceForm.slash_action_eq' _ ⟨g, rfl⟩
    exact hslash.symm ▸ weberDifference_isZeroAtImInfty

lemma weberH_eq_E4_cube (z : ℍ) : weberH z = E₄ z ^ 3 := by
  obtain ⟨c, hc⟩ :=
    CuspForm.exists_smul_discriminant_of_weight_eq_twelve weberDifferenceCuspForm
  have hcfun := congrArg DFunLike.coe hc
  have hcρ := congrFun hcfun UpperHalfPlane.ρ
  change c * ModularForm.discriminant UpperHalfPlane.ρ =
    weberDifferenceForm UpperHalfPlane.ρ at hcρ
  rw [weberDifferenceForm_apply, weberH_rho_eq_zero, E4_rho_eq_zero] at hcρ
  norm_num at hcρ
  have hc0 : c = 0 := hcρ.resolve_right
    (ModularForm.discriminant_ne_zero UpperHalfPlane.ρ)
  have hcz := congrFun hcfun z
  change c * ModularForm.discriminant z = weberDifferenceForm z at hcz
  rw [hc0, zero_mul, weberDifferenceForm_apply] at hcz
  exact sub_eq_zero.mp hcz.symm

def modularJ (z : ℍ) : ℂ :=
  E₄ z ^ 3 / (E₄ z ^ 3 - E₆ z ^ 2)

def jClassical (z : ℍ) : ℂ := 1728 * modularJ z

lemma E4_cube_sub_E6_sq_ne_zero (z : ℍ) :
    E₄ z ^ 3 - E₆ z ^ 2 ≠ 0 := by
  intro h
  have hΔ := ModularForm.discriminant_ne_zero z
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, h, zero_div] at hΔ
  exact hΔ rfl

lemma jClassical_eq_E4_cube_div_discriminant (z : ℍ) :
    jClassical z = E₄ z ^ 3 / ModularForm.discriminant z := by
  rw [jClassical, modularJ,
    ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  field_simp [E4_cube_sub_E6_sq_ne_zero z]

lemma jClassical_eq_768_sub_signedPairSum (z : ℍ) :
    jClassical z = 768 - signedPairSum z := by
  rw [jClassical_eq_E4_cube_div_discriminant, ← weberH_eq_E4_cube, weberH]
  exact mul_div_cancel_left₀ _ (ModularForm.discriminant_ne_zero z)

lemma signedX_ne_zero (z : ℍ) : signedX z ≠ 0 :=
  pow_ne_zero 24 (weberF_ne_zero z)

lemma signedX_cubic (z : ℍ) :
    signedX z ^ 3 - 48 * signedX z ^ 2 +
      signedPairSum z * signedX z - 4096 = 0 := by
  rw [← signedSum_eq_48 z, ← signedProduct_eq_4096 z]
  simp only [signedSum, signedPairSum, signedProduct]
  ring

lemma signedX_weber_rational_identity (z : ℍ) :
    (signedX z - 16) ^ 3 / signedX z = 768 - signedPairSum z := by
  field_simp [signedX_ne_zero z]
  linear_combination signedX_cubic z

theorem jClassical_eq_weberF (z : ℍ) :
    jClassical z = (weberF z ^ 24 - 16) ^ 3 / weberF z ^ 24 := by
  rw [jClassical_eq_768_sub_signedPairSum,
    ← signedX_weber_rational_identity, signedX]

end WeberSystemCertificate
