import Submission.Degree41Final

set_option warningAsError false

noncomputable section

open Complex EisensteinSeries Function MatrixGroups ModularForm UpperHalfPlane
open scoped ComplexConjugate Real Topology

namespace CM163Certificate

open Degree41Analytic WeberSystemCertificate

/-- The CM point of discriminant `-163`, in the convention in which
`qParam 1 tau163 = -exp (-pi * sqrt 163)`. -/
def tau163 : ℍ :=
  ⟨(1 + Complex.I * Real.sqrt 163) / 2, by
    simp⟩

@[simp] theorem coe_tau163 :
    (tau163 : ℂ) = (1 + Complex.I * Real.sqrt 163) / 2 := rfl

@[simp] theorem tau163_im : tau163.im = Real.sqrt 163 / 2 := by
  simp [tau163]

theorem sqrt163_pos : 0 < Real.sqrt 163 := Real.sqrt_pos.2 (by norm_num)

theorem tau163_high : (5 : ℝ) / 4 < tau163.im := by
  rw [tau163_im]
  have hs : (5 : ℝ) / 2 < Real.sqrt 163 := by
    nlinarith [Real.sqrt_nonneg (163 : ℝ),
      Real.sq_sqrt (show (0 : ℝ) ≤ 163 by norm_num)]
  linarith

theorem tau163_ne_zero : (tau163 : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp [tau163, sqrt163_pos.ne'] at him

theorem tau163_mul_sub_one :
    (tau163 : ℂ) * ((tau163 : ℂ) - 1) = -41 := by
  apply Complex.ext
  · simp [tau163, Complex.mul_re]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 163 by norm_num)]
  · simp [tau163, Complex.mul_im]
    ring

theorem qParam_tau163 :
    Function.Periodic.qParam (1 : ℝ) (tau163 : ℂ) =
      -(Real.exp (-Real.pi * Real.sqrt 163) : ℝ) := by
  rw [Function.Periodic.qParam]
  norm_num
  have hexponent :
      2 * (Real.pi : ℂ) * Complex.I *
          ((1 + Complex.I * Real.sqrt 163) / 2) =
        ((-Real.pi * Real.sqrt 163 : ℝ) : ℂ) + Real.pi * Complex.I := by
    calc
      2 * (Real.pi : ℂ) * Complex.I *
          ((1 + Complex.I * Real.sqrt 163) / 2) =
          Real.pi * Complex.I +
            Real.pi * (Complex.I * Complex.I) * Real.sqrt 163 := by ring
      _ = ((-Real.pi * Real.sqrt 163 : ℝ) : ℂ) +
          Real.pi * Complex.I := by
        rw [Complex.I_mul_I]
        push_cast
        ring
  rw [hexponent, Complex.exp_add, ← Complex.ofReal_exp,
    Complex.exp_pi_mul_I]
  rw [mul_neg, mul_one]
  congr 2
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- Public research-stream alias for Milla's normalized modular invariant. -/
def modularJ (z : ℍ) : ℂ := WeberSystemCertificate.modularJ z

/-- Milla's almost-holomorphic weight-two correction. -/
def E2star (z : ℍ) : ℂ :=
  E2 z - 3 / ((Real.pi * z.im : ℝ) : ℂ)

/-- Milla's normalized `s₂` convention. -/
def s2 (z : ℍ) : ℂ := E₄ z / E₆ z * E2star z

def guilleraState : WeberState := (.f, (2 : Fin 24))

def guilleraRoot : RootRep := some (35 : Fin 41)

def guilleraUAnalytic : ℂ :=
  rootValue guilleraState guilleraRoot tau163 ^ 2

def guilleraVAnalytic : ℂ :=
  stateValue guilleraState tau163 ^ 2

theorem p41Value_state_root (s : WeberState) (r : RootRep) (z : ℍ) :
    p41Value (stateValue s z ^ 2) (rootValue s r z ^ 2) = 0 := by
  apply p41Value_squares_eq_zero_of_phi41Value_eq_zero
  exact phi41Value_root_of_tendsto all_orbitNorm_tendsto_zero s r z

theorem p41Value_guillera_analytic_swapped :
    p41Value guilleraVAnalytic guilleraUAnalytic = 0 := by
  exact p41Value_state_root guilleraState guilleraRoot tau163

theorem scaledState_guilleraState :
    scaledState guilleraState = (.f, (10 : Fin 24)) := by
  decide +kernel

theorem repPoint_guilleraRoot_tau163 :
    repPoint guilleraRoot tau163 =
      (ModularGroup.T ^ (41 : ℕ)) • (ModularGroup.S • tau163) := by
  apply UpperHalfPlane.ext
  rw [coe_T_pow_smul, WeberSystemCertificate.coe_S_smul]
  simp only [coe_repPoint, guilleraRoot, repArg]
  rw [show (tau163 : ℂ)⁻¹ = -((tau163 : ℂ) - 1) / 41 by
    apply inv_eq_of_mul_eq_one_right
    calc
      (tau163 : ℂ) * (-((tau163 : ℂ) - 1) / 41) =
          -((tau163 : ℂ) * ((tau163 : ℂ) - 1)) / 41 := by ring
      _ = 1 := by rw [tau163_mul_sub_one]; norm_num]
  norm_num
  ring

theorem rootValue_guillera_eq_f2_state :
    rootValue guilleraState guilleraRoot tau163 =
      stateValue (.f2, (6 : Fin 24)) tau163 := by
  rw [rootValue, scaledState_guilleraState, repPoint_guilleraRoot_tau163,
    stateValue_T_iter, stateValue_S]
  congr 1

theorem guilleraUAnalytic_eq_f2_state_sq :
    guilleraUAnalytic = stateValue (.f2, (6 : Fin 24)) tau163 ^ 2 := by
  rw [guilleraUAnalytic, rootValue_guillera_eq_f2_state]

end CM163Certificate
