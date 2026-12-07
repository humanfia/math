import Submission.CM163JParametric

set_option warningAsError false

noncomputable section

open Complex Filter Function UpperHalfPlane
open scoped Manifold Topology

namespace CM163Certificate

open Degree41Analytic

local notation "D" => Derivative.normalizedDerivOfComplex
local notation "Jₘ" => _root_.modularJ

theorem hasDerivAt_repPoint_guillera_coe (z : ℍ) :
    HasDerivAt
      (fun w : ℂ =>
        ((repPoint guilleraRoot (UpperHalfPlane.ofComplex w) : ℍ) : ℂ))
      ((1 : ℂ) / (41 : ℂ)) (z : ℂ) := by
  have haffine : HasDerivAt
      (fun w : ℂ => (w + (1680 : ℂ)) / (41 : ℂ))
      ((1 : ℂ) / (41 : ℂ)) (z : ℂ) := by
    simpa only [id_eq] using
      ((hasDerivAt_id (z : ℂ)).add_const (1680 : ℂ)).div_const (41 : ℂ)
  apply haffine.congr_of_eventuallyEq
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  simp only [coe_repPoint, guilleraRoot, repArg]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  norm_num

theorem normalizedDeriv_comp_repPoint_guillera (F : ℍ → ℂ)
    (hF : MDiff F) :
    D (fun z => F (repPoint guilleraRoot z)) =
      fun z => (1 / 41) * D F (repPoint guilleraRoot z) := by
  funext z
  have hofz : UpperHalfPlane.ofComplex (z : ℂ) = z := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos]
  have houter :=
    (UpperHalfPlane.mdifferentiableAt_iff.mp
      (hF (repPoint guilleraRoot (UpperHalfPlane.ofComplex (z : ℂ))))).hasDerivAt
  have hcomp := houter.comp (z : ℂ) (hasDerivAt_repPoint_guillera_coe z)
  rw [hofz] at hcomp
  have htarget : HasDerivAt
      ((fun z : ℍ => F (repPoint guilleraRoot z)) ∘
        UpperHalfPlane.ofComplex)
      (deriv (F ∘ UpperHalfPlane.ofComplex)
          (repPoint guilleraRoot z : ℂ) * (1 / 41))
      (z : ℂ) := by
    apply hcomp.congr_of_eventuallyEq
    filter_upwards with w
    simp only [Function.comp_apply]
    congr 1
    apply UpperHalfPlane.ext
    simp only [coe_repPoint]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos
      (repArg_mem guilleraRoot (UpperHalfPlane.ofComplex w))]
  unfold Derivative.normalizedDerivOfComplex
  rw [htarget.deriv]
  ring

theorem cmA_D_function :
    D cmA = fun z => (1 / 41) * D Jₘ (repPoint guilleraRoot z) := by
  exact normalizedDeriv_comp_repPoint_guillera Jₘ
    round7_modularJ_mdifferentiable

theorem cmA_D2_function :
    D (D cmA) =
      fun z => (1 / 41 ^ 2) * D (D Jₘ) (repPoint guilleraRoot z) := by
  rw [cmA_D_function]
  change D ((1 / 41 : ℂ) •
      (fun z => D Jₘ (repPoint guilleraRoot z))) = _
  rw [Derivative.normalizedDerivOfComplex_smul]
  · rw [normalizedDeriv_comp_repPoint_guillera (D Jₘ)
      (Derivative.normalizedDerivOfComplex_mdifferentiable
        round7_modularJ_mdifferentiable)]
    funext z
    change (1 / 41 : ℂ) * ((1 / 41) * D (D Jₘ)
      (repPoint guilleraRoot z)) = _
    ring
  · exact (Derivative.normalizedDerivOfComplex_mdifferentiable
      round7_modularJ_mdifferentiable).comp
        (repPoint_mdifferentiable guilleraRoot)

def cmLambda : ℂ := (tau163 : ℂ) ^ 2 / 41

def cmNu : ℂ :=
  2 * (2 * Real.pi * Complex.I)⁻¹ * (tau163 : ℂ) ^ 3 / 41 ^ 2

theorem cmA_first_modular :
    D cmA tau163 = cmLambda * D cmB tau163 := by
  have h := congrFun cmA_D_function tau163
  rw [← cmGamma_smul_tau163, DJ_at_cmGamma_tau163] at h
  unfold cmLambda cmB
  norm_num at h ⊢
  linear_combination h

theorem cmA_second_modular :
    D (D cmA) tau163 =
      cmLambda ^ 2 * D (D cmB) tau163 + cmNu * D cmB tau163 := by
  have h := congrFun cmA_D2_function tau163
  rw [← cmGamma_smul_tau163, D2J_at_cmGamma_tau163] at h
  unfold cmLambda cmNu cmB
  norm_num at h ⊢
  linear_combination h

end CM163Certificate
