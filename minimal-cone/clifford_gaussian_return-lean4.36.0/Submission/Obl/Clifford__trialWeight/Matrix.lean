-- Adapted from o074 x0200 f902264, Matrix.lean
import Submission.Obl.Clifford__trialWeight.Lift

/-! # The inverse differential -/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordTrialChart (K w X range_band K_pos Charts cover X_smooth)
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordEllipse.Ellipse (Plane)
open Submission.Lib.CliffordStripTrial (JBound)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialWeight.Lift

abbrev EndPlane := Plane →L[ℝ] Plane
def E11 : EndPlane :=
  (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
def E21 : EndPlane :=
  (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
def E22 : EndPlane :=
  (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

def A (p : Plane) := K p.1 ^ 2 / J p.1
def B (p : Plane) := p.2 * k' p.1 * K p.1 / J p.1
def D (p : Plane) := K p.1
def Y (p : Plane) : EndPlane := A p • E11 + B p • E21 + D p • E22

theorem Y_apply (p u : Plane) : Y p u = (A p*u.1,B p*u.1 + D p*u.2) := by
  change (A p • (u.1,(0:ℝ)) + B p • ((0:ℝ),u.1) + D p • ((0:ℝ),u.2)) = _
  ext <;> simp

variable {p : Plane}

theorem X_deriv (hp : p ∈ band) (u : Plane) : fderiv ℝ X p u =
    (J p.1/K p.1^2*u.1, p.2*(-k' p.1/K p.1^2*u.1)+(K p.1)⁻¹*u.2) := by
  have hs := narrow (range_band hp)
  have hr := (R_deriv hs).comp_hasFDerivAt (𝕜 := ℝ) (f := fun q : Plane => q.1) p hasFDerivAt_fst
  have hd := ((K_deriv hs).inv (K_pos hp).ne').comp_hasFDerivAt (𝕜 := ℝ) (f := fun q : Plane => q.1)
    p hasFDerivAt_fst
  have h := hr.prodMk (hasFDerivAt_snd.fun_mul hd)
  have e : X = fun z : Plane => ((R ∘ Prod.fst) z,z.2 * (K⁻¹ ∘ Prod.fst) z) := by
    funext z
    exact Prod.ext rfl (div_eq_mul_inv _ _)
  rw [e,h.fderiv]
  rfl

theorem Y_right (hp : p ∈ band) :
    (fderiv ℝ X p).comp (Y p) = ContinuousLinearMap.id ℝ Plane := by
  have hk := K_pos hp
  have hj := J_pos (narrow (range_band hp))
  apply ContinuousLinearMap.ext
  intro u
  rw [ContinuousLinearMap.comp_apply, X_deriv hp,Y_apply,ContinuousLinearMap.id_apply]
  dsimp only [A,B,D]
  apply Prod.ext <;> dsimp <;> field_simp
  ring

theorem v_range (hp : p ∈ band) : 999/1000 ≤ v p.1 ∧ v p.1 ≤ 2501/1000 := by
  have h := range_band hp
  delta v
  constructor <;> linarith [h.1,h.2]

end Submission.Obl.Clifford__trialWeight.Lift
