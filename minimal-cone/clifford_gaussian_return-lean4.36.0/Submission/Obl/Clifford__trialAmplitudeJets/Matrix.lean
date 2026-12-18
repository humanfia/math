-- Adapted from o074, x0200, 002a961, Lift.lean
-- Adapted from o074, x0200, 8987696, Matrix.lean
import Submission.Lib.CliffordTrialChart

/-! # The right inverse of the real chart differential -/

open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordTrialChart (K w X range_band K_pos)
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordEllipse.Ellipse (Plane)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialAmplitudeJets.Lift

def wide := Ioo (-(1:ℝ)/1000) (1+1/1000)
def core := Icc (-((13:ℝ)/100000)) (1+6/100000)
def v (s : ℝ) := 1 + 3*s/2
def k' (s : ℝ) := 1 - 32*(4-3*s/2)/(5*v s^3)
def J (s : ℝ) := K s - s*k' s
def R (s : ℝ) := s / K s

variable {s : ℝ}

theorem narrow : core ⊆ wide := by
  intro t ht
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem v_pos (hs : s ∈ wide) : 0 < v s := by
  delta v
  linarith [hs.1]

theorem K_wide (hs : s ∈ wide) : 0 < K s := by
  have h := v_pos hs
  have h₀ := hs.1
  have h₁ := hs.2
  change 0 < s + 32*(1-s)/(5*v s^2)
  rw [add_comm,← neg_lt_iff_pos_add,lt_div_iff₀ (by positivity)]
  rcases le_total 0 s with he|he
  · have hu : 1 ≤ v s := by delta v; linarith
    have hc : 1 ≤ v s ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hc he]
  · have hu : v s ≤ 1 := by delta v; linarith
    have hc : v s ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonpos_left hc he]

theorem J_eq (hs : s ∈ wide) : J s = 32 * w s / (5 * v s^3) := by
  have h := v_pos hs
  change s + 32*(1-s)/(5*v s^2) - s*(1 - 32*(4-3*s/2)/(5*v s^3)) = _
  field_simp
  delta w v
  ring

theorem J_pos (hs : s ∈ wide) : 0 < J s := by
  have h : 0 < w s := by
    delta w
    nlinarith [hs.1,hs.2]
  have hv := v_pos hs
  rw [J_eq hs]
  positivity

theorem K_smooth (hs : s ∈ wide) : ContDiffAt ℝ ∞ K s := by
  have h : 0 < 1 + 3*s/2 := v_pos hs
  delta K
  fun_prop (disch := positivity)

theorem K_deriv (hs : s ∈ wide) : HasDerivAt K (k' s) s := by
  have hv : 0 < 1 + 3*s/2 := v_pos hs
  have ht := hasDerivAt_id' s
  have h₁ := (ht.const_sub 1).const_mul 32
  have h₂ := ((((ht.const_mul 3).div_const 2).const_add 1).fun_pow 2).const_mul 5
  have hn : 5 * (1 + 3*s/2)^2 ≠ 0 := by positivity
  convert ht.fun_add (h₁.div h₂ hn) using 1
  · rfl
  · delta k' v
    generalize hx : 1+3*s/2 = x at hv ⊢
    field_simp
    subst x
    ring

theorem R_smooth (hs : s ∈ wide) : ContDiffAt ℝ ∞ R s :=
  contDiffAt_id.div (K_smooth hs) (K_wide hs).ne'

theorem R_deriv (hs : s ∈ wide) : HasDerivAt R (J s / (K s)^2) s := by
  have h := (hasDerivAt_id' s).div (K_deriv hs) (K_wide hs).ne'
  rw [one_mul] at h
  exact h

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

end Submission.Obl.Clifford__trialAmplitudeJets.Lift
