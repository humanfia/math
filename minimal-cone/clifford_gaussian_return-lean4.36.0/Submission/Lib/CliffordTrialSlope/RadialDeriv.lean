-- Adapted from: here:o074
-- Adapted from o074, x0200, 002a961, Lift.lean
-- Adapted from o074, x0200, 8987696, Matrix.lean
-- Adapted from o074, x0200 and x0222, 4ee4886, Window.lean
import Submission.Lib.CliffordTrialChart
import Submission.Lib.CliffordJetWindow

/-! # The radial derivative and its sign -/
open Set
open scoped ContDiff
open Submission.Lib.CliffordTrialChart (K X w K_pos range_band)
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordEllipse.Ellipse (Plane)
open Submission.Lib.CliffordJetWindow (radius denom)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordTrialSlope
theorem radius_eq {s : ℝ} (h : s ∈ Ioc (0:ℝ) 1) : radius s = s / K s := by
  have hk : 0 < K s := K_pos (p := (s,0)) ⟨by simp; linarith [h.1],by dsimp; linarith [h.2]⟩
  delta radius
  rw [div_eq_div_iff (denom ⟨h.1.le,h.2⟩).ne' hk.ne']
  have hs := h.1
  delta K
  field_simp
  ring

namespace Lift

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

variable {p : Plane}

theorem v_range (hp : p ∈ band) : 999/1000 ≤ v p.1 ∧ v p.1 ≤ 2501/1000 := by
  have h := range_band hp
  delta v
  constructor <;> linarith [h.1,h.2]

theorem k'_range (hp : p ∈ band) : -26 ≤ k' p.1 ∧ k' p.1 ≤ 0 := by
  obtain ⟨hl,hu⟩ := v_range hp
  have h := v_pos (narrow (range_band hp))
  have hl' := pow_le_pow_left₀ (by norm_num) hl 3
  have hu' := pow_le_pow_left₀ h.le hu 3
  have hs := range_band hp
  delta k'
  rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,sub_le_iff_le_add,zero_add,
    div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  constructor <;> linarith [hs.1,hs.2]

end Lift
end Submission.Lib.CliffordTrialSlope
