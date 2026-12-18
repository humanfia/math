import Submission.Lib.CliffordHessianBoxes

/-! # Analytic square root in the change of radial variable -/

open Set Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordEllipse.Ellipse (Space Plane emb)
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordHessianBoxes (Kc K₁ K₂ J V R R₁ R₂ has_Kc has_K₁ budgets)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialAmplitudeJets.Transfer

structure Regular (s : ℂ) : Prop where
  hv : V s ≠ 0
  hk : 0 < (Kc s).re
  hj : J s ≠ 0

variable {s : ℂ} {z : Space}

theorem regular {p : Plane} (hp : p ∈ band) (hz : z ∈ closedBall (emb p) (3/2000)) :
    Regular z.1 := by
  obtain ⟨hv,hk,hj,-⟩ := budgets hp hz
  exact ⟨hv,hk,hj⟩

def root (s : ℂ) := Complex.sqrt (Kc s)
def root₁ (s : ℂ) := K₁ s*(1/root s)/2
def root₂ (s : ℂ) := K₂ s*(1/root s)/2 - K₁ s^2*(1/root s)/(4*Kc s)

namespace Regular
variable (h : Regular s)
include h

theorem slit : Kc s ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (.inl h.hk)
theorem ne : Kc s ≠ 0 := Complex.slitPlane_ne_zero h.slit

theorem square : root s ^ 2 = Kc s := by
  rw [root,sqrt_eq_exp h.ne,sq,← Complex.exp_add,add_halves,Complex.exp_log h.ne]

theorem root_ne : root s ≠ 0 := by
  intro he
  apply h.ne
  rw [← h.square,he]
  norm_num

theorem root_deriv : HasDerivAt root (root₁ s) s := by
  have hd := (Complex.hasDerivAt_sqrt h.slit).comp s (has_Kc h.hv)
  rw [neg_div,Complex.cpow_neg,one_div] at hd
  have ee : root₁ s = (Kc s ^ (2⁻¹:ℂ))⁻¹ / 2 * K₁ s := by
    change K₁ s*(1/root s)/2 = (root s)⁻¹ / 2 * K₁ s
    ring
  rw [ee]
  exact hd

theorem root₁_deriv : HasDerivAt root₁ (root₂ s) s := by
  have hd := ((has_K₁ h.hv).fun_mul
    ((hasDerivAt_const s (1:ℂ)).fun_div h.root_deriv h.root_ne)).div_const 2
  convert hd using 1
  · rfl
  unfold root₂ root₁
  rw [← h.square]
  have he := h.root_ne
  field_simp
  ring

theorem smooth_K : ContDiffAt ℂ ∞ Kc s := by
  have hv : 1 + 3*s/2 ≠ 0 := h.hv
  delta Kc V
  fun_prop (disch := simp [hv])

theorem smooth_root : ContDiffAt ℂ ∞ root s :=
  (Complex.differentiableOn_sqrt.analyticAt
    (Complex.isOpen_slitPlane.mem_nhds h.slit)).contDiffAt.comp s h.smooth_K

end Regular

theorem root_size (h : Regular z.1) : ‖root z.1‖ = R z := by
  delta R
  rw [← h.square,norm_pow,Real.sqrt_sq (norm_nonneg _)]

theorem root₁_size (h : Regular z.1) : ‖root₁ z.1‖ = R₁ z := by
  delta root₁ R₁
  rw [norm_div,norm_mul,norm_div,norm_one,Complex.norm_ofNat,root_size h]

theorem root₂_size (h : Regular z.1) : ‖root₂ z.1‖ ≤ R₂ z := by
  delta root₂ R₂
  apply (norm_sub_le ..).trans_eq
  simp only [norm_div,norm_mul,norm_pow,root_size h,Complex.norm_ofNat,norm_one]

end Submission.Obl.Clifford__trialAmplitudeJets.Transfer
