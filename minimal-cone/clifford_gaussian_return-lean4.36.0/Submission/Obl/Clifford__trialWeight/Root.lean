-- Adapted from o074 x0200 f902264, Root.lean
import Submission.Lib.CliffordTrialChart

/-! # Cauchy bounds for a ratio of square roots -/
open Set Filter Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordEllipse.Ellipse (Plane Space emb restrict jet_restrict cauchy)
open Submission.Lib.CliffordStripTrial (JBound)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialWeight.Root

def root (z : ℂ) := Complex.exp (Complex.log z / 2)

theorem root_sq {z : ℂ} (h : 0 < z.re) : root z ^ 2 = z := by
  have hz : z ≠ 0 := fun he => by rw [he,Complex.zero_re] at h; exact lt_irrefl _ h
  rw [root,sq,← Complex.exp_add,add_halves,Complex.exp_log hz]

theorem of_real {t : ℝ} (h : 0 < t) : root t = (√t:ℝ) := by
  have he : Real.exp (Real.log t/2) = √t := by
    apply (sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp
    rw [sq,← Real.exp_add,add_halves,Real.exp_log h,Real.sq_sqrt h.le]
  rw [← he,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_log h.le]
  norm_num [root]

theorem root_smooth {z : ℂ} (h : 0 < z.re) : ContDiffAt ℂ ∞ root z :=
  ((Complex.contDiffAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl h))).div_const 2).cexp

theorem root_norm {z : ℂ} (h : 0 < z.re) : ‖root z‖^2 = ‖z‖ := by
  rw [← norm_pow,root_sq h]

def ratio (H Q : Space → ℂ) (z : Space) := root (H z) / root (Q z)^3

def Good (H Q : Space → ℂ) (p : Plane) : Prop :=
  ∀ z ∈ closedBall (emb p) (3/10000), ContDiffAt ℂ ∞ H z ∧ ContDiffAt ℂ ∞ Q z ∧
    0 < (H z).re ∧ ‖H z‖ ≤ 8 ∧ 3/10 ≤ (Q z).re

variable {H Q : Space → ℂ} {p : Plane}

theorem Good.bound (h : Good H Q p) {z : Space} (hz : z ∈ closedBall (emb p) (3/10000)) :
    ContDiffAt ℂ ∞ (ratio H Q) z ∧ ‖ratio H Q z‖ ≤ 20 := by
  obtain ⟨hH,hQ,h₀,h₁,h₂⟩ := h z hz
  have hq : 0 < (Q z).re := by linarith
  have hq₁ : 3/10 ≤ ‖root (Q z)‖^2 := by
    rw [root_norm hq]
    exact h₂.trans (Complex.re_le_norm _)
  have hp : 0 < ‖root (Q z)‖ := lt_of_le_of_ne (norm_nonneg _) (by
    intro he
    rw [← he] at hq₁
    norm_num at hq₁)
  refine ⟨((root_smooth h₀).comp z hH).div (((root_smooth hq).comp z hQ).pow 3)
    (pow_ne_zero _ (norm_pos_iff.mp hp)),?_⟩
  rw [ratio,norm_div,norm_pow,div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [root_norm h₀,mul_pow,← pow_mul,Nat.mul_comm, pow_mul]
  have h₃ := pow_le_pow_left₀ (by norm_num) hq₁ 3
  linarith

theorem Good.jets (h : Good H Q p) {f : Plane → ℝ}
    (he : f =ᶠ[𝓝 p] restrict (ratio H Q)) :
    ContDiffAt ℝ ∞ f p ∧ JBound 8 20 27000 f p := by
  have hc := (h.bound (mem_closedBall_self (by norm_num))).1
  have hs : ContDiffAt ℝ ∞ (restrict (ratio H Q)) p :=
    Complex.reCLM.contDiff.contDiffAt.comp p
      ((hc.restrict_scalars ℝ).comp p emb.contDiff.contDiffAt)
  refine ⟨hs.congr_of_eventuallyEq he, JBound.congr ?_ he.symm⟩
  intro j hj
  have sub : closedBall (emb p) (j*(1/27000)) ⊆ closedBall (emb p) (3/10000) := by
    have hj' : (j:ℝ) ≤ 8 := by exact_mod_cast hj
    exact closedBall_subset_closedBall (by linarith)
  apply (jet_restrict hc j).trans
  have h₁ := cauchy j (show (0:ℝ) < 1/27000 by norm_num)
    (fun _ hz => (h.bound (sub hz)).1) (fun _ hz => (h.bound (sub hz)).2)
  rwa [one_div,inv_pow,div_inv_eq_mul] at h₁

end Submission.Obl.Clifford__trialWeight.Root
