import Submission.Obl.Clifford__trialRealJets.Tail
import Submission.Obl.Clifford__trialRealJets.Identify
import Submission.Obl.Clifford__trialRealJets.ModelJets

/-! # Bounds for the first ten jets of the fixed polynomial on the real band -/

open scoped ContDiff
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordEllipse.Ellipse (Plane)
open Submission.Lib.CliffordFixed (G)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialRealJets.Full

theorem approx_eq : approx = (R:ℝ)⁻¹ • (Complex.reCLM ∘ layer 0 0) := by
  funext p
  have he := congrArg Complex.re (identity p)
  rw [Complex.ofReal_re,div_eq_inv_mul,← Complex.ofReal_natCast,← Complex.ofReal_inv,
    Complex.re_ofReal_mul] at he
  exact he.symm

theorem projected {p : Plane} (hp : p ∈ band) {n : ℕ} (hn : n ≤ 9) :
    ‖iteratedFDeriv ℝ n approx p‖ ≤ scale n * (1.05:ℝ) := by
  have hh : ‖Complex.reCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    simpa using fun z : ℂ => Complex.abs_re_le_norm z
  have hR : 0 < (R:ℝ) := by norm_num [R]
  have hd : ContDiffAt ℝ n (layer 0 0) p := (smooth 0 0).contDiffAt.of_le (by simp)
  rw [approx_eq,iteratedFDeriv_const_smul_apply
    (Complex.reCLM.contDiff.contDiffAt.comp _ hd),norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_le_iff₀ hR]
  refine (Complex.reCLM.norm_iteratedFDeriv_comp_left hd le_rfl).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) hh).trans ?_
  exact (derivative_layer hp n n hn 0 0 (by omega)).trans_eq (by ring)

def allowances : Fin 10 → ℝ :=
  ![3.2,5.5,90,1600,70000,3000000,1200000000,500000000000,
    200000000000000,120000000000000000]

theorem constants (j : ℕ) (hj : j ≤ 9) :
    (scale j:ℝ) * 1.05 + 7/10^16 / 0.00029^j ≤ allowances (Fin.ofNat 10 j) := by
  interval_cases j <;> norm_num [allowances,scale,Fin.ofNat]

theorem estimates (p : Plane) (hp : p ∈ band) (j : ℕ) (hj : j ≤ 9) :
    ‖iteratedFDeriv ℝ j G p‖ ≤ allowances (Fin.ofNat 10 j) := by
  have h := remainder hp hj
  have hG : ContDiff ℝ ∞ G :=
    Submission.Obl.Clifford__trialGrowth.Repair.fixed_smooth.2.1
  rw [iteratedFDeriv_sub_apply (hG.contDiffAt.of_le (by simp))
    (project_smooth.contDiffAt.of_le (by simp))] at h
  exact (norm_le_insert' _ _).trans ((add_le_add (projected hp hj) h).trans (constants j hj))

end Submission.Obl.Clifford__trialRealJets.Full
