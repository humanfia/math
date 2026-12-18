import Submission.Obl.Clifford__trialAmplitudeJets.TransferReal
import Submission.Obl.Clifford__trialAmplitudeJets.TransferBounds
import Submission.Lib.CliffordStripTrial

/-! # Cauchy estimates for the transported Hessians -/

open Set Metric Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordEllipse.Ellipse (Space Plane emb restrict cauchy jet_restrict)
open Submission.Lib.CliffordHessianBoxes (budgets)
open Submission.Lib.CliffordBernsteinFit (Data)
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordTrialChart (X Model X_smooth)
open Submission.Lib.CliffordTriangle.Triangle (time)
open Submission.Lib.CliffordFixed (U)
open Submission.Lib.CliffordStripTrial (JBound)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialAmplitudeJets.Transfer

abbrev Form := Plane →L[ℝ] Plane →L[ℝ] ℝ

variable {p : Plane} {a : Plane → ℝ} {P : Space → ℂ} {n : ℕ}

/-- Test a jet of a bilinear form against arbitrary pairs of directions. -/
theorem jet_of_values {H : Plane → Form} (hs : ContDiffAt ℝ ∞ H p)
    {K : ℝ} (hk : 0 ≤ K)
    (hv : ∀ u v : Plane, ‖iteratedFDeriv ℝ n (fun q => H q u v) p‖ ≤ K * ‖u‖ * ‖v‖) :
    ‖iteratedFDeriv ℝ n H p‖ ≤ K := by
  apply ContinuousMultilinearMap.opNorm_le_bound hk
  intro t
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let L : Form →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ v).comp
    (ContinuousLinearMap.apply ℝ (Plane →L[ℝ] ℝ) u)
  have h := (iteratedFDeriv ℝ n (L ∘ H) p).le_opNorm t
  have h' := h.trans (mul_le_mul_of_nonneg_right (hv u v)
    (show 0 ≤ ∏ i, ‖t i‖ by positivity))
  rw [L.iteratedFDeriv_comp_left hs (by simp)] at h'
  exact h'.trans_eq (by ring)

/-- Pass the scalar complex estimate through restriction to the real band. -/
theorem jet_from_ball {f : Plane → ℝ} (hp : p ∈ interior band)
    (he : ∀ q ∈ interior band, P (emb q) = (f q:ℂ)) {K d : ℝ}
    (hd : 0 < d) (hn : n * d ≤ 3/2000)
    (hb : ∀ z ∈ closedBall (emb p) (3/2000), ContDiffAt ℂ ∞ P z ∧ ‖P z‖ ≤ K) :
    ‖iteratedFDeriv ℝ n f p‖ ≤ K / d^n := by
  have eq : f =ᶠ[𝓝 p] restrict P := by
    filter_upwards [isOpen_interior.mem_nhds hp] with q hq
    change f q = (P (emb q)).re
    rw [he q hq,Complex.ofReal_re]
  rw [(eq.iteratedFDeriv ℝ n).eq_of_nhds]
  have hc := (hb _ (mem_closedBall_self (by norm_num))).1
  exact (jet_restrict hc n).trans (cauchy n hd
    (fun z hz => (hb z (closedBall_subset_closedBall hn hz)).1)
    (fun z hz => (hb z (closedBall_subset_closedBall hn hz)).2))

theorem hessian_smooth (hp : p ∈ interior band) (ha : ContDiff ℝ ∞ a) :
    ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ a) ∘ X) p := by
  have h : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ a)) :=
    (ha.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
  exact h.contDiffAt.comp p (X_smooth (interior_subset hp))

variable (d : Data P) (ha : Model U a)
include d ha

theorem amplitude_jets (hp : p ∈ interior band) :
    |a (X p)| ≤ 100 ∧ ‖fderiv ℝ a (X p)‖ ≤ 1000 ∧
      JBound 1 300000 500 (fderiv ℝ (fderiv ℝ a) ∘ X) p := by
  have hp' := interior_subset hp
  have hz : emb p ∈ closedBall (emb p) (3/2000) := mem_closedBall_self (by norm_num)
  have b := complex_bounds d hp' hz
  obtain ⟨-,-,-,hb,hf,-⟩ := budgets hp' hz
  refine ⟨?_,?_,?_⟩
  · have e := b.B_size.trans hb
    rw [B_real d ha hp',Complex.norm_real,Real.norm_eq_abs] at e
    exact e.trans (by norm_num)
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    have h := b.A₁_size (mem_univ (emb v))
    rw [A₁_real d ha hp,Complex.norm_real,norm_emb] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hf.trans (by norm_num)) (norm_nonneg _))
  intro i hi
  apply jet_of_values (hessian_smooth hp ha.amplitude.1) (by positivity)
  intro u v
  refine (jet_from_ball hp (P := A₂ P (emb u) (emb v))
    (fun q hq => A₂_real d ha hq u v) (K := 120000 * ‖u‖ * ‖v‖)
    (d := 3/2000) (by norm_num) (by interval_cases i <;> norm_num) ?_).trans ?_
  · intro z h
    have bz := complex_bounds d hp' h
    obtain ⟨-,-,-,-,-,hs,-⟩ := budgets hp' h
    refine ⟨smooth_A₂ d bz.reg _ _,?_⟩
    have e := bz.A₂_size d (mem_univ (emb u)) (mem_univ (emb v))
    rw [norm_emb,norm_emb] at e
    exact e.trans (by gcongr)
  · rw [mul_div_right_comm,mul_div_right_comm]
    gcongr
    interval_cases i <;> norm_num

end Submission.Obl.Clifford__trialAmplitudeJets.Transfer
