import Submission.Obl.Clifford__gaussianProfile.Disk
import Submission.Obl.Clifford__gaussianProfile.Radial

/-! # Local inverse charts through order eight -/
open Set Metric Filter
open scoped Topology ContDiff
open Submission.Lib.CliffordEllipse.Ellipse (Space Plane emb cauchy restrict jet_restrict)
open Submission.Lib.CliffordTrialChart (Charts X Model K X_smooth cover range_band)
open Submission.Lib.CliffordJetTransport (band)
open Submission.Lib.CliffordFixed (U)
open Submission.Lib.CliffordStripTrial (JBound)
open Submission.Obl.Clifford__trialAmplitudeJets
open Submission.Obl.Clifford__trialAmplitudeJets.Lift
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Radial

variable {p : Plane}

-- The same inverse as CliffordHeightOrder.Lift.Y_smooth, with the o115 matrix.
theorem smooth_Y (hp : p ∈ band) : ContDiffAt ℝ ∞ Y p := by
  have hs := narrow (range_band hp)
  have hv : 1 + 3*p.1/2 ≠ 0 := (v_pos hs).ne'
  have hk : ContDiffAt ℝ ∞ D p := (K_smooth hs).comp p contDiffAt_fst
  have hd : ContDiffAt ℝ ∞ (fun x : Plane => k' x.1) p := by
    unfold k' v
    fun_prop (disch := simp [hv])
  have hj : ContDiffAt ℝ ∞ (fun q : Plane => J q.1) p :=
    hk.sub (contDiffAt_fst.mul hd)
  have hA : ContDiffAt ℝ ∞ A p := (hk.pow 2).div hj (J_pos hs).ne'
  have hB : ContDiffAt ℝ ∞ B p := ((contDiffAt_snd.mul hd).mul hk).div hj (J_pos hs).ne'
  unfold Y
  fun_prop

theorem step (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 8) :
    ∃ d : ℝ, 0 < d ∧ n*d ≤ 0.01 ∧ 100/d^n ≤ (13:ℝ)/2 * 2000^n := by
  refine ⟨1/(100*n),by positivity,?_,?_⟩ <;> interval_cases n <;> norm_num

/-- Estimate a row of the matrix applied to an arbitrary real vector. -/
theorem applied (hp : p ∈ band) {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 8) (u : Plane)
    (L : Plane →L[ℝ] ℝ) (G : Space →L[ℂ] ℂ) (hG : ‖G‖ ≤ 1)
    (he : ∀ v, G (emb v) = ↑(L v)) :
    ‖iteratedFDeriv ℝ n (fun q => L (Y q u)) p‖ ≤ 13/2 * 2000^n * ‖u‖ := by
  let P : Space → ℂ := fun z => G (Transfer.Y z (emb u))
  have eq : (fun q => L (Y q u)) = restrict P := by
    funext q
    change L (Y q u) = (G (Transfer.Y (emb q) (emb u))).re
    rw [Transfer.Y_real,he,Complex.ofReal_re]
  have hc (z) (hz : z ∈ closedBall (emb p) 0.01) : ContDiffAt ℂ ∞ P z :=
    G.contDiff.contDiffAt.comp z ((complex_bound hp hz).2 (emb u))
  have hb (z) (hz : z ∈ closedBall (emb p) 0.01) : ‖P z‖ ≤ 100 * ‖u‖ := by
    refine ((G.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hG)).trans
      ((Transfer.Y_size z (emb u)).trans ?_)
    rw [Transfer.norm_emb]
    exact mul_le_mul_of_nonneg_right (complex_bound hp hz).1 (norm_nonneg _)
  obtain ⟨d,hd,hδ,hb'⟩ := step n hn hn'
  rw [eq]
  refine (jet_restrict (hc _ (mem_closedBall_self (by norm_num))) n).trans
    ((cauchy n hd (fun z hz => hc z (closedBall_subset_closedBall hδ hz))
      (fun z hz => hb z (closedBall_subset_closedBall hδ hz))).trans ?_)
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hb' (norm_nonneg _)

-- Use the evaluation argument of o115 TransferJets.jet_of_values for linear maps.
theorem matrix_jets (hp : p ∈ band) : JBound 8 (13/2) 2000 Y p := by
  intro n hn
  rcases Nat.eq_zero_or_pos n with h|h
  · rw [h,norm_iteratedFDeriv_zero,pow_zero,mul_one]
    exact norm_Y hp
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro t
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have hc (L : Plane →L[ℝ] ℝ) (G : Space →L[ℂ] ℂ) (hG : ‖G‖ ≤ 1)
      (he : ∀ v, G (emb v) = ↑(L v)) :
      ‖L (iteratedFDeriv ℝ n Y p t u)‖ ≤ (13/2 * 2000^n * ∏ i, ‖t i‖) * ‖u‖ := by
    let Q : EndPlane →L[ℝ] ℝ := L.comp (ContinuousLinearMap.apply ℝ Plane u)
    have h₀ := (iteratedFDeriv ℝ n (Q ∘ Y) p).le_opNorm t
    have h₁ := h₀.trans (mul_le_mul_of_nonneg_right (applied hp h hn u L G hG he)
      (show 0 ≤ ∏ i, ‖t i‖ by positivity))
    rw [Q.iteratedFDeriv_comp_left (smooth_Y hp) (by simp)] at h₁
    exact h₁.trans_eq (by ring)
  rw [Prod.norm_def]
  exact max_le (hc (.fst ℝ ℝ ℝ) (.fst ℂ ℂ ℂ) (ContinuousLinearMap.norm_fst_le ..)
    (fun _ => rfl)) (hc (.snd ℝ ℝ ℝ) (.snd ℂ ℂ ℂ) (ContinuousLinearMap.norm_snd_le ..)
    (fun _ => rfl))

theorem charts : Charts := by
  intro x hx
  obtain ⟨p,hp,he⟩ := cover hx
  have hb := interior_subset hp
  refine ⟨p,hp,he,X_smooth hb,Y,smooth_Y hb,?_,matrix_jets hb⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hp] with z hz using Y_right hz

theorem lift : Charts ∧ ∃ a, Model U a := ⟨charts,model⟩

end Submission.Obl.Clifford__gaussianProfile.Radial
