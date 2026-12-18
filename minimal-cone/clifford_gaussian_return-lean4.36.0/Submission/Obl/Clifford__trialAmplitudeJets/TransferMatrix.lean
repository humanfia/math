import Submission.Obl.Clifford__trialAmplitudeJets.RootDerivative
import Submission.Obl.Clifford__trialAmplitudeJets.Matrix

/-! # The inverse matrix in complex coordinates -/

open Set Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordEllipse.Ellipse (Space Plane emb)
open Submission.Lib.CliffordHessianBoxes (Kc K₁ K₂ J V M D has_Kc has_K₁)
open Submission.Lib.CliffordTrialChart (K)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialAmplitudeJets.Transfer

def aa (s : ℂ) := Kc s^2/J s
def bb (s : ℂ) := K₁ s*Kc s/J s
def aa₁ (s : ℂ) := Kc s/J s*(2*K₁ s+s*K₂ s*Kc s/J s)
def bb₁ (s : ℂ) := (K₂ s*Kc s+K₁ s^2)/J s + s*K₁ s*Kc s*K₂ s/J s^2

def Y (z v : Space) : Space := (aa z.1*v.1, Kc z.1*v.2 + z.2*bb z.1*v.1)
def Y₁ (z u v : Space) : Space :=
  (aa₁ z.1*u.1*v.1,K₁ z.1*u.1*v.2 + (u.2*bb z.1 + z.2*(bb₁ z.1*u.1))*v.1)

namespace Regular
variable {s : ℂ} (h : Regular s)
include h

theorem has_J : HasDerivAt J (-s*K₂ s) s := by
  refine ((has_Kc h.hv).sub ((hasDerivAt_id' s).fun_mul (has_K₁ h.hv))).congr_deriv ?_
  ring

theorem has_aa : HasDerivAt aa (aa₁ s) s := by
  refine (((has_Kc h.hv).fun_pow 2).fun_div h.has_J h.hj).congr_deriv ?_
  unfold aa₁
  have := h.hj
  norm_num
  field_simp

theorem has_bb : HasDerivAt bb (bb₁ s) s := by
  refine (((has_K₁ h.hv).fun_mul (has_Kc h.hv)).fun_div h.has_J h.hj).congr_deriv ?_
  unfold bb₁
  have := h.hj
  field_simp
  ring

theorem smooth_K₁ : ContDiffAt ℂ ∞ K₁ s := by
  have hv : 1 + 3*s/2 ≠ 0 := h.hv
  delta K₁ V
  fun_prop (disch := simp [hv])

theorem smooth_J : ContDiffAt ℂ ∞ J s :=
  h.smooth_K.sub (contDiffAt_id.mul h.smooth_K₁)

end Regular

variable {z : Space}

theorem smooth_Y (h : Regular z.1) (v : Space) : ContDiffAt ℂ ∞ (fun q => Y q v) z := by
  have ha : ContDiffAt ℂ ∞ aa z.1 := (h.smooth_K.pow 2).div h.smooth_J h.hj
  have hb : ContDiffAt ℂ ∞ bb z.1 := (h.smooth_K₁.mul h.smooth_K).div h.smooth_J h.hj
  exact ((ha.comp z contDiffAt_fst).mul contDiffAt_const).prodMk
    (((h.smooth_K.comp z contDiffAt_fst).mul contDiffAt_const).add
     ((contDiffAt_snd.mul (hb.comp z contDiffAt_fst)).mul contDiffAt_const))

theorem Y_path {q : ℂ → Space} {u : Space} {t : ℂ} (h : Regular (q t).1)
    (hq : HasDerivAt q u t) (v : Space) :
    HasDerivAt (fun r => Y (q r) v) (Y₁ (q t) u v) t := by
  have h₁ : HasDerivAt (fun r => (q r).1) u.1 t := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hq
  have h₂ : HasDerivAt (fun r => (q r).2) u.2 t := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hq
  have ha := h.has_aa.comp (h := fun r => (q r).1) t h₁
  have hb := h.has_bb.comp (h := fun r => (q r).1) t h₁
  have hk := (has_Kc h.hv).comp (h := fun r => (q r).1) t h₁
  exact (ha.mul_const v.1).prodMk ((hk.mul_const v.2).fun_add
      ((h₂.fun_mul hb).mul_const v.1))

theorem Y_real (p v : Plane) : Y (emb p) (emb v) = emb (Lift.Y p v) := by
  rw [Lift.Y_apply]
  change Y ((p.1:ℂ),(p.2:ℂ)) ((v.1:ℂ),(v.2:ℂ)) =
    ((↑(Lift.A p*v.1):ℂ),(↑(Lift.B p*v.1+Lift.D p*v.2):ℂ))
  apply Prod.ext <;> dsimp only [Y,aa,bb,Lift.A,Lift.B,Lift.D,Lift.J,Lift.k',Lift.v,
    Kc,K₁,K,V] <;> delta J Kc K₁ V <;> push_cast <;> ring

theorem Y₁_real (p u v : Plane) : ∃ w, emb w = Y₁ (emb p) (emb u) (emb v) := by
  let y := Y₁ (emb p) (emb u) (emb v)
  refine ⟨(y.1.re,y.2.re),?_⟩
  change (↑y.1.re,↑y.2.re) = y
  apply Prod.ext <;> apply Complex.conj_eq_iff_re.mp
  all_goals
    dsimp only [y,Y₁,aa₁,bb,bb₁]
    delta J Kc K₁ K₂ V emb
    simp [map_ofNat]

theorem Y_size (z v : Space) : ‖Y z v‖ ≤ M z * ‖v‖ := by
  rw [Prod.norm_def]
  dsimp only [Y,M,aa,bb]
  apply max_le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
    rw [norm_mul,norm_div,norm_pow]
    gcongr
    exact norm_fst_le v
  · refine (norm_add_le ..).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)))
    simp only [norm_mul,norm_div]
    calc
      _ ≤ ‖Kc z.1‖*‖v‖ + ‖z.2‖*(‖K₁ z.1‖*‖Kc z.1‖/‖J z.1‖)*‖v‖ := by
        gcongr
        · exact norm_snd_le v
        · exact norm_fst_le v
      _ = _ := by ring

theorem aa₁_size (s : ℂ) : ‖aa₁ s‖ ≤
    ‖Kc s‖/‖J s‖*(2*‖K₁ s‖+‖s‖*‖K₂ s‖*‖Kc s‖/‖J s‖) := by
  rw [aa₁,norm_mul,norm_div]
  gcongr
  exact (norm_add_le ..).trans_eq (by simp only [norm_mul,norm_div,Complex.norm_ofNat])

theorem bb₁_size (s : ℂ) : ‖bb₁ s‖ ≤
    (‖K₂ s‖*‖Kc s‖+‖K₁ s‖^2)/‖J s‖ + ‖s‖*‖K₁ s‖*‖Kc s‖*‖K₂ s‖/‖J s‖^2 := by
  refine (norm_add_le ..).trans ?_
  simp only [norm_mul,norm_div,norm_pow]
  gcongr
  exact (norm_add_le ..).trans_eq (by simp only [norm_mul,norm_pow])

theorem Y₁_size (z u v : Space) : ‖Y₁ z u v‖ ≤ D z * ‖u‖ * ‖v‖ := by
  rw [Prod.norm_def]
  dsimp only [Y₁,D]
  apply max_le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)) (norm_nonneg _))
    simp only [norm_mul]
    gcongr
    · exact aa₁_size _
    · exact norm_fst_le u
    · exact norm_fst_le v
  · refine (norm_add_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)) (norm_nonneg _)))
    simp only [norm_mul]
    calc
      _ ≤ ‖K₁ z.1‖*‖u‖*‖v‖ +
          (‖u‖*(‖K₁ z.1‖ * ‖Kc z.1‖/‖J z.1‖) + ‖z.2‖*(
           ((‖K₂ z.1‖*‖Kc z.1‖+‖K₁ z.1‖^2)/‖J z.1‖ +
           ‖z.1‖*‖K₁ z.1‖*‖Kc z.1‖*‖K₂ z.1‖/‖J z.1‖^2)*‖u‖))*‖v‖ := by
        gcongr
        · exact norm_fst_le u
        · exact norm_snd_le v
        · refine (norm_add_le ..).trans ?_
          simp only [norm_mul,bb,norm_div]
          gcongr
          · exact norm_snd_le u
          · exact bb₁_size _
          · exact norm_fst_le u
        · exact norm_fst_le v
      _ = _ := by ring

end Submission.Obl.Clifford__trialAmplitudeJets.Transfer
