import Submission.Obl.Clifford__trialRealJets.NetBounds
import Submission.Lib.CliffordJetTransport

/-! # From mixed differences to real Fréchet derivatives

In a real direction the sum of the absolute values of the barycentric
components is bounded by the norm of the direction. Applying the derivative
to one direction before estimating avoids any dimension factor.
-/
open Submission.Lib.CliffordBernsteinFit (model model_diff model_smooth real_axes)
open Submission.Lib.CliffordEllipse.Ellipse (Space Plane emb left right gauge gauge_one)
open Submission.Lib.CliffordJetTransport (band gauge_band)
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialRealJets.Full

def layer (k l : ℕ) : Plane → ℂ := model (D-(k+l)) (diff k l) ∘ emb

theorem smooth (k l : ℕ) : ContDiff ℝ ∞ (layer k l) :=
  ((model_smooth _ _).restrict_scalars ℝ).comp emb.contDiff

theorem direction {k l : ℕ} (h : k+l < D) (v : Plane) :
    (ContinuousLinearMap.apply ℝ ℂ v) ∘ fderiv ℝ (layer k l) =
      left (emb v) • layer (k+1) l + right (emb v) • layer k (l+1) := by
  funext p
  have hf := ((model_smooth (D-(k+l)) (diff k l)).differentiable (by simp) (emb p)).hasFDerivAt
  have he := ((hf.restrictScalars ℝ).comp p emb.hasFDerivAt).fderiv
  change fderiv ℝ (model (D-(k+l)) (diff k l) ∘ emb) p v = _
  rw [he]
  change fderiv ℂ (model (D-(k+l)) (diff k l)) (emb p) (emb v) =
    left (emb v)*model (D-(k+1+l)) (diff (k+1) l) (emb p) +
    right (emb v)*model (D-(k+(l+1))) (diff k (l+1)) (emb p)
  have hd : D-(k+l) = D-(k+(l+1))+1 := by omega
  rw [hd,model_diff,← hd,plus_next,show k+1+l=k+(l+1) by omega]
  rfl

theorem advance {p : Plane} {n k l : ℕ} {B : ℝ} (h : k+l < D)
    (hp : ‖iteratedFDeriv ℝ n (layer (k+1) l) p‖ ≤ B)
    (hm : ‖iteratedFDeriv ℝ n (layer k (l+1)) p‖ ≤ B) :
    ‖iteratedFDeriv ℝ (n+1) (layer k l) p‖ ≤ B := by
  have hb : 0 ≤ B := (norm_nonneg _).trans hp
  have hp' : ContDiffAt ℝ n (layer (k+1) l) p :=
    (smooth _ _).contDiffAt.of_le (by simp)
  have hm' : ContDiffAt ℝ n (layer k (l+1)) p :=
    (smooth _ _).contDiffAt.of_le (by simp)
  rw [← norm_iteratedFDeriv_fderiv]
  refine ContinuousMultilinearMap.opNorm_le_bound hb fun m =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  let L := ContinuousLinearMap.apply ℝ ℂ v
  have hL : ‖iteratedFDeriv ℝ n (L ∘ fderiv ℝ (layer k l)) p‖ ≤ B * ‖v‖ := by
    rw [direction h,iteratedFDeriv_add_apply
        (f := left (emb v) • layer (k+1) l) (g := right (emb v) • layer k (l+1))
        (hp'.const_smul (left (emb v))) (hm'.const_smul (right (emb v))),
        iteratedFDeriv_const_smul_apply hp',iteratedFDeriv_const_smul_apply hm']
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul]
    refine (add_le_add (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hm (norm_nonneg _))).trans ?_
    rw [← add_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (real_axes v) hb
  have hF : ContDiffAt ℝ ∞ (fderiv ℝ (layer k l)) p :=
    (smooth k l).contDiffAt.fderiv_right (by simp)
  rw [L.iteratedFDeriv_comp_left hF (by simp)] at hL
  exact ((L.compContinuousMultilinearMap
    (iteratedFDeriv ℝ n (fderiv ℝ (layer k l)) p)).le_opNorm m).trans
    ((mul_le_mul_of_nonneg_right hL (by positivity)).trans_eq (by ring))

theorem derivative_layer {p : Plane} (hp : p ∈ band) (n d : ℕ) (hd : d ≤ 9)
    (k l : ℕ) (he : k+l+n = d) :
    ‖iteratedFDeriv ℝ n (layer k l) p‖ ≤ (scale d:ℝ) * R * 1.05 := by
  induction n generalizing k l with
  | zero =>
    have h := (all_diff d hd k l he).size (emb p)
    rw [norm_iteratedFDeriv_zero,layer,Function.comp_apply,show k+l=d by omega]
    rw [Nat.cast_mul] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc
      _ ≤ (1.00026:ℝ)^(D-d) := pow_le_pow_left₀
        (zero_le_one.trans (gauge_one _)) ((gauge_band hp).trans (by norm_num)) _
      _ ≤ 1.00026^D := pow_le_pow_right₀ (by norm_num) (Nat.sub_le ..)
      _ ≤ 1.05 := by norm_num [D]
  | succ n ih =>
    exact advance (by unfold D; omega) (ih (k+1) l (by omega)) (ih k (l+1) (by omega))

end Submission.Obl.Clifford__trialRealJets.Full
