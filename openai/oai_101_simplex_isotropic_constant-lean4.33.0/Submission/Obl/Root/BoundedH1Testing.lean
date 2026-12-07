import Submission.Obl.Root.BoundedH1Approx
import Submission.Obl.Root.WeakSmoothPairing
import Submission.Lib.EntropyRemainder.GaussianIBP
import Submission.Lib.EntropyRemainder.WeakDivergence

/-! Bounded Gaussian H1 tests for an L1 source and L2 divergence flux. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.GaussianH1Duality

open Submission.Lib.EntropyRemainder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "e" => fun r : Fin m => (PiLp.single 2 r (1 : ℝ) : E)

lemma bounded_integral_tendsto {p : ℕ → E → ℝ} {f w : E → ℝ}
    (hp : ∀ n, AEStronglyMeasurable (p n) γ) {B : ℝ}
    (hb : ∀ n x, |p n x| ≤ B) (ht : ∀ᵐ x ∂γ, Tendsto (fun n => p n x) atTop (𝓝 (f x)))
    (hw : Integrable w γ) :
    Tendsto (fun n => ∫ x, p n x*w x ∂γ) atTop (𝓝 (∫ x, f x*w x ∂γ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => B*‖w x‖)
    (fun n => (hp n).mul hw.aestronglyMeasurable) (hw.norm.const_mul B)
  · intro n
    exact Eventually.of_forall fun x => by
      change ‖p n x*w x‖ ≤ _
      rw [norm_mul,Real.norm_eq_abs (p n x)]
      exact mul_le_mul_of_nonneg_right (hb n x) (norm_nonneg _)
  · filter_upwards [ht] with x hx
    exact hx.mul_const (w x)

lemma hasWeakGradient_of_smooth {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    HasWeakGradient f (fun r x => fderiv ℝ f x (e r)) := by
  intro r z hz hzK
  have hdz : Continuous (fun x => fderiv ℝ z x (e r)) :=
    (hz.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf : Continuous (fun x => fderiv ℝ f x (e r)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi₁ : Integrable (fun x => z x*f x) γ :=
    (hz.continuous.mul hf.continuous).integrable_of_hasCompactSupport hzK.mul_right
  have hi₂ : Integrable (fun x => fderiv ℝ z x (e r)*f x) γ :=
    (hdz.mul hf.continuous).integrable_of_hasCompactSupport (hzK.fderiv_apply ℝ _).mul_right
  have hi₃ : Integrable (fun x => z x*fderiv ℝ f x (e r)) γ :=
    (hz.continuous.mul hdf).integrable_of_hasCompactSupport hzK.mul_right
  have hi₄ : Integrable (fun x => x r*(z x*f x)) γ :=
    ((EuclideanSpace.proj r).continuous.mul (hz.continuous.mul hf.continuous)).integrable_of_hasCompactSupport
      hzK.mul_right.mul_left
  have hei (x : E) : inner ℝ x (e r) = x r := by simp [PiLp.inner_apply]
  have he := gaussian_integral_mul_fderiv (e r)
    (hz.differentiable (by simp)) (hf.differentiable (by simp)) hi₁ hi₂ hi₃
    (by simpa only [hei] using hi₄)
  have hright : (fun x => f x*(x r*z x-fderiv ℝ z x (e r))) =
      fun x => x r*(z x*f x)-fderiv ℝ z x (e r)*f x := by funext x; ring
  rw [hright,integral_sub hi₄ hi₂]
  simpa only [hei,mul_comm] using he

/-- Bounded pointwise approximation and bounded derivative energy imply weak
convergence of derivatives against every L2 field. -/
theorem gradient_pairing_tendsto {p : ℕ → E → ℝ} {f : E → ℝ} {D : Fin m → E → ℝ}
    (hp : ∀ n, ContDiff ℝ ∞ (p n)) {B : ℝ} (hb : ∀ n x, |p n x| ≤ B)
    (ht : ∀ᵐ x ∂γ, Tendsto (fun n => p n x) atTop (𝓝 (f x)))
    (hD : ∀ r, MemLp (D r) 2 γ) (hw : HasWeakGradient f D)
    (hbound : ∀ r, ∃ M : ℝ, 0 ≤ M ∧ ∀ n,
      MemLp (fun x => fderiv ℝ (p n) x (e r)) 2 γ ∧
        (∫ x, (fderiv ℝ (p n) x (e r))^2 ∂γ) ≤ M)
    (r : Fin m) {y : E → ℝ} (hy : MemLp y 2 γ) :
    Tendsto (fun n => ∫ x, fderiv ℝ (p n) x (e r)*y x ∂γ) atTop
      (𝓝 (∫ x, D r x*y x ∂γ)) := by
  obtain ⟨M,hM,hbound⟩ := hbound r
  apply WeakL2Derivative.pairing_tendsto_of_compact_smooth_tests
    (fun n => (hbound n).1) (hD r) hM (fun n => (hbound n).2) _ hy
  intro z hz hzK
  simp_rw [(hasWeakGradient_of_smooth (hp _)) r z hz hzK,hw r z hz hzK]
  apply bounded_integral_tendsto (fun n => (hp n).continuous.aestronglyMeasurable) hb ht
  exact (((EuclideanSpace.proj r).continuous.mul hz.continuous).sub
    ((hz.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hzK.mul_left.sub (hzK.fderiv_apply ℝ _))

/-- Cutoffs admit a smooth test as soon as the source and flux products are
integrable; the source itself need not be square integrable. -/
theorem smooth_testing_of_integrable {H z : E → ℝ} {v : Fin m → E → ℝ}
    (hw : ∀ w : E → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w →
      (∫ x, H x*w x ∂γ) = ∑ r, ∫ x, v r x*fderiv ℝ w x (e r) ∂γ)
    (hz : ContDiff ℝ ∞ z) (hHz : Integrable (fun x => H x*z x) γ)
    (hvz : ∀ r, Integrable (fun x => v r x*z x) γ)
    (hvd : ∀ r, Integrable (fun x => v r x*fderiv ℝ z x (e r)) γ) :
    (∫ x, H x*z x ∂γ) = ∑ r, ∫ x, v r x*fderiv ℝ z x (e r) ∂γ := by
  let w (n : ℕ) (x : E) := z x*smoothCutoff n x
  have he (n : ℕ) : (∫ x, (H x*z x)*smoothCutoff n x ∂γ) =
      ∑ r, ((∫ x, (v r x*fderiv ℝ z x (e r))*smoothCutoff n x ∂γ) +
        ∫ x, (v r x*z x)*fderiv ℝ (smoothCutoff n) x (e r) ∂γ) := by
    have hh := hw (w n) (hz.mul (smoothCutoff_contDiff n)) (smoothCutoff_hasCompactSupport n).mul_left
    have hd (x : E) (r : Fin m) : fderiv ℝ (w n) x (e r) =
        fderiv ℝ z x (e r)*smoothCutoff n x + z x*fderiv ℝ (smoothCutoff n) x (e r) := by
      erw [fderiv_mul (hz.differentiable (by simp) x)
        ((smoothCutoff_contDiff n (k := 1)).differentiable (by norm_num) x)]
      simp only [add_apply,smul_apply,smul_eq_mul]
      ring
    simpa only [w,← mul_assoc,hd,mul_add,integral_add
      (integrable_mul_smoothCutoff (hvd _) n)
      (integrable_mul_fderiv_smoothCutoff (hvz _) n _)] using hh
  have hr : Tendsto (fun n => ∑ r, ((∫ x, (v r x*fderiv ℝ z x (e r))*smoothCutoff n x ∂γ) +
        ∫ x, (v r x*z x)*fderiv ℝ (smoothCutoff n) x (e r) ∂γ)) atTop
      (𝓝 (∑ r, ∫ x, v r x*fderiv ℝ z x (e r) ∂γ)) := by
    apply tendsto_finsetSum
    intro r _
    simpa only [add_zero] using (integral_mul_smoothCutoff_tendsto (hvd r)).add
      (integral_mul_fderiv_smoothCutoff_tendsto (hvz r) (e r))
  exact tendsto_nhds_unique (integral_mul_smoothCutoff_tendsto hHz)
    (hr.congr (fun n => (he n).symm))

/-- A bounded Gaussian H1 function tests every distributional divergence with
an integrable source and a square-integrable flux. -/
theorem weak_h1_testing_integrable_source {H f : E → ℝ} {v D : Fin m → E → ℝ}
    (hH : Integrable H γ) (hv : ∀ r, MemLp (v r) 2 γ)
    (hfm : AEStronglyMeasurable f γ) {C : ℝ} (hC : 0 ≤ C)
    (hfb : ∀ᵐ x ∂γ, |f x| ≤ C) (hD : ∀ r, MemLp (D r) 2 γ)
    (hfw : HasWeakGradient f D)
    (hw : ∀ z : E → ℝ, ContDiff ℝ ∞ z → HasCompactSupport z →
      (∫ x, H x*z x ∂γ) = ∑ r, ∫ x, v r x*fderiv ℝ z x (e r) ∂γ) :
    (∫ x, H x*f x ∂γ) = ∑ r, ∫ x, v r x*D r x ∂γ := by
  obtain ⟨p,hp,⟨B,hB,hpB⟩,hpt,hpd⟩ := exists_bounded_smooth_h1_approx hfm hC hfb hD hfw
  have hpL (n : ℕ) : MemLp (p n) 2 γ := MemLp.of_bound
    (hp n).continuous.aestronglyMeasurable B (Eventually.of_forall fun x => hpB n x)
  have he (n : ℕ) : (∫ x, H x*p n x ∂γ) =
      ∑ r, ∫ x, v r x*fderiv ℝ (p n) x (e r) ∂γ := by
    apply smooth_testing_of_integrable hw (hp n)
    · exact hH.mul_bdd (hp n).continuous.aestronglyMeasurable (Eventually.of_forall fun x => hpB n x)
    · exact fun r => (hv r).integrable_mul (hpL n)
    · intro r
      obtain ⟨M,hM,hMn⟩ := hpd r
      exact (hv r).integrable_mul (hMn n).1
  have hl : Tendsto (fun n => ∫ x, H x*p n x ∂γ) atTop (𝓝 (∫ x, H x*f x ∂γ)) := by
    simpa only [mul_comm] using bounded_integral_tendsto
      (fun n => (hp n).continuous.aestronglyMeasurable) hpB hpt hH
  have hr : Tendsto (fun n => ∑ r, ∫ x, v r x*fderiv ℝ (p n) x (e r) ∂γ) atTop
      (𝓝 (∑ r, ∫ x, v r x*D r x ∂γ)) := by
    apply tendsto_finsetSum
    intro r _
    simpa only [mul_comm] using gradient_pairing_tendsto hp hpB hpt hD hfw hpd r (hv r)
  exact tendsto_nhds_unique hl (hr.congr (fun n => (he n).symm))

end Submission.Obl.Root.GaussianH1Duality
