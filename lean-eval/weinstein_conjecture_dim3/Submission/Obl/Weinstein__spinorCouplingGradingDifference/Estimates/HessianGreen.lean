-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/HessianGreen.lean.
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.Background
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.HessianMass
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.DiracGreen

/-! # Green's formula for the extended Hessian -/

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FramedWeitzenbock (frame_deriv_bilinear spinPair spinPair_value)
open MeasureTheory
open scoped Manifold ContDiff

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

theorem frame_divergence_mul (f : Frame I M) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    {b : M → Fin 3 → ℝ} (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => b x j)) (x : M) :
    f.divergence (fun y j => φ y * b y j) x =
      (∑ j, f.deriv j φ x * b x j) + φ x * f.divergence b x := by
  have hd (j : Fin 3) : f.deriv j (fun y => φ y * b y j) x =
      f.deriv j φ x * b x j + φ x * f.deriv j (fun y => b y j) x := by
    have h := frame_deriv_bilinear f (ContinuousLinearMap.mul ℝ ℝ) hφ (hb j) j x
    exact h
  simp only [divergence_formula, hd, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_sub, Finset.mul_sum]
  have he (k : Fin 3) : f.christoffel j j k x * (φ x * b x k) = φ x * (f.christoffel j j k x * b x k) := by ring
  simp only [he]
  ring
/-- The vector current whose divergence is the antisymmetric part of the curl pairing. -/
def curlCurrent (b d : M → Fin 3 → ℝ) (x : M) (j : Fin 3) :=
  b x (j+1)*d x (j+2) - b x (j+2)*d x (j+1)

omit [IsManifold I ∞ M] in
theorem curlCurrent_smooth {b d : M → Fin 3 → ℝ}
    (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => b x j))
    (hd : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => d x j)) (j : Fin 3) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => curlCurrent b d x j) :=
  ((hb _).mul (hd _)).sub ((hb _).mul (hd _))

theorem curl_current_identity (f : Frame I M) {b d : M → Fin 3 → ℝ}
    (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => b x j))
    (hd : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => d x j)) (x : M) :
    (∑ j, d x j * f.curl b x j) - (∑ j, b x j * f.curl d x j) =
      f.divergence (curlCurrent b d) x := by
  have hp (i j k : Fin 3) : f.deriv i (fun y => b y j*d y k) x =
      f.deriv i (fun y => b y j) x*d x k + b x j*f.deriv i (fun y => d y k) x :=
    frame_deriv_bilinear f (ContinuousLinearMap.mul ℝ ℝ) (hb j) (hd k) i x
  have hD (i j : Fin 3) : f.deriv i (fun y => curlCurrent b d y j) x =
      (f.deriv i (fun y => b y (j+1)) x*d x (j+2) + b x (j+1)*f.deriv i (fun y => d y (j+2)) x) -
      (f.deriv i (fun y => b y (j+2)) x*d x (j+1) + b x (j+2)*f.deriv i (fun y => d y (j+1)) x) := by
    rw [← hp,← hp]
    have h₁ := (((hb (j+1)).mul (hd (j+2))).mdifferentiable (by simp) x).hasMFDerivAt
    have h₂ := (((hb (j+2)).mul (hd (j+1))).mdifferentiable (by simp) x).hasMFDerivAt
    exact DFunLike.congr_fun (h₁.sub h₂).mfderiv (f.vec i x)
  have hs (i j k : Fin 3) : f.bracket i j k x = -f.bracket j i k x := by
    unfold Frame.bracket
    rw [VectorField.mlieBracket_swap (V := ⇑(f.vec i)) (W := ⇑(f.vec j)),Pi.neg_apply,map_neg]
  have hz (i k : Fin 3) : f.bracket i i k x = 0 := by linarith only [hs i i k]
  simp only [divergence_formula,hD]
  norm_num [curl_formula,curlCurrent,christoffel_formula,Fin.sum_univ_succ,
    hs 1 0,hs 2 0,hs 2 1,hz]
  ring

variable [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

private theorem variationPair_line_left (v d w : Variation) (t : ℝ) :
    variationPair (v + t • d) w = variationPair v w + t * variationPair d w := by
  simp [variationPair, realPair_formula, Fin.sum_univ_three, Complex.add_re, Complex.mul_re]
  ring

private theorem variationPair_line_right (v w d : Variation) (t : ℝ) :
    variationPair v (w + t • d) = variationPair v w + t * variationPair v d := by
  simp [variationPair, realPair_formula, Fin.sum_univ_three, Complex.add_re, Complex.mul_re]
  ring

theorem hessian_at_zero (r : ℝ) (u : Configuration I M) (v : M → Variation) (x : M) :
    hessian g r u 0 v x = (fun j => g.frame.curl (fun y => (v y).1) x j - g.frame.deriv j (fun y => (v y).2.2) x,
      g.frame.dirac (fun _ _ => 0) (fun y => (v y).2.1) x, g.frame.divergence (fun y => (v y).1) x) := by
  have H (j : Fin 3) : cliff j 0 = 0 := by fin_cases j <;> simp [cliff_formula]
  simp [hessian_formula, H, realPair_formula]

omit [IsManifold I ∞ M] [MeasurableSpace M] in
private theorem variation_components_smooth {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ, Variation) ∞ v) :
    (∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun y => (v y).1 j)) ∧
    ContMDiff I 𝓘(ℝ, Spinor) ∞ (fun y => (v y).2.1) ∧ ContMDiff I 𝓘(ℝ) ∞ (fun y => (v y).2.2) := by
  let P := ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Spinor × ℝ)
  let Q := ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ)
  exact ⟨fun j => ((ContinuousLinearMap.proj j).comp P).contDiff.contMDiff.comp hv,
    ((ContinuousLinearMap.fst ℝ Spinor ℝ).comp Q).contDiff.contMDiff.comp hv,
    ((ContinuousLinearMap.snd ℝ Spinor ℝ).comp Q).contDiff.contMDiff.comp hv⟩

private theorem hessian_green_density (r : ℝ) (u : Configuration I M) (t : ℝ) {v w : M → Variation}
    (hv : ContMDiff I 𝓘(ℝ, Variation) ∞ v) (hw : ContMDiff I 𝓘(ℝ, Variation) ∞ w) (x : M) :
    variationPair (hessian g r u t v x) (w x) - variationPair (v x) (hessian g r u t w x) =
      (∑ j, (w x).1 j * g.frame.curl (fun y => (v y).1) x j) -
      (∑ j, (v x).1 j * g.frame.curl (fun y => (w y).1) x j) +
      g.frame.divergence (fun y j => (w y).2.2 * (v y).1 j) x -
      g.frame.divergence (fun y j => (v y).2.2 * (w y).1 j) x +
      g.frame.divergence (diracCurrent (fun y => (v y).2.1) (fun y => (w y).2.1)) x := by
  obtain ⟨hb, hs, hz⟩ := variation_components_smooth hv
  obtain ⟨hd, hp, hy⟩ := variation_components_smooth hw
  rw [hessian_affine_path g r u t v x, hessian_affine_path g r u t w x, variationPair_line_left,
    variationPair_line_right, hessianPotential_symmetric, add_sub_add_right_eq_sub,
    hessian_at_zero, hessian_at_zero, frame_divergence_mul g.frame hy hb, frame_divergence_mul g.frame hz hd]
  have h := frame_dirac_green g.frame (fun _ _ => 0) (hs.mdifferentiable (by simp) x) (hp.mdifferentiable (by simp) x)
  simp only [variationPair, Fin.sum_univ_three]
  linear_combination h

/-- The one integration identity needed by the formal Green formula. -/
def DivergenceTheorem : Prop := ∀ b : M → Fin 3 → ℝ,
  (∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => b x j)) →
  Integrable (g.frame.divergence b) g.vol ∧ (∫ x, g.frame.divergence b x ∂g.vol) = 0

/-- Formal symmetry on smooth variations, for every coefficient configuration. -/
theorem framed_hessian_green (hdiv : DivergenceTheorem g) (r : ℝ) (u : Configuration I M)
    (t : ℝ) {v w : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v)
    (hw : ContMDiff I 𝓘(ℝ,Variation) ∞ w) :
    (∫ x, variationPair (hessian g r u t v x) (w x) - variationPair (v x) (hessian g r u t w x) ∂g.vol) = 0 := by
  obtain ⟨hb,hs,hz⟩ := variation_components_smooth hv
  obtain ⟨hd,hp,hy⟩ := variation_components_smooth hw
  obtain ⟨hB,hB₀⟩ := hdiv _ (curlCurrent_smooth hb hd)
  obtain ⟨hC,hC₀⟩ := hdiv _ (fun j => hy.mul (hb j))
  obtain ⟨hD,hD₀⟩ := hdiv _ (fun j => hz.mul (hd j))
  obtain ⟨hS,hS₀⟩ := hdiv _ (contMDiff_diracCurrent hs hp)
  simp_rw [hessian_green_density g r u t hv hw,curl_current_identity g.frame hb hd]
  have he := integral_add ((hB.add hC).sub hD) hS
  have hf := integral_sub (hB.add hC) hD
  have hg := integral_add hB hC
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply] at he hf hg hB₀ hC₀ hD₀
  rw [he,hf,hg,hB₀,hC₀,hD₀,hS₀]
  ring

/-- Eigenvectors belonging to distinct eigenvalues of the extended Hessian are
orthogonal for the physical L² pairing. -/
theorem hessian_eigen_orthogonal (hdiv : DivergenceTheorem g) {r t ev ew : ℝ} {u : Configuration I M} {v w : M → Variation}
    (hv : Eigen g r u t ev v) (hw : Eigen g r u t ew w) (he : ev ≠ ew) :
    ∫ x, variationPair (v x) (w x) ∂g.vol = 0 := by
  have h := framed_hessian_green g hdiv r u t hv.1 hw.1
  have hl (x : M) : variationPair (ev • v x) (w x) = ev * variationPair (v x) (w x) := by
    simpa [variationPair, realPair_formula] using variationPair_line_left 0 (v x) (w x) ev
  have hr (x : M) : variationPair (v x) (ew • w x) = ew * variationPair (v x) (w x) := by
    simpa [variationPair, realPair_formula] using variationPair_line_right (v x) 0 (w x) ew
  simp_rw [hv.2, hw.2, hl, hr, ← sub_mul] at h
  rw [integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr he)

end

end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates
