-- Adapted from this LOT tree, o008/x0023 at cdadef8, HessianAdjoint.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.ContactDivergence
import Submission.Obl.Weinstein__hessianSpectralWindows.HessianMass
import Submission.Obl.Weinstein__hessianSpectralWindows.SpinorVariation

/-! # Formal self-adjointness of the extended Hessian -/

namespace Submission.Obl.Weinstein__hessianSpectralWindows

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__framedPrimitivePairing (framePair_continuous framed_stokes)
open Submission.Lib.FramedWeitzenbock (frame_deriv_bilinear spinPair spinPair_value)
open MeasureTheory
open scoped Manifold ContDiff

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] (f : Frame I M)

private def fromComponents {b : M → Fin 3 → ℝ} (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => b x j)) :
    OneForm I (M := M) := ∑ j, scaleCovector (hb j) (f.covec j)

private theorem components_fromComponents {b : M → Fin 3 → ℝ} (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => b x j)) :
    f.components (fromComponents f hb) = b := by
  funext x i
  simp [fromComponents, Frame.components, Fin.sum_univ_three, scaleCovector, f.dual]
  fin_cases i <;> simp

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) [IsFiniteMeasure g.vol]

omit [T2Space M] [CompactSpace M] [BorelSpace M] [IsFiniteMeasure g.vol] in
private theorem curl_integrand (b d : M → Fin 3 → ℝ) (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => b x j))
    (hd : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => d x j)) (x : M) :
    (∑ j, b x j * g.frame.curl d x j) =
      ∑ j, g.frame.components (fromComponents g.frame hb) x j *
        g.frame.magnetic (frameExterior g.frame (fromComponents g.frame hd)) x j := by
  simp only [frame_magnetic_of_exterior _ (frameExterior_derivative _ _), components_fromComponents]

/-- Curl is symmetric for the framed volume on the compact manifold. -/
theorem framed_curl_adjoint {b d : M → Fin 3 → ℝ} (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => b x j))
    (hd : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => d x j)) :
    (∫ x, ∑ j, b x j * g.frame.curl d x j ∂g.vol) = ∫ x, ∑ j, d x j * g.frame.curl b x j ∂g.vol := by
  simp_rw [curl_integrand g b d hb hd, curl_integrand g d b hd hb]
  exact framed_stokes g (frameExterior_derivative _ _) (frameExterior_derivative _ _)

omit [T2Space M] in
private theorem integrable_curl_pair {b d : M → Fin 3 → ℝ} (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => b x j))
    (hd : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => d x j)) :
    Integrable (fun x => ∑ j, b x j * g.frame.curl d x j) g.vol := by
  simp_rw [curl_integrand g b d hb hd]
  exact (framePair_continuous g.frame _ _).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem variationPair_line_left (v d w : Variation) (t : ℝ) :
    variationPair (v + t • d) w = variationPair v w + t * variationPair d w := by
  simp [variationPair, realPair, Fin.sum_univ_three, Complex.add_re, Complex.mul_re]
  ring

private theorem variationPair_line_right (v w d : Variation) (t : ℝ) :
    variationPair v (w + t • d) = variationPair v w + t * variationPair v d := by
  simp [variationPair, realPair, Fin.sum_univ_three, Complex.add_re, Complex.mul_re]
  ring

omit [T2Space M] [CompactSpace M] [BorelSpace M] [IsFiniteMeasure g.vol] [FiniteDimensional ℝ E] in
theorem hessian_at_zero (r : ℝ) (u : Configuration I M) (v : M → Variation) (x : M) :
    hessian g r u 0 v x = (fun j => g.frame.curl (fun y => (v y).1) x j - g.frame.deriv j (fun y => (v y).2.2) x,
      g.frame.dirac (fun _ _ => 0) (fun y => (v y).2.1) x, g.frame.divergence (fun y => (v y).1) x) := by
  have H (j : Fin 3) : cliff j 0 = 0 := by fin_cases j <;> simp [cliff]
  simp [hessian, H, realPair]

omit [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [FiniteDimensional ℝ E] in
private theorem variation_components_smooth {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ, Variation) ∞ v) :
    (∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun y => (v y).1 j)) ∧
    ContMDiff I 𝓘(ℝ, Spinor) ∞ (fun y => (v y).2.1) ∧ ContMDiff I 𝓘(ℝ) ∞ (fun y => (v y).2.2) := by
  let P := ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Spinor × ℝ)
  let Q := ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ)
  exact ⟨fun j => ((ContinuousLinearMap.proj j).comp P).contDiff.contMDiff.comp hv,
    ((ContinuousLinearMap.fst ℝ Spinor ℝ).comp Q).contDiff.contMDiff.comp hv,
    ((ContinuousLinearMap.snd ℝ Spinor ℝ).comp Q).contDiff.contMDiff.comp hv⟩

omit [T2Space M] [CompactSpace M] [BorelSpace M] [IsFiniteMeasure g.vol] [FiniteDimensional ℝ E] in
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

/-- The antisymmetric part of the Hessian pairing integrates to zero on all smooth variations. -/
theorem framed_hessian_green (r : ℝ) (u : Configuration I M) (t : ℝ) {v w : M → Variation}
    (hv : ContMDiff I 𝓘(ℝ, Variation) ∞ v) (hw : ContMDiff I 𝓘(ℝ, Variation) ∞ w) :
    (∫ x, variationPair (hessian g r u t v x) (w x) - variationPair (v x) (hessian g r u t w x) ∂g.vol) = 0 := by
  obtain ⟨hb, hs, hz⟩ := variation_components_smooth hv
  obtain ⟨hd, hp, hy⟩ := variation_components_smooth hw
  have hA := integrable_curl_pair g hd hb
  have hB := integrable_curl_pair g hb hd
  have hC (j : Fin 3) := hy.mul (hb j)
  have hD (j : Fin 3) := hz.mul (hd j)
  have hE := contMDiff_diracCurrent hs hp
  have hI := framed_divergence_integrable g _ hC
  have hJ := framed_divergence_integrable g _ hD
  have hK := framed_divergence_integrable g _ hE
  simp_rw [hessian_green_density g r u t hv hw]
  have h₁ := integral_add (((hA.sub hB).add hI).sub hJ) hK
  have h₂ := integral_sub ((hA.sub hB).add hI) hJ
  have h₃ := integral_add (hA.sub hB) hI
  have hY := framed_integral_divergence g _ hC
  have hZ := framed_integral_divergence g _ hD
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at h₁ h₂ h₃ hY hZ
  rw [h₁, h₂, h₃, integral_sub hA hB, framed_curl_adjoint g hd hb, hY, hZ, framed_integral_divergence g _ hE]
  ring

/-- Eigenvectors belonging to distinct eigenvalues of the extended Hessian are
orthogonal for the physical L² pairing. -/
theorem hessian_eigen_orthogonal {r t ev ew : ℝ} {u : Configuration I M} {v w : M → Variation}
    (hv : Eigen g r u t ev v) (hw : Eigen g r u t ew w) (he : ev ≠ ew) :
    ∫ x, variationPair (v x) (w x) ∂g.vol = 0 := by
  have h := framed_hessian_green g r u t hv.1 hw.1
  have hl (x : M) : variationPair (ev • v x) (w x) = ev * variationPair (v x) (w x) := by
    simpa [variationPair, realPair] using variationPair_line_left 0 (v x) (w x) ev
  have hr (x : M) : variationPair (v x) (ew • w x) = ew * variationPair (v x) (w x) := by
    simpa [variationPair, realPair] using variationPair_line_right (v x) 0 (w x) ew
  simp_rw [hv.2, hw.2, hl, hr, ← sub_mul] at h
  rw [integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr he)

end

end Submission.Obl.Weinstein__hessianSpectralWindows
