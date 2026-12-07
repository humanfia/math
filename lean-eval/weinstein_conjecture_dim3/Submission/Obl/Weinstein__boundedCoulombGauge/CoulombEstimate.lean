-- Adapted from this LOT tree, o008/x0023 at 6af30d4, CoulombEstimate.lean.
import Submission.Obl.Weinstein__boundedCoulombGauge.CoulombGauge

/-! # The unitary Coulomb gauge and its physical norm -/

noncomputable section

namespace Submission.Obl.Weinstein__boundedCoulombGauge.CoulombGauge

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__hessianSpectralWindows (frame_divergence_mul framed_integral_divergence)
open Submission.Lib.FramedWeitzenbock (frame_deriv_smooth)
open MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

variable [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

omit [I.Boundaryless] in
/-- Integration by parts pairs co-closed potentials to zero against every
smooth exact form. -/
theorem gradient_orthogonal {B : M → Fin 3 → ℝ} (hB : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => B x j))
    (hdiv : ∀ x, g.frame.divergence B x = 0) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    ∫ x, ∑ j, g.frame.deriv j φ x * B x j ∂g.vol = 0 := by
  let _ := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  have h := framed_integral_divergence g (fun x j => φ x * B x j) (fun j => hφ.mul (hB j))
  simpa only [frame_divergence_mul g.frame hφ hB,hdiv,mul_zero,add_zero] using h

/-- Energy of the real frame components in the metric fixed by the background. -/
def formEnergy (B : M → Fin 3 → ℝ) : ℝ := ∫ x, ∑ j, (B x j)^2 ∂g.vol

omit [I.Boundaryless] in
/-- A divergence-free representative minimizes the physical L² norm in its
real gauge orbit. The decrease is exactly the Dirichlet energy of the gauge. -/
theorem energy_identity {P B : M → Fin 3 → ℝ} (hB : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => B x j))
    (hdiv : ∀ x, g.frame.divergence B x = 0) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (eq : ∀ x j, B x j = P x j + g.frame.deriv j φ x) :
    formEnergy g P = formEnergy g B + formEnergy g (fun x j => g.frame.deriv j φ x) := by
  let _ := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let G (x : M) (j : Fin 3) := g.frame.deriv j φ x
  let cross (x : M) := ∑ j, G x j * B x j
  have hG (j) : Continuous (fun x => G x j) := (frame_deriv_smooth g.frame hφ j).continuous
  have hi {f : M → ℝ} (h : Continuous f) : Integrable f g.vol :=
    h.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc : Integrable cross g.vol := hi (continuous_finsetSum Finset.univ fun j _ => (hG j).mul (hB j).continuous)
  have hh : Integrable (fun x => ∑ j, (B x j)^2) g.vol := hi (continuous_finsetSum Finset.univ fun j _ => (hB j).continuous.pow 2)
  have hd : Integrable (fun x => ∑ j, (G x j)^2) g.vol := hi (continuous_finsetSum Finset.univ fun j _ => (hG j).pow 2)
  have point (x : M) : (∑ j, (P x j)^2) = (∑ j, (B x j)^2) + (∑ j, (G x j)^2) - 2*cross x := by
    dsimp only [cross]
    rw [← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have h : B x j = P x j + G x j := eq x j
    rw [h]; ring
  have hsum : Integrable (fun x => (∑ j, (B x j)^2) + (∑ j, (G x j)^2)) g.vol := hh.add hd
  unfold formEnergy
  simp_rw [point]
  rw [integral_sub hsum (hc.const_mul 2),integral_add hh hd,integral_const_mul,
    show (∫ x, cross x ∂g.vol) = 0 from gradient_orthogonal g hB hdiv hφ,mul_zero,sub_zero]


end Submission.Obl.Weinstein__boundedCoulombGauge.CoulombGauge
