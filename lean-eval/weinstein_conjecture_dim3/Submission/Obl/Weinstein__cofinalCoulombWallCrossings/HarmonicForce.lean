-- Adapted from this LOT tree, o070/x0183 at fb27250, HarmonicForce.lean.
-- Adapted from this LOT tree, o060/x0156 at 8b7f673, HarmonicForce.lean.
-- From this LOT tree, o060/x0157 at 4be6663, HarmonicForce.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.HarmonicForms
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicPenalty

/-! # Pointwise size of the magnetic force in the penalized Coulomb action -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.HarmonicForce

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- On the physical harmonic subspace a single constant compares the pointwise
coefficient one-norm with the measured Hilbert norm of the field. -/
theorem pointwise_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : harmonicSpace g, ∀ x, ∑ j, |b.val x j| ≤ K * ‖harmonicDomain g b‖ := by
  let := finite_harmonic g
  let V := (harmonicLp g).range
  let e : harmonicSpace g ≃ₗ[ℝ] V := LinearEquiv.ofInjective (harmonicLp g) (harmonicLp_injective g)
  let T : V →L[ℝ] C(M,Fin 3 → ℝ) := ((harmonicSpace g).subtype.comp e.symm.toLinearMap).toContinuousLinearMap
  refine ⟨3*‖T‖,by positivity,fun b x => ?_⟩
  have eq : ‖harmonicLp g b‖ = ‖harmonicDomain g b‖ := by
    nlinarith only [norm_sq_L2 g b,harmonic_norm_sq g b,norm_nonneg (harmonicLp g b),norm_nonneg (harmonicDomain g b)]
  have he : T (e b) = b.val := congrArg Subtype.val (e.symm_apply_apply b)
  have hsup := T.le_opNorm (e b)
  rw [he] at hsup
  change ‖b.val‖ ≤ ‖T‖ * ‖harmonicLp g b‖ at hsup
  rw [eq] at hsup
  have h (j : Fin 3) : |b.val x j| ≤ ‖T‖ * ‖harmonicDomain g b‖ :=
    (norm_le_pi_norm (b.val x) j).trans ((b.val.norm_coe_le_norm x).trans hsup)
  simpa only [Fin.sum_univ_three] using (show |b.val x 0|+|b.val x 1|+|b.val x 2| ≤ _ by
    linarith [h 0,h 1,h 2])

/-- The gradient of the harmonic height as a smooth spatial one-form. Its
normalizing factor uses the physical L² metric on harmonic forms. -/
def radial (b : harmonicSpace g) : harmonicSpace g :=
  (HarmonicPenalty.height (harmonicDomain g b))⁻¹ • b

theorem radial_field (b : harmonicSpace g) :
    harmonicDomain g (radial g b) = HarmonicPenalty.force (harmonicDomain g b) :=
  map_smul _ _ _

/-- The penalized harmonic force has uniformly bounded spatial coefficients,
even at arbitrarily distant lifts in the cover. -/
theorem ramp_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (L P ρ μ : ℝ), |ρ| ≤ L → |μ| ≤ P → ∀ (b : harmonicSpace g) x,
      (∑ j, |ρ*g.frame.components a x j + μ*(radial g b).val x j|) ≤ 3*L + P*K := by
  obtain ⟨K,hK,pointwise⟩ := pointwise_bound g
  refine ⟨K,hK,fun L P ρ μ hρ hμ b x => ?_⟩
  have hforce : (∑ j, |(radial g b).val x j|) ≤ K := by
    apply (pointwise (radial g b) x).trans
    rw [radial_field]
    simpa using mul_le_mul_of_nonneg_left (HarmonicPenalty.norm_force _) hK
  have unit (j : Fin 3) : |g.frame.components a x j| ≤ 1 := by
    have hj := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => sq_nonneg (g.frame.components a x i))
      (Finset.mem_univ j)
    rw [g.unit x] at hj
    exact ((sq_le_one_iff_abs_le_one _).mp hj)
  have each (j : Fin 3) : |ρ*g.frame.components a x j + μ*(radial g b).val x j| ≤
      L + P*|(radial g b).val x j| := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_mul_of_nonneg_left (unit j) (abs_nonneg ρ)).trans (by simpa using hρ))
      (mul_le_mul_of_nonneg_right hμ (abs_nonneg _))
  calc
    _ ≤ ∑ j, (L + P*|(radial g b).val x j|) := Finset.sum_le_sum fun j _ => each j
    _ = 3*L + P*(∑ j, |(radial g b).val x j|) := by rw [Finset.sum_add_distrib,Finset.mul_sum]; simp
    _ ≤ _ := by gcongr; exact (abs_nonneg μ).trans hμ

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.HarmonicForce
