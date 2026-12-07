-- Adapted from this LOT tree, o070/x0171 at deb4397, TrialSobolevRadius.lean.
-- Adapted from this LOT tree, o060/0bf9bda at 0bf9bda, TrialSobolevRadius.lean.
-- Adapted from this LOT tree, o060/x0157 at f64f0df, TrialSobolevRadius.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombRawGraph
import Submission.Lib.CoulombTrialData

/-! # Converting an ordinary Hessian graph radius to the frozen trial size -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FramedWeitzenbock Submission.Lib.CoulombTrialData
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (reference_solves)
open MeasureTheory UniformSpace SpectralBands HessianGradient BandSampling
open scoped Manifold ContDiff RealInnerProductSpace GraphHilbert VariationHilbert NNReal

private theorem affine_rows_bound (d v : Variation) {r U : ℝ} (hr : |r| ≤ U) :
    ‖d.1+v.1‖^2+‖r • v.2.1‖^2 ≤ 2*fiberPair d d+(2+U^2)*fiberPair v v := by
  have bound (w : Variation) : ‖w.1‖^2 ≤ fiberPair w w ∧ ‖w.2.1‖^2 ≤ fiberPair w w := by
    refine ⟨(pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le w) 2).trans (norm_sq_le_metric w),?_⟩
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le w.2).trans (norm_snd_le w)) 2).trans
      (norm_sq_le_metric w)
  have sum := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le d.1 v.1) 2
  have spin := mul_le_mul (pow_le_pow_left₀ (abs_nonneg r) hr 2) (bound v).2
    (sq_nonneg ‖v.2.1‖) (sq_nonneg U)
  rw [norm_smul,Real.norm_eq_abs,mul_pow]
  nlinarith only [sum,spin,(bound d).1,(bound v).1,sq_nonneg (‖d.1‖-‖v.1‖)]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M))

local notation "h₀" => And.left (reference_solves g h)
local notation "A" => operator g h₀ 0 1
local notation "G" => GraphHilbert.testGraph A

private def density (v : Domain g) (x : M) : ℝ :=
  mass (field g v) x + kinetic g.frame 0 (field g v) x

private theorem density_bound : ∃ C ≥ (0:ℝ), ∀ w : Domain g,
    Integrable (density g w) g.vol ∧ (∫ x, density g w x ∂g.vol) ≤ C * ‖G w‖^2 := by
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  obtain ⟨c,hc,energy⟩ := graph_energy_bound g h₀ 0 1
  refine ⟨1+c,by linarith,?_⟩
  intro w
  have hv := field_smooth g w
  have im := (mass_continuous hv.continuous).integrable_of_hasCompactSupport (μ := g.vol) (.of_compactSpace _)
  have ik := (kinetic_continuous g.frame 0 hv).integrable_of_hasCompactSupport (μ := g.vol) (.of_compactSpace _)
  refine ⟨im.add ik,?_⟩
  have eq : ‖G w‖^2 = ‖w‖^2+‖A w‖^2 := by
    rw [GraphHilbert.completed_norm_sq,GraphHilbert.inclusion_testGraph,GraphHilbert.action_testGraph,
      Completion.norm_coe,Completion.norm_coe]
  change (∫ x, mass (field g w) x+kinetic g.frame 0 (field g w) x ∂g.vol) ≤ _
  rw [integral_add im ik,show (∫ x, mass (field g w) x ∂g.vol) = ‖w‖^2 from (norm_sq_eq g w).symm,eq]
  nlinarith only [energy w,sq_nonneg ‖A w‖]

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] [CompactSpace M] [BorelSpace M] in
private theorem nabla_zero (w : Domain g) (j : Fin 3) (x : M) :
    nabla g.frame 0 j (field g w) x = g.frame.deriv j (field g w) x := by
  rw [nabla_expansion g.frame 0 (field_smooth g w)]
  change _ + (0:ℝ) • _ = _
  simp

/-- One raw radius works for all trials with the same background connection
and bounded spinor rescaling, uniformly in the cutoff. -/
theorem trial_sobolev_radius (d : Domain g) (T R : ℝ≥0) :
    ∃ B ≥ (0:ℝ), ∀ (v : Domain g) (u : Configuration I M) (r : ℝ), |r| ≤ T → ‖G v‖ ≤ R →
      (∀ x, g.frame.components u.potential x = (field g d x).1+(field g v x).1) →
      (∀ x, u.spinor x = r • (field g v x).2.1) → sobolevSize g u ≤ B := by
  obtain ⟨C,hC,estimate⟩ := density_bound g h
  let b := 2+(T:ℝ)^2
  have hb : 0 ≤ b := by dsimp [b]; positivity
  refine ⟨2*(C*‖G d‖^2)+b*(C*R^2),by positivity,?_⟩
  intro v u r hr hv conn spin
  let B := g.frame.components u.potential
  have df (w : Domain g) (j : Fin 3) (x : M) :
      g.frame.deriv j (fun y => (field g w y).1) x = (g.frame.deriv j (field g w) x).1 :=
    frame_deriv_linear g.frame formPart (field_smooth g w) j x
  have ds (j : Fin 3) (x : M) : g.frame.deriv j u.spinor x = r • (g.frame.deriv j (field g v) x).2.1 := by
    rw [funext spin]
    exact frame_deriv_linear g.frame (r • spinPart) (field_smooth g v) j x
  have dB (j : Fin 3) (x : M) : g.frame.deriv j B x =
      (g.frame.deriv j (field g d) x).1 + (g.frame.deriv j (field g v) x).1 := by
    dsimp only [B]
    rw [funext conn,frame_deriv_add g.frame (v := fun y => (field g d y).1) (w := fun y => (field g v y).1)
      (formPart.contDiff.contMDiff.comp (field_smooth g d)) (formPart.contDiff.contMDiff.comp (field_smooth g v)),df,df]
  let f (x : M) := ‖B x‖^2 + ‖u.spinor x‖^2 +
      ∑ j, (‖g.frame.deriv j B x‖^2+‖g.frame.deriv j u.spinor x‖^2)
  have bd (x : M) : f x ≤ 2*density g d x+b*density g v x := by
    have zeroOrder : ‖B x‖^2+‖u.spinor x‖^2 ≤ 2*mass (field g d) x + b*mass (field g v) x := by
      dsimp only [B]
      rw [conn,spin]
      exact affine_rows_bound _ _ hr
    have each (j : Fin 3) : ‖g.frame.deriv j B x‖^2+‖g.frame.deriv j u.spinor x‖^2 ≤
        2*fiberPair (nabla g.frame 0 j (field g d) x) (nabla g.frame 0 j (field g d) x) +
        b*fiberPair (nabla g.frame 0 j (field g v) x) (nabla g.frame 0 j (field g v) x) := by
      rw [dB,ds,nabla_zero,nabla_zero]
      exact affine_rows_bound _ _ hr
    have grad : (∑ j, (‖g.frame.deriv j B x‖^2+‖g.frame.deriv j u.spinor x‖^2)) ≤
        2*kinetic g.frame 0 (field g d) x+b*kinetic g.frame 0 (field g v) x := by
      calc
        _ ≤ _ := Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j)
        _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]; rfl
    dsimp only [f,density]
    linarith only [grad,zeroOrder]
  change (∫ x, f x ∂g.vol) ≤ _
  calc
    _ ≤ ∫ x, 2*density g d x+b*density g v x ∂g.vol :=
      integral_mono_of_nonneg (.of_forall fun x => by dsimp [f]; positivity)
        (((estimate d).1.const_mul 2).add ((estimate v).1.const_mul b)) (.of_forall bd)
    _ = 2*(∫ x, density g d x ∂g.vol)+b*(∫ x, density g v x ∂g.vol) := by
      rw [integral_add ((estimate d).1.const_mul 2) ((estimate v).1.const_mul b),
        integral_const_mul,integral_const_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (estimate d).2 (by norm_num))
      (mul_le_mul_of_nonneg_left ((estimate v).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hv 2) hC)) hb)

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior
