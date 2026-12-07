-- Adapted from this LOT tree, o058/x0147 at 7a7615f, GraphSobolevPower.lean.
-- Adapted from this LOT tree, o028/x0139 at 28a70e1, GraphSobolevPower.lean.
-- Adapted from this LOT tree, o008/x0087 at 2551309, GraphSobolev.lean.
import Mathlib.MeasureTheory.Function.Holder
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.LocalSobolevPower
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.ShrunkCover
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.PhysicalFredholm

/-! # Fourth- and sixth-power Sobolev bounds for the physical Hessian graph -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryWindowActionConcentration.VariationHilbert

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__smallCurvaturePrimitive (pullOne box_in_double box_open box_ball)
open MeasureTheory Set Metric UniformSpace SpectralBands HessianGradient ChartGaugeGradient BandSampling
open scoped Manifold ContDiff Topology ENNReal NNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- The Sobolev estimate for any smooth variation in the unperturbed frame.
No spectral window, connection or solution enters its constant. -/
theorem frame_sobolev_power (m : ℕ) (hm : m = 2 ∨ m = 3) : ∃ C ≥ (0 : ℝ), ∀ v : M → Variation, ContMDiff I 𝓘(ℝ,Variation) ∞ v →
    (∫ x, ‖v x‖^(2*m) ∂g.vol) ≤ C*(∫ x, mass v x + kinetic g.frame 0 v x ∂g.vol)^m := by
  obtain ⟨ρ,hρ,J,hJ,small⟩ := Submission.Obl.Weinstein__irreducibleSliceProjectionChart.LocalSobolev.shrunk_integral g
  obtain ⟨S,hS,localBound⟩ := LocalSobolev.interior_sobolev_power (W := Variation) m hm hρ.1 hρ.2
  obtain ⟨B,hB,covect⟩ := cover_covectors c g.frame
  obtain ⟨T,hT,compare⟩ := CoverIntegration.cover_integral_comparison g
  let K := 1+18*B^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  refine ⟨J*c.size*S*(K*T)^m,by positivity,?_⟩
  intro v hv
  let Z := fun x => mass v x+kinetic g.frame 0 v x
  have hz : Continuous Z := (mass_continuous hv.continuous).add (kinetic_continuous g.frame 0 hv)
  have hz₀ (x) : 0 ≤ Z x := add_nonneg (fiberPair_nonneg _) (kinetic_nonneg ..)
  have htot := (compare Z hz hz₀).2
  have hchart (i : Fin c.size) : (∫ p in ball 0 ρ, ‖v (c.chart i p)‖^(2*m)) ≤ S*((K*T)*∫ x, Z x ∂g.vol)^m := by
    let V := v ∘ c.chart i
    have hV : ContDiffOn ℝ 1 V wideBox := fun p hp =>
      (((hv _).comp p (c.smooth i p (ball_subset_closedBall hp)).2.1).contDiffAt.of_le (by simp)).contDiffWithinAt
    apply (localBound V hV).trans
    apply mul_le_mul_of_nonneg_left _ hS
    apply pow_le_pow_left₀ (integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    have comp := CoverIntegration.chart_integrable i hz
    have hwide : closedBall (0:BoxSpace) 1 ⊆ wideBox := closedBall_subset_ball (by norm_num)
    have hi : IntegrableOn (fun p => ‖V p‖^2+‖fderiv ℝ V p‖^2) box :=
      ((((hV.continuousOn.norm.pow 2).add ((hV.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).norm.pow 2)).mono hwide).integrableOn_compact (isCompact_closedBall _ _)).mono_set
        (box_ball ▸ ball_subset_closedBall)
    have bound : (∫ p in box, ‖V p‖^2+‖fderiv ℝ V p‖^2) ≤ K*∫ p in box, Z (c.chart i p) := by
      rw [← integral_const_mul]
      apply integral_mono_ae hi (comp.const_mul K)
      apply ae_restrict_of_forall_mem box_open.measurableSet
      intro p hp
      have zeroPot : ‖pullOne I (c.chart i) (0:OneForm I (M := M)) p - fderiv ℝ (fun _ : BoxSpace => (0:ℝ)) p‖ ≤ 0 := by
        change ‖(0 : TangentSpace I (c.chart i p) →L[ℝ] ℝ).comp _ - _‖ ≤ 0
        simp
        apply ContinuousLinearMap.ext
        intro w
        rfl
      have der := coordinate_deriv_bound g.frame 0 (c.smooth i p (box_in_double hp)).2.1 hv
        (differentiableAt_const (c := (0:ℝ))) (zero_le_one.trans hB)
        (fun j => covect i j p (box_in_double hp)) le_rfl zeroPot
      have hg : gauged (fun _ => 0) (v ∘ c.chart i) = V := by
        funext y
        simp [gauged,rotor,turn_apply,V]
      rw [hg] at der
      simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero] at der
      change ‖fderiv ℝ V p‖^2 ≤ 18*B^2*kinetic g.frame 0 v (c.chart i p) at der
      have massbd := norm_sq_le_metric (V p)
      change ‖V p‖^2 ≤ mass v (c.chart i p) at massbd
      dsimp only [K,Z]
      nlinarith only [massbd,der,kinetic_nonneg g.frame 0 v (c.chart i p),
        mul_nonneg (sq_nonneg B) (fiberPair_nonneg (v (c.chart i p)))]
    apply bound.trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK
    exact (Finset.single_le_sum (fun j _ => integral_nonneg (fun p => hz₀ (c.chart j p))) (Finset.mem_univ i)).trans htot
  have start := small _ (hv.continuous.norm.pow (2*m)) (fun x => pow_nonneg (norm_nonneg (v x)) (2*m))
  apply start.trans
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hchart i
  calc
    _ ≤ J*∑ _i : Fin c.size, (S*((K*T)*∫ x, Z x ∂g.vol)^m) := mul_le_mul_of_nonneg_left hsum hJ
    _ = _ := by simp [Z, mul_pow]; ring

variable [T2Space M] [I.Boundaryless] {u : Configuration I M}
  (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r t : ℝ)

theorem graph_sobolev_power (m : ℕ) (hm : m = 2 ∨ m = 3) : ∃ C ≥ (0:ℝ), ∀ v : Domain g,
    (∫ x, ‖field g v x‖^(2*m) ∂g.vol) ≤ C*(‖v‖^2+‖operator g hu r t v‖^2)^m := by
  let : IsFiniteMeasure g.vol := framed_volume_finite g
  obtain ⟨S,hS,sob⟩ := frame_sobolev_power g m hm
  obtain ⟨B,hB,kin⟩ := graph_energy_bound g hu r t
  refine ⟨S*(1+B)^m,by positivity,?_⟩
  intro v
  let F := field g v
  have hF := field_smooth g v
  have hmass := (mass_continuous hF.continuous).integrable_of_hasCompactSupport (μ := g.vol) (.of_compactSpace _)
  have hk := (kinetic_continuous g.frame 0 hF).integrable_of_hasCompactSupport (μ := g.vol) (.of_compactSpace _)
  have he := sob F hF
  rw [integral_add hmass hk,show (∫ x, mass F x ∂g.vol) = ‖v‖^2 from (norm_sq_eq g v).symm] at he
  apply he.trans
  rw [mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hS
  apply pow_le_pow_left₀ (add_nonneg (sq_nonneg _) (integral_nonneg fun x => kinetic_nonneg ..))
  have e := kin v
  nlinarith only [e,sq_nonneg ‖operator g hu r t v‖]

end Submission.Obl.Weinstein__stationaryWindowActionConcentration.VariationHilbert
