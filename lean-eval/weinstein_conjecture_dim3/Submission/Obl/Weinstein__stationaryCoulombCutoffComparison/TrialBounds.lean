import Submission.Lib.CoulombTrialData
import Submission.Obl.Weinstein__spatialDefectActionApproximation.GraphBounds
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.MonopoleCompact

/-! Coulomb normalization and uniform graph bounds from the spinor fourth moment. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.CoulombTrialData Submission.Lib.SpinorFrame Submission.Lib.MonopoleCurve
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration
open Submission.Obl.Weinstein__spatialDefectActionApproximation
open Submission.Obl.Weinstein__boundedCoulombGauge.CoulombGauge
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open MeasureTheory Filter Set
open scoped ContDiff Manifold Topology ENNReal RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

/-- A measured trial has a pointwise spinor bound depending on the individual field. -/
theorem individually_measured {r S R δ : ℝ} {k : ℕ} {u : Configuration I M} {z : ℤ}
    (tr : StationaryTrial g h r S R δ k u z) : ∃ K, Measured g h r K δ u := by
  have hc : Continuous (fun x => realPair (u.spinor x) (u.spinor x)) := by
    simp_rw [realPair_self_eq_sq_norms]
    exact (tr.smooth.continuous.fst.norm.pow 2).add (tr.smooth.continuous.snd.norm.pow 2)
  obtain ⟨K,hK⟩ := isCompact_range hc |>.bddAbove
  exact ⟨K,tr.smooth,tr.curvature,fun x => hK (mem_range_self x),tr.defect⟩

local instance : IsFiniteMeasure g.vol :=
  Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g

private theorem spin_mass_le (s : Spinor) : realPair s s ≤ 2 * ‖s‖^2 := by
  rw [realPair_self_eq_sq_norms]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le s) 2,
    pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le s) 2]

/-- The magnetic equation bounds the curvature in L² using only the integral spinor cap. -/
theorem trial_curvature_bound (r S : ℝ) :
    ∃ B ≥ (0:ℝ), ∀ {u : Configuration I M} {δ K : ℝ}, Measured g h r K δ u →
      (∫ x, ‖u.spinor x‖^4 ∂g.vol) ≤ S → δ ≤ 1 →
      formEnergy g (g.frame.curl (relativeConnection g h u)) ≤ B^2 := by
  let C := 2 + 12*r^2 * (4*|S| + g.vol.real univ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ?_⟩
  intro u δ K hu spin hδ
  rw [Real.sq_sqrt hC]
  let P := defectDensity g h r u
  let U (x : M) := ‖u.spinor x‖^4
  have iP : Integrable P g.vol :=
    (Measured.continuous_density g h hu).integrable_of_hasCompactSupport (.of_compactSpace _)
  have iU : Integrable U g.vol :=
    (hu.smooth.continuous.norm.pow 4).integrable_of_hasCompactSupport (.of_compactSpace _)
  have force (x : M) (j : Fin 3) :
      (moment j (u.spinor x) - g.frame.components a x j)^2 ≤ 2 * (4 * U x + 1) := by
    have hm := (abs_moment_le (u.spinor x) j).trans (spin_mass_le _)
    have ha := abs_contact_component g x j
    have hmsq := sq_le_sq.mpr (hm.trans (le_abs_self _))
    have hasq : (g.frame.components a x j)^2 ≤ (1:ℝ)^2 := sq_le_sq.mpr (ha.trans (le_abs_self _))
    dsimp only [U]
    nlinarith only [hmsq,hasq,sq_nonneg (moment j (u.spinor x) + g.frame.components a x j)]
  have point (x : M) : (∑ j, g.frame.curl (relativeConnection g h u) x j ^ 2) ≤
      2*P x + (12*r^2) * (4*U x+1) := by
    let m := magneticRow g h r u x
    let t (j : Fin 3) := moment j (u.spinor x) - g.frame.components a x j
    have step (j : Fin 3) :
        g.frame.curl (relativeConnection g h u) x j ^ 2 ≤
          2 * (m j)^2 + 4*r^2*(4*U x+1) := by
      have eq : g.frame.curl (relativeConnection g h u) x j = m j + r*t j := by
        rw [curl_relative g h hu.exterior]
        dsimp [m,magneticRow,t]
        ring
      rw [eq]
      nlinarith only [sq_nonneg (m j-r*t j), mul_le_mul_of_nonneg_left (force x j) (sq_nonneg r)]
    have all := Finset.sum_le_sum (s := Finset.univ) fun j _ => step j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at all
    change _ ≤ 2*(‖diracRow g u x‖^2 + ∑ j, (m j)^2) + _
    linarith only [all,sq_nonneg ‖diracRow g u x‖]
  have iF : Integrable (fun x => 4*U x+1) g.vol := (iU.const_mul 4).add (integrable_const _)
  have bd := integral_mono_of_nonneg (μ := g.vol)
    (.of_forall fun x => Finset.sum_nonneg fun j _ => sq_nonneg (g.frame.curl (relativeConnection g h u) x j))
    ((iP.const_mul 2).add (iF.const_mul (12*r^2))) (.of_forall point)
  change formEnergy g _ ≤ ∫ x, 2*P x + (12*r^2) * (4*U x+1) ∂g.vol at bd
  rw [integral_add (iP.const_mul 2) (iF.const_mul (12*r^2)), integral_const_mul, integral_const_mul,
    integral_add (iU.const_mul 4) (integrable_const _), integral_const_mul, integral_const, smul_eq_mul,
    mul_one] at bd
  exact bd.trans (add_le_add (by linarith only [hu.defect.trans hδ] : 2*(∫ x, P x ∂g.vol) ≤ 2)
    (mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left (spin.trans (le_abs_self _)) (by norm_num : (0:ℝ) ≤ 4)) _) (by positivity)))

variable [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]

/-- After one genuine unitary gauge transformation the relative connection is co-closed and
has uniformly bounded mass. The fourth moment and the integrated measurement persist. -/
theorem normalize_trial (r S : ℝ) : ∃ C ≥ (0:ℝ), ∀ {u : Configuration I M} {R δ k z},
    StationaryTrial g h r S R δ k u z → δ ≤ 1 →
      ∃ (q : M → ℂ) (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q), (∀ x, q x * star (q x) = 1) ∧
        let w := gaugeChange hq u
        (∃ K, Measured g h r K δ w) ∧ (∫ x, ‖w.spinor x‖^4 ∂g.vol) ≤ S ∧
        criticalValue g h r w = criticalValue g h r u ∧
        (∀ x, g.frame.divergence (relativeConnection g h w) x = 0) ∧
        formEnergy g (relativeConnection g h w) ≤ C := by
  obtain ⟨B,hB,curv⟩ := trial_curvature_bound g h r S
  obtain ⟨C,hC,normalize⟩ := SpatialGauge.normalize g B hB
  refine ⟨C,hC,?_⟩
  intro u R δ k z tr hδ
  obtain ⟨K,hm⟩ := individually_measured g h tr
  obtain ⟨p,q,_,hq,h1,dq,_,hdiv,hbd⟩ :=
    normalize _ (relative_smooth g h u) (curv hm tr.spin hδ)
  have shift (x : M) (i : Fin 3) : g.frame.components (phaseConnection hq) x i = p x i := by
    have ne : q x ≠ 0 := fun hn => by simpa [hn] using h1 x
    have eq := (unit_phase_derivative hq h1 x (g.frame.vec i x)).symm.trans (dq i x)
    change -(Complex.I * (g.frame.components (phaseConnection hq) x i : ℂ)) * q x =
      -(Complex.I * (p x i : ℂ)) * q x at eq
    exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero (neg_injective (mul_right_cancel₀ ne eq)))
  let w := gaugeChange hq u
  have rel : relativeConnection g h w = fun y => relativeConnection g h u y + p y := by
    funext y i
    change g.frame.components u.potential y i + g.frame.components (phaseConnection hq) y i -
      g.frame.components h y i = (g.frame.components u.potential y i - g.frame.components h y i) + p y i
    rw [shift]
    abel
  refine ⟨q,hq,h1,⟨K,Measured.gauge g h hm hq h1⟩,?_,?_,by rwa [rel],by rwa [rel]⟩
  · have eq (x : M) : ‖w.spinor x‖ = ‖u.spinor x‖ := by
      have H := congrArg norm (h1 x)
      rw [norm_mul,norm_star,norm_one] at H
      have one : ‖q x‖ = 1 := by nlinarith only [H,norm_nonneg (q x)]
      change ‖q x • u.spinor x‖ = _
      rw [norm_smul,one,one_mul]
    change (∫ x, ‖w.spinor x‖^4 ∂g.vol) ≤ S
    simpa only [eq] using tr.spin
  · unfold criticalValue
    rw [charge_gaugeChange g hq h1 h u tr.curvature]
    rfl

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison
