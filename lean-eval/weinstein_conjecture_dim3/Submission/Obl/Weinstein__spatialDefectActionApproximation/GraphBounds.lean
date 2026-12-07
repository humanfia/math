import Submission.Obl.Weinstein__spatialDefectActionApproximation.Measurements
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.RawEstimates
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.PhysicalSource

/-! # Graph estimates from the integrated stationary equations -/

noncomputable section
namespace Submission.Obl.Weinstein__spatialDefectActionApproximation

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.SpinorFrame Submission.Lib.MonopoleActionArcs
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration
open Submission.Obl.Weinstein__boundedCoulombGauge.CoulombGauge
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.PhysicalSource
open CoulombAction SpectralBands MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace ENNReal
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "U" => referenceConfig g h
local notation "h₀" => And.left (reference_solves g h)
local notation "G" => GraphHilbert.testGraph (operator g h₀ 0 1)
local notation "J" => graphValue g h₀ 0 1
local notation "T" => graphAction g h₀ 0 1
local notation "Q" => graphBilinear g h₀ 0 1 quadraticFiber
local instance : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem scaled_mass (b : Fin 3 → ℝ) (s : Spinor) (α : ℝ) :
    fiberPair (b,α • s,0) (b,α • s,0) = (∑ j, b j ^ 2) + α^2 * realPair s s := by
  rw [fiberPair_self]
  change (∑ j, b j ^ 2) + (‖(α • s).1‖^2 + ‖(α • s).2‖^2) + (0:ℝ)^2 = _
  rw [← realPair_self_eq_sq_norms, realPair_smul_self]
  ring

private theorem centered_rows {r K ε : ℝ} (hr : 0 ≤ r) {u : Configuration I M}
    (hu : Measured g h r K ε u)
    (div : ∀ x, g.frame.divergence (relativeConnection g h u) x = 0) (x : M) :
    sliceResidual g (u := U) 0 (field g (state g h r hu.smooth)) r x =
      (magneticRow g h r u x, Real.sqrt (2*r) • diracRow g u x, 0) := by
  let α := Real.sqrt (2*r)
  have rows : field g (state g h r hu.smooth) =
      fun y => (relativeConnection g h u y, α • u.spinor y, 0) := funext (state_field g h r hu.smooth)
  let B := g.frame.components u.potential
  have pot : (fun y j => g.frame.components h y j + relativeConnection g h u y j) = B := by
    funext y j
    exact add_sub_cancel _ _
  have refD := (reference_solves g h).2.2.1 x
  change g.frame.dirac (g.frame.components h) (fun _ => 0) x = 0 at refD
  have mzero (j : Fin 3) : moment j 0 = 0 := by simp [moment,realPair]
  have dz (j : Fin 3) : g.frame.deriv j (fun _ : M => (0 : ℝ)) x = 0 := by
    rw [Frame.deriv, mfderiv_const]
    rfl
  rw [rows]
  simp only [sliceResidual, referenceConfig, smul_zero, zero_add, mzero, sub_zero,
    pot, refD, dz, Complex.ofReal_zero, mul_zero, zero_smul, add_zero, div, realPair, Prod.fst_zero, Prod.snd_zero,
    star_zero, zero_mul, Complex.zero_re]
  refine Prod.ext (funext fun j => ?_) (Prod.ext (?_) rfl)
  · change g.frame.curl (relativeConnection g h u) x j - moment j (α • u.spinor x) / 2 +
      r * g.frame.components a x j = _
    rw [curl_relative g h hu.exterior, moment_real_smul, show α^2 = 2*r from Real.sq_sqrt (by positivity)]
    unfold magneticRow
    ring
  · exact dirac_const_smul (f := g.frame) B α hu.smooth x

/-- Shrinking squared measurements force the full reference-graph residual to zero. -/
theorem residual_sq_le {r K ε : ℝ} (hr : 0 ≤ r) {u : Configuration I M} (hu : Measured g h r K ε u)
    (div : ∀ x, g.frame.divergence (relativeConnection g h u) x = 0) :
    ‖monopoleResidual g h₀ 0 (G (state g h r hu.smooth),r)‖^2 ≤ (1+4*r)*ε := by
  let z := state g h r hu.smooth
  let R := monopoleResidual g h₀ 0 (G z,r)
  have cpos : 0 ≤ 1+4*r := by positivity
  calc
    ‖R‖^2 = ∫ x, ‖R x‖^2 ∂g.vol := by rw [← real_inner_self_eq_norm_sq,L2.inner_def]; simp only [real_inner_self_eq_norm_sq]
    _ ≤ ∫ x, (1+4*r) * defectDensity g h r u x ∂g.vol := by
      apply integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _)
        (((Measured.continuous_density g h hu).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _)
      filter_upwards [monopoleResidual_test g h₀ 0 z r] with x hx
      change R x = _ at hx
      rw [hx, physical_norm_sq, centered_rows g h hr hu div, scaled_mass, Real.sq_sqrt (by positivity)]
      let D := diracRow g u x
      let m := ∑ j, magneticRow g h r u x j ^ 2
      have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hs : realPair D D ≤ 2*‖D‖^2 := by
        rw [realPair_self_eq_sq_norms]
        linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le D) 2,
          pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le D) 2]
      change m + 2*r*realPair D D ≤ (1+4*r)*(‖D‖^2+m)
      nlinarith only [mul_le_mul_of_nonneg_left hs hr, mul_nonneg hr hm, sq_nonneg ‖D‖]
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hu.defect cpos

private theorem state_mass_bound {r K ε L : ℝ} {u : Configuration I M} (hu : Measured g h r K ε u)
    (bd : formEnergy g (relativeConnection g h u) ≤ L) :
    ‖J (G (state g h r hu.smooth))‖ ≤ Real.sqrt (L + g.vol.real univ * ((Real.sqrt (2*r))^2 * K)) := by
  let α := Real.sqrt (2*r)
  let b := relativeConnection g h u
  have cb := (relative_smooth g h u).continuous
  have hP : Integrable (fun x => ∑ j, b x j ^ 2) g.vol :=
    (continuous_finsetSum _ (fun j _ => ((continuous_apply j).comp cb).pow 2)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  apply Real.le_sqrt_of_sq_le
  rw [graphValue_test,physicalEquiv_coe,norm_smoothAsLp,norm_sq_eq]
  have H : (∫ x, fiberPair (field g (state g h r hu.smooth) x) (field g (state g h r hu.smooth) x) ∂g.vol) ≤
      ∫ x, (∑ j, b x j ^ 2) + α^2*K ∂g.vol := by
    apply integral_mono_of_nonneg (.of_forall fun x => fiberPair_nonneg _)
      (hP.add (integrable_const _))
    filter_upwards with x
    rw [state_field, scaled_mass]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hu.spin x) (sq_nonneg α)) _
  rw [integral_add hP (integrable_const _), integral_const, smul_eq_mul] at H
  exact H.trans (add_le_add_left bd _)

/-- A bounded relative connection and spinor, together with bounded L² equation error,
bound the full graph norm after Coulomb normalization. -/
theorem graph_bound {r K : ℝ} (hr : 0 ≤ r) (L : ℝ) :
    ∃ R : ℝ, ∀ {u : Configuration I M} {ε : ℝ} (hu : Measured g h r K ε u),
      ε ≤ 1 → (∀ x, g.frame.divergence (relativeConnection g h u) x = 0) →
      formEnergy g (relativeConnection g h u) ≤ L → ‖G (state g h r hu.smooth)‖ ≤ R := by
  let α := Real.sqrt (2*r)
  let S := α * Real.sqrt K
  let V := Real.sqrt (L + g.vol.real univ * (α^2*K))
  let D := Real.sqrt (1+4*r)
  refine ⟨V + (D + ‖couplingColumn g r‖ + ‖quadraticFiber‖*S*V), ?_⟩
  intro u ε hu hε div bd
  let z := state g h r hu.smooth
  let y := G z
  let res := monopoleResidual g h₀ 0 (y,r)
  have hv : ‖J y‖ ≤ V := state_mass_bound g h hu bd
  have hs : ∀ᵐ x ∂g.vol, ‖(graphL4 g h₀ 0 1 y x).2.1‖ ≤ S := by
    change ∀ᵐ x ∂g.vol, ‖(graphL4 g h₀ 0 1 (G z) x).2.1‖ ≤ S
    rw [graphL4_test]
    filter_upwards [smoothAsL4_ae g z] with x hx
    rw [hx, state_field, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    have cap := hu.spin x
    rw [realPair_self_eq_sq_norms] at cap
    rw [Prod.norm_def]
    exact max_le (Real.le_sqrt_of_sq_le (by linarith only [cap,sq_nonneg ‖(u.spinor x).2‖]))
      (Real.le_sqrt_of_sq_le (by linarith only [cap,sq_nonneg ‖(u.spinor x).1‖]))
  have hQ := quadratic_bound g h₀ 0 1 y hs
  have hres : ‖res‖ ≤ D := Real.le_sqrt_of_sq_le ((residual_sq_le g h hr hu div).trans
    (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 1+4*r) hε))
  have hT : ‖T y‖ ≤ D + ‖couplingColumn g r‖ + ‖quadraticFiber‖*S*V := by
    have eq : T y = res - couplingColumn g r - Q y y := by
      change T y = T y + couplingColumn g r + Q y y - couplingColumn g r - Q y y
      abel
    rw [eq]
    calc
      _ ≤ (‖res‖ + ‖couplingColumn g r‖) + ‖Q y y‖ := (norm_sub_le ..).trans
        (add_le_add_left (norm_sub_le ..) _)
      _ ≤ _ := add_le_add (add_le_add_left hres _) (hQ.trans (mul_le_mul_of_nonneg_left hv
        (mul_nonneg (ContinuousLinearMap.opNorm_nonneg quadraticFiber) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))))
  have eq := physical_graph_inner g h₀ 0 1 y y
  simp only [real_inner_self_eq_norm_sq] at eq
  exact (le_of_sq_le_sq (b := ‖J y‖ + ‖T y‖)
    (by nlinarith only [eq,mul_nonneg (norm_nonneg (J y)) (norm_nonneg (T y))]) (by positivity)).trans
    (add_le_add hv hT)

end Submission.Obl.Weinstein__spatialDefectActionApproximation
