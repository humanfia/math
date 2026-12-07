-- Adapted from this LOT tree, o070/x0171 at deb4397, StationaryActionBound.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.StationaryEnergy
import Submission.Obl.Weinstein__hessianSpectralWindows.HessianAdjoint

/-! Uniform bounds on curvature and critical value at approximate stationary fields. -/
noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.StationaryEnergy

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame
open Submission.Lib.FramedWeitzenbock Submission.Lib.MonopoleCurve
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__framedPrimitivePairing (spinor_moment_norm)
open Submission.Obl.Weinstein__spatialDefectActionApproximation
open Submission.Obl.Weinstein__boundedCoulombGauge.CoulombGauge (formEnergy)
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Set MeasureTheory
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

private theorem four_terms_sq (w x y z : ℝ) :
    (w+x-y+z)^2 ≤ 4*(w^2+x^2+y^2+z^2) := by
  nlinarith only [sq_nonneg (w-x),sq_nonneg (w+y),sq_nonneg (w-z),
    sq_nonneg (x+y),sq_nonneg (x-z),sq_nonneg (y+z)]

private theorem moment_squares (s : Spinor) : (∑ j, moment j s ^ 2) ≤ 4*‖s‖^4 := by
  rw [spinor_moment_norm, ← spinPair_value]
  have h := pow_le_pow_left₀ (spinPair_nonneg s)
    ((le_abs_self _).trans (spinPair_bound s s)) 2
  calc
    _ ≤ (2*‖s‖*‖s‖)^2 := h
    _ = _ := by ring

/-- The magnetic equation gives a uniform L² curvature radius after the
fourth moment has been controlled. -/
theorem curvature_radius (h : OneForm I (M := M)) (T : ℝ) :
    ∃ R ≥ (0:ℝ), ∀ {r : ℝ}, 1 ≤ r → r ≤ T → ∀ (u : Configuration I M),
      ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor → IsExteriorDerivative I u.potential u.curvature →
      (∫ x, defectDensity g h r u x ∂g.vol) ≤ 1 →
      formEnergy g (g.frame.magnetic u.curvature) ≤ R^2 := by
  let := framed_volume_finite g
  obtain ⟨S,hS,spin⟩ := fourth_moment g h T
  let H := g.frame.curl (g.frame.components h)
  let Q (x : M) := ∑ j, (H x j)^2
  have iQ : Integrable Q g.vol :=
    (continuous_finsetSum _ fun j _ => (ChartAxes.smooth_curl g.frame h j).continuous.pow 2
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  let B := 4*(1 + T^2*(4*S+g.vol.real univ) + formEnergy g H)
  have hQ : 0 ≤ formEnergy g H := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨Real.sqrt B,Real.sqrt_nonneg _,?_⟩
  intro r hr hT u hs hc defect
  rw [Real.sq_sqrt hB]
  let P := defectDensity g h r u
  let W (x : M) := ‖u.spinor x‖^4
  have hW : Integrable W g.vol := (hs.continuous.norm.pow 4).integrable_of_hasCompactSupport (.of_compactSpace _)
  have iP : Integrable P g.vol := (density_continuous g h r u hs hc
    ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have rsq := pow_le_pow_left₀ (zero_le_one.trans hr) hT 2
  have point (x : M) : (∑ j, g.frame.magnetic u.curvature x j ^ 2) ≤
      4*(P x + T^2*(4*W x+1) + Q x) := by
    let m (j : Fin 3) := moment j (u.spinor x)
    let e := magneticRow g h r u x
    let A := g.frame.components a x
    have step (j : Fin 3) : g.frame.magnetic u.curvature x j ^ 2 ≤
        4*(e j^2 + r^2*(m j^2 + A j^2) + H x j^2) := by
      have eqn : g.frame.magnetic u.curvature x j = e j+r*m j-r*A j+H x j := by
        dsimp [e,m,A,H,magneticRow]
        ring
      rw [eqn]
      convert four_terms_sq (e j) (r*m j) (r*A j) (H x j) using 1 <;> ring
    have sm := Finset.sum_le_sum (s := Finset.univ) (fun j _ => step j)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,show (∑ j, A j^2) = 1 from g.unit x] at sm
    have force : r^2*((∑ j, m j^2)+1) ≤ T^2*(4*W x+1) :=
      mul_le_mul rsq (add_le_add (moment_squares (u.spinor x)) le_rfl)
        (by positivity) (sq_nonneg _)
    have he : (∑ j, e j^2) ≤ P x := le_add_of_nonneg_left (sq_nonneg _)
    exact sm.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add he force) le_rfl) (by norm_num))
  have iW : Integrable (fun x => 4*W x+1) g.vol := (hW.const_mul 4).add (integrable_const (μ := g.vol) (1:ℝ))
  have iR : Integrable (fun x => P x+T^2*(4*W x+1)+Q x) g.vol := (iP.add (iW.const_mul (T^2))).add iQ
  have bd := integral_mono_of_nonneg (μ := g.vol)
    (.of_forall fun x => Finset.sum_nonneg fun j _ => sq_nonneg (g.frame.magnetic u.curvature x j))
    (iR.const_mul 4) (.of_forall point)
  change formEnergy g (g.frame.magnetic u.curvature) ≤ ∫ x, 4*(P x+T^2*(4*W x+1)+Q x) ∂g.vol at bd
  rw [integral_const_mul, integral_add (f := fun x => P x+T^2*(4*W x+1)) (iP.add (iW.const_mul _)) iQ,integral_add iP (iW.const_mul _),
      integral_const_mul,integral_add (hW.const_mul _) (integrable_const _),integral_const_mul,
      integral_const,smul_eq_mul,mul_one] at bd
  have hs' : (∫ x, W x ∂g.vol) ≤ S := spin hr hT u hs hc defect
  exact bd.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add defect
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hs' (by norm_num : 0 ≤ (4:ℝ))) le_rfl)
      (sq_nonneg T))) le_rfl) (by norm_num))

private theorem dot_bound (u v : M → Fin 3 → ℝ)
    (hu : ∀ j, Continuous (fun x => u x j)) (hv : ∀ j, Continuous (fun x => v x j)) :
    |∫ x, ∑ j, u x j*v x j ∂g.vol| ≤ formEnergy g u + formEnergy g v := by
  let := framed_volume_finite g
  have iU : Integrable (fun x => ∑ j, (u x j)^2) g.vol := (continuous_finsetSum Finset.univ fun j _ => (hu j).pow 2
    ).integrable_of_hasCompactSupport (μ := g.vol) (.of_compactSpace _)
  have iV : Integrable (fun x => ∑ j, (v x j)^2) g.vol := (continuous_finsetSum Finset.univ fun j _ => (hv j).pow 2
    ).integrable_of_hasCompactSupport (μ := g.vol) (.of_compactSpace _)
  change _ ≤ (∫ x, ∑ j, (u x j)^2 ∂g.vol) + ∫ x, ∑ j, (v x j)^2 ∂g.vol
  rw [← integral_add iU iV]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) (iU.add iV) (.of_forall fun x => ?_))
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  change (∑ j, |u x j * v x j|) ≤ (∑ j, (u x j)^2) + ∑ j, (v x j)^2
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  nlinarith only [sq_nonneg (|u x j|-|v x j|),sq_abs (u x j),sq_abs (v x j),
    sq_nonneg (u x j),sq_nonneg (v x j)]

variable [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]

/-- Curl symmetry identifies the helicity with that of a bounded Coulomb
representative. The estimate applies to the original configuration. -/
theorem critical_value_bound (h : OneForm I (M := M)) (T : ℝ) :
    ∃ D ≥ (0:ℝ), ∀ {r : ℝ}, 1 ≤ r → r ≤ T → ∀ (u : Configuration I M),
      ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor → IsExteriorDerivative I u.potential u.curvature →
      (∫ x, defectDensity g h r u x ∂g.vol) ≤ 1 → |criticalValue g h r u| ≤ D := by
  let := framed_volume_finite g
  obtain ⟨R,hR,curvature⟩ := curvature_radius g h T
  obtain ⟨C,hC,normalize⟩ := SpatialGauge.normalize g R hR
  let H := formEnergy g (g.frame.components h) + R^2
  let A := formEnergy g (g.frame.components a) + R^2
  have nonneg (P : OneForm I (M := M)) : 0 ≤ formEnergy g (g.frame.components P) :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH : 0 ≤ H := add_nonneg (nonneg h) (sq_nonneg _)
  have hA : 0 ≤ A := add_nonneg (nonneg a) (sq_nonneg _)
  refine ⟨(C+R^2+2*H+|T| * A)/2, by positivity, ?_⟩
  intro r hr hT u hs hc defect
  let B := g.frame.components u.potential
  let F := g.frame.magnetic u.curvature
  have eqn : F = g.frame.curl B := funext fun x => funext fun j => frame_magnetic_curl g.frame hc x j
  have hB (j : Fin 3) := Submission.Lib.ReebFlow.contMDiff_oneForm_apply u.potential (g.frame.vec j)
  have hF (j : Fin 3) : Continuous (fun x => F x j) :=
    Submission.Obl.Weinstein__framedPrimitivePairing.continuous_frame_magnetic g u.curvature j
  have bd : formEnergy g F ≤ R^2 := curvature hr hT u hs hc defect
  obtain ⟨d,_,hd,_,_,_,shift,_,small⟩ :=
    normalize B (contMDiff_pi_module_iff.mpr hB) (eqn ▸ bd)
  have helicity : pairing g u.potential u.curvature = ∫ x, ∑ j, (B x+d x) j*F x j ∂g.vol := by
    change (∫ x, ∑ j, B x j * F x j ∂g.vol) = _
    rw [eqn, framed_curl_adjoint g (b := fun x => B x+d x) (d := B)
      (fun j => (hB j).add (contMDiff_pi_module_iff.mp hd j)) hB]
    simp_rw [shift B (contMDiff_pi_module_iff.mpr hB)]
  have bB : |pairing g u.potential u.curvature| ≤ C+R^2 := by
    rw [helicity]
    exact (dot_bound g _ _ (fun j => (hB j).continuous.add (contMDiff_pi_module_iff.mp hd j).continuous) hF
      ).trans (add_le_add small bd)
  have coeff (P : OneForm I (M := M)) : |pairing g P u.curvature| ≤ formEnergy g (g.frame.components P)+R^2 :=
    (dot_bound g _ _ (fun j => (Submission.Lib.ReebFlow.contMDiff_oneForm_apply P (g.frame.vec j)).continuous) hF
      ).trans (add_le_add le_rfl bd)
  have bH : |2*pairing g h u.curvature| ≤ 2*H := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (coeff h) (by norm_num)
  have bA : |r*pairing g a u.curvature| ≤ |T| * A := by
    rw [abs_mul,abs_of_nonneg (zero_le_one.trans hr)]
    exact mul_le_mul (hT.trans (le_abs_self _)) (coeff a) (abs_nonneg _) (abs_nonneg _)
  unfold criticalValue charge energy
  rw [zero_sub,mul_neg,sub_neg_eq_add,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact div_le_div_of_nonneg_right ((abs_add_le ..).trans
    (add_le_add ((abs_sub ..).trans (add_le_add bB bH)) bA)) (by norm_num)

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.StationaryEnergy
