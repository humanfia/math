import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.FramedMonopole
import Submission.Lib.MonopoleCurve
import Submission.Lib.MonopoleVortices
import Submission.Obl.Weinstein__gradedMonopoleTubeCompactness.Compactness
import Submission.Lib.FramedWeitzenbock
import Submission.Obl.Weinstein__boundedCoulombGauge
import Submission.Obl.Weinstein__coulombMonopoleChartBounds
import Submission.Obl.Weinstein__gradedMonopoleTubeCompactness.Equations
import Submission.Obl.Weinstein__gradedMonopoleTubeCompactness.ChartLimits
set_option linter.unusedVariables false

/-! # Compactness of the fixed-degree critical values at large coupling -/

namespace Submission.Obl.Weinstein__gradedMonopoleTubeCompactness

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FramedWeitzenbock (framed_spinor_bounds)
open Submission.Obl.Weinstein__hessianSpectralWindows (gaugeChange solves_gaugeChange)
open Submission.Obl.Weinstein__hessianSpectralWindows.HessianGradient (pointwise_spinor_norm)
open Submission.Obl.Weinstein__framedPrimitivePairing (framed_volume_finite magnetic_density_bounds)
open Submission.Lib.MonopoleVortices (BoxSpace box)
open Submission.Obl.Weinstein__smallCurvaturePrimitive (box_ball box_in_double)
open Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- Express the Coulomb child's component formula using the gauge action which also
transports the spinor and its grading. -/
private theorem coulomb_representatives (R : ℝ) :
    ∃ A : ℝ, ∀ w : Configuration I M, IsExteriorDerivative I w.potential w.curvature →
      (∀ x j, |g.frame.magnetic w.curvature x j| ≤ R) →
      ∃ (q : M → ℂ) (hq : ContMDiff I 𝓘(ℝ, ℂ) ∞ q), (∀ x, q x * star (q x) = 1) ∧
        (∀ x, g.frame.divergence (g.frame.components (gaugeChange hq w).potential) x = 0) ∧
        (∫ x, ∑ j, (g.frame.components (gaugeChange hq w).potential x j) ^ 2 ∂g.vol) ≤ A := by
  obtain ⟨A, hA⟩ := Weinstein.boundedCoulombGauge E H I M a c g R
  refine ⟨A, fun w hw hR => ?_⟩
  obtain ⟨v, ⟨q, hq, hunit, _, _, hpotential⟩, hdiv, hmass⟩ := hA w hw hR
  have hb : g.frame.components v.potential = g.frame.components (gaugeChange hq w).potential :=
    funext fun x => funext fun j => hpotential x (g.frame.vec j x)
  rw [hb] at hdiv hmass
  exact ⟨q, hq, hunit, hdiv, hmass⟩

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [BorelSpace M] in
/-- Project the first coefficient derivative in a chart to its spinor component. -/
private theorem chart_spinor_derivative_le (v : Configuration I M)
    (hv : ContMDiff I 𝓘(ℝ, Spinor) ∞ v.spinor) (i : Fin c.size) {x : BoxSpace} (hx : x ∈ box) :
    ‖fderiv ℝ (v.spinor ∘ c.chart i) x‖ ≤
      ‖iteratedFDeriv ℝ 1 (fieldCoefficients g.frame v ∘ c.chart i) x‖ := by
  let G := fieldCoefficients g.frame v ∘ c.chart i
  let S := ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) Spinor
  have hsmooth := (smooth_fieldCoefficients g.frame v hv _).comp x (c.smooth i x (box_in_double hx)).2.1
  have hG : DifferentiableAt ℝ G x := hsmooth.contDiffAt.differentiableAt (by simp)
  have he : fderiv ℝ (v.spinor ∘ c.chart i) x = S.comp (fderiv ℝ G x) :=
    (S.hasFDerivAt.comp x hG.hasFDerivAt).fderiv
  rw [he, norm_iteratedFDeriv_one]
  exact (S.opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..))

/-- An interval of couplings in the spinor-estimate tail gives uniform bounds for
normalization. All derivative orders then hold for the same sequence of representatives. -/
private theorem compact_modulo_gauge_on_tail (h : OneForm I (M := M)) :
    ∀ᶠ r in atTop, CompactModuloGaugeAt g h r := by
  classical
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : IsFiniteMeasure g.vol := framed_volume_finite g
  obtain ⟨T, L, hL, hpoint⟩ := framed_spinor_bounds g h
  obtain ⟨J, hJ, hmag⟩ := magnetic_density_bounds g h L 0 hL
  filter_upwards [eventually_gt_atTop (max T 1)] with r hr
  intro s hs w hw
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hs.eventually_const_lt hr).and (hs.eventually_lt_const (lt_add_one r)))
  let tail (n : ℕ) := n + N
  have hrange (n : ℕ) : max T 1 < s (tail n) ∧ s (tail n) < r + 1 :=
    hN _ (Nat.le_add_left N n)
  have hT (n : ℕ) := (le_max_left T 1).trans (hrange n).1.le
  have hone (n : ℕ) := (le_max_right T 1).trans (hrange n).1.le
  have hR (n : ℕ) : |s (tail n)| ≤ r + 1 := by
    rw [abs_of_nonneg (zero_le_one.trans (hone n))]
    exact (hrange n).2.le
  have hcurv (n : ℕ) (x : M) (j : Fin 3) :
      |g.frame.magnetic (w (tail n)).curvature x j| ≤ J * (2 * (r + 1)) := by
    obtain ⟨W, _, hW, hF, _⟩ := hmag _ _ (hone n) (hw _) (hpoint _ _ (hT n) (hw _))
    exact (hF x j).trans (mul_le_mul_of_nonneg_left
      ((hW x).2.trans (by linarith [(hrange n).2])) (zero_le_one.trans hJ))
  obtain ⟨A, normalize⟩ := coulomb_representatives g (J * (2 * (r + 1)))
  choose q hq hunit hdiv hmass using fun n =>
    normalize (w (tail n)) (hw _).2.1 (hcurv n)
  let v (n : ℕ) := gaugeChange (hq n) (w (tail n))
  have hv (n : ℕ) : Solves g h (s (tail n)) (v n) :=
    solves_gaugeChange g (hq n) (hunit n) (hw _)
  have hspin (n : ℕ) (x : M) : ‖(v n).spinor x‖ ≤ 2 + 2 * L :=
    pointwise_spinor_norm g hL (hone n) (hpoint _ _ (hT n) (hv n)) x
  choose C hC using Weinstein.coulombMonopoleChartBounds E H I M a c g h (r + 1) A (2 + 2 * L)
  have hjets (m n : ℕ) := hC m _ (v n) (hR n) (hv n) (hdiv n) (hmass n) (hspin n)
  let W (n : ℕ) := fieldCoefficients g.frame (v n)
  obtain ⟨k, hk, f, hf, hconv, hder⟩ := manifold_subsequence_of_jet_bounds c W
    (fun n => smooth_fieldCoefficients g.frame _ (hv n).1)
    (fun i m => ⟨C m, fun n => hjets m n i⟩)
  have htail : StrictMono tail := fun _ _ hij => Nat.add_lt_add_right hij N
  have hseq : Tendsto (fun n => s (tail (k n))) atTop (𝓝 r) :=
    hs.comp (htail.comp hk).tendsto_atTop
  obtain ⟨u, hu, htube⟩ := solution_of_coefficient_limit g h hseq
    (v ∘ k) (fun n => hv (k n)) hf hconv hder
  refine ⟨tail ∘ k, htail.comp hk, q ∘ k, fun n => hq (k n), fun n => hunit (k n),
    u, hu, htube, C 1, Eventually.of_forall fun n i x hx => ?_⟩
  have hbox : box ⊆ closedBall (0 : BoxSpace) 1 := box_ball ▸ ball_subset_closedBall
  exact (chart_spinor_derivative_le g _ (hv (k n)).1 i hx).trans (hjets 1 (k n) i x (hbox hx))

end Submission.Obl.Weinstein__gradedMonopoleTubeCompactness

theorem Submission.Weinstein.gradedMonopoleTubeCompactness : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c) (h : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (d : ℤ) (T K p : ℝ), p < 2 → (∀ (s : ℝ) (w : Submission.Lib.FramedMonopole.Configuration I M), T ≤ s → 1 ≤ s → Submission.Lib.FramedMonopole.Solves g h s w → Submission.Lib.FramedMonopole.Pointwise g 1 s w → Submission.Lib.FramedMonopole.HasGrading g s w d → (∀ (i : Fin c.size) (j : Fin 3) (x : Submission.Lib.MonopoleVortices.BoxSpace), x ∈ Submission.Lib.MonopoleVortices.box → ∀ v : Submission.Lib.MonopoleVortices.BoxSpace, |fderiv ℝ (fun y => Submission.Lib.FramedMonopole.moment j (w.spinor (c.chart i y))) x v| ≤ Real.sqrt s * ‖v‖) → |Submission.Lib.FramedMonopole.charge g h w| ≤ K * s ^ p) → ∃ B : ℝ, ∀ r : ℝ, B < r → ∀ ρ : {u : Submission.Lib.FramedMonopole.Configuration I M // Submission.Lib.MonopoleCurve.IrreducibleAt g h r u} → ℝ, (∀ u, 0 < ρ u) → ∃ F : Finset {u : Submission.Lib.FramedMonopole.Configuration I M // Submission.Lib.MonopoleCurve.IrreducibleAt g h r u}, Filter.Eventually (fun s : ℝ => ∀ w : Submission.Lib.FramedMonopole.Configuration I M, Submission.Lib.MonopoleCurve.IrreducibleAt g h s w → Submission.Lib.FramedMonopole.HasGrading g s w d → ∃ u ∈ F, ∃ w' : Submission.Lib.FramedMonopole.Configuration I M, Submission.Lib.MonopoleCurve.IrreducibleAt g h s w' ∧ Submission.Lib.FramedMonopole.HasGrading g s w' d ∧ Submission.Lib.MonopoleCurve.InTube g.frame u.val w' (ρ u) ∧ Submission.Lib.MonopoleCurve.criticalValue g h s w' = Submission.Lib.MonopoleCurve.criticalValue g h s w) (nhds r) := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a c g h d T K p hp hbound
  apply Submission.Obl.Weinstein__gradedMonopoleTubeCompactness.tubes_of_compact_modulo_gauge
    g h d T K p hp hbound
  exact Submission.Obl.Weinstein__gradedMonopoleTubeCompactness.compact_modulo_gauge_on_tail g h
