-- Adapted from this LOT tree, o070/x0183 at fb27250, QuadraticTests.lean.
-- Adapted from this LOT tree, o060/b5c2657 at b5c2657, QuadraticTests.lean.
-- Adapted from this LOT tree, o060/x0156 at 132c5ae, QuadraticTests.lean.
import Submission.Obl.Weinstein__expandingSlabGainApproximation.KineticField
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.GaugeVelocity

/-! # Weak continuity of the spatial quadratic term at the physical L² regularity -/

noncomputable section
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.QuadraticTests

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__expandingSlabGainApproximation
open VariationHilbert ReferenceFlow HessianGradient SpectralBands MeasureTheory Set Filter
open scoped Manifold ContDiff Interval Topology RealInnerProductSpace

section
variable {X V : Type*} [MeasurableSpace X] (μ : Measure X) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] V)

def tested (z : Lp V ⊤ μ) (x : Lp V 2 μ) : ℝ :=
  L1.integralCLM (((innerSL ℝ (E := V)).holderL μ ⊤ 1 1) z ((B.holderL μ 2 2 1) x x))

theorem continuous_tested (z : Lp V ⊤ μ) : Continuous (tested μ B z) := by
  let q := B.holderL μ 2 2 1
  let c := ((innerSL ℝ (E := V)).holderL μ ⊤ 1 1) z
  exact L1.integralCLM.continuous.comp (c.continuous.comp (q.continuous.clm_apply continuous_id))

theorem tested_eq (z : Lp V ⊤ μ) (x : Lp V 2 μ) :
    tested μ B z x = ∫ p, ⟪z p,B (x p) (x p)⟫ ∂μ := by
  let q := B.holder 1 x x
  let w := (innerSL ℝ (E := V)).holder 1 z q
  change L1.integralCLM w = _
  rw [← L1.integral_eq,L1.integral_eq_integral]
  apply integral_congr_ae
  filter_upwards [(innerSL ℝ (E := V)).coeFn_holder (r := 1) z q,B.coeFn_holder (r := 1) x x] with p h₁ h₂
  change w p = _ at h₁
  change q p = _ at h₂
  rw [h₁,h₂]
  rfl

end

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local instance : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g

def physicalQuadratic : Fiber →L[ℝ] Fiber →L[ℝ] Fiber :=
  quadraticFiber.bilinearComp fiberEquiv.symm.toContinuousLinearMap fiberEquiv.symm.toContinuousLinearMap

def test (z : Domain g) (y : SectionL2 g) : ℝ :=
  tested g.vol physicalQuadratic (ContinuousMap.toLp ⊤ g.vol ℝ (asContinuous g z)) y

omit [T2Space M] in
theorem continuous_test (z : Domain g) : Continuous (test g z) :=
  continuous_tested g.vol physicalQuadratic _

omit [T2Space M] in
theorem test_smooth (z : Domain g) {F : ℝ × M → Variation} (hF : TimePath.Smooth I F) (t : ℝ) :
    test g z (KineticTests.path g hF t) =
      ∫ x, ⟪fiberEquiv (field g z x),quadraticFiber (F (t,x)) (F (t,x))⟫ ∂g.vol := by
  unfold test
  rw [tested_eq]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℝ) g.vol (asContinuous g z),
    CylinderCore.measured_ae g hF.continuous t] with x hx hy
  change KineticTests.path g hF t x = _ at hy
  rw [hx,hy]
  change ⟪fiberEquiv (field g z x),quadraticFiber (fiberEquiv.symm (fiberEquiv (F (t,x))))
    (fiberEquiv.symm (fiberEquiv (F (t,x))))⟫ = _
  rw [fiberEquiv.symm_apply_apply]

omit [T2Space M] in
/-- The tested quadratic term converges on any bounded interval when the
physical fields converge locally uniformly in L². -/
theorem integral_limit (z : Domain g) {F : ℕ → ℝ × M → Variation} {W : ℝ × M → Variation}
    (hF : ∀ n, TimePath.Smooth I (F n)) (hW : TimePath.Smooth I W)
    (hc : Tendsto (fun n => KineticTests.path g (hF n)) atTop (𝓝 (KineticTests.path g hW))) (s t : ℝ) :
    Tendsto (fun n => ∫ u in s..t, test g z (KineticTests.path g (hF n) u)) atTop
      (𝓝 (∫ u in s..t, test g z (KineticTests.path g hW u))) := by
  have eval : Continuous (fun w : C(ℝ,SectionL2 g) × ℝ => test g z (w.1 w.2)) :=
    (continuous_test g z).comp continuous_eval
  have cont : Continuous (fun y : C(ℝ,SectionL2 g) => ∫ u in s..t, test g z (y u)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' eval s t
  exact (cont.tendsto _).comp hc

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.QuadraticTests
