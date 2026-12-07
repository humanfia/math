-- Adapted from this LOT tree, o070/x0183 at fb27250, ResidualObservationLimit.lean.
-- Adapted from this LOT tree, o060/b5c2657 at b5c2657, ResidualObservationLimit.lean.
-- Adapted from this LOT tree, o060/x0156 at 132c5ae, ResidualObservationLimit.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.WeakResidual

/-! # Local physical compactness preserves the smooth weak equation -/

noncomputable section
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.QuadraticTests

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__expandingSlabGainApproximation
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open VariationHilbert ReferenceFlow ReferenceFlow.Picard HessianGradient SpectralBands MeasureTheory Set Filter
open scoped Manifold ContDiff Interval Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

private def lower (h : OneForm I (M := M)) (ρ : ℝ → ℝ) (z : Domain g) (y : SectionL2 g) (t : ℝ) : ℝ :=
  ⟪smoothAsLp g (referenceHessian g z),y⟫ + test g z y + observed g z (fixedSource g h ρ) t

omit [I.Boundaryless] in
private theorem continuous_lower (h : OneForm I (M := M)) {ρ : ℝ → ℝ} (cρ : Continuous ρ) (z : Domain g) :
    Continuous (Function.uncurry (lower g h ρ z)) :=
  (((continuous_const.inner (𝕜 := ℝ) continuous_fst).add ((continuous_test g z).comp continuous_fst)).add
    ((continuous_observed g z (continuous_fixedSource g h cρ)).comp continuous_snd))

private theorem integral_eq (h : OneForm I (M := M)) {ρ : ℝ → ℝ} (cρ : Continuous ρ)
    {F : ℝ × M → Variation} (hF : TimePath.Smooth I F) (z : Domain g) (s t : ℝ) :
    (∫ u in s..t, observed g z (Extended.residual g h ρ F) u) =
      ⟪smoothAsLp g z,KineticTests.path g hF t⟫ - ⟪smoothAsLp g z,KineticTests.path g hF s⟫ +
      ∫ u in s..t, lower g h ρ z (KineticTests.path g hF u) u := by
  let a := smoothAsLp g z
  let y := KineticTests.path g hF
  let dy := KineticTests.path g (TimePath.smooth_dt hF)
  have cd : Continuous (fun u => ⟪a,dy u⟫) := continuous_const.inner dy.continuous
  have pair : Continuous (fun u : ℝ => (y u,u)) := y.continuous.prodMk continuous_id
  have cl := (continuous_lower g h cρ z).comp pair
  change Continuous (fun u => lower g h ρ z (y u) u) at cl
  have row (u : ℝ) : observed g z (Extended.residual g h ρ F) u = ⟪a,dy u⟫+lower g h ρ z (y u) u :=
    observed_residual g h cρ hF z u
  simp_rw [row]
  rw [intervalIntegral.integral_add (f := fun u => ⟪a,dy u⟫) (g := fun u => lower g h ρ z (y u) u)
    (cd.intervalIntegrable ..) (cl.intervalIntegrable ..)]
  have der (u : ℝ) : HasDerivAt (fun v => ⟪a,y v⟫) ⟪a,dy u⟫ u :=
    (innerSL ℝ a).hasFDerivAt.comp_hasDerivAt u (KineticTests.hasDerivAt_path g hF u)
  exact congrArg (· + (∫ u in s..t, lower g h ρ z (y u) u))
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => der u) (cd.intervalIntegrable ..))

/-- All fixed smooth spatial tests of the extended residual converge on arbitrary
time intervals under local strong convergence of the fields in physical L². -/
theorem residual_limit (h : OneForm I (M := M)) {ρ : ℝ → ℝ} (cρ : Continuous ρ)
    {F : ℕ → ℝ × M → Variation} {W : ℝ × M → Variation}
    (hF : ∀ n, TimePath.Smooth I (F n)) (hW : TimePath.Smooth I W)
    (hc : Tendsto (fun n => KineticTests.path g (hF n)) atTop (𝓝 (KineticTests.path g hW)))
    (z : Domain g) (s t : ℝ) :
    Tendsto (fun n => ∫ u in s..t, observed g z (Extended.residual g h ρ (F n)) u) atTop
      (𝓝 (∫ u in s..t, observed g z (Extended.residual g h ρ W) u)) := by
  let a := smoothAsLp g z
  have pair : Continuous (fun p : C(ℝ,SectionL2 g) × ℝ => (p.1 p.2,p.2)) := continuous_eval.prodMk continuous_snd
  have cl := (continuous_lower g h cρ z).comp pair
  change Continuous (fun p : C(ℝ,SectionL2 g) × ℝ => lower g h ρ z (p.1 p.2) p.2) at cl
  have ci : Continuous (fun y : C(ℝ,SectionL2 g) => ∫ u in s..t, lower g h ρ z (y u) u) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cl s t
  have et (v : ℝ) : Continuous (fun y : C(ℝ,SectionL2 g) => ⟪a,y v⟫) :=
    continuous_const.inner (𝕜 := ℝ) (continuous_eval_const v)
  have cont := ((et t).sub (et s)).add ci
  have eqn (n : ℕ) := integral_eq g h cρ (hF n) z s t
  rw [funext eqn,integral_eq g h cρ hW z s t]
  exact (cont.tendsto _).comp hc

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.QuadraticTests
