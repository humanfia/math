-- Adapted from this LOT tree, o070/x0183 at fb27250, ForcedRowsLimit.lean.
-- Adapted from this LOT tree, o060/b5c2657 at b5c2657, ForcedRowsLimit.lean.
-- Adapted from this LOT tree, o060/x0156 at 41bfad9, ForcedRowsLimit.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.ResidualObservationLimit
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SpatialDuality

/-! # Exact spinor and bounded magnetic residual of a locally strong physical limit -/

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

theorem smooth_residual_slice (h : OneForm I (M := M)) (ρ : ℝ → ℝ) {F : ℝ × M → Variation}
    (hF : TimePath.Smooth I F) (t : ℝ) :
    ContMDiff I 𝓘(ℝ,Variation) ∞ (fun x => Extended.residual g h ρ F (t,x)) := by
  have src : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ (fun x => (fixedSource g h ρ (t,x)).1) :=
    contMDiff_pi_module_iff.mpr fun j =>
      ((contMDiff_const (c := ρ t)).mul (Submission.Lib.ReebFlow.contMDiff_oneForm_apply a (g.frame.vec j))).sub
        (ChartAxes.smooth_curl g.frame h j)
  have v : ContMDiff I 𝓘(ℝ,Variation) ∞ (fun x => fixedSource g h ρ (t,x)) :=
    src.prodMk_space (contMDiff_const.prodMk_space contMDiff_const)
  let d := TimePath.sectionAt g hF t
  have cdt : ContMDiff I 𝓘(ℝ,Variation) ∞ (fun x => TimePath.dt F (t,x)) :=
    field_smooth g (TimePath.sectionAt g (TimePath.smooth_dt hF) t)
  rw [funext (residual_parts g h ρ hF t)]
  exact (cdt.add (field_smooth g (referenceHessian g d + quadraticDomain g d))).add v

theorem continuous_residual_test (h : OneForm I (M := M)) {ρ : ℝ → ℝ} (cρ : Continuous ρ)
    {F : ℝ × M → Variation} (hF : TimePath.Smooth I F) (z : Domain g) :
    Continuous (observed g z (Extended.residual g h ρ F)) := by
  have cf := (KineticTests.path g hF).continuous
  have cd := (KineticTests.path g (TimePath.smooth_dt hF)).continuous
  rw [funext (observed_residual g h cρ hF z)]
  exact (continuous_const.inner (𝕜 := ℝ) cd).add (((continuous_const.inner (𝕜 := ℝ) cf).add
    ((continuous_test g z).comp cf)).add (continuous_observed g z (continuous_fixedSource g h cρ)))

/-- Errors vanishing in tested spatial L² leave a magnetic force with the original
component bound and a zero spinor row at every spacetime point of a smooth limit. -/
theorem forced_rows_limit (h : OneForm I (M := M)) {ρ : ℝ → ℝ} (cρ : Continuous ρ)
    {F : ℕ → ℝ × M → Variation} {W : ℝ × M → Variation}
    (hF : ∀ n, TimePath.Smooth I (F n)) (hW : TimePath.Smooth I W)
    (hc : Tendsto (fun n => KineticTests.path g (hF n)) atTop (𝓝 (KineticTests.path g hW)))
    {δ : ℝ} {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (bound : ∀ z : Domain g, (∀ x, (field g z x).2.2 = 0) → ∀ s t : ℝ, s ≤ t →
      ∀ᶠ n in atTop, ∀ u ∈ Icc s t, |observed g z (Extended.residual g h ρ (F n)) u| ≤
        δ * magneticMass g z + ε n * ‖smoothAsLp g z‖) :
    (∀ t x j, |(Extended.residual g h ρ W (t,x)).1 j| ≤ δ) ∧
      ∀ t x, (Extended.residual g h ρ W (t,x)).2.1 = 0 := by
  have single (z : Domain g) (sz : ∀ x, (field g z x).2.2 = 0) (u : ℝ) :
      |observed g z (Extended.residual g h ρ W) u| ≤ δ * magneticMass g z := by
    apply abs_le_of_interval_tests (continuous_residual_test g h cρ hW z) _ u
    intro s t hst
    have lim := (residual_limit g h cρ hF hW hc z s t).abs
    let B := δ * magneticMass g z
    let C := ‖smoothAsLp g z‖
    have lB : Tendsto (fun n => (t-s)*(B+ε n*C)) atTop (𝓝 ((t-s)*B)) := by
      simpa only [zero_mul,add_zero] using (((he.mul_const C).const_add B).const_mul (t-s))
    apply le_of_tendsto_of_tendsto lim lB
    filter_upwards [bound z sz s t hst] with n hn
    have cap := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := observed g z (Extended.residual g h ρ (F n))) (a := s) (b := t)
      (C := B+ε n*C) (fun u hu => by
        rw [uIoc_of_le hst] at hu
        exact hn u ⟨hu.1.le,hu.2⟩)
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst),mul_comm (B+ε n*C)] using cap
  have rows (t : ℝ) := rows_of_tests g (smooth_residual_slice g h ρ hW t) (fun z sz => single z sz t)
  exact ⟨fun t => (rows t).1,fun t => (rows t).2⟩

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.QuadraticTests
