-- Adapted from this LOT tree, o058/x0146 at d54f471, SymmetricRamp.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.RawRampCompact

/-! # Strong compactness from estimates on symmetric compact time slabs -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.RawRampCompact

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.SpinorFrame Submission.Lib.FramedWeitzenbock Submission.Lib.FramedRampEstimate Submission.Lib.FloerContinuationData
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open MeasureTheory Filter Set UniformSpace Picard SpectralBands HessianGradient CylinderCore
open scoped Manifold ContDiff Topology NNReal GraphHilbert VariationHilbert

/-- Squared physical L² density in the same row norms as the approximate ramp. -/
theorem norm_sq_rows (v : Variation) : ‖fiberEquiv v‖^2 =
    (∑ j, (v.1 j)^2) + realPair v.2.1 v.2.1 + v.2.2^2 := by
  rw [physical_norm_sq,fiberPair_self,← spinPair_value,spinPair_self]

private theorem enclosing (l r : ℝ) (hlr : l ≤ r) :
    ∃ R : ℕ, 0 < R ∧ ∀ f : ℝ → ℝ, Continuous f → (∀ t, 0 ≤ f t) →
      (∫ t in l..r, f t) ≤ ∫ t in -(R:ℝ)..R, f t := by
  obtain ⟨R,hR⟩ := exists_nat_gt (|l|+|r|+1)
  have hl : -(R:ℝ) ≤ l := by linarith [neg_abs_le l,abs_nonneg r]
  have hr : r ≤ (R:ℝ) := by linarith [le_abs_self r,abs_nonneg l]
  have pos : 0 < (R:ℝ) := by linarith [abs_nonneg l,abs_nonneg r]
  exact ⟨R,by exact_mod_cast pos,fun f cf hf =>
    intervalIntegral.integral_mono_interval hl hlr hr (Eventually.of_forall hf) (cf.intervalIntegrable ..)⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local instance : IsFiniteMeasure g.vol := framed_volume_finite g
private abbrev refCert : ContMDiff I 𝓘(ℝ,Spinor) ∞ (referenceConfig a).spinor := contMDiff_const
local notation "J" => graphValue g (refCert (a := a)) 0 0
local notation "T" => graphAction g (refCert (a := a)) 0 0
local notation "Q" => graphBilinear g (refCert (a := a)) 0 0 quadraticFiber

/-- A local mass bound and convergence of the squared defects on each symmetric
slab suffice. Both conclusions persist for every fixed compact time interval. -/
theorem compact_symmetric (p : Domain g) {ρ : ℝ → ℝ} {p₀ p₁ : ℝ} (ramp : UnitRamp p₀ p₁ ρ)
    (u : ℕ → ℝ × M → Variation) (hu : ∀ n, PhysicalGain.Smooth (I := I) (u n)) (K : ℝ)
    (spin : ∀ n q, realPair (u n q).2.1 (u n q).2.1 ≤ K)
    (mass : ∀ R : ℕ, 0 < R → ∃ C, ∀ᶠ n in atTop,
      (∫ t in -(R:ℝ)..R, ∫ y, ‖fiberEquiv (u n (t,y))‖^2 ∂g.vol) ≤ C)
    (small : ∀ R : ℕ, 0 < R → Tendsto (fun n => ∫ t in -(R:ℝ)..R,
      ∫ y, ‖fiberEquiv (residual g p ρ (u n) t y)‖^2 ∂g.vol) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (w : C(ℝ,GraphHilbert.Space (referenceHessian g))),
      StrictMono φ ∧
      (∀ L : Set ℝ, IsCompact L → TendstoUniformlyOn
        (fun n t => measured g (hu (φ n)).continuous t) (fun t => J (w t)) atTop L) ∧
      (∀ t, J (w t) ∈ CappedSource.cap g.vol (Real.sqrt K).toNNReal) ∧
      ∀ t, HasDerivAt (fun s => J (w s))
        (-(T (w t)+(Q (w t) (w t)+(couplingColumn g (ρ t)-smoothAsLp g p)))) t := by
  apply compact g p ramp u hu K spin
  · intro l r hlr
    obtain ⟨R,hR,inc⟩ := enclosing l r hlr
    obtain ⟨C,hC⟩ := mass R hR
    have bound : ∀ᶠ n in atTop, (∫ t in l..r, ∫ y, ‖fiberEquiv (u n (t,y))‖^2 ∂g.vol) ≤ C := by
      filter_upwards [hC] with n hn
      apply (inc _ _ (fun t => integral_nonneg fun y => sq_nonneg _)).trans hn
      simp_rw [← norm_measured_sq g (hu n).continuous]
      exact (measured g (hu n).continuous).continuous.norm.pow 2
    obtain ⟨B,hB⟩ := (isBoundedUnder_of_eventually_le bound).bddAbove_range
    exact ⟨B,fun n => hB ⟨n,rfl⟩⟩
  · intro l r hlr
    obtain ⟨R,hR,inc⟩ := enclosing l r hlr
    apply squeeze_zero' (Eventually.of_forall fun n => intervalIntegral.integral_nonneg hlr
      fun t _ => integral_nonneg fun y => sq_nonneg _) _ (small R hR)
    apply Eventually.of_forall
    intro n
    apply inc _ _ (fun t => integral_nonneg fun y => sq_nonneg _)
    simp_rw [← residual_norm_sq g p ρ (hu n)]
    let x := graphPath g (hu n)
    let d := measured g (velocity_smooth (hu n)).continuous
    have E : Continuous (fun t => d t + (T (x t) + (Q (x t) (x t) +
        (couplingColumn g (ρ t)-smoothAsLp g p)))) :=
      d.continuous.add (((T).continuous.comp x.continuous).add
        ((((Q).continuous.comp x.continuous).clm_apply x.continuous).add
          (((couplingColumn g).continuous.comp ramp.1.continuous).sub continuous_const)))
    exact E.norm.pow 2

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.RawRampCompact
