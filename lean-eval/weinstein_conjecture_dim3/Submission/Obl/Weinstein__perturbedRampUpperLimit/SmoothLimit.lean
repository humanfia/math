import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ReferenceLimit
import Submission.Obl.Weinstein__perturbedRampUpperLimit.Conclusion

/-! # The genuine gain represented by a physical graph limit -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FloerContinuationData Submission.Lib.FramedFloerTransport
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open VariationHilbert SpectralBands HessianGradient ReferenceFlow MeasureTheory Filter Set
open scoped Manifold ContDiff Interval Topology NNReal ENNReal
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "h₀" => (contMDiff_const (c := (0 : Spinor)) : ContMDiff I 𝓘(ℝ,Spinor) ∞ (Configuration.spinor (Picard.referenceConfig a)))
local notation "A" => operator g (u := Picard.referenceConfig a) h₀ 0 0
local notation "J" => graphValue g h₀ 0 0
local notation "T" => graphAction g h₀ 0 0
local notation "Q" => graphBilinear g h₀ 0 0 quadraticFiber

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have e : (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ := by norm_num
  simpa only [ENNReal.coe_add, ENNReal.coe_inv (show (4:ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_inv (show (2:ℝ≥0) ≠ 0 by norm_num), ENNReal.coe_ofNat] using
    congrArg (fun k : ℝ≥0 => (k:ℝ≥0∞)) e

/-- Pass the uniform convergence of measured sections through the physical
isometry and represent the strong graph limit by a smooth exact ramp. -/
theorem smooth_limit_gain {p q : ℝ} {ρ : ℝ → ℝ} (hρ : UnitRamp p q ρ)
    {F : ℕ → ℝ × M → Variation} (hF : ∀ n, TimePath.Smooth I (F n))
    (w : C(ℝ,GraphHilbert.Space A)) (S : ℝ≥0)
    (cap : ∀ t, ∀ᵐ y ∂g.vol, ‖(fiberEquiv.symm ((J (w t)) y)).2.1‖ ≤ S)
    (flow : ∀ t, HasDerivAt (fun s => J (w s))
      (-(T (w t)+(Q (w t) (w t)+SpatialTimePowers.rampSource g h ρ hρ.1.continuous t))) t)
    (lim : TendstoUniformlyOn (fun n t => smoothAsLp g (TimePath.sectionAt g (hF n) t))
      (fun t => J (w t)) atTop (Icc (0:ℝ) 1)) :
    ∃ (W : ℝ × M → Variation) (hW : TimePath.Smooth I W),
      TendstoUniformlyOn (fun n => Extended.path g (hF n)) (Extended.path g hW) atTop (Icc (0:ℝ) 1) ∧
      Extended.gain g ρ W ∈ rampGains g h p q := by
  obtain ⟨d,hd,hW,mem⟩ := SpatialTimePowers.reference_limit g h hρ w w.continuous S cap flow
  refine ⟨fun z => field g (d z.1) z.2,hW,?_,mem⟩
  have e (t : ℝ) : physicalEquiv g (Extended.path g hW t) = J (w t) := by
    change physicalEquiv g (d t : L2 g) = _
    rw [← hd t]
    exact (graphValue_test g (u := Picard.referenceConfig a) h₀ 0 0 (d t)).symm
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim ε hε] with n hn t ht
  rw [← (physicalEquiv g).dist_map,e,Extended.path,physicalEquiv_coe]
  exact hn t ht

end Submission.Obl.Weinstein__perturbedRampUpperLimit
