import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace.ChartComparison
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.LocalizedEvolution

/-! # Spectral comparison of the physical and trial inserted heat traces -/

noncomputable section
namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.FramedHeatColumns
open Submission.Lib.FramedWeitzenbock Submission.Lib.FramedHessianL2 Submission.Lib.FramedHeatTrace
open Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry
open Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution
open HeatScale MeasureTheory Real Set Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

private theorem scale_inside_residual {r τ : ℝ} (hr : 1 ≤ r) (hτ : τ ≤ time r) : r * τ ≤ 1 := by
  have hrp := zero_lt_one.trans_le hr
  have hw := width_pos hrp
  have hpow : r ≤ (width r)^2 := by
    rw [width_sq hrp.le]
    exact (rpow_one r).symm.le.trans (rpow_le_rpow_of_exponent_le hr (by norm_num))
  refine (mul_le_mul_of_nonneg_left hτ hrp.le).trans ?_
  rw [time,← div_eq_mul_inv,div_le_one (by positivity)]
  linarith only [hpow,sq_nonneg (width r)]

/-- The frame-dependent Gaussian residual and the unsigned Gaussian mass control
the signed spectral trace at half time, uniformly over the physical eigenbasis. -/
theorem magnetic_trace_comparison (L : Localization g.frame c) (U A K : ℝ)
    (hU : 0 ≤ U) (hA : 0 ≤ A) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ) (P : OneForm I (M := M)) (F : TwoForm I (M := M))
      (s : ℝ) (m : Modes g r ⟨P,F,0⟩ s), 1 ≤ r → s ∈ Icc (0:ℝ) 1 →
      PrimitiveBound I c P (U*r) →
      ResidualBound L ⟨fun x => s • P x,P.contMDiff.const_smul_section⟩
        ⟨fun x => s • F x,F.contMDiff.const_smul_section⟩ r K →
      (Summable (fun n => exp (-((m.ev n / r^(3/5:ℝ))^2)/4)) ∧
        (∑' n, exp (-((m.ev n / r^(3/5:ℝ))^2)/4)) ≤ A*r^(9/5:ℝ)) →
      |m.insertedTrace P (r^(3/5:ℝ)) - trialTrace g L
        ⟨fun x => s • P x,P.contMDiff.const_smul_section⟩
        ⟨fun x => s • F x,F.contMDiff.const_smul_section⟩ P (r^(3/5:ℝ))| ≤ C*r^(19/10:ℝ) := by
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__hessianSpectralWindows.framed_volume_finite g
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨V,hV,hop⟩ := spinMultiplication_norm g
  obtain ⟨S,hS,D,hD,hgauss⟩ := physical_residual_bound c g.frame
  obtain ⟨B,hB,hduh⟩ := PhysicalTrial.compare g spinBasis (V*U) A (D*K) S
    (mul_nonneg hV hU) hA (mul_nonneg hD hK) hS
  refine ⟨(√π)⁻¹ * (c.size * B),by positivity,?_⟩
  intro r P F s m hr _ hP hres hmass
  have hrp := zero_lt_one.trans_le hr
  have ht := time_pos hrp
  let l := chartCutoffsOfLocalization L
  let Q : OneForm I (M := M) := ⟨fun x => s • P x,P.contMDiff.const_smul_section⟩
  let G : TwoForm I (M := M) := ⟨fun x => s • F x,F.contMDiff.const_smul_section⟩
  have hct := hmass.1.countable_support
  rw [show Function.support (fun n => exp (-((m.ev n / r^(3/5:ℝ))^2)/4)) = univ from
    eq_univ_of_forall fun _ => (exp_pos _).ne', countable_univ_iff] at hct
  letI : Countable m.carrier := hct
  let T i := l.trialMatrix i Q G (time r)
  have hT i x y : T i (x,y) = kernel L Q G i (1/(2*(width r)^2)) x y := by
    rw [show 1/(2*(width r)^2) = time r from one_div _]
    exact l.trialMatrix_apply i Q G ht x y
  apply (trialTrace_of_chart_differences g m L Q G P (width_pos hrp) T hT (D := B*r^(19/10:ℝ)) ?_).trans_eq
  · ring
  intro i
  let Z n := weightedSpin g (l.χ i) (spinMode g m n)
  let A₀ := spinMultiplication g P
  let K₀ t := rowKernelMap M (l.trialMatrix i Q G t)
  let K₁ t := rowKernelMap M (l.timeMatrix i Q G t)
  let H₀ t := rowKernelMap M (l.residualMatrix i Q G t)
  let R t (j : Fin c.size) := if j=i then H₀ t else 0
  have hsum t : ∑ j, R t j = H₀ t := by simp [R]
  have hbnd : ‖A₀‖ ≤ V*U*r := (hop P _ (mul_nonneg hU hrp.le) hP).trans_eq (mul_assoc ..).symm
  have hevol τ (hτ : τ ∈ Ioc 0 (time r)) : HasDerivAt K₀ (K₁ τ) τ ∧
      HeatColumns.Residual g r ⟨P,F,0⟩ s (K₀ τ) (K₁ τ) (∑ j,R τ j) ∧
      ChartKernels.LocalBound c (S*sqrt τ) (D*K*HeatDuhamel.envelope r τ) (R τ) := by
    rw [hsum]
    exact ⟨localized_kernel_hasDerivAt l i Q G hτ.1,
      localized_kernel_residual g l i r s P F G hτ.1,
      hgauss L Q G hrp hK hres i hτ.1 (scale_inside_residual hr hτ.2)⟩
  have hcont : ContinuousOn (fun τ => ∑ j,R τ j) (Ioc 0 (time r)) := by
    simp_rw [hsum]
    exact (rowKernelMap M).continuous.comp_continuousOn ((l.residualMatrix_continuous i Q G).mono Ioc_subset_Ioi_self)
  have hinit n : Tendsto (fun τ => PhysicalTrial.row g m (K₀ τ) n) (𝓝[>] 0) (𝓝 (Z n)) :=
    localized_kernel_initial g l i Q G m n
  have hZ n : ‖Z n‖ ≤ 1 := (weightedSpin_norm g (l.χ i)
    (fun x => (abs_of_nonneg (l.weights_range i x).1).trans_le (l.weights_range i x).2) _).trans
    (spinMode_norm g m n)
  exact (hduh r hr ⟨P,F,0⟩ s m contMDiff_const A₀ K₀ K₁ R Z hbnd hmass.1 hmass.2 hevol hcont hinit hZ).2

end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace
