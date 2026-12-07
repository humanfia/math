-- Adapted from this LOT tree, o058/x0146 at 7a9d6c6, CylinderField.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.GaugeField
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Smooth cylinder fields in the physical measurement space -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderField

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open MeasureTheory Set Filter UniformSpace
open scoped Manifold ContDiff Topology Interval

variable {Z V : Type*} [TopologicalSpace Z] [CompactSpace Z] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [CompleteSpace V]

/-- Joint continuity of a field and its pointwise time derivative makes
the field differentiable in the uniform spatial norm. -/
theorem hasDerivAt_curry (U F : C(ℝ × Z,V))
    (der : ∀ t x, HasDerivAt (fun s => U (s,x)) (F (t,x)) t) (t : ℝ) :
    HasDerivAt (fun s => U.curry s) (F.curry t) t := by
  let f : ℝ → C(Z,V) := F.curry
  have cf : Continuous f := F.curry.continuous
  have represent (s : ℝ) : U.curry s = U.curry 0 + ∫ a in (0:ℝ)..s, f a := by
    ext x
    have he := (ContinuousMap.evalCLM ℝ x : C(Z,V) →L[ℝ] V).intervalIntegral_comp_comm
      (cf.intervalIntegrable (μ := volume) 0 s)
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun a (_ : a ∈ [[(0:ℝ),s]]) => der a x)
      ((F.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (μ := volume) 0 s)
    change (∫ a in (0:ℝ)..s, F (a,x)) = (∫ a in (0:ℝ)..s, f a) x at he
    change U (s,x) = U (0,x)+(∫ a in (0:ℝ)..s, f a) x
    rw [← he,hi]
    abel
  rw [show (fun s => U.curry s) = (fun s => U.curry 0 + ∫ a in (0:ℝ)..s, f a) from funext represent]
  exact ((intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable ..)
    (cf.stronglyMeasurable.stronglyMeasurableAtFilter) cf.continuousAt).const_add _)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- Jointly continuous smooth-core fields give continuous paths in the physical L² space. -/
theorem continuous_field (u : ℝ → Domain g)
    (hc : Continuous (fun z : ℝ × M => field g (u z.1) z.2)) :
    Continuous (fun s => physicalEquiv g (u s : L2 g)) := by
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let U : C(ℝ × M,Fiber) := ⟨_,fiberEquiv.continuous.comp hc⟩
  have eqn (s : ℝ) : physicalEquiv g (u s : L2 g) = ContinuousMap.toLp 2 g.vol ℝ (U.curry s) :=
    physicalEquiv_coe g (u s)
  simp_rw [eqn]
  exact (ContinuousMap.toLp 2 g.vol ℝ).continuous.comp U.curry.continuous

/-- The pointwise velocity of a smooth-core field is its strong L² derivative. -/
theorem strong_field (u f : ℝ → Domain g)
    (cu : Continuous (fun z : ℝ × M => field g (u z.1) z.2))
    (cf : Continuous (fun z : ℝ × M => field g (f z.1) z.2))
    (der : ∀ t x, HasDerivAt (fun s => field g (u s) x) (field g (f t) x) t) (t : ℝ) :
    HasDerivAt (fun s => physicalEquiv g (u s : L2 g)) (physicalEquiv g (f t : L2 g)) t := by
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let U : C(ℝ × M,Fiber) := ⟨_,fiberEquiv.continuous.comp cu⟩
  let F : C(ℝ × M,Fiber) := ⟨_,fiberEquiv.continuous.comp cf⟩
  have du := hasDerivAt_curry U F (fun s x =>
    fiberEquiv.hasFDerivAt.comp_hasDerivAt s (der s x)) t
  have ld := (ContinuousMap.toLp 2 g.vol ℝ).hasFDerivAt.comp_hasDerivAt t du
  have eqn (s : ℝ) : physicalEquiv g (u s : L2 g) = ContinuousMap.toLp 2 g.vol ℝ (U.curry s) := physicalEquiv_coe g _
  have eqf : physicalEquiv g (f t : L2 g) = ContinuousMap.toLp 2 g.vol ℝ (F.curry t) := physicalEquiv_coe g _
  simp_rw [eqn,eqf]
  exact ld

/-- Physical continuity of the field and of its Hessian implies continuity
of the associated graph path. -/
theorem continuous_testGraph (A : Domain g →ₗ[ℝ] Domain g) (u : ℝ → Domain g)
    (hc : Continuous (fun z : ℝ × M => field g (u z.1) z.2))
    (ha : Continuous (fun z : ℝ × M => field g (A (u z.1)) z.2)) :
    Continuous (fun s => GraphHilbert.testGraph A (u s)) := by
  let J (s : ℝ) := physicalEquiv g (u s : L2 g)
  let T (s : ℝ) := physicalEquiv g (A (u s) : L2 g)
  have hJ := continuous_field g u hc
  have hT := continuous_field g (fun s => A (u s)) ha
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have squeeze (s : ℝ) : ‖GraphHilbert.testGraph A (u s)-GraphHilbert.testGraph A (u t)‖ ≤
      ‖J s-J t‖+‖T s-T t‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [GraphHilbert.completed_norm_sq,map_sub,map_sub]
    simp only [GraphHilbert.inclusion_testGraph,GraphHilbert.action_testGraph]
    dsimp [J,T]
    rw [← (physicalEquiv g).map_sub,← (physicalEquiv g).map_sub]
    simp only [LinearIsometryEquiv.norm_map]
    nlinarith only [mul_nonneg (norm_nonneg ((u s : L2 g)-u t)) (norm_nonneg ((A (u s) : L2 g)-A (u t)))]
  apply squeeze_zero (fun _ => norm_nonneg _) squeeze
  simpa only [zero_add] using (tendsto_iff_norm_sub_tendsto_zero.mp (hJ.continuousAt (x := t))).add
    (tendsto_iff_norm_sub_tendsto_zero.mp (hT.continuousAt (x := t)))

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderField
