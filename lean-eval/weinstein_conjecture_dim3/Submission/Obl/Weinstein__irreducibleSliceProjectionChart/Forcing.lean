import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.MonopoleResidual
import Submission.Lib.MonopoleProjection

/-! # The parameter forcing on the physical Hessian graph -/

noncomputable section
namespace Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert

open Function Set Filter MeasureTheory UniformSpace
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleCurve Submission.Lib.MonopoleProjection Submission.Lib.HilbertGraphRange
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (F : CurlFamily g)

local instance : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g

/-- The curl in the measured first component. -/
def measuredForce : Parameters →L[ℝ] SectionL2 g :=
  let b := fiberEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Fin 3 → ℝ) (Spinor × ℝ))
  (ContinuousMap.toLp 2 g.vol ℝ).comp ((b.compLeftContinuous ℝ M).comp F.force)

omit [T2Space M] in
theorem measuredForce_ae (p : Parameters) :
    (fun x => measuredForce g F p x) =ᵐ[g.vol] fun x => fiberEquiv (F.force p x,0,0) :=
  ContinuousMap.coeFn_toLp g.vol _ (𝕜 := ℝ)

omit [T2Space M] in
theorem measuredForce_form (p : Parameters) :
    measuredForce g F p = measuredDirection g (F.form p) := by
  apply Lp.ext
  filter_upwards [measuredForce_ae g F p,smoothAsLp_ae g (curvatureDirection g (F.form p))] with x hx h'
  exact hx.trans ((congrArg (fun b => fiberEquiv (b,0,0)) (F.force_eq p x)).trans h'.symm)

theorem measuredForce_pair (p : Parameters) (v : Domain g) :
    inner ℝ (measuredForce g F p) (physicalEquiv g (v : L2 g)) =
      ∫ x, ∑ j, (field g v x).1 j * F.force p x j ∂g.vol := by
  rw [measuredForce_form,curvatureDirection_pair]
  simp only [F.force_eq]

variable [I.Boundaryless]

set_option maxHeartbeats 800000 in
/-- A finite-dimensional correction in the parameter Hilbert space suffices
to make the full family surjective on the closed physical graph at the center. -/
theorem force_stabilizes {p : Parameters} {r : ℝ} {u : Configuration I M}
    (hu : Solves g (F.form p) r u)
    (detect : ∀ v : M → Variation, Eigen g r u 1 0 v →
      (∀ t : Parameters, (∫ x, ∑ j, (v x).1 j * F.force t x j ∂g.vol) = 0) → v = 0) :
    let T := graphAction g hu.1 r 1
    ∃ A : T.rangeᗮ →L[ℝ] Parameters,
      Surjective ((parameterOperator g hu.1 r).coprod ((measuredForce g F).comp A)) := by
  let T := graphAction g hu.1 r 1
  have hF := (hessian_fredholm g hu.1 r 1).1
  let : CompleteSpace T.range := hF.isClosed_range.completeSpace_coe
  let : FiniteDimensional ℝ (SectionL2 g ⧸ T.range) := hF.finite_coker
  let : FiniteDimensional ℝ T.rangeᗮ := Module.Finite.equiv T.range.quotientEquivOrthogonal.toLinearEquiv
  have hann : ∀ w ∈ T.rangeᗮ, (∀ b, inner ℝ (measuredForce g F b) w = 0) → w = 0 := by
    intro w hw hb
    obtain ⟨v,hv,hv₀⟩ := smooth_cokernel g hu.1 r 1 hw
    have he := (mem_eigenspace_iff g hu.1 r 1 0 v).mp
      (Module.End.mem_eigenspace_iff.mpr (by simpa only [zero_smul] using hv₀))
    have hz := detect (field g v) he (fun t => by rw [← measuredForce_pair g F t v,hv]; exact hb t)
    have v₀ : v = 0 := (field_injective g) (hz.trans (field g).map_zero.symm)
    rw [← hv,v₀,Completion.coe_zero,map_zero]
  obtain ⟨A,S,hsolve⟩ := finite_perturbation_solver T hF.isClosed_range (measuredForce g F).toLinearMap hann
  refine ⟨A.toContinuousLinearMap,fun y => ⟨((S y,0),T.rangeᗮ.orthogonalProjectionOnto y),?_⟩⟩
  change T (S y) + couplingColumn g 0 + measuredForce g F (A _) = y
  rw [map_zero,add_zero]
  exact hsolve y

end Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
