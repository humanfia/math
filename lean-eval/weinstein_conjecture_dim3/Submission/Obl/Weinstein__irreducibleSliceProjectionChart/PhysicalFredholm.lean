-- Adapted from this LOT tree, o008/x0017 at 7dbf46d, PhysicalFredholm.lean.
import Submission.Lib.HilbertGraphRange
import Submission.Obl.Weinstein__hessianSpectralWindows.WeakChart
import Submission.Obl.Weinstein__hessianSpectralWindows.PhysicalSections
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.InfinitesimalGauge
import Submission.Obl.Weinstein__hessianSpectralWindows.HessianCoercivity

/-! # Fredholm stabilization of irreducible critical points by smooth one-forms -/

noncomputable section

namespace Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.HilbertGraphRange
open Set MeasureTheory UniformSpace SpectralBands
open scoped GraphHilbert
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r t : ℝ)

/-- Evaluation and the differential Hessian on the closed graph, with physical L² codomain. -/
def graphValue : GraphHilbert.Space (operator g hu r t) →L[ℝ] SectionL2 g :=
  (physicalEquiv g).toContinuousLinearEquiv.toContinuousLinearMap.comp (GraphHilbert.inclusion _)

def graphAction : GraphHilbert.Space (operator g hu r t) →L[ℝ] SectionL2 g :=
  (physicalEquiv g).toContinuousLinearEquiv.toContinuousLinearMap.comp (GraphHilbert.action _)

theorem graphValue_test (v : Domain g) :
    graphValue g hu r t (GraphHilbert.testGraph _ v) = physicalEquiv g (v : L2 g) :=
  congrArg (physicalEquiv g) (GraphHilbert.inclusion_testGraph _ v)

theorem graphAction_test (v : Domain g) :
    graphAction g hu r t (GraphHilbert.testGraph _ v) = physicalEquiv g (operator g hu r t v : L2 g) :=
  congrArg (physicalEquiv g) (GraphHilbert.action_testGraph _ v)

theorem physical_graph_inner (v w : GraphHilbert.Space (operator g hu r t)) :
    inner ℝ v w = inner ℝ (graphValue g hu r t v) (graphValue g hu r t w) +
      inner ℝ (graphAction g hu r t v) (graphAction g hu r t w) := by
  change _ = inner ℝ (physicalEquiv g _) (physicalEquiv g _) + inner ℝ (physicalEquiv g _) (physicalEquiv g _)
  rw [(physicalEquiv g).inner_map_map,(physicalEquiv g).inner_map_map]
  exact GraphHilbert.completed_inner _ v w

theorem physical_graph_green (v w : GraphHilbert.Space (operator g hu r t)) :
    inner ℝ (graphAction g hu r t v) (graphValue g hu r t w) =
      inner ℝ (graphValue g hu r t v) (graphAction g hu r t w) := by
  change inner ℝ (physicalEquiv g _) (physicalEquiv g _) = inner ℝ (physicalEquiv g _) (physicalEquiv g _)
  rw [(physicalEquiv g).inner_map_map,(physicalEquiv g).inner_map_map]
  exact GraphHilbert.green _ (operator_symmetric g hu r t) v w

variable [I.Boundaryless]

theorem physical_graph_compact : IsCompactOperator (graphValue g hu r t) :=
  (hessian_graph_inclusion_compact g hu r t).clm_comp (physicalEquiv g).toContinuousLinearEquiv.toContinuousLinearMap

/-- Finite kernel and closed range of the physical closed Hessian for any
smooth coefficients, independently of weak regularity. -/
theorem hessian_closed_range :
    FiniteDimensional ℝ (graphAction g hu r t).ker ∧ IsClosed ((graphAction g hu r t).range : Set (SectionL2 g)) :=
  compact_graph_closed_range _ _ (physical_graph_compact g hu r t) (physical_graph_inner g hu r t)

omit [I.Boundaryless] in
/-- Every measured cokernel vector is represented by a smooth pointwise
kernel vector of the physical Hessian. -/
theorem smooth_cokernel {w : SectionL2 g}
    (hw : w ∈ (graphAction g hu r t).rangeᗮ) :
    ∃ v : Domain g, physicalEquiv g (v : L2 g) = w ∧ operator g hu r t v = 0 := by
  let A := operator g hu r t
  let F := physicalEquiv g
  have test (v : Domain g) : inner ℝ w (F (A v : L2 g)) = 0 := by
    rw [real_inner_comm]
    apply (Submodule.mem_orthogonal _ _).mp hw
    exact ⟨GraphHilbert.testGraph A v,graphAction_test g hu r t v⟩
  have weak : GraphHilbert.WeakFirst A 0 (F.symm w) := by
    intro v
    rw [zero_mul,← F.inner_map_map (F.symm w) (A v : L2 g),F.apply_symm_apply]
    exact test v
  have hweak := (weakFirst_iff g hu r t 0 (F.symm w)).mp weak
  change WeakEigen g r u t 0 (F (F.symm w)) at hweak
  rw [F.apply_symm_apply] at hweak
  obtain ⟨z,hz,hrep⟩ :=
    Submission.Obl.Weinstein__hessianSpectralWindows.weakEigen_smooth_rep g r u t 0 hu hweak
  let v := ofSmooth g hz
  have eqn : F (v : L2 g) = w :=
    (physicalEquiv_coe g v).trans (Lp.ext ((smoothAsLp_ae g v).trans hrep.symm))
  refine ⟨v,eqn,ext_inner_right ℝ (fun y => ?_)⟩
  rw [inner_zero_left,(operator_symmetric g hu r t) v y]
  have hi := test y
  rwa [← eqn,F.inner_map_map,Completion.inner_coe] at hi

/-- The measured graph Hessian is Fredholm of index zero. The graph inclusion
identifies its kernel with the physical cokernel. -/
theorem hessian_fredholm :
    (graphAction g hu r t).IsFredholm ∧ (graphAction g hu r t).toLinearMap.index = 0 := by
  apply symmetric_graph_fredholm (graphValue g hu r t) _ (physical_graph_compact g hu r t)
    (physical_graph_inner g hu r t)
    ((physicalEquiv g).injective.comp (GraphHilbert.inclusion_injective _ (operator_symmetric g hu r t)))
    ((physicalEquiv g).surjective.denseRange.comp (GraphHilbert.dense_inclusion _) (physicalEquiv g).continuous)
    (physical_graph_green g hu r t)
  intro w hw
  obtain ⟨v,hv,_⟩ := smooth_cokernel g hu r t hw
  exact ⟨GraphHilbert.testGraph _ v,(graphValue_test g hu r t v).trans hv⟩

local instance : ∀ x : M, ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) := fun _ =>
  inferInstanceAs (ContinuousAdd (E →L[ℝ] ℝ))
local instance : ∀ x : M, AddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := fun _ =>
  inferInstanceAs (AddCommGroup (E →L[ℝ] E →L[ℝ] ℝ))

omit [I.Boundaryless] [MeasurableSpace M] [FiniteDimensional ℝ E] [CompactSpace M] [BorelSpace M] [T2Space M] in
private theorem exterior_add {P Q : OneForm I (M := M)} {F G : TwoForm I (M := M)}
    (hP : IsExteriorDerivative I P F) (hQ : IsExteriorDerivative I Q G) :
    IsExteriorDerivative I (P + Q) (F + G) := by
  intro X Y x
  have hd (V : SmoothVectorField I (M := M)) (v : TangentSpace I x) :
      mvfderiv I (fun y => (P + Q) y (V y)) x v =
        mvfderiv I (fun y => P y (V y)) x v + mvfderiv I (fun y => Q y (V y)) x v :=
    DFunLike.congr_fun (((Submission.Lib.ReebFlow.contMDiff_oneForm_apply P V).mdifferentiable (by simp) x).hasMFDerivAt.add
      ((Submission.Lib.ReebFlow.contMDiff_oneForm_apply Q V).mdifferentiable (by simp) x).hasMFDerivAt).mfderiv v
  change F x (X x) (Y x) + G x (X x) (Y x) =
    mvfderiv I (fun y => (P + Q) y (Y y)) x (X x) -
    mvfderiv I (fun y => (P + Q) y (X y)) x (Y x) - (P + Q) x _
  have dP : F x (X x) (Y x) = mvfderiv I (fun y => P y (Y y)) x (X x) -
    mvfderiv I (fun y => P y (X y)) x (Y x) - P x (VectorField.mlieBracket I (⇑X) (⇑Y) x) := hP X Y x
  have dQ : G x (X x) (Y x) = mvfderiv I (fun y => Q y (Y y)) x (X x) -
    mvfderiv I (fun y => Q y (X y)) x (Y x) - Q x (VectorField.mlieBracket I (⇑X) (⇑Y) x) := hQ X Y x
  rw [hd, hd, dP, dQ]
  change _ = _ - _ - (P x _ + Q x _)
  ring

/-- The exact-curvature perturbation as a smooth variation, in the connection
part of the monopole equation. -/
def curvatureDirection : OneForm I (M := M) →ₗ[ℝ] Domain g where
  toFun k := ofSmooth g (v := fun x => (g.frame.curl (g.frame.components k) x,0,0))
    ((contMDiff_pi_module_iff.mpr (ChartAxes.smooth_curl g.frame k)).prodMk_space (contMDiff_const.prodMk_space contMDiff_const))
  map_add' k l := by
    have he := exterior_add (frameExterior_derivative g.frame k)
      (frameExterior_derivative g.frame l)
    apply field_injective g
    funext x
    apply Prod.ext
    · funext j
      change g.frame.curl (g.frame.components (k+l)) x j = g.frame.curl (g.frame.components k) x j + g.frame.curl (g.frame.components l) x j
      rw [← frame_magnetic_curl _ he,← frame_magnetic_curl _ (frameExterior_derivative _ k),← frame_magnetic_curl _ (frameExterior_derivative _ l)]
      change g.frame.magnetic (frameExterior g.frame k) x j + g.frame.magnetic (frameExterior g.frame l) x j = _
      rfl
    · change (0 : Spinor × ℝ) = 0 + 0
      rw [add_zero]
  map_smul' b k := by
    apply field_injective g
    funext x
    apply Prod.ext
    · funext j
      change g.frame.curl (g.frame.components (b•k)) x j = b*g.frame.curl (g.frame.components k) x j
      rw [← frame_magnetic_curl _ (HessianGradient.exterior_smul (frameExterior_derivative g.frame k) b),
        ← frame_magnetic_curl _ (frameExterior_derivative _ k)]
      rfl
    · change (0 : Spinor × ℝ) = b • 0
      rw [smul_zero]

/-- The measured perturbation is the differential of the magnetic forcing with
respect to the smooth one-form parameter. -/
def measuredDirection : OneForm I (M := M) →ₗ[ℝ] SectionL2 g := (smoothAsLp g).comp (curvatureDirection g)

omit [I.Boundaryless] in
theorem curvatureDirection_pair (k : OneForm I (M := M)) (v : Domain g) :
    inner ℝ (measuredDirection g k) (physicalEquiv g (v : L2 g)) =
      ∫ x, ∑ j, (field g v x).1 j * g.frame.curl (g.frame.components k) x j ∂g.vol := by
  change inner ℝ (smoothAsLp g (curvatureDirection g k)) _ = _
  rw [← physicalEquiv_coe,(physicalEquiv g).inner_map_map,Completion.inner_coe,inner_eq]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change fiberPair (g.frame.curl (g.frame.components k) x,0,0) (field g v x) = _
  rw [fiberPair_apply,variationPair]
  simp [realPair,mul_comm]

end Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
