-- Adapted from this LOT tree, o058/x0147 at 7a7615f, GlobalGraphRegularity.lean.
-- Adapted from this LOT tree, o028/x0139 at 28a70e1, GlobalGraphRegularity.lean.
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.MixedMultiplication
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.SobolevLift
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.PowerRegularity

/-! # Smooth representatives of stationary graph solutions -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryWindowActionConcentration.GlobalGraphRegularity

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open Submission.Obl.Weinstein__coulombMonopoleChartBounds
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Set MeasureTheory UniformSpace Filter Function
open scoped Manifold ContDiff Topology
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r t : ℝ)

local notation "A" => operator g hu r t
local notation "J" => graphValue g hu r t
local notation "T" => graphAction g hu r t
local notation "S" => ShiftedHessian.inverse g hu r t
local notation "X" => GraphHilbert.Space A

variable (B : Variation →L[ℝ] Variation →L[ℝ] Variation) (D : GraphHilbert.Space (operator g hu r t) →L[ℝ] GraphHilbert.Space (operator g hu r t) →L[ℝ] SectionL2 g)
  (test : ∀ v w : Domain g, smoothAsLp g (testProduct g B v w) =
    D (GraphHilbert.testGraph (operator g hu r t) v) (GraphHilbert.testGraph (operator g hu r t) w))
  (x : GraphHilbert.Space (operator g hu r t)) (f : Domain g) (eqn : graphAction g hu r t x + D x x = smoothAsLp g f)

include test eqn

/-- A graph solution is the shifted inverse of a source with one graph derivative. -/
theorem second_domain : ∃ z, S (J z) = x := by
  let k := ShiftedHessian.kernelTest g hu r t (J x)
  have hx : T x + ShiftedHessian.kernelProjection g hu r t (J x) = (S).symm x := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      congrArg (S).symm (ShiftedHessian.inverse_shift g hu r t x)
  have hsrc : (S).symm x + D x x = J (GraphHilbert.testGraph A (f+k)) := by
    rw [← hx,graphValue_test,physicalEquiv_coe,map_add,← eqn]
    change _ = _ + smoothAsLp g (ShiftedHessian.kernelTest g hu r t _)
    rw [ShiftedHessian.kernelTest_measured,add_right_comm]
  have hflip (v w : Domain g) :
      smoothAsLp g (testProduct g B.flip v w) = D.flip (GraphHilbert.testGraph A v) (GraphHilbert.testGraph A w) := by
    have h : testProduct g B.flip v w = testProduct g B w v := field_injective g rfl
    exact (congrArg (smoothAsLp g) h).trans (test w v)
  apply SobolevLift.quadratic_gain J _ S D (MixedMultiplication.mixed g hu r t B)
    (MixedMultiplication.mixed g hu r t B.flip) _ _ x _ hsrc
  · exact (physicalEquiv g).surjective.denseRange.comp (GraphHilbert.dense_inclusion A) (physicalEquiv g).continuous
  · exact MixedMultiplication.mixed_value g hu r t B D test
  · exact MixedMultiplication.mixed_value g hu r t B.flip D.flip hflip

/-- Approximation of a graph state by smooth fields with a common bound at order m. -/
def Approximable (m : ℕ) (x : X) : Prop :=
  ∃ v : ℕ → Domain g, Tendsto (fun n => GraphHilbert.testGraph A (v n)) atTop (𝓝 x) ∧
    UniformOrder g.frame g.vol m (fun n => field g (v n))

private theorem second_order : Approximable g hu r t 2 x := by
  obtain ⟨z,hz⟩ := second_domain g hu r t B D test x f eqn
  obtain ⟨s,hs,conv⟩ := mem_closure_iff_seq_limit.mp (GraphHilbert.dense_testGraph A z)
  choose y hy using hs
  have hconv : Tendsto (fun n => GraphHilbert.testGraph A (y n)) atTop (𝓝 z) := by
    simpa only [hy] using conv
  obtain ⟨C,hC⟩ := hconv.cauchySeq.isBounded_range.exists_norm_le
  refine ⟨fun n => ShiftedHessian.inverseCore g hu r t (y n),?_,
    ShiftedHessian.inverseCore_uniform g hu r t 1 y ((uniformOrder_one_iff g hu r t y).mpr
      ⟨(C:ℝ)^2,fun n => pow_le_pow_left₀ (norm_nonneg _) (hC _ (mem_range_self n)) 2⟩)⟩
  rw [← hz]
  simpa only [comp_def,ShiftedHessian.inverseCore_test,graphValue_test,physicalEquiv_coe] using
    (((S).continuous.tendsto _).comp (((J).continuous.tendsto z).comp hconv))

private theorem next_order {m : ℕ} (prior : Approximable g hu r t (m+2) x) :
    Approximable g hu r t (m+2+1) x := by
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  obtain ⟨v,hv,bound⟩ := prior
  let k := ShiftedHessian.kernelTest g hu r t (J x)
  let y (n : ℕ) := (f+k) - testProduct g B (v n) (v n)
  have hb := uniformOrder_bilinear g.frame g.vol B (productEmbeddings g) (productEmbeddings g) m
    (fun n => field_smooth g (v n)) (fun n => field_smooth g (v n)) bound bound
  have hy : UniformOrder g.frame g.vol (m+2) (fun n => field g (y n)) :=
    ShiftedHessian.uniform_test_sub g (m+2) (fun _ => f+k) _ (uniformOrder_fixed _ _ _ _) hb
  refine ⟨fun n => ShiftedHessian.inverseCore g hu r t (y n),?_,ShiftedHessian.inverseCore_uniform g hu r t _ y hy⟩
  have product_lim := ((D.continuous.clm_apply continuous_id).tendsto x).comp hv
  have y_lim : Tendsto (fun n => smoothAsLp g (y n)) atTop (𝓝 (smoothAsLp g (f+k) - D x x)) := by
    simpa only [y,map_sub,test,comp_def,id_eq] using
      (tendsto_const_nhds (x := smoothAsLp g (f+k))).sub product_lim
  have lhs : smoothAsLp g (f+k) - D x x = T x + ShiftedHessian.kernelProjection g hu r t (J x) := by
    change smoothAsLp g (f+ShiftedHessian.kernelTest g hu r t _) - D x x = _
    rw [map_add,← eqn,ShiftedHessian.kernelTest_measured]
    abel
  simpa only [comp_def,ShiftedHessian.inverseCore_test,lhs,ShiftedHessian.inverse_shift] using
    ((S).continuous.tendsto _).comp y_lim

/-- A smooth source for the physical Hessian plus a pointwise quadratic term
gives a smooth representative of every graph solution. -/
theorem smooth_of_quadratic_equation : ∃ w : Domain g, GraphHilbert.testGraph A w = x := by
  have approx (m : ℕ) : Approximable g hu r t (m+2) x := by
    induction m with
    | zero => exact second_order g hu r t B D test x f eqn
    | succ m ih => exact next_order g hu r t B D test x f eqn ih
  obtain ⟨res⟩ := hessian_resolution_of_weak_eigen g hu 0 0 (fun e W h => weakEigen_smooth_rep g 0 u 0 e hu h)
  obtain ⟨w,hw⟩ := smooth_rep_of_all_powers g hu res (x := GraphHilbert.inclusion A x) (by
    intro m
    obtain ⟨v,hv,hm⟩ := approx m
    obtain ⟨C,hC⟩ := bounded_power_of_order g hu m v hm.1.1
    apply SpectralApproximation.of_approx res (v := v) _ (operator_symmetric g hu 0 0) hC
    simpa only [comp_def,GraphHilbert.inclusion_testGraph] using
      ((GraphHilbert.inclusion A).continuous.tendsto x).comp hv)
  exact ⟨w,GraphHilbert.inclusion_injective A (operator_symmetric g hu r t)
    ((GraphHilbert.inclusion_testGraph A w).trans hw)⟩

omit test eqn in
/-- For arbitrary smooth forcing and parameter displacement, every stationary
solution of the completed monopole residual has a smooth representative.
This includes degenerate and reducible stationary limits. -/
theorem monopole_graph_smooth (z : GraphHilbert.Space (operator g hu r 1)) (η : ℝ) (w : Domain g)
    (h : monopoleResidual g hu r (z,η) = smoothAsLp g w) :
    ∃ d : Domain g, GraphHilbert.testGraph (operator g hu r 1) d = z := by
  apply smooth_of_quadratic_equation g hu r 1 quadraticVariation (graphBilinear g hu r 1 quadraticFiber)
    (quadraticProduct_measured g hu r) z (w - η • couplingTest g)
  change graphAction g hu r 1 z + η • smoothAsLp g (couplingTest g) +
    graphBilinear g hu r 1 quadraticFiber z z = smoothAsLp g w at h
  rw [map_sub,map_smul,← h]
  abel

end Submission.Obl.Weinstein__stationaryWindowActionConcentration.GlobalGraphRegularity
