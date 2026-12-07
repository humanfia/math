-- Adapted from this LOT tree, o058/x0145 at a0036ea, ShiftPowers.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ShiftedEstimates

/-! # Positive and negative powers of the shifted framed Hessian on smooth sections -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ShiftedHessian

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open Submission.Obl.Weinstein__coulombMonopoleChartBounds
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Set Filter Function MeasureTheory UniformSpace
open scoped Topology ContDiff Manifold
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
local notation "S" => inverse g hu r t
local notation "P" => kernelProjection g hu r t
local notation "V" => inverseCoreLinear g hu r t
local notation "X" => GraphHilbert.Space A

omit [I.Boundaryless] in
theorem measured_core_injective : Injective (smoothAsLp g) := by
  intro x y eq
  apply Completion.coe_injective _
  apply (physicalEquiv g).injective
  simpa only [physicalEquiv_coe] using eq

/-- The shift on smooth sections, including the finite-dimensional kernel correction. -/
def forwardCore : Domain g →ₗ[ℝ] Domain g where
  toFun v := A v+kernelTest g hu r t (smoothAsLp g v)
  map_add' v w := by
    apply measured_core_injective g
    simp only [map_add,kernelTest_measured]
    abel
  map_smul' k v := by
    apply measured_core_injective g
    simp only [map_add,map_smul,kernelTest_measured,smul_add,RingHom.id_apply]

local notation "U" => forwardCore g hu r t

/-- Applying the shifted inverse to a first graph source raises spatial order. -/
def graphInverse : X →L[ℝ] X := (S).toContinuousLinearMap.comp J

local notation "G" => graphInverse g hu r t

theorem forward_measured (v : Domain g) : smoothAsLp g (U v) =
    T (GraphHilbert.testGraph A v)+P (J (GraphHilbert.testGraph A v)) := by
  rw [graphValue_test,graphAction_test,physicalEquiv_coe,physicalEquiv_coe]
  change smoothAsLp g (A v+kernelTest g hu r t (smoothAsLp g v)) = _
  rw [map_add,kernelTest_measured]

theorem graphInverse_test (v : Domain g) : G (GraphHilbert.testGraph A v) = GraphHilbert.testGraph A (V v) := by
  change S (J (GraphHilbert.testGraph A v)) = _
  rw [graphValue_test,physicalEquiv_coe]
  exact (inverseCore_test g hu r t v).symm

theorem inverse_forward (v : Domain g) : V (U v) = v := by
  apply ((Completion.coe_injective _).comp (GraphHilbert.value A).symm.injective : Injective (GraphHilbert.testGraph A))
  change GraphHilbert.testGraph A (inverseCore g hu r t (U v)) = _
  rw [inverseCore_test,forward_measured,inverse_shift]
  rfl

theorem graphInverse_pow_test (k : ℕ) (v : Domain g) :
    (G^k) (GraphHilbert.testGraph A v) = GraphHilbert.testGraph A ((V^k) v) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',pow_succ' V]; exact (congrArg G ih).trans (graphInverse_test g hu r t _)

theorem inverse_forward_pow (k : ℕ) (v : Domain g) : (V^k) ((U^k) v) = v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ' U,pow_succ V]
    change (V^k) (V (U ((U^k) v))) = v
    rw [inverse_forward,ih]

theorem kernel_graph_value (y : SectionL2 g) : J (S (P y)) = P y := by
  let v := kernelTest g hu r t y
  have meas : J (GraphHilbert.testGraph A v) = P y := by rw [graphValue_test,physicalEquiv_coe,kernelTest_measured]
  have h := inverse_shift g hu r t (GraphHilbert.testGraph A v)
  rw [graphAction_test,show A v = 0 from kernelTest_action g hu r t y,Completion.coe_zero,map_zero,zero_add,meas] at h
  let : CompleteSpace (T).range := (hessian_closed_range g hu r t).2.completeSpace_coe
  have idem : P (P y) = P y := (T).rangeᗮ.starProjection_eq_self_iff.mpr ((T).rangeᗮ.starProjection_apply_mem y)
  rw [idem] at h
  rw [h,meas]

theorem kernel_graph_pow (k : ℕ) (y : SectionL2 g) : (G^k) (S (P y)) = S (P y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    change G ((G^k) (S (P y))) = _
    rw [ih]
    exact congrArg S (kernel_graph_value g hu r t y)

omit [I.Boundaryless] [T2Space M] [BorelSpace M] [CompactSpace M] [FiniteDimensional ℝ E] in
private theorem order_zero (m : ℕ) (v : ℕ → Domain g)
    (h : UniformOrder g.frame g.vol m (fun n => field g (v n))) :
    UniformOrder g.frame g.vol 0 (fun n => field g (v n)) := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih h.1

/-- Raising a bounded smooth family by the forward shifted operator costs one derivative. -/
theorem forward_order (m : ℕ) (v : ℕ → Domain g)
    (h : UniformOrder g.frame g.vol (m+1) (fun n => field g (v n))) :
    UniformOrder g.frame g.vol m (fun n => field g (U (v n))) := by
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  obtain ⟨C,hC⟩ := (uniformOrder_zero_iff g v).mp (order_zero g _ v h)
  have b (n : ℕ) : ‖smoothAsLp g (v n)‖ ≤ Real.sqrt C := by rw [norm_smoothAsLp]; exact Real.le_sqrt_of_sq_le (hC n)
  have hk := kernel_uniform g hu r t (fun n => smoothAsLp g (v n)) b m
  change UniformOrder _ _ _ (fun n => field g (A (v n)+kernelTest g hu r t (smoothAsLp g (v n))))
  simp only [map_add,Pi.add_def]
  exact uniformOrder_add _ _ m (fun n => field_smooth g _) (fun n => field_smooth g _)
    (hessian_uniform_apply g hu r t m v h) hk

theorem forward_pow_order (k m : ℕ) (v : ℕ → Domain g)
    (h : UniformOrder g.frame g.vol (m+k) (fun n => field g (v n))) :
    UniformOrder g.frame g.vol m (fun n => field g ((U^k) (v n))) := by
  induction k generalizing m with
  | zero => exact h
  | succ k ih =>
    rw [pow_succ']
    exact forward_order g hu r t m _ (ih (m+1) (by rwa [show m+1+k = m+(k+1) by omega]))

theorem inverse_pow_order (k m : ℕ) (v : ℕ → Domain g)
    (h : UniformOrder g.frame g.vol m (fun n => field g (v n))) :
    UniformOrder g.frame g.vol (m+k) (fun n => field g ((V^k) (v n))) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [pow_succ']
    exact inverseCore_uniform g hu r t (m+k) _ ih

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ShiftedHessian
