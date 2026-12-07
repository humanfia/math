-- Adapted from this LOT tree, o058/x0147 at 7a7615f, ShiftedEstimates.lean.
-- Adapted from this LOT tree, o028/x0139 at 28a70e1, ShiftedEstimates.lean.
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.ShiftedHessian

/-! # Sobolev estimates for the kernel-corrected inverse -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryWindowActionConcentration.ShiftedHessian

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open Submission.Obl.Weinstein__coulombMonopoleChartBounds
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Set MeasureTheory UniformSpace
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
local notation "S" => inverse g hu r t
local notation "V" => inverseCore g hu r t

/-- Smooth nullvectors have every uniform Sobolev bound as soon as their
physical norms are bounded. -/
theorem kernel_uniform (w : ℕ → SectionL2 g) {C : ℝ} (hc : ∀ n, ‖w n‖ ≤ C) (m : ℕ) :
    UniformOrder g.frame g.vol m (fun n => field g (kernelTest g hu r t (w n))) := by
  induction m with
  | zero =>
    apply (uniformOrder_zero_iff g _).mpr
    exact ⟨(C:ℝ)^2,fun n => pow_le_pow_left₀ (norm_nonneg _) ((kernelTest_norm_le g hu r t _).trans (hc n)) 2⟩
  | succ m ih =>
    apply hessian_uniform_gain g hu r t m _ ih
    simp_rw [kernelTest_action]
    exact uniformOrder_fixed _ _ _ _

omit [T2Space M] [I.Boundaryless] in
/-- Subtracting two uniformly bounded smooth families preserves each order. -/
theorem uniform_test_sub (m : ℕ) (v w : ℕ → Domain g)
    (hv : UniformOrder g.frame g.vol m (fun n => field g (v n)))
    (hw : UniformOrder g.frame g.vol m (fun n => field g (w n))) :
    UniformOrder g.frame g.vol m (fun n => field g (v n - w n)) := by
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  have hn := uniformOrder_param_smul g.frame g.vol (s := fun _ => (-1 : ℝ))
    ⟨1,fun _ => by norm_num⟩ m (fun n => field_smooth g (w n)) hw
  have he : (fun n => field g (v n - w n)) = fun n x => field g (v n) x + (-1:ℝ) • field g (w n) x := by
    funext n x
    rw [(field g).map_sub,Pi.sub_apply,neg_one_smul,sub_eq_add_neg]
  rw [he]
  have hneg (n) : ContMDiff I 𝓘(ℝ,Variation) ∞ (fun x => (-1:ℝ) • field g (w n) x) :=
    ((-1:ℝ) • ContinuousLinearMap.id ℝ Variation).contDiff.contMDiff.comp (field_smooth g (w n))
  exact uniformOrder_add g.frame g.vol m (fun n => field_smooth g (v n)) hneg hv hn

/-- The inverse sends a bounded family of smooth sources of order m to a
bounded family of smooth solutions of order m+1. -/
theorem inverseCore_uniform (m : ℕ) (y : ℕ → Domain g)
    (hy : UniformOrder g.frame g.vol m (fun n => field g (y n))) :
    UniformOrder g.frame g.vol (m+1) (fun n => field g (V (y n))) := by
  have hy₀ : UniformOrder g.frame g.vol 0 (fun n => field g (y n)) := by
    induction m with
    | zero => exact hy
    | succ m ih => exact ih hy.1
  obtain ⟨C,hC⟩ := (uniformOrder_zero_iff g y).mp hy₀
  let v := fun n => V (y n)
  let p := fun n => S (smoothAsLp g (y n))
  let k := fun n => kernelTest g hu r t (J (p n))
  have hp n : ‖p n‖ ≤ ‖(S).toContinuousLinearMap‖ * Real.sqrt C := by
    apply ((S).toContinuousLinearMap.le_opNorm _).trans
    rw [norm_smoothAsLp]
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (hC n)) (norm_nonneg _)
  have hv₁ : UniformOrder g.frame g.vol 1 (fun n => field g (v n)) := by
    apply (uniformOrder_one_iff g hu r t v).mpr
    refine ⟨(‖(S).toContinuousLinearMap‖ * Real.sqrt C)^2,fun n => ?_⟩
    rw [show GraphHilbert.testGraph A (v n) = p n from inverseCore_test g hu r t _]
    exact pow_le_pow_left₀ (norm_nonneg _) (hp n) 2
  have hk (j : ℕ) : UniformOrder g.frame g.vol j (fun n => field g (k n)) := by
    exact kernel_uniform g hu r t (fun n => J (p n))
      (fun n => ((J).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hp n) (norm_nonneg _))) j
  have gain (j : ℕ) (hv : UniformOrder g.frame g.vol j (fun n => field g (v n)))
      (h : UniformOrder g.frame g.vol j (fun n => field g (y n))) :
      UniformOrder g.frame g.vol (j+1) (fun n => field g (v n)) := by
    apply hessian_uniform_gain g hu r t j v hv
    change UniformOrder _ _ _ (fun n => field g (A (V (y n))))
    simp_rw [inverseCore_action]
    exact uniform_test_sub g j y k h (hk j)
  change UniformOrder _ _ _ (fun n => field g (v n))
  induction m with
  | zero => exact hv₁
  | succ m ih => exact gain (m+1) (ih hy.1) hy

/-- Linearity of the smooth inverse follows from its graph representative. -/
def inverseCoreLinear : Domain g →ₗ[ℝ] Domain g where
  toFun := V
  map_add' v w := by
    apply ((Completion.coe_injective _).comp (GraphHilbert.value A).symm.injective :
      Function.Injective (GraphHilbert.testGraph A))
    change GraphHilbert.testGraph A (V (v + w)) = GraphHilbert.testGraph A (V v + V w)
    rw [map_add,inverseCore_test,inverseCore_test,inverseCore_test,map_add,map_add]
  map_smul' k v := by
    apply ((Completion.coe_injective _).comp (GraphHilbert.value A).symm.injective :
      Function.Injective (GraphHilbert.testGraph A))
    change GraphHilbert.testGraph A (V (k • v)) = GraphHilbert.testGraph A (k • V v)
    rw [map_smul,inverseCore_test,inverseCore_test,map_smul,map_smul]

end Submission.Obl.Weinstein__stationaryWindowActionConcentration.ShiftedHessian
