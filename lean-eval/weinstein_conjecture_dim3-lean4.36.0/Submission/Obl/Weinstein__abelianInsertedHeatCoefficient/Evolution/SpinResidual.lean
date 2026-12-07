import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace.KernelBridge

/-! # The physical Hessian residual of a spin matrix -/

noncomputable section
namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole
open Submission.Lib.FramedWeitzenbock Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace
open MeasureTheory Set
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- At zero background spinor the Hessian preserves the spin summand and acts there
by the frame Dirac operator of the scaled potential. -/
theorem hessian_spin_section (r s : ℝ) (P : OneForm I (M := M)) (F : TwoForm I (M := M))
    (w : M → Spinor) :
    hessian g r ⟨P,F,0⟩ s (fun x => (0,w x,0)) =
      fun x => (0,g.frame.dirac (g.frame.components (s • P)) w x,0) := by
  funext x
  have hc (j : Fin 3) : cliff j 0 = 0 := by
    fin_cases j <;> simp [cliff]
  simp [hessian, Frame.components, Frame.curl, Frame.divergence, Frame.deriv,
    hc,realPair]
  refine ⟨?_,rfl,?_⟩
  · funext j
    change (0:ℝ)-0-0 = 0
    ring
  · apply Finset.sum_eq_zero
    intro j _
    change (0:ℝ)-0 = 0
    ring

omit [MeasurableSpace M] in
/-- The adjoint of a spin row is a test variation with only its spin entry nonzero. -/
theorem column_rowKernelMap (K : C(M × M,SpinEnd)) (x : M) (z : SpinHilbert) :
    HeatColumns.column (rowKernelMap M K) x z = fun y => (0,K (x,y) z.ofLp,0) := by
  funext y
  simp only [HeatColumns.column, rowKernelMap_apply, rowMap_adjoint, columnMap_apply,
    ContinuousLinearEquiv.symm_apply_apply]

/-- A time derivative and a spin Dirac-square defect give exactly the residual required
by weak testing against eigenmodes of the full physical Hessian. -/
theorem spin_matrix_residual (r s : ℝ) (P : OneForm I (M := M)) (F : TwoForm I (M := M))
    (K dK R : C(M × M,SpinEnd))
    (hs : ∀ x (v : Spinor), ContMDiff I 𝓘(ℝ,Spinor) ∞ (fun y => K (x,y) v))
    (he : ∀ x y (v : Spinor), R (x,y) v = dK (x,y) v +
      g.frame.dirac (g.frame.components (s • P))
        (g.frame.dirac (g.frame.components (s • P)) (fun y' => K (x,y') v)) y) :
    HeatColumns.Residual g r ⟨P,F,0⟩ s (rowKernelMap M K) (rowKernelMap M dK)
      (rowKernelMap M R) := by
  constructor
  · intro x z
    rw [column_rowKernelMap]
    exact contMDiff_const.prodMk_space ((hs x z.ofLp).prodMk_space contMDiff_const)
  · intro x z y
    simp only [rowKernelMap_apply, rowMap_adjoint, columnMap_apply, column_rowKernelMap,
      hessian_spin_section, ← map_add]
    rw [he]
    simp only [Prod.mk_add_mk,zero_add]

end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution
