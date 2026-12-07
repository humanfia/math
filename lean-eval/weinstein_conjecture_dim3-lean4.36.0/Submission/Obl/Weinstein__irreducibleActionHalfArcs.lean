import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.FramedMonopole
import Submission.Lib.MonopoleCurve
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphHalfArcs
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.SmoothGraphZeros
set_option linter.unusedVariables false

/-!
# `Submission.Weinstein.irreducibleActionHalfArcs`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Weinstein__irreducibleActionHalfArcs/`
belong to this obligation.
-/

open Submission.Obl.Weinstein__irreducibleActionHalfArcs
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert (parameterOperator graphValue_test)
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert (physicalEquiv_coe)

theorem Submission.Weinstein.irreducibleActionHalfArcs : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c) (h : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (d : ℤ) (r σ : ℝ) (u : Submission.Lib.FramedMonopole.Configuration I M), 1 < r → (σ = 1 ∨ σ = -1) → Submission.Lib.MonopoleCurve.IrreducibleAt g h r u → Submission.Lib.MonopoleCurve.ParameterRegular g r u → ∃ δ : ℝ, 0 < δ ∧ ∃ A : Finset (ContinuousMap ℝ ℝ), (∀ v ∈ A, Submission.Lib.MonopoleCurve.RootGerm r σ v) ∧ Filter.Eventually (fun s : ℝ => (∀ v ∈ A, Submission.Lib.MonopoleCurve.Realized g h d s v) ∧ ∀ w : Submission.Lib.FramedMonopole.Configuration I M, Submission.Lib.MonopoleCurve.IrreducibleAt g h s w → Submission.Lib.FramedMonopole.HasGrading g s w d → Submission.Lib.MonopoleCurve.InTube g.frame u w δ → ∃ v ∈ A, v s = Submission.Lib.MonopoleCurve.criticalValue g h s w) (Submission.Lib.MonopoleCurve.side r σ) := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a c g h d r σ u hr hσ hu hreg
  have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  apply halfArcs_of_smooth_graph_zeros g (zero_lt_one.trans hr) hu hreg d hσne
  obtain ⟨hF, onto, hdim⟩ := GraphCurve.parameter_linearization g hu.1.1 r hreg
  obtain ⟨l, e, he⟩ := GraphCurve.coordinate _ hF onto hdim
  have first (p) : (e p).1 = parameterOperator g hu.1.1 r p :=
    congrArg Prod.fst (DFunLike.congr_fun he p)
  filter_upwards [GraphRegularity.bordered_graph_zeros_smooth g hu.1.1 r e first] with p hp hz
  obtain ⟨v, hv⟩ := hp hz
  refine ⟨v, ?_⟩
  rw [← hv, graphValue_test, physicalEquiv_coe]
