-- Adapted from this LOT tree, o008/x0033 at 46a7429, DiracContinuation.lean.
import Submission.Lib.FramedDiracContinuation
import Submission.Obl.Weinstein__parametricIrreducibleTransversality.LocalPhase

/-! # Weak unique continuation for the framed spin Dirac operator -/

noncomputable section

namespace Submission.Obl.Weinstein__parametricIrreducibleTransversality.DiracOperators

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Obl.Weinstein__hessianSpectralWindows (framed_volume_open_pos framed_integral_divergence)
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open LocalPhase (WeakContinuation)
open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology InnerProductSpace

variable {E H M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [FiniteDimensional ℝ E] [T2Space M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- Propagate a neighborhood of vanishing through a connected Euclidean coordinate domain. -/
theorem weak_in_coordinates [ProperSpace P] (B : Fin 3 → C^∞⟮I,M;ℝ⟯) (e : OpenPartialHomeomorph P M)
    {U : Set P} (hU : IsOpen U) (hconn : IsPreconnected U) (hsrc : U ⊆ e.source)
    (hsmooth : ∀ x ∈ U, ContMDiffAt 𝓘(ℝ,P) I ∞ e x ∧ ContMDiffAt I 𝓘(ℝ,P) ∞ e.symm (e x)) :
    WeakContinuation g.frame (fun x i => B i x) (e '' U) := by
  let _ := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let _ := framed_volume_open_pos g
  exact Submission.Lib.FramedDiracContinuation.weak_in_coordinates g
    (framed_integral_divergence g) B e hU hconn hsrc hsmooth

/-- In particular, each of the actual unit Reeb boxes has weak continuation. -/
theorem weak_on_box (B : Fin 3 → C^∞⟮I,M;ℝ⟯) (e : OpenPartialHomeomorph BoxSpace M)
    (he : SmoothChart I e) : WeakContinuation g.frame (fun x i => B i x) (e '' box) := by
  let _ := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let _ := framed_volume_open_pos g
  exact Submission.Lib.FramedDiracContinuation.weak_on_box g (framed_integral_divergence g) B e he

/-- All exact curvature perturbations detect the smooth adjoint kernel at every
irreducible critical point, including those whose spinor has zeros. -/
theorem annihilator_zero [ConnectedSpace M] {h : OneForm I (M := M)} {r : ℝ} (hr : 0 < r)
    {u : Configuration I M} (hu : Solves g h r u) (hi : ∃ x, u.spinor x ≠ 0)
    {v : M → Variation} (hv : Eigen g r u 1 0 v) (hk : PerturbationKernel.KillsPerturbations g (fun y => (v y).1)) :
    v = 0 := by
  let B (i : Fin 3) : C^∞⟮I,M;ℝ⟯ := ⟨fun x => g.frame.components u.potential x i,
    Submission.Lib.ReebFlow.contMDiff_oneForm_apply u.potential (g.frame.vec i)⟩
  exact LocalPhase.annihilator_zero_of_weakContinuation g hr hu hi (fun i => weak_on_box g B _ (c.smooth i)) hv hk

end Submission.Obl.Weinstein__parametricIrreducibleTransversality.DiracOperators
