-- Adapted from o008/x0023, cdadef8, Submission/Obl/Weinstein__fixedDegreeCriticalFamily/GraphHilbert.lean.
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.LinearMapCompletion

/-! # Graph completion of a symmetric operator on an inner product domain -/

noncomputable section

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.GraphHilbert

open UniformSpace Set
open scoped RealInnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A : V →ₗ[ℝ] V)

/-- Equip the test domain with the sum of the physical and operator quadratic forms. -/
@[nolint unusedArguments] def Domain (_A : V →ₗ[ℝ] V) := V

scoped instance : AddCommGroup (Domain A) := inferInstanceAs (AddCommGroup V)
scoped instance : Module ℝ (Domain A) := inferInstanceAs (Module ℝ V)

def value : Domain A ≃ₗ[ℝ] V := LinearEquiv.refl ℝ V

scoped instance : InnerProductSpace.Core ℝ (Domain A) where
  inner x y := inner ℝ (value A x) (value A y) + inner ℝ (A (value A x)) (A (value A y))
  conj_inner_symm x y := by simp only [conj_trivial,real_inner_comm (value A y),real_inner_comm (A (value A y))]
  re_inner_nonneg x := add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  add_left x y z := by simp only [map_add,inner_add_left]; abel
  smul_left x y k := by simp [real_inner_smul_left,mul_add]
  definite x h := by
    change inner ℝ (value A x) (value A x) + inner ℝ (A (value A x)) (A (value A x)) = 0 at h
    apply (value A).map_eq_zero_iff.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have h₁ : 0 ≤ inner ℝ (value A x) (value A x) := real_inner_self_nonneg
    have h₂ : 0 ≤ inner ℝ (A (value A x)) (A (value A x)) := real_inner_self_nonneg
    linarith

scoped instance : NormedAddCommGroup (Domain A) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
scoped instance : InnerProductSpace ℝ (Domain A) := .ofCore _

theorem norm_sq (v : Domain A) : ‖v‖^2 = ‖value A v‖^2 + ‖A (value A v)‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  change inner ℝ (value A v) (value A v) + inner ℝ (A (value A v)) (A (value A v)) = _
  simp only [real_inner_self_eq_norm_sq]

def valueMap : Domain A →L[ℝ] V :=
  (value A).toLinearMap.mkContinuous 1 fun v => by
    rw [one_mul]
    change ‖value A v‖ ≤ ‖v‖
    exact le_of_sq_le_sq (by nlinarith only [norm_sq A v, sq_nonneg (‖A (value A v)‖)]) (norm_nonneg _)

/-- The graph Hilbert space and its bounded inclusion in the physical completion. -/
abbrev Space := Completion (Domain A)

def inclusion : Space A →L[ℝ] Completion V := (valueMap A).completion

@[simp] theorem inclusion_coe (v : Domain A) : inclusion A v = (value A v : Completion V) :=
  ContinuousLinearMap.completion_apply_coe ..

end Submission.Obl.Weinstein__spinorCouplingGradingDifference.GraphHilbert
