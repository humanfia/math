-- Adapted from this LOT tree, o008/x0023 at cdadef8, GraphHilbert.lean.
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.LinearMapCompletion

/-! # Graph completion of a symmetric operator on an inner product domain -/

noncomputable section

namespace Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert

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

def operatorMap : Domain A →L[ℝ] V :=
  (A.comp (value A).toLinearMap).mkContinuous 1 fun v => by
    rw [one_mul]
    change ‖A (value A v)‖ ≤ ‖v‖
    exact le_of_sq_le_sq (by nlinarith only [norm_sq A v, sq_nonneg (‖value A v‖)]) (norm_nonneg _)

/-- The graph Hilbert space and its two bounded coordinate projections. -/
abbrev Space := Completion (Domain A)

def inclusion : Space A →L[ℝ] Completion V := (valueMap A).completion

def action : Space A →L[ℝ] Completion V := (operatorMap A).completion

@[simp] theorem inclusion_coe (v : Domain A) : inclusion A v = (value A v : Completion V) :=
  ContinuousLinearMap.completion_apply_coe ..

@[simp] theorem action_coe (v : Domain A) : action A v = (A (value A v) : Completion V) :=
  ContinuousLinearMap.completion_apply_coe ..

theorem dense_inclusion : DenseRange (inclusion A) := by
  apply Completion.denseRange_coe.mono
  rintro _ ⟨v,rfl⟩
  exact ⟨((value A).symm v : Domain A),by simp⟩

theorem completed_norm_sq (v : Space A) : ‖v‖^2 = ‖inclusion A v‖^2 + ‖action A v‖^2 := by
  refine Completion.induction_on v (isClosed_eq (continuous_norm.pow _) (((inclusion A).continuous.norm.pow _).add
    ((action A).continuous.norm.pow _))) ?_
  intro x
  simpa only [inclusion_coe,action_coe,Completion.norm_coe] using norm_sq A x

theorem completed_inner (v w : Space A) :
    inner ℝ v w = inner ℝ (inclusion A v) (inclusion A w) + inner ℝ (action A v) (action A w) := by
  refine Completion.induction_on₂ v w ?_ ?_
  · exact isClosed_eq (continuous_fst.inner continuous_snd)
      ((((inclusion A).continuous.comp continuous_fst).inner ((inclusion A).continuous.comp continuous_snd)).add
        (((action A).continuous.comp continuous_fst).inner ((action A).continuous.comp continuous_snd)))
  · intro x y
    simp only [inclusion_coe,action_coe,Completion.inner_coe]
    rfl

/-- A test vector as an element of the completed graph. -/
def testGraph : V →ₗ[ℝ] Space A := Completion.toComplₗᵢ.toLinearMap.comp (value A).symm.toLinearMap

@[simp] theorem inclusion_testGraph (v : V) : inclusion A (testGraph A v) = (v : Completion V) :=
  (inclusion_coe A ((value A).symm v)).trans (by simp)

@[simp] theorem action_testGraph (v : V) : action A (testGraph A v) = (A v : Completion V) :=
  (action_coe A ((value A).symm v)).trans (by simp)

theorem dense_testGraph : DenseRange (testGraph A) := by
  apply Completion.denseRange_coe.mono
  rintro _ ⟨v,rfl⟩
  refine ⟨value A v,?_⟩
  change (((value A).symm (value A v) : Domain A) : Space A) = _
  simp

theorem green (h : A.IsSymmetric) (v w : Space A) :
    inner ℝ (action A v) (inclusion A w) = inner ℝ (inclusion A v) (action A w) := by
  refine Completion.induction_on₂ v w ?_ ?_
  · exact isClosed_eq (((action A).continuous.comp continuous_fst).inner (((inclusion A).continuous.comp continuous_snd)))
      (((inclusion A).continuous.comp continuous_fst).inner (((action A).continuous.comp continuous_snd)))
  · intro x y
    simpa only [action_coe,inclusion_coe,Completion.inner_coe] using h (value A x) (value A y)

/-- Green's identity makes the graph completion the graph of a closed operator. -/
theorem inclusion_injective (h : A.IsSymmetric) : Function.Injective (inclusion A) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  change inclusion A x = 0 at hx
  have hz : ∀ y : Space A, inner ℝ (action A x) (inclusion A y) = 0 := by
    intro y
    rw [green A h,hx,inner_zero_left]
  have hy : ∀ y : Completion V, inner ℝ (action A x) y = 0 :=
    isClosed_property (dense_inclusion A) (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hz
  have ha : action A x = 0 := inner_self_eq_zero.mp (hy _)
  have hnorm := completed_norm_sq A x
  simp [hx,ha] at hnorm
  exact hnorm

end Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
