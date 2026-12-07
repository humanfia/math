-- Adapted from this LOT tree, o008/x0023 at cdadef8, GraphResolvent.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.GraphCompact
import Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
import LeanPool.CompactSpectral.Analysis.InnerProductSpace.CompactSelfAdjoint.SpectralTheorem
import LeanPool.CompactSpectral.Analysis.InnerProductSpace.CompactSelfAdjoint.CutoffProjector

/-! # The positive compact inverse associated to the Hessian graph form -/

noncomputable section

namespace Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert

open UniformSpace Set Module
open scoped Topology RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A : V →ₗ[ℝ] V)

/-- Inverse of the positive graph form, acting on physical L². -/
def resolvent : Completion V →L[ℝ] Completion V := (inclusion A).comp (inclusion A).adjoint

theorem resolvent_selfAdjoint : IsSelfAdjoint (resolvent A) := by
  change star (resolvent A) = _
  simp only [resolvent,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

theorem resolvent_compact (hc : IsCompactOperator (inclusion A)) : IsCompactOperator (resolvent A) :=
  hc.comp_clm (inclusion A).adjoint

theorem adjoint_injective : Function.Injective (inclusion A).adjoint := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  change (inclusion A).adjoint x = 0 at hx
  have hz (w : Space A) : inner ℝ x (inclusion A w) = 0 := by
    rw [← (inclusion A).adjoint_inner_left,hx,inner_zero_left]
  exact inner_self_eq_zero.mp (isClosed_property (dense_inclusion A)
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hz x)

theorem resolvent_injective (h : A.IsSymmetric) : Function.Injective (resolvent A) :=
  (inclusion_injective A h).comp (adjoint_injective A)

/-- The squared operator in variational form, imposed on one graph vector
and all vectors of the original test domain. -/
def WeakSquare (Λ : ℝ) (z : Space A) : Prop :=
  ∀ v : V, inner ℝ (action A z) (A v : Completion V) =
    Λ * inner ℝ (inclusion A z) (v : Completion V)

/-- Elliptic regularity needed from the differential operator: every weak
squared eigenvector in the graph domain is represented by a smooth test vector. -/
def WeakSquareRegular : Prop := ∀ Λ z, WeakSquare A Λ z →
  ∃ v : V, (v : Completion V) = inclusion A z

/-- The bounded graph inverse solves the variational equation exactly. -/
theorem adjoint_variational (x : Completion V) (v : V) :
    inner ℝ (resolvent A x) (v : Completion V) +
      inner ℝ (action A ((inclusion A).adjoint x)) (A v : Completion V) =
      inner ℝ x (v : Completion V) := by
  have h := (inclusion A).adjoint_inner_left (testGraph A v) x
  rw [completed_inner,inclusion_testGraph,action_testGraph] at h
  exact h

theorem weak_of_eigen {μ : ℝ} (hμ : μ ≠ 0) {x : Completion V}
    (hx : resolvent A x = μ • x) : WeakSquare A (μ⁻¹-1) ((inclusion A).adjoint x) := by
  intro v
  have h := adjoint_variational A x v
  rw [hx,real_inner_smul_left] at h
  change _ = (μ⁻¹-1)*inner ℝ (resolvent A x) _
  rw [hx,real_inner_smul_left]
  calc
    _ = inner ℝ x (v : Completion V) - μ*inner ℝ x (v : Completion V) := by linarith only [h]
    _ = _ := by field_simp

/-- A regular weak solution satisfies the square eigenproblem already on the
test domain. -/
theorem square_eigen_of_weak (h : A.IsSymmetric) {Λ : ℝ} {z : Space A}
    (hz : WeakSquare A Λ z) {v : V} (hv : (v : Completion V) = inclusion A z) :
    A (A v) = Λ • v := by
  have he : testGraph A v = z := inclusion_injective A h ((inclusion_testGraph A v).trans hv)
  subst z
  apply ext_inner_right ℝ
  intro w
  have e := hz w
  simp only [action_testGraph,inclusion_testGraph,Completion.inner_coe] at e
  rw [h,real_inner_smul_left]
  exact e

/-- The inverse acts by the reciprocal squared spectral weight on every
eigenvector in the test domain. -/
theorem resolvent_eigen (h : A.IsSymmetric) {v : V} {e : ℝ} (hv : A v = e • v) :
    resolvent A (v : Completion V) = (1+e^2)⁻¹ • (v : Completion V) := by
  let m := (1+e^2)⁻¹
  have hm : m*(1+e^2) = 1 := inv_mul_cancel₀ (by positivity)
  have adj : (inclusion A).adjoint (v : Completion V) = m • testGraph A v := by
    apply ext_inner_right ℝ
    apply isClosed_property (dense_testGraph A)
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id))
    intro w
    simp only [id_eq]
    rw [(inclusion A).adjoint_inner_left,inclusion_testGraph,real_inner_smul_left,completed_inner,
      inclusion_testGraph,inclusion_testGraph,action_testGraph,action_testGraph,Completion.inner_coe,Completion.inner_coe,
      hv,real_inner_smul_left,← h, hv,real_inner_smul_left]
    nlinarith only [congrArg (fun a : ℝ => a*inner ℝ v w) hm]
  change inclusion A ((inclusion A).adjoint _) = _
  rw [adj,map_smul,inclusion_testGraph]

end Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
