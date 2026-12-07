-- Adapted from this LOT tree, o008/x0023 at cdadef8, WeakFirstOrder.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.GraphResolvent

/-! # First-order distributional regularity suffices for the graph square -/

noncomputable section

namespace Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert

open UniformSpace Set
open scoped Topology RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A : V →ₗ[ℝ] V)

/-- First-order distributional eigensections, tested on the original common domain. -/
def WeakFirst (e : ℝ) (x : Completion V) : Prop :=
  ∀ v : V, inner ℝ x (A v : Completion V) = e * inner ℝ x (v : Completion V)

theorem weak_square_regular_of_first (h : A.IsSymmetric)
    (regular : ∀ e x, WeakFirst A e x → ∃ v : V, (v : Completion V) = x) :
    WeakSquareRegular A := by
  intro Λ z hz
  let x := inclusion A z
  let y := action A z
  have hv (v : V) : inner ℝ x (A v : Completion V) = inner ℝ y (v : Completion V) := by
    simpa only [inclusion_testGraph,action_testGraph] using (green A h z (testGraph A v)).symm
  have hw (w : Space A) : inner ℝ y (action A w) = Λ * inner ℝ x (inclusion A w) := by
    apply isClosed_property (dense_testGraph A) (isClosed_eq
      (continuous_const.inner (action A).continuous)
      (continuous_const.mul (continuous_const.inner (inclusion A).continuous)))
    intro v
    simpa only [Pi.mul_apply,inclusion_testGraph,action_testGraph] using hz v
  have hen : ‖y‖^2 = Λ*‖x‖^2 := by
    simpa only [← real_inner_self_eq_norm_sq] using hw z
  by_cases hx : x = 0
  · exact ⟨0,(by simpa using hx.symm : ((0:V) : Completion V) = x)⟩
  have hn := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hp : 0 ≤ Λ := nonneg_of_mul_nonneg_left (hen.symm.trans_ge (sq_nonneg _)) hn
  by_cases h₀ : Λ = 0
  · rw [h₀,zero_mul] at hen
    have hy : y = 0 := by simpa using hen
    exact regular 0 x fun v => by rw [hv,hy,inner_zero_left,zero_mul]
  let c := Real.sqrt Λ
  have hc : 0 < c := Real.sqrt_pos.mpr (lt_of_le_of_ne hp (Ne.symm h₀))
  have hs : c*c = Λ := Real.mul_self_sqrt hp
  have plus : WeakFirst A c (c•x+y) := by
    intro v
    rw [inner_add_left,real_inner_smul_left,hv,inner_add_left,real_inner_smul_left]
    have h := hz v
    change inner ℝ y (A v : Completion V) = Λ * inner ℝ x (v : Completion V) at h
    rw [h,← hs]; ring
  have minus : WeakFirst A (-c) (c•x-y) := by
    intro v
    rw [inner_sub_left,real_inner_smul_left,hv,inner_sub_left,real_inner_smul_left]
    have h := hz v
    change inner ℝ y (A v : Completion V) = Λ * inner ℝ x (v : Completion V) at h
    rw [h,← hs]; ring
  obtain ⟨p,hp'⟩ := regular _ _ plus
  obtain ⟨m,hm⟩ := regular _ _ minus
  refine ⟨(c+c)⁻¹ • (p+m),?_⟩
  change _ = x
  rw [Completion.coe_smul,Completion.coe_add,hp',hm]
  have heq : (c•x+y)+(c•x-y) = (c+c)•x := by rw [add_smul]; abel
  rw [heq,inv_smul_smul₀ (by positivity)]

end Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
