-- Adapted from this LOT tree, o058/x0145 at c32e000, KernelFlow.lean.
-- Adapted from this LOT tree, o028/x0135 at c7eda27, KernelFlow.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Entire trajectories forced only in the kernel of a symmetric operator -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow

open Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
open Real Filter
open scoped RealInnerProductSpace

/-- A two-sided bounded trajectory for a nonzero real scalar exponential vanishes. -/
private theorem bounded_exponential_zero {f : ℝ → ℝ} {c B : ℝ} (hc : c ≠ 0)
    (hd : ∀ t, HasDerivAt f (c*f t) t) (hb : ∀ t, |f t| ≤ B) : ∀ t, f t = 0 := by
  let W (t : ℝ) := exp (-(c*t))*f t
  have hw (t) : HasDerivAt W 0 t := by
    have he := ((Real.hasDerivAt_exp (-(c*t))).comp t ((hasDerivAt_id t).const_mul c).neg).mul (hd t)
    convert he using 1
    · rfl
    · simp only [id_eq,mul_one,Function.comp_apply,Pi.neg_apply]
      ring
  have eqw (t : ℝ) : W t = W 0 :=
    is_const_of_deriv_eq_zero (fun x => (hw x).differentiableAt) (fun x => (hw x).deriv) t 0
  have form (t : ℝ) : f t = exp (c*t) * f 0 := by
    have he := eqw t
    change exp (-(c*t))*f t = exp (-(c*0))*f 0 at he
    rw [mul_zero,neg_zero,exp_zero,one_mul,exp_neg] at he
    exact (inv_mul_eq_iff_eq_mul₀ (exp_ne_zero _)).mp he
  have hz : f 0 = 0 := by
    by_contra hn
    let K := (|B|+1)/|f 0|
    have hK : 0 < K := div_pos (by positivity) (abs_pos.mpr hn)
    let t := log K / c
    have he : c*t = log K := by dsimp only [t]; field_simp
    have H := hb t
    rw [form,he,exp_log hK,abs_mul,abs_of_pos hK] at H
    change (|B|+1) / |f 0| * |f 0| ≤ B at H
    rw [div_mul_cancel₀ _ (abs_ne_zero.mpr hn)] at H
    linarith [le_abs_self B]
  intro t
  rw [form,hz,mul_zero]

/-- A bounded entire solution of the weak evolution u' = -A u + h with A h = 0
stays in the kernel. A uniform bound modulo arbitrary kernel vectors suffices. -/
theorem entire_kernel_of_forcing {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : V →ₗ[ℝ] V) (R : Resolution A) (hA : A.IsSymmetric) (u h : ℝ → V)
    (hk : ∀ t, A (h t) = 0)
    (equation : ∀ v t, HasDerivAt (fun s => inner ℝ v (u s)) (inner ℝ v (-A (u t) + h t)) t)
    (bounded : ∃ B, ∀ t, ∃ z : V, A z = 0 ∧ ‖u t-z‖ ≤ B) : ∀ t, A (u t) = 0 := by
  obtain ⟨B,hB⟩ := bounded
  have orth (i : R.Index) (hi : R.value i ≠ 0) (z : V) (hz : A z = 0) :
      inner ℝ (R.vector i) z = 0 :=
    R.orthogonal_eigen hA (e := 0) (by simpa only [zero_smul] using hz) hi
  have coeff (i : R.Index) (hi : R.value i ≠ 0) (t : ℝ) : inner ℝ (R.vector i) (u t) = 0 := by
    apply bounded_exponential_zero (c := -R.value i) (B := B) (neg_ne_zero.mpr hi) _ _ t
    · intro s
      have H := equation (R.vector i) s
      rw [inner_add_right,inner_neg_right,← hA (R.vector i) (u s),R.eigen,real_inner_smul_left,
        orth i hi (h s) (hk s),add_zero] at H
      simpa only [neg_mul] using H
    · intro s
      obtain ⟨z,hz,hmax⟩ := hB s
      have hh := abs_real_inner_le_norm (R.vector i) (u s-z)
      rw [inner_sub_right,orth i hi z hz,sub_zero,R.norm_vector i,one_mul] at hh
      exact hh.trans hmax
  intro t
  have zeroMode (i : R.Index) : inner ℝ (R.vector i) (A (u t)) = 0 := by
    rw [← hA (R.vector i) (u t),R.eigen,real_inner_smul_left]
    by_cases h : R.value i = 0
    · rw [h,zero_mul]
    · rw [coeff i h,mul_zero]
  have H := R.parseval (A (u t))
  simp only [zeroMode,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at H
  have hn := H.unique hasSum_zero
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
