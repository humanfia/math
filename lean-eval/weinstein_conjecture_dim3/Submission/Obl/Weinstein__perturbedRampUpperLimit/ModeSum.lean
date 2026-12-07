import Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
import Submission.Obl.Weinstein__perturbedRampUpperLimit.FiniteModes

/-! # Finite expansions in the smooth domain of a discrete symmetric operator -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ModeSum

open UniformSpace Filter Set MeasureTheory
open Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
open scoped RealInnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {A : V →ₗ[ℝ] V} (b : Resolution A)

def sum (s : Finset b.Index) (f : b.Index → ℝ) : V := ∑ i ∈ s, f i • b.vector i

theorem included_sum (s : Finset b.Index) (f : b.Index → ℝ) :
    ((sum b s f : V) : Completion V) = ∑ i ∈ s, f i • b.basis i := by
  change Completion.toComplₗᵢ (𝕜 := ℝ) (sum b s f) = _
  simp [sum,map_sum,b.included]

theorem action_sum (s : Finset b.Index) (f : b.Index → ℝ) :
    A (sum b s f) = sum b s (fun i => b.value i*f i) := by
  simp [sum,map_sum,b.eigen,smul_smul,mul_comm]

theorem norm_sq_sum (s : Finset b.Index) (f : b.Index → ℝ) :
    ‖sum b s f‖^2 = ∑ i ∈ s, (f i)^2 := by
  rw [← Completion.norm_coe (sum b s f), included_sum,← real_inner_self_eq_norm_sq,
    b.basis.orthonormal.inner_sum]
  simp [pow_two]

def coeff (v : V) (i : b.Index) := inner ℝ (b.vector i) v

theorem coeff_repr (v : V) (i : b.Index) : coeff b v i = b.basis.repr (v : Completion V) i := by
  rw [b.basis.repr_apply_apply,← b.included]
  exact (Completion.inner_coe ..).symm

theorem coeff_action (hA : A.IsSymmetric) (v : V) (i : b.Index) :
    coeff b (A v) i = b.value i * coeff b v i := by
  rw [coeff,← hA,b.eigen,real_inner_smul_left]
  rfl

theorem project_coeff (s : Finset b.Index) (v : V) :
    ((sum b s (coeff b v) : V) : Completion V) = FiniteModes.projection b.basis s (v : Completion V) := by
  simp_rw [included_sum,FiniteModes.projection_apply,coeff_repr]

theorem sum_coeff_sq_le (s : Finset b.Index) (v : V) : (∑ i ∈ s, (coeff b v i)^2) ≤ ‖v‖^2 := by
  rw [← norm_sq_sum,← Completion.norm_coe (sum b s _),project_coeff,← Completion.norm_coe v]
  exact pow_le_pow_left₀ (norm_nonneg _) (FiniteModes.norm_projection ..) 2

/-- Inverses of the nonzero eigenvalues are bounded uniformly, since only
finitely many eigenvalues have absolute value at most one. -/
theorem inverse_bound : ∃ G ≥ (1:ℝ), ∀ i, |(b.value i)⁻¹| ≤ G := by
  classical
  let s := (b.finite 1).toFinset
  let G := ∑ i ∈ s, |(b.value i)⁻¹|
  refine ⟨max 1 G,le_max_left ..,fun i => ?_⟩
  by_cases h : |b.value i| ≤ 1
  · exact (Finset.single_le_sum (fun j (_ : j ∈ s) => abs_nonneg (b.value j)⁻¹)
      ((b.finite 1).mem_toFinset.mpr h)).trans (le_max_right ..)
  · rw [abs_inv]
    exact ((inv_le_one₀ (lt_of_lt_of_le zero_lt_one (le_of_not_ge h))).mpr (le_of_not_ge h)).trans
      (le_max_left ..)

/-- Uniform inequality in the complement of the zero modes, valid for
every finite sum with constants independent of its cutoff. -/
theorem inverse_estimate {G : ℝ} (hG : 0 ≤ G) (h : ∀ i, |(b.value i)⁻¹| ≤ G)
    (s : Finset b.Index) (f : b.Index → ℝ) (hzero : ∀ i, b.value i = 0 → f i = 0) :
    ‖sum b s f‖ ≤ G * ‖A (sum b s f)‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hG (norm_nonneg _))
  rw [mul_pow, action_sum,norm_sq_sum,norm_sq_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : b.value i = 0
  · simp [hi,hzero i hi]
  · have H : |f i| ≤ G*|b.value i*f i| := by
      calc |f i| = |(b.value i)⁻¹| * |b.value i*f i| := by
              rw [← abs_mul,inv_mul_cancel_left₀ hi]
           _ ≤ _ := mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ModeSum
