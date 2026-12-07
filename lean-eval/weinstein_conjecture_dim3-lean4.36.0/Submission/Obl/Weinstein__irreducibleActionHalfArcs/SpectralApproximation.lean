-- Adapted from this LOT tree, o049/x0120 at cd54ba8, SpectralApproximation.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral

/-! # Smooth approximations of weak solutions by spectral truncation -/

noncomputable section
namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs.SpectralApproximation

open Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
open Filter UniformSpace
open scoped Topology RealInnerProductSpace ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {D : V →ₗ[ℝ] V} (b : Resolution D)

/-- The spectral graph norm of order k is finite. -/
def HasPower (k : ℕ) (x : Completion V) : Prop :=
  Summable fun i => ‖b.value i ^ k * b.basis.repr x i‖ ^ 2

theorem zero_power (x : Completion V) : HasPower b 0 x := by
  simpa [HasPower, b.basis.repr_apply_apply] using b.basis.orthonormal.inner_products_summable x

theorem two_more {x y : Completion V}
    (eqn : ∀ i, b.value i ^ 2 * b.basis.repr x i = b.basis.repr y i)
    {k : ℕ} (hy : HasPower b k y) : HasPower b (k+2) x := by
  simpa only [HasPower, pow_add, mul_assoc, eqn] using hy

theorem power_le {x : Completion V} {j k : ℕ} (h : j ≤ k) (hx : HasPower b k x) :
    HasPower b j x := by
  apply ((zero_power b x).add hx).of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_)
  simp only [pow_zero, one_mul, norm_mul, norm_pow]
  by_cases hi : ‖b.value i‖ ≤ 1
  · have hl := pow_le_one₀ (norm_nonneg _) hi (n := j)
    have hh := mul_le_mul_of_nonneg_right hl (norm_nonneg (b.basis.repr x i))
    rw [one_mul] at hh
    exact (pow_le_pow_left₀ (by positivity) hh 2).trans (le_add_of_nonneg_right (sq_nonneg _))
  · have hl := pow_le_pow_right₀ (le_of_not_ge hi) h
    have hh := mul_le_mul_of_nonneg_right hl (norm_nonneg (b.basis.repr x i))
    exact (pow_le_pow_left₀ (by positivity) hh 2).trans (le_add_of_nonneg_left (sq_nonneg _))

private def window (n : ℕ) : Finset b.Index := (b.finite n).toFinset

private theorem window_tendsto : Tendsto (window b) atTop atTop := by
  apply Monotone.tendsto_atTop_finset
  · intro m n h i hi
    simpa [window] using (le_trans (by simpa [window] using hi : |b.value i| ≤ (m:ℝ)) (Nat.cast_le.mpr h))
  · intro i
    obtain ⟨n,hn⟩ := exists_nat_ge |b.value i|
    exact ⟨n,by simpa [window] using hn⟩

/-- A smooth finite spectral sum using all modes in the closed n-window. -/
def trunc (x : Completion V) (n : ℕ) : V :=
  ∑ i ∈ window b n, b.basis.repr x i • b.vector i

private theorem coe_sum {ι : Type*} (s : Finset ι) (v : ι → V) :
    ((∑ i ∈ s, v i : V) : Completion V) = ∑ i ∈ s, (v i : Completion V) :=
  map_sum (Completion.toComplₗᵢ (𝕜 := ℝ) (E := V)).toLinearMap v s

private theorem coe_vector (i : b.Index) : (b.vector i : Completion V) = b.basis i :=
  b.included i

private theorem pow_vector (i : b.Index) (k : ℕ) :
    (D ^ k) (b.vector i) = (b.value i ^ k) • b.vector i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, b.eigen, smul_smul, pow_succ]

theorem trunc_tendsto (x : Completion V) :
    Tendsto (fun n => ((trunc b x n : V) : Completion V)) atTop (𝓝 x) := by
  simpa only [trunc, coe_sum, Completion.coe_smul, coe_vector, Function.comp_def] using
    (b.basis.hasSum_repr x).comp (window_tendsto b)

theorem cauchy_pow_trunc {x : Completion V} {k : ℕ} (hx : HasPower b k x) :
    CauchySeq fun n => (D ^ k) (trunc b x n) := by
  let c (i : b.Index) := b.value i ^ k * b.basis.repr x i
  have hc : Memℓp c 2 := by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    simpa [HasPower, c] using hx
  let z := b.basis.repr.symm ⟨c,hc⟩
  have h := (b.basis.hasSum_repr_symm ⟨c,hc⟩).comp (window_tendsto b)
  have conv : Tendsto (fun n => (((D ^ k) (trunc b x n) : V) : Completion V)) atTop (𝓝 z) := by
    simpa only [trunc, map_sum, map_smul, pow_vector, smul_smul, coe_sum,
      Completion.coe_smul, coe_vector, mul_comm (b.basis.repr x _) _, c, z, Function.comp_def] using h
  simpa only [Metric.cauchySeq_iff, Completion.dist_eq] using conv.cauchySeq

/-- Uniform power bounds on smooth approximations to the source pass to the
spectral coefficients of its L² limit. -/
theorem of_approx {x : Completion V} {v : ℕ → V}
    (hv : Tendsto (fun n => (v n : Completion V)) atTop (𝓝 x)) (hD : D.IsSymmetric)
    {k : ℕ} {C : ℝ} (hC : ∀ n, ‖(D ^ k) (v n)‖ ≤ C) : HasPower b k x := by
  classical
  apply summable_of_sum_le (c := C^2) (fun _ => sq_nonneg _)
  intro s
  have coeff (i : b.Index) (n : ℕ) :
      b.value i ^ k * b.basis.repr (v n : Completion V) i =
        inner ℝ (b.basis i) ((D ^ k) (v n) : Completion V) := by
    rw [b.basis.repr_apply_apply, ← coe_vector, Completion.inner_coe, Completion.inner_coe,
      ← hD.pow k, pow_vector, real_inner_smul_left]
  have tend (i : b.Index) : Tendsto (fun n => b.basis.repr (v n : Completion V) i)
      atTop (𝓝 (b.basis.repr x i)) := by
    simpa only [b.basis.repr_apply_apply] using tendsto_const_nhds.inner hv (𝕜 := ℝ) (x := b.basis i)
  apply le_of_tendsto (tendsto_finsetSum s (fun i _ => (((tend i).const_mul _).norm.pow 2)))
  filter_upwards with n
  simp only [coeff]
  exact (b.basis.orthonormal.sum_inner_products_le (((D^k) (v n)) : Completion V)).trans
    (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hC n) 2)

end Submission.Obl.Weinstein__irreducibleActionHalfArcs.SpectralApproximation
