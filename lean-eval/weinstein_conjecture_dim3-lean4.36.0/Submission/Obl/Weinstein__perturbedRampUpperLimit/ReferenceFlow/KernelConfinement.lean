-- Adapted from this LOT tree, o058/x0145 at c32e000, KernelConfinement.lean.
-- Adapted from this LOT tree, o028/x0135 at 1e1e649, KernelConfinement.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpectralConfinement

/-! # A uniform L² bound modulo the smooth kernel -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpectralConfinement

open Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
open Set

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A : V →ₗ[ℝ] V}

/-- Local finiteness separates zero from all other spectral values. -/
theorem nonzero_gap (R : Resolution A) : ∃ K > 0, ∀ i, R.value i ≠ 0 → K ≤ |R.value i| := by
  classical
  let S := (R.finite 1).toFinset.filter fun i => R.value i ≠ 0
  let T := insert (1:ℝ) (S.image fun i => |R.value i|)
  have hT : T.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
  have hp : ∀ t ∈ T, 0 < t := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact zero_lt_one
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    exact abs_pos.mpr (Finset.mem_filter.mp hi).2
  refine ⟨T.min' hT,hp _ (T.min'_mem hT),fun i hi => ?_⟩
  by_cases h : |R.value i| ≤ 1
  · apply T.min'_le
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨i,Finset.mem_filter.mpr ⟨(R.finite 1).mem_toFinset.mpr h,hi⟩,rfl⟩)
  · exact (T.min'_le 1 (Finset.mem_insert_self ..)).trans (le_of_not_ge h)

/-- The kernel of the diagonalizable self-adjoint operator lies in its finite zero band. -/
theorem finite_kernel (R : Resolution A) (hA : A.IsSymmetric) : FiniteDimensional ℝ A.ker := by
  let S := band A ({0} : Set ℝ)
  let : FiniteDimensional ℝ S := R.finite_band hA (R := 0) (fun e (he : e = 0) => by simp [he])
  apply Submodule.finiteDimensional_of_le (S₂ := S)
  intro v hv
  apply Submodule.subset_span
  exact ⟨0,rfl,by simpa only [zero_smul] using (LinearMap.mem_ker.mp hv)⟩

/-- The normalized representative of a whole trajectory obeys a common bound
depending on its forcing and the operator, independently of its initial bound. -/
theorem uniform_mod_kernel (R : Resolution A) (hA : A.IsSymmetric) :
    ∃ K > 0, ∀ (u f : ℝ → V) (B : ℝ),
      (∀ v t, HasDerivAt (fun s => inner ℝ v (u s)) (inner ℝ v (-A (u t) + f t)) t) →
      (∀ t, ‖f t‖ ≤ B) →
      (∃ C, ∀ t, ∃ z, A z = 0 ∧ ‖u t-z‖ ≤ C) →
      ∀ t, ∃ z, A z = 0 ∧ u t-z ∈ A.kerᗮ ∧ ‖u t-z‖^2 ≤ 2*B^2/K^2 := by
  classical
  let := finite_kernel R hA
  obtain ⟨K,hK,gap⟩ := nonzero_gap R
  refine ⟨K,hK,fun u f B ode hf hu t => ?_⟩
  let z := A.ker.starProjection (u t)
  have zker : A z = 0 := A.ker.starProjection_apply_mem (u t)
  have perp : u t-z ∈ A.kerᗮ := A.ker.sub_starProjection_mem_orthogonal (u t)
  refine ⟨z,zker,perp,?_⟩
  let c (i : R.Index) := inner ℝ (R.vector i) (u t-z)
  have value_zero (i) (hi : R.value i = 0) : c i = 0 := by
    apply perp
    change A (R.vector i) = 0
    rw [R.eigen,hi,zero_smul]
  have value_nonzero (i) (hi : R.value i ≠ 0) : c i = inner ℝ (R.vector i) (u t) := by
    dsimp only [c]
    rw [inner_sub_right,R.orthogonal_eigen hA (v := z) (e := 0) (by simpa using zker) hi,sub_zero]
  have H := R.parseval (u t-z)
  rw [← H.tsum_eq]
  apply H.summable.tsum_le_of_sum_le
  intro F
  let G := F.filter (fun i => R.value i ≠ 0)
  have drop : ∑ i ∈ G, (c i)^2 = ∑ i ∈ F, (c i)^2 := by
    apply Finset.sum_filter_of_ne
    intro i _ h hi
    exact h (by rw [value_zero i hi]; norm_num)
  change ∑ i ∈ F, (c i)^2 ≤ _
  rw [← drop]
  calc
    _ = ∑ i ∈ G, (inner ℝ (R.vector i) (u t))^2 := Finset.sum_congr rfl fun i hi => by
      rw [value_nonzero i (Finset.mem_filter.mp hi).2]
    _ ≤ _ := high_modes R hA u f G hK (fun i hi => gap i (Finset.mem_filter.mp hi).2)
      (fun i _ => ode (R.vector i)) hf hu t

/-- The kernel components at two times drift by at most the time difference
times the forcing bound. Both centers are characterized by orthogonality. -/
theorem kernel_center_drift (hA : A.IsSymmetric) (u f : ℝ → V) {B : ℝ}
    (ode : ∀ v t, HasDerivAt (fun s => inner ℝ v (u s)) (inner ℝ v (-A (u t) + f t)) t)
    (hf : ∀ t, ‖f t‖ ≤ B) {s t : ℝ} {z w : V} (hz : A z = 0) (hw : A w = 0)
    (ps : u s-z ∈ A.kerᗮ) (pt : u t-w ∈ A.kerᗮ) :
    ‖z-w‖ ≤ B*|s-t| := by
  let v := z-w
  have zero : A v = 0 := by simp only [v,map_sub,hz,hw,sub_self]
  have hd (r : ℝ) : HasDerivAt (fun x => inner ℝ v (u x)) (inner ℝ v (f r)) r := by
    simpa only [inner_add_right,inner_neg_right,← hA v (u r),zero,inner_zero_left,neg_zero,zero_add]
      using ode v r
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt) (fun x _ =>
      (norm_inner_le_norm v (f x)).trans (mul_le_mul_of_nonneg_left (hf x) (norm_nonneg v)))
    (x := t) (y := s) trivial trivial
  have ls := ps v (LinearMap.mem_ker.mpr zero)
  have lt := pt v (LinearMap.mem_ker.mpr zero)
  rw [inner_sub_right,sub_eq_zero] at ls lt
  change ‖inner ℝ v (u s) - inner ℝ v (u t)‖ ≤ _ at h
  rw [ls,lt,← inner_sub_right,show z-w = v from rfl,real_inner_self_eq_norm_sq,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs,mul_assoc] at h
  by_cases hv : ‖v‖ = 0
  · change ‖v‖ ≤ _
    rw [hv]
    exact mul_nonneg ((norm_nonneg _).trans (hf 0)) (abs_nonneg _)
  · rw [sq] at h
    exact (le_of_mul_le_mul_left h (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)))

/-- On a whole trajectory the nonzero modes stay in a fixed ball, and the
zero modes move at bounded speed. This controls displacement in a fixed gauge. -/
theorem uniform_displacement (R : Resolution A) (hA : A.IsSymmetric) :
    ∃ K > 0, ∀ (u f : ℝ → V) (B : ℝ),
      (∀ v t, HasDerivAt (fun s => inner ℝ v (u s)) (inner ℝ v (-A (u t) + f t)) t) →
      (∀ t, ‖f t‖ ≤ B) → (∃ C, ∀ t, ∃ z, A z = 0 ∧ ‖u t-z‖ ≤ C) →
      ∀ s t, ‖u s-u t‖ ≤ 2*Real.sqrt (2*B^2/K^2) + B*|s-t| := by
  obtain ⟨K,hK,conf⟩ := uniform_mod_kernel R hA
  refine ⟨K,hK,fun u f B ode hf hu s t => ?_⟩
  obtain ⟨z,hz,pz,nz⟩ := conf u f B ode hf hu s
  obtain ⟨w,hw,pw,nw⟩ := conf u f B ode hf hu t
  have h := kernel_center_drift hA u f ode hf hz hw pz pw
  calc
    ‖u s-u t‖ = ‖((u s-z)+(z-w))-(u t-w)‖ := by congr 1; abel
    _ ≤ (‖u s-z‖+‖z-w‖)+‖u t-w‖ := (norm_sub_le ..).trans (add_le_add (norm_add_le ..) (le_refl _))
    _ ≤ _ := by linarith only [h,Real.le_sqrt_of_sq_le nz,Real.le_sqrt_of_sq_le nw]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpectralConfinement
