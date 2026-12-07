import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ParallelBilinear
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.BundleLaplacian

/-! Sums and constant multiples of parallel bilinear contractions. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

universe u

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι κ μ ν : Type u} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem arrayBilinear_coeff_add (C D : ν → κ → μ → R) (u : κ → R) (v : μ → R) :
    arrayBilinear (C+D) u v = arrayBilinear C u v + arrayBilinear D u v := by
  funext c
  simp only [arrayBilinear, Pi.add_apply, add_mul, sum_add_distrib]

theorem arrayBilinear_coeff_real_smul (r : ℝ) (C : ν → κ → μ → R)
    (u : κ → R) (v : μ → R) :
    arrayBilinear (r • C) u v = r • arrayBilinear C u v := by
  funext c
  simp only [arrayBilinear, Pi.smul_apply, smul_mul_assoc, ← smul_sum]

theorem IsParallelBilinear.add
    {d : ι → Derivation ℝ R R} {A : ι → κ → κ → R} {B : ι → μ → μ → R}
    {D : ι → ν → ν → R} {C E : ν → κ → μ → R}
    (hC : IsParallelBilinear d A B D C) (hE : IsParallelBilinear d A B D E) :
    IsParallelBilinear d A B D (C+E) := by
  intro i u v
  simp only [arrayBilinear_coeff_add, bundleD_add]
  rw [hC i u v, hE i u v]
  abel

theorem IsParallelBilinear.real_smul
    {d : ι → Derivation ℝ R R} {A : ι → κ → κ → R} {B : ι → μ → μ → R}
    {D : ι → ν → ν → R} {C : ν → κ → μ → R}
    (hC : IsParallelBilinear d A B D C) (r : ℝ) :
    IsParallelBilinear d A B D (r • C) := by
  intro i u v
  simp only [arrayBilinear_coeff_real_smul, bundleD_real_smul]
  rw [hC i u v, smul_add]

noncomputable def BoundedParallelBilinear.add
    {d : ι → Derivation ℝ R R} {A : ι → κ → κ → R} {B : ι → μ → μ → R}
    {D : ι → ν → ν → R} {good : (R →ₐ[ℝ] ℝ) → Prop}
    (C E : BoundedParallelBilinear d A B D good) : BoundedParallelBilinear d A B D good where
  coeff := C.coeff + E.coeff
  parallel := C.parallel.add E.parallel
  bound := C.bound + E.bound
  bound_nonneg := add_nonneg C.bound_nonneg E.bound_nonneg
  coeff_bound φ hφ c a b := by
    simp only [Pi.add_apply, map_add]
    exact (abs_add_le _ _).trans (add_le_add (C.coeff_bound φ hφ c a b) (E.coeff_bound φ hφ c a b))

noncomputable def BoundedParallelBilinear.scale
    {d : ι → Derivation ℝ R R} {A : ι → κ → κ → R} {B : ι → μ → μ → R}
    {D : ι → ν → ν → R} {good : (R →ₐ[ℝ] ℝ) → Prop}
    (C : BoundedParallelBilinear d A B D good) (r : ℝ) : BoundedParallelBilinear d A B D good where
  coeff := r • C.coeff
  parallel := C.parallel.real_smul r
  bound := |r| * C.bound
  bound_nonneg := mul_nonneg (abs_nonneg _) C.bound_nonneg
  coeff_bound φ hφ c a b := by
    simp only [Pi.smul_apply, map_smul, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (C.coeff_bound φ hφ c a b) (abs_nonneg r)

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
