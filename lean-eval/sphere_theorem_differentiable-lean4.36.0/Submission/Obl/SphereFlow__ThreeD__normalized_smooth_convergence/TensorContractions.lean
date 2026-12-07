import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ParallelLinear

/-! Parallel permutation and contraction of covariant tensor indices. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

universe u

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι κ : Type u} [Fintype ι] [Fintype κ]

theorem bundleD_twice_prolonged
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (H : (ι × (ι × κ)) → R) (m i j : ι) (a : κ) :
    bundleD d (prolongedConnection (prolongedConnection A Γ) Γ) m H (i,(j,a)) =
      bundleD2 d A Γ m (fun i j a => H (i,(j,a))) i j a := by
  rw [show H = Function.uncurry (fun i p => H (i,p)) from rfl, bundleD_prolonged]
  simp only [bundleD1, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (fun p => H (i,p)) = Function.uncurry (fun j a => H (i,(j,a))) from rfl,
    bundleD_prolonged]
  simp only [bundleD1, bundleD2, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Function.uncurry]
  ring

open Classical in
noncomputable def traceTwoCoeff (P : ι → ι → R) (a : κ) (p : ι × (ι × κ)) : R :=
  if a = p.2.2 then P p.1 p.2.1 else 0

theorem traceTwoCoeff_apply (P : ι → ι → R) (H : (ι × (ι × κ)) → R) (a : κ) :
    arrayLinear (traceTwoCoeff P) H a = ∑ i, ∑ j, P i j * H (i,(j,a)) := by
  classical
  simp only [arrayLinear, traceTwoCoeff, Fintype.sum_prod_type, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true]

theorem traceTwoCoeff_parallel
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k)) :
    IsParallelLinear d (prolongedConnection (prolongedConnection A Γ) Γ) A (traceTwoCoeff P) := by
  intro m H
  have hl : arrayLinear (traceTwoCoeff P) H =
      ∑ i, ∑ j, P i j • (fun a => H (i,(j,a))) := by
    funext a
    simp only [traceTwoCoeff_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hl]
  funext a
  rw [bundleD_contraction d A Γ P hP]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, traceTwoCoeff_apply,
    bundleD_twice_prolonged]

noncomputable def traceTwoOperation
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (good : (R →ₐ[ℝ] ℝ) → Prop)
    (hP0 : ∀ φ, good φ → ∀ i j, |φ (P i j)| ≤ 1) :
    BoundedParallelLinear d (prolongedConnection (prolongedConnection A Γ) Γ) A good where
  coeff := traceTwoCoeff P
  parallel := traceTwoCoeff_parallel d A Γ P hP
  bound := 1
  bound_nonneg := by norm_num
  coeff_bound φ hφ a p := by
    classical
    simp only [traceTwoCoeff]
    split_ifs
    · exact hP0 φ hφ p.1 p.2.1
    · simp

open Classical in
noncomputable def swapTwoCoeff (p q : ι × (ι × κ)) : R :=
  if q = (p.2.1,(p.1,p.2.2)) then 1 else 0

theorem swapTwoCoeff_apply (H : (ι × (ι × κ)) → R) (i j : ι) (a : κ) :
    arrayLinear (swapTwoCoeff (R := R)) H (i,(j,a)) = H (j,(i,a)) := by
  classical
  simp [arrayLinear, swapTwoCoeff]

theorem swapTwoCoeff_parallel
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) :
    IsParallelLinear d (prolongedConnection (prolongedConnection A Γ) Γ)
      (prolongedConnection (prolongedConnection A Γ) Γ) (swapTwoCoeff (R := R)) := by
  intro m H
  have hl : arrayLinear (swapTwoCoeff (R := R)) H = (fun p => H (p.2.1,(p.1,p.2.2))) := by
    funext ⟨i,j,a⟩
    exact swapTwoCoeff_apply H i j a
  funext ⟨i,j,a⟩
  rw [hl, bundleD_twice_prolonged, swapTwoCoeff_apply, bundleD_twice_prolonged]
  simp only [bundleD2, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  ring

noncomputable def swapTwoOperation
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (good : (R →ₐ[ℝ] ℝ) → Prop) :
    BoundedParallelLinear d (prolongedConnection (prolongedConnection A Γ) Γ)
      (prolongedConnection (prolongedConnection A Γ) Γ) good where
  coeff := swapTwoCoeff
  parallel := swapTwoCoeff_parallel d A Γ
  bound := 1
  bound_nonneg := by norm_num
  coeff_bound φ hφ p q := by
    classical
    simp only [swapTwoCoeff]
    split_ifs <;> simp

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
