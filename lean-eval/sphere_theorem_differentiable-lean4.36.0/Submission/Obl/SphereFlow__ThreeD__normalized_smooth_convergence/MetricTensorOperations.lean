import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TensorContractions
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.BundleLaplacian

/-! Parallel scalar multiplication and insertion of the metric tensor. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

universe u

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι κ : Type u} [Fintype ι] [Fintype κ]

open Classical in
noncomputable def scalarIdentityCoeff (r : ℝ) (a b : κ) : R :=
  if a = b then r • (1:R) else 0

theorem scalarIdentityCoeff_apply (r : ℝ) (u : κ → R) :
    arrayLinear (scalarIdentityCoeff r) u = r • u := by
  classical
  funext a
  simp [arrayLinear, scalarIdentityCoeff, smul_mul_assoc]

noncomputable def scalarIdentityOperation
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R)
    (good : (R →ₐ[ℝ] ℝ) → Prop) (r : ℝ) : BoundedParallelLinear d A A good where
  coeff := scalarIdentityCoeff r
  parallel i u := by simp only [scalarIdentityCoeff_apply, bundleD_real_smul]
  bound := |r|
  bound_nonneg := abs_nonneg r
  coeff_bound φ hφ a b := by
    classical
    simp only [scalarIdentityCoeff]
    split_ifs <;> simp [map_smul]

open Classical in
noncomputable def metricInsertCoeff (g : ι → ι → R) (p : ι × (ι × κ)) (a : κ) : R :=
  if p.2.2 = a then g p.1 p.2.1 else 0

theorem metricInsertCoeff_apply (g : ι → ι → R) (u : κ → R) (i j : ι) (a : κ) :
    arrayLinear (metricInsertCoeff g) u (i,(j,a)) = g i j * u a := by
  classical
  simp [arrayLinear, metricInsertCoeff]

theorem metricInsertCoeff_parallel
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (g : ι → ι → R)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j)) :
    IsParallelLinear d A (prolongedConnection (prolongedConnection A Γ) Γ) (metricInsertCoeff g) := by
  intro m u
  have he : arrayLinear (metricInsertCoeff g) u = (fun p => g p.1 p.2.1 * u p.2.2) := by
    funext ⟨i,j,a⟩
    exact metricInsertCoeff_apply g u i j a
  funext ⟨i,j,a⟩
  rw [he, bundleD_twice_prolonged, metricInsertCoeff_apply]
  change (bundleD d A m (g i j • u) - ∑ k, Γ k m i • (g k j • u) -
    ∑ k, Γ k m j • (g i k • u)) a = g i j * bundleD d A m u a
  rw [bundleD_smul]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    hmet, sum_add_distrib, sum_mul, add_mul]
  simp only [mul_assoc, mul_left_comm, mul_comm]
  ring

noncomputable def metricInsertOperation
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (g : ι → ι → R)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (good : (R →ₐ[ℝ] ℝ) → Prop) (hg0 : ∀ φ, good φ → ∀ i j, |φ (g i j)| ≤ 1) :
    BoundedParallelLinear d A (prolongedConnection (prolongedConnection A Γ) Γ) good where
  coeff := metricInsertCoeff g
  parallel := metricInsertCoeff_parallel d A Γ g hmet
  bound := 1
  bound_nonneg := by norm_num
  coeff_bound φ hφ p a := by
    classical
    simp only [metricInsertCoeff]
    split_ifs
    · exact hg0 φ hφ p.1 p.2.1
    · simp

open Classical in
noncomputable def transposeTwoCoeff (p q : ι × ι) : R :=
  if q = (p.2,p.1) then 1 else 0

theorem transposeTwoCoeff_apply (U : (ι × ι) → R) (i j : ι) :
    arrayLinear (transposeTwoCoeff (R := R)) U (i,j) = U (j,i) := by
  classical
  simp [arrayLinear, transposeTwoCoeff]

theorem transposeTwoCoeff_parallel (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R) :
    IsParallelLinear d (covTwoConnection Γ) (covTwoConnection Γ) (transposeTwoCoeff (R := R)) := by
  intro m U
  have he : arrayLinear (transposeTwoCoeff (R := R)) U = Function.uncurry (fun i j => U (j,i)) := by
    funext ⟨i,j⟩
    exact transposeTwoCoeff_apply U i j
  funext ⟨i,j⟩
  rw [he, covTwo_derivative, transposeTwoCoeff_apply]
  change d m (U (j,i)) - (∑ k, Γ k m i * U (j,k)) - (∑ k, Γ k m j * U (k,i)) =
    bundleD d (covTwoConnection Γ) m (Function.uncurry (fun i j => U (i,j))) (j,i)
  rw [covTwo_derivative]
  ring

noncomputable def transposeTwoOperation
    (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R) (good : (R →ₐ[ℝ] ℝ) → Prop) :
    BoundedParallelLinear d (covTwoConnection Γ) (covTwoConnection Γ) good where
  coeff := transposeTwoCoeff
  parallel := transposeTwoCoeff_parallel d Γ
  bound := 1
  bound_nonneg := by norm_num
  coeff_bound φ hφ p q := by
    classical
    simp only [transposeTwoCoeff]
    split_ifs <;> simp

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
