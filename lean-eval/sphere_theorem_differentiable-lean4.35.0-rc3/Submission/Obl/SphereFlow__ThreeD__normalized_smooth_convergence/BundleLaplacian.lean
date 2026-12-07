import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.BundleCalculus

/-! Linearity of the rough Laplacian and multiplication by a parallel tensor. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem bundleD_real_smul (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R)
    (i : ι) (r : ℝ) (u : κ → R) :
    bundleD d A i (r • u) = r • bundleD d A i u := by
  ext a
  simp only [bundleD, Pi.smul_apply, Derivation.map_smul, mul_smul_comm,
    ← smul_sum, smul_add]

theorem bundleLap_sub (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (P : ι → ι → R) (u v : κ → R) :
    bundleLap d A Γ P (u-v) = bundleLap d A Γ P u - bundleLap d A Γ P v := by
  unfold bundleLap
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  simp only [bundleD_sub, smul_sub, sum_sub_distrib]
  module

theorem bundleLap_real_smul (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (P : ι → ι → R) (r : ℝ) (u : κ → R) :
    bundleLap d A Γ P (r • u) = r • bundleLap d A Γ P u := by
  simp only [bundleLap, bundleD_real_smul, smul_comm (P _ _) r,
    smul_comm (Γ _ _ _) r, ← smul_sum, ← smul_sub]

theorem bundleLap_parallel_mul (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (u : κ → R) (hu : ∀ i, bundleD d A i u = 0) (f : R) :
    bundleLap d A Γ P (f • u) = scalarLap d Γ P f • u := by
  simp only [bundleLap, bundleD_smul, hu, smul_zero, add_zero,
    scalarLap, sum_smul, sub_smul, mul_smul]

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
