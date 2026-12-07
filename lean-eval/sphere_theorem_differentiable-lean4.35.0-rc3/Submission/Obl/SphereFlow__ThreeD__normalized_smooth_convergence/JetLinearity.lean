import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.JetComponents
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.BundleLaplacian

/-! Linear identities are preserved under iterated covariant differentiation. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

universe u

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι κ : Type u} [Fintype ι] [Fintype κ]

theorem jetSection_add (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R)
    (Γ : ι → ι → ι → R) (u v : κ → R) :
    ∀ k, jetSection d A Γ (u+v) k = jetSection d A Γ u k + jetSection d A Γ v k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    funext p
    simp only [jetSection, ih, bundleD_add, Pi.add_apply]

theorem jetSection_real_smul (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R)
    (Γ : ι → ι → ι → R) (r : ℝ) (u : κ → R) :
    ∀ k, jetSection d A Γ (r • u) k = r • jetSection d A Γ u k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    funext p
    simp only [jetSection, ih, bundleD_real_smul, Pi.smul_apply]

theorem parallelLinear_eigen_slice
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (L : κ → κ → R) (hL : IsParallelLinear d A A L)
    (u : κ → R) (r : ℝ) (hu : arrayLinear L u = r • u)
    (k : ℕ) (v : Fin k → ι) (a : κ) :
    arrayLinear L (fun b => jetSection d A Γ u k (jetIndexAt v b)) a =
      r • jetSection d A Γ u k (jetIndexAt v a) := by
  rw [← linearJetCoeff_slice_apply, ← parallelLinear_jetSection hL Γ u,
    hu, jetSection_real_smul]
  rfl

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
