-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Tensor/LinearAlgebra/RankOneBilinear.lean, DifferentialGeometry/Analysis/Calculus/Derivative/RankOneContraction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Tensor/LinearAlgebra/RankOneBilinear.lean ======
section


open scoped BigOperators

namespace LinearMap

theorem sum_smul_apply_eq_sum_coordinates
    {R M N P ι ι' κ : Type*} [CommSemiring R]
    [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
    [Module R M] [Module R N] [Module R P] [Fintype ι] [Fintype ι']
    (H : M →ₗ[R] N →ₗ[R] P) (e : Module.Basis ι R M) (f : Module.Basis ι' R N)
    (s : Finset κ) (a : κ → R) (v : κ → M) (w : κ → N) (C : ι → ι' → R)
    (hC : ∀ i j, C i j = ∑ k ∈ s, a k * e.repr (v k) i * f.repr (w k) j) :
    (∑ k ∈ s, a k • H (v k) (w k)) = ∑ i, ∑ j, C i j • H (e i) (f j) := by
  have hexpand (x : M) (y : N) :
      H x y = ∑ i, ∑ j, e.repr x i • f.repr y j • H (e i) (f j) := by
    rw [← sum_repr_mul_repr_mul e f (B := H) x y]
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    apply Finset.sum_congr rfl
    intro i hi
    exact Finsupp.sum_fintype _ _ (fun _ => by simp)
  calc
    (∑ k ∈ s, a k • H (v k) (w k)) =
        ∑ k ∈ s, ∑ i, ∑ j,
          (a k * e.repr (v k) i * f.repr (w k) j) • H (e i) (f j) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hexpand (v k) (w k)]
      simp only [Finset.smul_sum, smul_smul, mul_assoc]
    _ = ∑ i, ∑ j,
        (∑ k ∈ s, a k * e.repr (v k) i * f.repr (w k) j) • H (e i) (f j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_smul]
    _ = ∑ i, ∑ j, C i j • H (e i) (f j) := by
      simp_rw [← hC]

end LinearMap
end
-- ====== end DifferentialGeometry/Tensor/LinearAlgebra/RankOneBilinear.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/Derivative/RankOneContraction.lean ======
section


open scoped BigOperators

namespace ContinuousLinearMap

theorem sum_mul_apply_diagonal_eq_sum_coordinates
    {𝕜 E ι κ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
    (H : E →L[𝕜] E →L[𝕜] 𝕜) (e : Module.Basis ι 𝕜 E)
    (s : Finset κ) (a : κ → 𝕜) (v : κ → E) (C : ι → ι → 𝕜)
    (hC : ∀ i j, C i j = ∑ k ∈ s, a k * e.repr (v k) i * e.repr (v k) j) :
    (∑ k ∈ s, a k * H (v k) (v k)) = ∑ i, ∑ j, C i j * H (e i) (e j) := by
  simpa only [smul_eq_mul, toLinearMap₁₂_apply_apply_apply] using
    H.toLinearMap₁₂.sum_smul_apply_eq_sum_coordinates e e s a v v C hC

end ContinuousLinearMap

namespace DifferentialGeometry.Analysis.Calculus

theorem sum_mul_iteratedFDeriv_two_diagonal_eq_sum_coordinates
    {𝕜 E ι κ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
    (u : E → 𝕜) (x : E) (e : Module.Basis ι 𝕜 E)
    (s : Finset κ) (a : κ → 𝕜) (v : κ → E) (C : ι → ι → 𝕜)
    (hC : ∀ i j, C i j = ∑ k ∈ s, a k * e.repr (v k) i * e.repr (v k) j) :
    (∑ k ∈ s, a k * iteratedFDeriv 𝕜 2 u x ![v k, v k]) =
      ∑ i, ∑ j, C i j * iteratedFDeriv 𝕜 2 u x ![e i, e j] := by
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using
    ContinuousLinearMap.sum_mul_apply_diagonal_eq_sum_coordinates
      (fderiv 𝕜 (fderiv 𝕜 u) x) e s a v C hC

end DifferentialGeometry.Analysis.Calculus
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Derivative/RankOneContraction.lean ======
