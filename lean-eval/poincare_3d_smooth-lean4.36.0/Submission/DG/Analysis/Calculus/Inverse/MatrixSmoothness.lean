-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Matrix/Determinant.lean, DifferentialGeometry/Analysis/Calculus/Inverse/MatrixSmoothness.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Matrix.Normed
import Submission.DG.Analysis.Integration.Measure.Jacobian.Derivative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Matrix/Determinant.lean ======
section


noncomputable section

open scoped ContDiff Matrix.Norms.Elementwise

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem contDiff_det {𝕜 R : Type*} [NontriviallyNormedField 𝕜]
    [NormedCommRing R] [NormedAlgebra 𝕜 R] {n : ℕ∞ω} :
    ContDiff 𝕜 n (det : Matrix ι ι R → R) := by
  change ContDiff 𝕜 n (fun A : Matrix ι ι R => A.det)
  simp_rw [det_apply']
  refine ContDiff.sum fun σ _ => ?_
  exact contDiff_const.mul (contDiff_prod fun i _ =>
    contDiff_pi.mp (contDiff_pi.mp contDiff_id (σ i)) i)

theorem fderiv_det_apply (A B : Matrix ι ι ℝ) :
    fderiv ℝ det A B = trace (adjugate A * B) := by
  have hline : HasDerivAt (fun t : ℝ => A + t • B) B 0 := by
    exact (((hasDerivAt_id (0 : ℝ)).smul_const B).const_add A).congr_deriv (one_smul ℝ B)
  have hchain := (contDiff_det (𝕜 := ℝ) (n := 1)).differentiable (by simp) A
    |>.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hdet := DifferentialGeometry.Integral.Measure.hasDerivAt_det_eq_trace_adjugate_mul
    (fun t : ℝ => A + t • B) B 0
    (fun i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp hline i) j)
  exact (hchain.unique hdet).trans
    (congrArg (fun C : Matrix ι ι ℝ => trace (adjugate C * B))
      (show A + (0 : ℝ) • B = A by simp))

theorem fderiv_sqrt_det_apply (A B : Matrix ι ι ℝ) (hpos : 0 < A.det) :
    fderiv ℝ (fun C : Matrix ι ι ℝ => Real.sqrt C.det) A B =
      (1 / 2) * trace (A⁻¹ * B) * Real.sqrt A.det := by
  have hline : HasDerivAt (fun t : ℝ => A + t • B) B 0 := by
    exact (((hasDerivAt_id (0 : ℝ)).smul_const B).const_add A).congr_deriv (one_smul ℝ B)
  have houter := (contDiff_det (𝕜 := ℝ) (n := 1)).contDiffAt.sqrt hpos.ne'
  have hchain := houter.differentiableAt (by simp)
    |>.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hdet := DifferentialGeometry.Integral.Measure.hasDerivAt_sqrt_det_eq_half_trace_inv_mul
    (fun t : ℝ => A + t • B) B 0
    (fun i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp hline i) j) (by simpa using hpos)
  exact (hchain.unique hdet).trans
    (congrArg (fun C : Matrix ι ι ℝ => (1 / 2) * trace (C⁻¹ * B) * Real.sqrt C.det)
      (show A + (0 : ℝ) • B = A by simp))

theorem iteratedDeriv_two_sqrt_det_of_deriv_eq_zero
    {G : ℝ → Matrix ι ι ℝ} {t : ℝ} (hG : ContDiffAt ℝ 2 G t)
    (hzero : deriv G t = 0) (hpos : 0 < (G t).det) :
    iteratedDeriv 2 (fun s => Real.sqrt (G s).det) t =
      (1 / 2) * trace ((G t)⁻¹ * iteratedDeriv 2 G t) * Real.sqrt (G t).det := by
  have houter := (contDiff_det (𝕜 := ℝ) (n := 2)).contDiffAt.sqrt hpos.ne'
  have h := iteratedDeriv_vcomp_two houter hG
  let B := iteratedFDeriv ℝ 2 (fun C : Matrix ι ι ℝ => Real.sqrt C.det) (G t)
  have hvanish : B (fun _ => deriv G t) = 0 :=
    (congrArg (fun v : Matrix ι ι ℝ => B (fun _ => v)) hzero).trans B.map_zero
  refine h.trans ?_
  exact (congrArg (fun v : ℝ =>
    v + fderiv ℝ (fun C : Matrix ι ι ℝ => Real.sqrt C.det) (G t) (iteratedDeriv 2 G t))
    hvanish).trans ((zero_add _).trans (fderiv_sqrt_det_apply _ _ hpos))

end Matrix
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Matrix/Determinant.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/Inverse/MatrixSmoothness.lean ======
section


noncomputable section

open scoped ContDiff

namespace DifferentialGeometry
namespace Analysis

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

open scoped Matrix.Norms.Elementwise in
theorem contDiff_det_of_entries (N : X → Matrix (Fin n) (Fin n) ℝ)
    (hN : ∀ a b : Fin n, ContDiff ℝ ∞ (fun x => N x a b)) :
    ContDiff ℝ ∞ (fun x => (N x).det) := by
  exact (Matrix.contDiff_det (𝕜 := ℝ) (n := ∞)).comp
    (contDiff_pi.mpr fun i => contDiff_pi.mpr (hN i))

theorem contDiff_adjugate_of_entries (N : X → Matrix (Fin n) (Fin n) ℝ)
    (hN : ∀ a b : Fin n, ContDiff ℝ ∞ (fun x => N x a b)) (k l : Fin n) :
    ContDiff ℝ ∞ (fun x => (N x).adjugate k l) := by
  classical
  simp_rw [Matrix.adjugate_apply]
  refine contDiff_det_of_entries (fun x => (N x).updateRow l (Pi.single k 1)) (fun a b => ?_)
  rcases eq_or_ne a l with h | h
  · subst h
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simp only [Matrix.updateRow_ne h]
    exact hN a b

theorem contDiffAt_inv_of_entries (N : X → Matrix (Fin n) (Fin n) ℝ)
    (hN : ∀ a b : Fin n, ContDiff ℝ ∞ (fun x => N x a b)) {x₀ : X} (hx₀ : (N x₀).det ≠ 0)
    (k l : Fin n) :
    ContDiffAt ℝ ∞ (fun x => (N x)⁻¹ k l) x₀ := by
  have hcongr : (fun x => (N x)⁻¹ k l) = fun x => ((N x).det)⁻¹ * (N x).adjugate k l := by
    funext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [hcongr]
  exact ((contDiff_det_of_entries N hN).contDiffAt.inv hx₀).mul
    (contDiff_adjugate_of_entries N hN k l).contDiffAt

end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Inverse/MatrixSmoothness.lean ======
