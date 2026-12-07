import Submission.Obl.Root.WeakJacobianCalculus
import Submission.Obl.Root.WeakHessianSymmetry
import Submission.Obl.Root.WeakSpectralChain

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "Sym" => selfAdjoint Mat
local notation "e" => fun r : Fin m => (PiLp.single 2 r (1 : ℝ) : E)

open WeakL2Derivative GaussianH1Duality
open Submission.Lib.GaussianTransport GaussianMatrixSmooth
open Submission.Obl.Entropy__c1_bounded_matrix_calculus

/-- Uniqueness of weak derivatives identifies the Jacobian calculus with the
spectral derivative induced by any chosen parameter chain. -/
theorem jacobian_spectral_chain {A : E → Sym} {Z : Fin m → E → Sym} {S : Set Sym}
    (hchain : ∀ r, HasSmoothWeakChain A (Z r) S (e r))
    {J : E → Mat} (C : WeakJacobianCalculus J)
    (hJA : J =ᵐ[γ] (fun x => cfc gaussianHazard (A x : Mat))) :
    ∀ᵐ x ∂γ, WeakSpectralSurplus.ChainAt (A x).property gaussianHazard
      (fun r => (Z r x : Mat)) (fun r => C.derivative r x) := by
  let D : Fin m → E → Mat := fun r x => spectralDerivative (A x).property gaussianHazard (Z r x : Mat)
  have hc (r i j : Fin m) := (hchain r).cfc_entry
    (contDiff_gaussianHazard.differentiable (by simp)) contDiff_selfAdjoint_gaussianHazard i j
  have hw (i j : Fin m) : HasWeakGradient (fun x => cfc gaussianHazard (A x : Mat) i j)
      (fun r x => D r x i j) := weakGradient_of_directional (fun r => (hc r i j).2)
  have he (r i j : Fin m) : (fun x => C.derivative r x i j) =ᵐ[γ] (fun x => D r x i j) :=
    weak_gradient_unique (hJA.mono fun x hx => congrArg (fun M : Mat => M i j) hx)
      (C.weak i j) (hw i j) (fun r => C.memLp r i j) (fun r => (hc r i j).1) r
  have hall : ∀ᵐ x ∂γ, ∀ r i j, C.derivative r x i j=D r x i j :=
    ae_all_iff.mpr fun r => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => he r i j
  filter_upwards [hall] with x hx
  intro r i j
  have hm : C.derivative r x=D r x := by ext i j; exact hx r i j
  dsimp only
  rw [hm]
  simpa only [D,Unitary.conjStarAlgAut_symm_apply,Unitary.coe_star,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
    spectralDerivative_eigenbasis (A x).property gaussianHazard (Z r x : Mat) i j

end Submission.Obl.Root
