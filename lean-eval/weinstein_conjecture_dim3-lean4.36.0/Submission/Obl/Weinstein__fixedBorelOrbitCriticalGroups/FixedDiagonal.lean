-- Adapted from this LOT tree, o064/x0160 at 021555a, FixedDiagonal.lean.
-- Adapted from this LOT tree, o060/x0158 at 1236e5e, FixedDiagonal.lean.
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedSignature
import Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.SpinorSigns
import Mathlib.LinearAlgebra.QuadraticForm.Real

/-! # Equivariant signed coordinates and the index at a fixed critical field -/

noncomputable section
namespace Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.FixedDiagonal

open Submission.Lib.FiniteMorseApproximation
open Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedBlocks Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedSignature
open Module Set
open scoped ContDiff

variable {b c : ℕ}
private abbrev R (b : ℕ) := Fin b → ℝ
private abbrev Z (c : ℕ) := Fin c → ℂ

private theorem real_coordinates {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (Q : QuadraticForm ℝ W) {n : ℕ} (dim : finrank ℝ W = n) :
    ∃ w : Fin n → ℝ, (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧ Q.Equivalent (QuadraticMap.weightedSumSquares ℝ w) := by
  subst n
  exact Q.equivalent_one_zero_neg_one_weighted_sum_squared

/-- Independent real and complex linear changes of coordinates put the
fixed Hessian into signed diagonal form. Its real Morse index counts a
negative spinor coordinate twice. The statement also permits zero modes. -/
theorem signed_coordinates (f : State b c → ℝ) (hf : ContDiff ℝ ∞ f)
    (inv : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, f (rotate z x) = f x) (u : R b) :
    ∃ (eR : R b ≃L[ℝ] R b) (eC : Z c ≃L[ℂ] Z c) (w : Fin b → ℝ) (q : Fin c → ℝ),
      (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧ (∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) ∧
      (∀ v : State b c, Hess f (u,0) v v = (∑ i, w i * (eR v.1 i)^2) + ∑ i, q i * ‖eC v.2 i‖^2) ∧
      sigNeg (quadratic (Hess (fun y => f (y,0)) u)) = {i | w i < 0}.ncard ∧
      index f (u,0) = {i | w i < 0}.ncard + 2 * {i | q i < 0}.ncard := by
  let Q := quadratic (Hess (fun y => f (y,0)) u)
  have realDiag : ∃ w : Fin b → ℝ, (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧
      Q.Equivalent (QuadraticMap.weightedSumSquares ℝ w) := by
    exact real_coordinates Q (Module.finrank_fin_fun ℝ)
  obtain ⟨w,hw,⟨e⟩⟩ := realDiag
  let eR := e.toLinearEquiv.toContinuousLinearEquiv
  have rform (v : R b) : Hess (fun y => f (y,0)) u v v = ∑ i, w i * (eR v i)^2 := by
    change Q v = ∑ i, w i * (e v i)^2
    rw [← e.map_app,QuadraticMap.weightedSumSquares_apply]
    simp only [sq,smul_eq_mul]
  let H := EuclideanSpace ℂ (Fin c)
  let E : H ≃L[ℂ] Z c := EuclideanSpace.equiv (Fin c) ℂ
  let ER := E.toContinuousLinearMap.restrictScalars ℝ
  let g : H → ℝ := fun z => f (u,E z)
  have cs : ContDiff ℝ ∞ (fun z : Z c => f (u,z)) := hf.comp (contDiff_const.prodMk contDiff_id)
  have cg : ContDiff ℝ ∞ g := cs.comp ER.contDiff
  let B := Hess g 0
  let J : H →L[ℝ] H := (Complex.I • ContinuousLinearMap.id ℂ H).restrictScalars ℝ
  have equiv (v : H) : g (J v) = g v := by
    change f (u,E (Complex.I • v)) = _
    rw [map_smul]
    exact inv Complex.I Complex.norm_I (u,E v)
  have sym (v z : H) : B v z = B z v := cg.contDiffAt.isSymmSndFDerivAt (by simp) v z
  obtain ⟨eH,a,cf,_⟩ := SpinorSpectrum.diagonalize B sym
    (invariant_zero g cg J equiv) (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := c))
  obtain ⟨scale,q,hq,hscale⟩ := SpinorSpectrum.sign_coordinates a
  let eC := E.symm.trans (eH.toContinuousLinearEquiv.trans (E.trans scale.toContinuousLinearEquiv))
  have res : B = restrict ER (Hess (fun z => f (u,z)) 0) := by
    simpa [B,g,ER] using hessian_affine (fun z => f (u,z)) cs ER 0 0
  have cform (z : Z c) : Hess (fun x => f (u,x)) 0 z z = ∑ i, q i * ‖eC z i‖^2 := by
    have v := congrArg (fun A : H →L[ℝ] H →L[ℝ] ℝ => A (E.symm z) (E.symm z)) res
    change B (E.symm z) (E.symm z) = Hess (fun x => f (u,x)) 0 (E (E.symm z)) (E (E.symm z)) at v
    rw [E.apply_symm_apply] at v
    exact v.symm.trans ((cf (E.symm z)).trans (hscale (E (eH (E.symm z)))))
  have even (v : State b c) : f (v.1,-v.2) = f v := by
    simpa [rotate] using inv (-1) (by simp) v
  have diag (v : State b c) : Hess f (u,0) v v =
      (∑ i, w i * (eR v.1 i)^2) + ∑ i, q i * ‖eC v.2 i‖^2 :=
    (split_fixed f hf even u v v).trans (congrArg₂ (·+·) (rform v.1) (cform v.2))
  exact ⟨eR,eC,w,q,hw,hq,diag,QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨e⟩,index_diagonal f (u,0) eR.toLinearEquiv eC.toLinearEquiv w q diag⟩

/-- Nonsingular fixed orbits have signed coordinates with no zero weights. -/
theorem regular_coordinates (f : State b c → ℝ) (hf : ContDiff ℝ ∞ f)
    (inv : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, f (rotate z x) = f x) (u : R b) (reg : regularOrbit f (u,0)) :
    ∃ (eR : R b ≃L[ℝ] R b) (eC : Z c ≃L[ℂ] Z c) (w : Fin b → ℝ) (q : Fin c → ℝ),
      (∀ i, w i = -1 ∨ w i = 1) ∧ (∀ i, q i = -1 ∨ q i = 1) ∧
      (∀ x : State b c, Hess f (u,0) x x = (∑ i, w i * (eR x.1 i)^2) + ∑ i, q i * ‖eC x.2 i‖^2) ∧
      index f (u,0) = {i | w i < 0}.ncard + 2*{i | q i < 0}.ncard := by
  obtain ⟨eR,eC,w,q,hw,hq,diag,_,hi⟩ := signed_coordinates f hf inv u
  obtain ⟨rw₀,rq₀⟩ := regular_weights f hf u reg eR.toLinearEquiv eC.toLinearEquiv w q diag
  exact ⟨eR,eC,w,q,fun i => (hw i).imp_right (fun h => h.resolve_left (rw₀ i)),
    fun i => (hq i).imp_right (fun h => h.resolve_left (rq₀ i)),diag,hi⟩

end Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.FixedDiagonal
