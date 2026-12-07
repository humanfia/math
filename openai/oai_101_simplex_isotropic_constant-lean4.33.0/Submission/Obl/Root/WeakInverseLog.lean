import Submission.Obl.Root.GaussianParameterWeakChain
import Submission.Obl.Entropy__transport_finite_jacobian_energy.Determinant

/-! Explicit logarithm-of-determinant and inverse weak chain rules. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators MatrixOrder Matrix.Norms.L2Operator ContDiff

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.WeakL2Derivative

open Submission.Lib.GaussianTransport GaussianMatrixSmooth

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "Sym" => selfAdjoint Mat

local instance : FiniteDimensional ℝ Sym := finiteDimensional_selfAdjointMatrix

noncomputable def matrixEntry (i j : Fin m) : Mat →L[ℝ] ℝ :=
  ({ toFun := fun A => A i j
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Mat →ₗ[ℝ] ℝ).toContinuousLinearMap

@[simp] lemma matrixEntry_apply (i j : Fin m) (A : Mat) : matrixEntry i j A = A i j := rfl

lemma contDiffAt_sym_logdet (A : Sym) (hA : (A : Mat).PosDef) :
    ContDiffAt ℝ 2 (fun B : Sym => Real.log (B : Mat).det) A := by
  have hc : ContDiff ℝ 2 (fun B : Sym => (B : Mat).det) :=
    Submission.Obl.Entropy__transport_finite_jacobian_energy.contDiff_matrix_det
      (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => (symEntry i j).contDiff)
  exact hc.contDiffAt.log hA.det_pos.ne'

lemma fderiv_sym_logdet (A H : Sym) (hA : (A : Mat).PosDef) :
    fderiv ℝ (fun B : Sym => Real.log (B : Mat).det) A H = ((A : Mat)⁻¹ * (H : Mat)).trace := by
  let P : Sym →L[ℝ] (Fin m → Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j => symEntry i j
  have he := Submission.Obl.Entropy__transport_finite_jacobian_energy.fderiv_logdet_apply
    P.differentiableAt (show Matrix.det (P A) ≠ 0 from hA.det_pos.ne') H
  rw [P.fderiv] at he
  exact he

lemma HasSmoothWeakChain.logdet_of_posDef {J G : E → Sym} {S : Set Sym} {v : E}
    (h : HasSmoothWeakChain J G S v) (hS : ∀ A ∈ S, (A : Mat).PosDef)
    (hJ : ∀ᵐ x ∂γ, J x ∈ S) :
    MemLp (fun x => ((J x : Mat)⁻¹ * (G x : Mat)).trace) 2 γ ∧
      HasWeakDeriv (fun x => Real.log (J x : Mat).det)
        (fun x => ((J x : Mat)⁻¹ * (G x : Mat)).trace) v := by
  have hh := h (fun A : Sym => Real.log (A : Mat).det)
    (fun A hA => contDiffAt_sym_logdet A (hS A hA))
  have he : (fun x => fderiv ℝ (fun A : Sym => Real.log (A : Mat).det) (J x) (G x)) =ᵐ[γ]
      (fun x => ((J x : Mat)⁻¹ * (G x : Mat)).trace) := by
    filter_upwards [hJ] with x hx
    exact fderiv_sym_logdet (J x) (G x) (hS (J x) hx)
  exact ⟨hh.1.ae_eq he, hh.2.congr_ae (Eventually.of_forall fun _ => rfl) he⟩

lemma hasFDerivAt_sym_inverse (A : Sym) (hA : (A : Mat).PosDef) :
    HasFDerivAt (fun B : Sym => (B : Mat)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ Mat (A : Mat)⁻¹ (A : Mat)⁻¹).comp symInclusion) A := by
  have hu : IsUnit (A : Mat) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hd := hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit
  have hei : (↑hu.unit⁻¹ : Mat) = (A : Mat)⁻¹ := by
    simp only [← Ring.inverse_unit,hu.unit_spec,Matrix.nonsing_inv_eq_ringInverse]
  rw [hu.unit_spec,hei] at hd
  convert! hd.comp A (symInclusion (ι := Fin m)).hasFDerivAt using 1
  funext B
  exact Matrix.nonsing_inv_eq_ringInverse (A := (B : Mat))

lemma contDiffAt_sym_inverse (A : Sym) (hA : (A : Mat).PosDef) :
    ContDiffAt ℝ 2 (fun B : Sym => (B : Mat)⁻¹) A := by
  have hu : IsUnit (A : Mat) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hh := contDiffAt_ringInverse (n := 2) ℝ hu.unit
  rw [hu.unit_spec] at hh
  convert! hh.comp A (symInclusion (ι := Fin m)).contDiff.contDiffAt using 1
  funext B
  exact Matrix.nonsing_inv_eq_ringInverse (A := (B : Mat))

lemma HasSmoothWeakChain.inverse_entry_of_posDef {J G : E → Sym} {S : Set Sym} {v : E}
    (h : HasSmoothWeakChain J G S v) (hS : ∀ A ∈ S, (A : Mat).PosDef)
    (hJ : ∀ᵐ x ∂γ, J x ∈ S) (i j : Fin m) :
    MemLp (fun x => (-(J x : Mat)⁻¹ * (G x : Mat) * (J x : Mat)⁻¹) i j) 2 γ ∧
      HasWeakDeriv (fun x => (J x : Mat)⁻¹ i j)
        (fun x => (-(J x : Mat)⁻¹ * (G x : Mat) * (J x : Mat)⁻¹) i j) v := by
  let Φ : Sym → ℝ := fun A => (A : Mat)⁻¹ i j
  have hh := h Φ (fun A hA => (matrixEntry i j).contDiff.contDiffAt.comp A
    (contDiffAt_sym_inverse A (hS A hA)))
  have he : (fun x => fderiv ℝ Φ (J x) (G x)) =ᵐ[γ]
      (fun x => (-(J x : Mat)⁻¹ * (G x : Mat) * (J x : Mat)⁻¹) i j) := by
    filter_upwards [hJ] with x hx
    have hd := (matrixEntry i j).hasFDerivAt.comp (J x)
      (hasFDerivAt_sym_inverse (J x) (hS (J x) hx))
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.mulLeftRight_apply,symInclusion_apply,Matrix.neg_mul,Matrix.mul_neg,
      Φ,Function.comp_def,matrixEntry_apply] using
      congrArg (fun D : Sym →L[ℝ] ℝ => D (G x)) hd.fderiv
  exact ⟨hh.1.ae_eq he, hh.2.congr_ae (Eventually.of_forall fun _ => rfl) he⟩


lemma HasSmoothWeakChain.logdet {J G : E → Sym} {c L : ℝ} {v : E}
    (h : HasSmoothWeakChain J G (spectralInterval c L) v) (hc : 0 < c)
    (hJ : ∀ᵐ x ∂γ, J x ∈ spectralInterval c L) :
    MemLp (fun x => ((J x : Mat)⁻¹ * (G x : Mat)).trace) 2 γ ∧
      HasWeakDeriv (fun x => Real.log (J x : Mat).det)
        (fun x => ((J x : Mat)⁻¹ * (G x : Mat)).trace) v :=
  h.logdet_of_posDef (fun _ hA => posDef_of_pos_scalar_le hc hA.1) hJ

lemma HasSmoothWeakChain.inverse_entry {J G : E → Sym} {c L : ℝ} {v : E}
    (h : HasSmoothWeakChain J G (spectralInterval c L) v) (hc : 0 < c)
    (hJ : ∀ᵐ x ∂γ, J x ∈ spectralInterval c L) (i j : Fin m) :
    MemLp (fun x => (-(J x : Mat)⁻¹ * (G x : Mat) * (J x : Mat)⁻¹) i j) 2 γ ∧
      HasWeakDeriv (fun x => (J x : Mat)⁻¹ i j)
        (fun x => (-(J x : Mat)⁻¹ * (G x : Mat) * (J x : Mat)⁻¹) i j) v :=
  h.inverse_entry_of_posDef (fun _ hA => posDef_of_pos_scalar_le hc hA.1) hJ i j

end Submission.Obl.Root.WeakL2Derivative
