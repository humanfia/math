import Submission.Obl.Root.StrictLogDet
import Submission.Lib.GaussianTransport.GaussianTails

/-! Scalar Lipschitz estimates lift to Frobenius estimates on real Hermitian matrices. -/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.FrobeniusFunctionalCalculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℝ

lemma frobSq_unitary_left (U : Matrix.unitaryGroup ι ℝ) (A : Mat) :
    frobSq ((U:Mat)*A)=frobSq A := by
  rw [frobSq_eq_trace,frobSq_eq_trace,transpose_mul]
  have hU : (U:Mat).transpose*(U:Mat)=1 := by
    simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self U
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (U:Mat).transpose, hU,one_mul]

lemma frobSq_unitary_right (U : Matrix.unitaryGroup ι ℝ) (A : Mat) :
    frobSq (A*(U:Mat))=frobSq A := by
  rw [frobSq_eq_trace,frobSq_eq_trace,transpose_mul]
  have hU : (U:Mat)*(U:Mat).transpose=1 := by
    simpa only [Unitary.coe_star,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self U
  calc
    _ = ((U:Mat).transpose*(A.transpose*A)*(U:Mat)).trace := by simp only [Matrix.mul_assoc]
    _ = (A.transpose*A*((U:Mat)*(U:Mat).transpose)).trace := by
      rw [Matrix.trace_mul_cycle,hU,one_mul,mul_one]
    _ = _ := by rw [hU,mul_one]

lemma mixed_cfc_entry {A B : Mat} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f : ℝ → ℝ) (i j : ι) :
    (star (hA.eigenvectorUnitary : Mat)*(cfc f A-cfc f B)*(hB.eigenvectorUnitary : Mat)) i j =
      (f (hA.eigenvalues i)-f (hB.eigenvalues j))*
        (star (hA.eigenvectorUnitary : Mat)*(hB.eigenvectorUnitary : Mat)) i j := by
  let U := hA.eigenvectorUnitary
  let V := hB.eigenvectorUnitary
  have hleft : star (U:Mat)*cfc f A*(V:Mat)=
      diagonal (fun i => f (hA.eigenvalues i))*(star (U:Mat)*(V:Mat)) := by
    rw [hA.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    change star (U:Mat)*((U:Mat)*diagonal _*star (U:Mat))*(V:Mat)=_
    simp only [← Matrix.mul_assoc,Unitary.coe_star_mul_self,one_mul,Function.comp_def,
      RCLike.ofReal_real_eq_id,id_eq]
  have hright : star (U:Mat)*cfc f B*(V:Mat)=
      (star (U:Mat)*(V:Mat))*diagonal (fun j => f (hB.eigenvalues j)) := by
    rw [hB.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    change star (U:Mat)*((V:Mat)*diagonal _*star (V:Mat))*(V:Mat)=_
    simp only [Matrix.mul_assoc,Unitary.coe_star_mul_self,mul_one,Function.comp_def,
      RCLike.ofReal_real_eq_id,id_eq]
  change (star (U:Mat)*(cfc f A-cfc f B)*(V:Mat)) i j=_
  rw [mul_sub,sub_mul,hleft,hright,Matrix.sub_apply,diagonal_mul,mul_diagonal]
  ring

/-- Every scalar contraction induces a contraction in squared Frobenius distance. -/
theorem cfc_nonexpansive {f : ℝ → ℝ} (hf : ∀ x y, |f x-f y|≤|x-y|)
    {A B : Mat} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    frobSq (cfc f A-cfc f B)≤frobSq (A-B) := by
  have he (g : ℝ → ℝ) : frobSq (cfc g A-cfc g B)=
      ∑ i, ∑ j, ((g (hA.eigenvalues i)-g (hB.eigenvalues j))*
        (star (hA.eigenvectorUnitary : Mat)*(hB.eigenvectorUnitary : Mat)) i j)^2 := by
    rw [← frobSq_unitary_left (star hA.eigenvectorUnitary),
      ← frobSq_unitary_right hB.eigenvectorUnitary]
    simp only [frobSq,Unitary.coe_star,mixed_cfc_entry hA hB]
  have hid : frobSq (A-B)=frobSq (cfc (fun x : ℝ => x) A-cfc (fun x : ℝ => x) B) := by
    rw [cfc_id' ℝ A hA.isSelfAdjoint,cfc_id' ℝ B hB.isSelfAdjoint]
  rw [he f,hid,he]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have hh := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr
    (hf (hA.eigenvalues i) (hB.eigenvalues j))
  rw [sq_abs,sq_abs] at hh
  simpa only [mul_pow] using mul_le_mul_of_nonneg_right hh
    (sq_nonneg ((star (hA.eigenvectorUnitary : Mat)*(hB.eigenvectorUnitary : Mat)) i j))

/-- The Gaussian hazard has the matrix contraction estimate used by equality compactness. -/
theorem gaussianHazard_nonexpansive (A B : Mat) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (∑ i, ∑ j, (cfc Submission.Lib.GaussianTransport.gaussianHazard A i j-
      cfc Submission.Lib.GaussianTransport.gaussianHazard B i j)^2) ≤ ∑ i, ∑ j, (A i j-B i j)^2 := by
  apply cfc_nonexpansive (f := Submission.Lib.GaussianTransport.gaussianHazard) _ hA hB
  intro x y
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using
    Submission.Lib.GaussianTransport.lipschitzWith_gaussianHazard.dist_le_mul x y

end Submission.Obl.Root.FrobeniusFunctionalCalculus
