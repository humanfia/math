import Submission.Obl.Root.MatrixLogSmooth
import Submission.Obl.Entropy__gaussian_exact_remainder_expansion.Scalar

/-! All-orders matrix smoothness of the Gaussian entropy coefficients. -/

open Matrix Set Filter
open scoped Matrix.Norms.L2Operator ContDiff Topology

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.GaussianMatrixSmooth

open Submission.Lib.GaussianTransport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℝ
local notation "Sym" => selfAdjoint Mat

local instance : FiniteDimensional ℝ Sym := finiteDimensional_selfAdjointMatrix

lemma posDef_cfc_of_pos {A : Mat} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : Continuous f) (hp : ∀ a, 0 < f a) : (cfc f A).PosDef := by
  have hQ : (cfc f A).IsHermitian := cfc_predicate _ _
  apply hQ.posDef_iff_eigenvalues_pos.mpr
  intro i
  have hs := hQ.eigenvalues_mem_spectrum_real i
  rw [cfc_map_spectrum f A hA.isSelfAdjoint hf.continuousOn] at hs
  rcases hs with ⟨a,_,ha⟩
  rw [← ha]
  exact hp a

/-- Smoothness of the scalar transport's matrix functional calculus. -/
lemma contDiff_cfc_exponentialTransport :
    ContDiff ℝ ∞ (fun A : Sym => cfc exponentialTransport (A : Mat)) := by
  let p : Mat →L[ℝ] Sym := (selfAdjointPart ℝ).toContinuousLinearMap
  let T : Sym → Sym := fun A => p (tailMatrix (symInclusion A))
  have hT : ContDiff ℝ ∞ T :=
    p.contDiff.comp (contDiff_tailMatrix.comp (symInclusion (ι := ι)).contDiff)
  have hTc (A : Sym) : (T A : Mat) = cfc (fun a => normalCDF (-a)) (A : Mat) := by
    dsimp only [T]
    rw [symInclusion_apply,tailMatrix_eq_cfc A.property]
    exact (cfc_predicate (fun a => normalCDF (-a)) (A : Mat)).coe_selfAdjointPart_apply ℝ
  have hTp (A : Sym) : (T A : Mat).PosDef := by
    rw [hTc]
    exact posDef_cfc_of_pos A.property
      (contDiff_normalCDF.continuous.comp continuous_neg) (fun a => normalCDF_pos (-a))
  have hlog : ContDiff ℝ ∞ (fun A => selfAdjointCFC Real.log (T A)) := by
    rw [contDiff_iff_contDiffAt]
    intro A
    exact (contDiffAt_selfAdjoint_log (T A) (hTp A)).comp A hT.contDiffAt
  have he : (fun A : Sym => cfc exponentialTransport (A : Mat)) =
      fun A => -symInclusion (selfAdjointCFC Real.log (T A)) := by
    funext A
    change cfc exponentialTransport (A : Mat) = -cfc Real.log (T A : Mat)
    rw [hTc]
    erw [← cfc_comp Real.log (fun a => normalCDF (-a)) (A : Mat) A.property
      (((A : Mat).finite_real_spectrum.image (fun a => normalCDF (-a))).continuousOn _)
      ((A : Mat).finite_real_spectrum.continuousOn _)]
    erw [← cfc_neg _ (A : Mat)]
    rfl
  rw [he]
  exact ((symInclusion (ι := ι)).contDiff.comp hlog).neg

lemma contDiff_cfc_transportRatio :
    ContDiff ℝ ∞ (fun A : Sym => cfc transportRatio (A : Mat)) := by
  have hq : ContDiff ℝ ∞ (fun A : Sym => cfc gaussianHazard (A : Mat)) :=
    (symInclusion (ι := ι)).contDiff.comp contDiff_selfAdjoint_gaussianHazard
  have hi : ContDiff ℝ ∞ (fun A : Sym => Ring.inverse (cfc gaussianHazard (A : Mat))) := by
    rw [contDiff_iff_contDiffAt]
    intro A
    have hu := isUnit_cfc gaussianHazard (A : Mat) contDiff_gaussianHazard.continuous.continuousOn
      A.property (fun a _ => (gaussianHazard_pos a).ne')
    have hh := contDiffAt_ringInverse (n := ∞) ℝ hu.unit
    rw [IsUnit.unit_spec] at hh
    exact hh.comp A hq.contDiffAt
  have he : (fun A : Sym => cfc transportRatio (A : Mat)) =
      fun A : Sym => cfc exponentialTransport (A : Mat) * Ring.inverse (cfc gaussianHazard (A : Mat)) := by
    funext A
    exact cfc_map_div exponentialTransport gaussianHazard (A : Mat)
      (fun a _ => (gaussianHazard_pos a).ne') contDiff_exponentialTransport.continuous.continuousOn
      contDiff_gaussianHazard.continuous.continuousOn A.property
  rw [he]
  exact contDiff_cfc_exponentialTransport.mul hi

lemma contDiff_cfc_transportSlope :
    ContDiff ℝ ∞ (fun A : Sym => cfc transportSlope (A : Mat)) := by
  have he (A : Sym) : cfc transportSlope (A : Mat) =
      1 - cfc transportRatio (A : Mat) * (cfc gaussianHazard (A : Mat)-(A : Mat)) := by
    unfold transportSlope gaussianGap
    erw [cfc_sub _ _ _ ((A : Mat).finite_real_spectrum.continuousOn _)
        ((A : Mat).finite_real_spectrum.continuousOn _),
      cfc_mul _ _ _ ((A : Mat).finite_real_spectrum.continuousOn _)
        ((A : Mat).finite_real_spectrum.continuousOn _),
      cfc_sub _ _ _ ((A : Mat).finite_real_spectrum.continuousOn _)
        ((A : Mat).finite_real_spectrum.continuousOn _),cfc_id' ℝ (A : Mat) A.property]
    erw [cfc_const (1 : ℝ) (A : Mat) A.property]
    simp
  simp_rw [he]
  exact contDiff_const.sub (contDiff_cfc_transportRatio.mul
    (((symInclusion (ι := ι)).contDiff.comp contDiff_selfAdjoint_gaussianHazard).sub
      (symInclusion (ι := ι)).contDiff))

lemma contDiff_cfc_entropyF :
    ContDiff ℝ ∞ (fun A : Sym => cfc
      Submission.Obl.Entropy__gaussian_exact_remainder_expansion.f (A : Mat)) := by
  have he (A : Sym) : cfc Submission.Obl.Entropy__gaussian_exact_remainder_expansion.f (A : Mat) =
      cfc transportRatio (A : Mat)*(1+cfc transportSlope (A : Mat)) := by
    unfold Submission.Obl.Entropy__gaussian_exact_remainder_expansion.f
    rw [Submission.Obl.Entropy__gaussian_exact_remainder_expansion.b_eq]
    rw [cfc_mul _ _ _ ((A : Mat).finite_real_spectrum.continuousOn _)
        ((A : Mat).finite_real_spectrum.continuousOn _),
      cfc_const_add _ _ _ ((A : Mat).finite_real_spectrum.continuousOn _)]
    simp
  simp_rw [he]
  exact contDiff_cfc_transportRatio.mul (contDiff_const.add contDiff_cfc_transportSlope)

lemma contDiff_selfAdjointCFC_of_contDiff_coe {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (fun A : Sym => cfc f (A : Mat))) :
    ContDiff ℝ ∞ (selfAdjointCFC (ι := ι) f) := by
  let p : Mat →L[ℝ] Sym := (selfAdjointPart ℝ).toContinuousLinearMap
  have he : selfAdjointCFC (ι := ι) f = fun A : Sym => p (cfc f (A : Mat)) := by
    funext A
    apply Subtype.ext
    exact ((cfc_predicate f (A : Mat)).coe_selfAdjointPart_apply ℝ).symm
  rw [he]
  exact p.contDiff.comp hf

lemma contDiff_selfAdjoint_transportRatio : ContDiff ℝ ∞ (selfAdjointCFC (ι := ι) transportRatio) :=
  contDiff_selfAdjointCFC_of_contDiff_coe contDiff_cfc_transportRatio

lemma contDiff_selfAdjoint_transportSlope : ContDiff ℝ ∞ (selfAdjointCFC (ι := ι) transportSlope) :=
  contDiff_selfAdjointCFC_of_contDiff_coe contDiff_cfc_transportSlope

lemma contDiff_selfAdjoint_entropyF : ContDiff ℝ ∞
    (selfAdjointCFC (ι := ι) Submission.Obl.Entropy__gaussian_exact_remainder_expansion.f) :=
  contDiff_selfAdjointCFC_of_contDiff_coe contDiff_cfc_entropyF

end Submission.Obl.Root.GaussianMatrixSmooth
