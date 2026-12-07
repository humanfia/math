import Submission.Obl.Root.GaussianInverseSmooth

/-! Smooth spectral logarithm, obtained by inverting the matrix exponential. -/

open Matrix Set Filter
open scoped Matrix.Norms.L2Operator ContDiff Topology

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.GaussianMatrixSmooth

open Submission.Lib.GaussianTransport
open Submission.Obl.Entropy__c1_bounded_matrix_calculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℝ
local notation "Sym" => selfAdjoint Mat

local instance : FiniteDimensional ℝ Sym := finiteDimensional_selfAdjointMatrix

/-- A smooth self-adjoint functional calculus has the usual divided-difference derivative. -/
lemma fderiv_selfAdjointCFC_coe {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hF : ContDiff ℝ 1 (selfAdjointCFC (ι := ι) f)) (A B : Sym) :
    (fderiv ℝ (selfAdjointCFC f) A B : Mat) =
      spectralDerivative A.property f (B : Mat) := by
  have hd := (symInclusion (ι := ι)).hasFDerivAt.comp A
    ((hF.differentiable (by norm_num) A).hasFDerivAt)
  have he := hasFDerivAt_cfc (symInclusion (ι := ι)).continuous
    (fun A : Sym => A.property) hf ((symInclusion (ι := ι)).hasFDerivAt (x := A))
  have hh := hd.unique he
  simpa [spectralDerivative, ContinuousLinearMap.comp_apply] using
    congrArg (fun D : Sym →L[ℝ] Mat => D B) hh

lemma contDiff_selfAdjoint_exp : ContDiff ℝ ∞ (selfAdjointCFC (ι := ι) Real.exp) := by
  let p : Mat →L[ℝ] Sym := (selfAdjointPart ℝ).toContinuousLinearMap
  have hs : ContDiff ℝ ∞ (NormedSpace.exp : Mat → Mat) :=
    (show AnalyticOnNhd ℝ NormedSpace.exp univ from fun x _ => NormedSpace.exp_analytic x).contDiff
  have he : selfAdjointCFC (ι := ι) Real.exp =
      fun A => p (NormedSpace.exp (symInclusion A)) := by
    funext A
    apply Subtype.ext
    rw [symInclusion_apply, ← CFC.real_exp_eq_normedSpace_exp A.property]
    exact ((cfc_predicate Real.exp (A : Mat)).coe_selfAdjointPart_apply ℝ).symm
  rw [he]
  exact p.contDiff.comp (hs.comp (symInclusion (ι := ι)).contDiff)

lemma dslope_exp_pos (a b : ℝ) : 0 < dslope Real.exp a b := by
  by_cases h : b = a
  · rw [h,dslope_same,Real.deriv_exp]
    exact Real.exp_pos a
  · rw [dslope_of_ne _ h]
    exact (Real.exp_strictMono.strictMonoOn univ).slope_pos
      (mem_univ _) (mem_univ _) (Ne.symm h)

lemma injective_fderiv_selfAdjoint_exp (A : Sym) :
    Function.Injective (fderiv ℝ (selfAdjointCFC Real.exp) A) := by
  intro B C h
  have he : spectralDerivative A.property Real.exp (B : Mat) =
      spectralDerivative A.property Real.exp (C : Mat) := by
    simpa only [fderiv_selfAdjointCFC_coe Real.differentiable_exp
      (contDiff_selfAdjoint_exp (ι := ι) |>.of_le (by simp))] using congrArg Subtype.val h
  have hA : (A : Mat).IsHermitian := A.property
  let e := (Unitary.conjStarAlgAut ℝ Mat hA.eigenvectorUnitary).symm
  apply Subtype.ext
  apply e.injective
  ext i j
  have hh := congrArg (fun M : Mat => e M i j) he
  simp only [e,spectralDerivative_eigenbasis] at hh
  exact mul_left_cancel₀ (dslope_exp_pos _ _).ne' hh

noncomputable def expDerivEquiv (A : Sym) : Sym ≃L[ℝ] Sym :=
  (LinearEquiv.ofBijective (fderiv ℝ (selfAdjointCFC Real.exp) A).toLinearMap
    ⟨injective_fderiv_selfAdjoint_exp A,
      LinearMap.injective_iff_surjective.mp (injective_fderiv_selfAdjoint_exp A)⟩).toContinuousLinearEquiv

/-- The spectral logarithm is smooth at each exponential. -/
lemma contDiffAt_log_at_exp (A : Sym) :
    ContDiffAt ℝ ∞ (selfAdjointCFC Real.log) (selfAdjointCFC Real.exp A) := by
  let f : Sym → Sym := selfAdjointCFC Real.exp
  let g : Sym → Sym := selfAdjointCFC Real.log
  have hgf : Function.LeftInverse g f := by
    intro B
    apply Subtype.ext
    change cfc Real.log (cfc Real.exp (B : Mat)) = (B : Mat)
    rw [CFC.real_exp_eq_normedSpace_exp B.property]
    exact CFC.log_exp (B : Mat) B.property
  have hf : ContDiffAt ℝ ∞ f A := contDiff_selfAdjoint_exp.contDiffAt
  have hd : HasFDerivAt f (expDerivEquiv A : Sym →L[ℝ] Sym) A :=
    (contDiff_selfAdjoint_exp.differentiable (by norm_num) A).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hf.hasStrictFDerivAt' hd hn
  have he : g =ᶠ[𝓝 (f A)] hf.localInverse hd hn := by
    filter_upwards [hs.eventually_right_inverse] with B hB
    change f (hf.localInverse hd hn B) = B at hB
    exact (congrArg g hB).symm.trans (hgf _)
  exact (hf.to_localInverse hd hn).congr_of_eventuallyEq he

/-- The spectral logarithm is smooth throughout the positive definite cone. -/
lemma contDiffAt_selfAdjoint_log (J : Sym) (hJ : (J : Mat).PosDef) :
    ContDiffAt ℝ ∞ (selfAdjointCFC Real.log) J := by
  have he : selfAdjointCFC Real.exp (selfAdjointCFC Real.log J) = J := by
    apply Subtype.ext
    change cfc Real.exp (cfc Real.log (J : Mat)) = (J : Mat)
    erw [← cfc_comp Real.exp Real.log (J : Mat) J.property
      Real.continuous_exp.continuousOn
      (Real.continuousOn_log.mono (fun a ha => (posDef_spectrum_subset_pos hJ ha).ne'))]
    trans cfc (fun a : ℝ => a) (J : Mat)
    · apply cfc_congr
      intro a ha
      exact Real.exp_log (posDef_spectrum_subset_pos hJ ha)
    · exact cfc_id' ℝ (J : Mat) J.property
  simpa only [he] using contDiffAt_log_at_exp (selfAdjointCFC Real.log J)

end Submission.Obl.Root.GaussianMatrixSmooth
