import Submission.Convolution

open LeanEval.Analysis.WienerLevy
open MeasureTheory
open scoped ComplexConjugate ENNReal lp Real

namespace Submission.Wiener

noncomputable section

variable {T : ℝ} [Fact (0 < T)]

theorem norm_synth_le (a : WienerSeq) : ‖synth (T := T) a‖ ≤ ‖a‖ := by
  rw [norm_eq_tsum_norm]
  exact
    (hasSum_synth (T := T) (Memℓp.summable_of_one a.2)).norm_le_of_bounded
      (summable_norm a).hasSum fun n ↦ by
        simp only [norm_smul, fourier_norm, mul_one]
        exact le_rfl

theorem synth_add (a b : WienerSeq) :
    synth (T := T) (a + b) = synth a + synth b := by
  rw [synth, synth, synth, ←
    (summable_smul_fourier (Memℓp.summable_of_one a.2)).tsum_add
      (summable_smul_fourier (Memℓp.summable_of_one b.2))]
  apply tsum_congr
  intro n
  simp only [Pi.add_apply, add_smul]

theorem synth_smul (c : ℂ) (a : WienerSeq) :
    synth (T := T) (c • a) = c • synth a := by
  rw [synth, synth, ← Summable.tsum_const_smul c
    (summable_smul_fourier (Memℓp.summable_of_one a.2))]
  apply tsum_congr
  intro n
  simp only [Pi.smul_apply, smul_smul, smul_eq_mul]

/-- Fourier synthesis as a bounded linear map from `ℓ¹` to continuous
functions on the additive circle. -/
def synthCLM : WienerSeq →L[ℂ] C(AddCircle T, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun a : WienerSeq ↦ synth (T := T) a
      map_add' := synth_add
      map_smul' := synth_smul }
    1 fun a ↦ by
      change ‖synth (T := T) (a : ℤ → ℂ)‖ ≤ 1 * ‖a‖
      simpa only [one_mul] using norm_synth_le (T := T) a

@[simp]
theorem synthCLM_apply (a : WienerSeq) : synthCLM (T := T) a = synth a :=
  rfl

@[simp]
theorem synth_basis (n : ℤ) (z : ℂ) :
    synth (T := T) (basis n z) = z • fourier n := by
  rw [synth, tsum_eq_single n]
  · simp
  · intro k hkn
    simp [hkn.symm]

theorem synth_conv (a b : WienerSeq) :
    synth (T := T) (conv a b) = synth a * synth b := by
  let pointwiseMul :=
    ContinuousLinearMap.mul ℂ C(AddCircle T, ℂ)
  let leftA : WienerSeq →L[ℂ] C(AddCircle T, ℂ) :=
    synthCLM.comp (convCLM.flip b)
  let rightA : WienerSeq →L[ℂ] C(AddCircle T, ℂ) :=
    (pointwiseMul.flip (synth b)).comp synthCLM
  have hA : leftA = rightA := lp.ext_continuousLinearMap
      (E := fun _ : ℤ ↦ ℂ) (p := (1 : ℝ≥0∞)) (𝕜 := ℂ) (by norm_num) fun i ↦ by
    apply ContinuousLinearMap.ext
    intro z
    let ai := basis i z
    let leftB : WienerSeq →L[ℂ] C(AddCircle T, ℂ) :=
      synthCLM.comp (convCLM ai)
    let rightB : WienerSeq →L[ℂ] C(AddCircle T, ℂ) :=
      (pointwiseMul (synth ai)).comp synthCLM
    have hB : leftB = rightB := lp.ext_continuousLinearMap
        (E := fun _ : ℤ ↦ ℂ) (p := (1 : ℝ≥0∞)) (𝕜 := ℂ) (by norm_num) fun j ↦ by
      apply ContinuousLinearMap.ext
      intro w
      change synth (T := T) (conv (basis i z) (basis j w)) =
        synth (basis i z) * synth (basis j w)
      rw [conv_basis, synth_basis, synth_basis, synth_basis]
      ext x
      simp
      ring
    exact DFunLike.congr_fun hB b
  exact DFunLike.congr_fun hA a

@[simp]
theorem synth_one : synth (T := T) (1 : WienerSeq) = 1 := by
  ext x
  simp

/-- Fourier synthesis as an algebra homomorphism. -/
def synthAlgHom : WienerSeq →ₐ[ℂ] C(AddCircle T, ℂ) where
  toFun := fun a : WienerSeq ↦ synth (T := T) a
  map_one' := synth_one
  map_mul' := synth_conv
  map_zero' := by
    change synth (T := T) (0 : ℤ → ℂ) = 0
    simp [synth]
  map_add' := synth_add
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      one_def, ← basis_smul, synth_basis]
    ext x
    simp

@[simp]
theorem synthAlgHom_apply (a : WienerSeq) :
    synthAlgHom (T := T) a = synth a :=
  rfl

/-- Package a summable coefficient family as an element of `WienerSeq`. -/
def ofSummable (a : ℤ → ℂ) (ha : Summable a) : WienerSeq :=
  ⟨a, by
    apply memℓp_gen
    simpa using ha.norm⟩

@[simp]
theorem ofSummable_apply (a : ℤ → ℂ) (ha : Summable a) (n : ℤ) :
    ofSummable a ha n = a n :=
  rfl

theorem synth_fourierCoeff (f : C(AddCircle T, ℂ))
    (hf : Summable (fourierCoeff f)) :
    synth (T := T) (ofSummable (fourierCoeff f) hf) = f := by
  apply (hasSum_synth hf).unique
  simpa only [ofSummable_apply] using hasSum_fourier_series_of_summable hf

end

end Submission.Wiener
