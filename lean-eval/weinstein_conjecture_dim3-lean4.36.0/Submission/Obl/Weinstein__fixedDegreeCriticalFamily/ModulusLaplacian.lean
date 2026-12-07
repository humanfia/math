import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.CurvatureDerivative

/-! # The ordinary frame Laplacian of the squared first spinor modulus -/

noncomputable section

namespace Submission.Obl.Weinstein__fixedDegreeCriticalFamily.NearUnit

open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Obl.Weinstein__interiorSpinorGradients
open Complex Metric Set Filter
open scoped ContDiff Topology ComplexConjugate

/-- Squared modulus relative to that of a unit spinor, viewed as a complex scalar. -/
def defect (f : BoxSpace → ℂ) (x : BoxSpace) : ℂ := conj (f x) * f x - 1

lemma defect_eq (f : BoxSpace → ℂ) (x : BoxSpace) :
    defect f x = ((‖f x‖ ^ 2 - 1 : ℝ) : ℂ) := by
  simp [defect, conj_mul']

lemma defect_smooth {f : BoxSpace → ℂ} (hf : ContDiffOn ℝ ∞ f wideBox) :
    ContDiffOn ℝ ∞ (defect f) wideBox :=
  ((conjCLE.contDiff.comp_contDiffOn hf).mul hf).sub contDiffOn_const

private lemma zero_cov (f : BoxSpace → ℂ) (p v : BoxSpace) :
    cov (0 : Potential) f p v = fderiv ℝ f p v := by simp [cov]

lemma defect_derivative (A : Potential) {f : BoxSpace → ℂ} {p : BoxSpace}
    (hf : DifferentiableAt ℝ f p) (v : BoxSpace) :
    fderiv ℝ (defect f) p v =
      conj (cov A f p v) * f p + conj (f p) * cov A f p v := by
  have hd : DifferentiableAt ℝ (fun x => conj (f x) * f x) p :=
    (conjCLE.differentiableAt.comp p hf).mul hf
  change fderiv ℝ (fun x => (conj (f x) * f x) - 1) p v = _
  rw [(hd.hasFDerivAt.sub_const 1).fderiv]
  exact fderiv_spin_pairing A hf hf v

lemma defect_gradient_le {f : BoxSpace → ℂ} {p : BoxSpace} (A : Potential)
    (hf : DifferentiableAt ℝ f p) :
    ‖cdMap 0 (defect f) p‖ ≤ 2 * ‖f p‖ * ‖cdMap A f p‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [cdMap_apply, zero_cov, defect_derivative A hf]
  apply (norm_add_le _ _).trans
  simp only [norm_mul, norm_conj, ← cdMap_apply]
  nlinarith only [mul_le_mul_of_nonneg_left ((cdMap A f p).le_opNorm v) (norm_nonneg (f p))]

/-- The gauge terms cancel after differentiating each Hermitian pairing twice. -/
theorem defect_laplacian (A : Potential) (f : BoxSpace → ℂ)
    (V : Fin 3 → BoxSpace → BoxSpace)
    (hA : ContDiffOn ℝ ∞ A wideBox) (hf : ContDiffOn ℝ ∞ f wideBox)
    (hV : ∀ j, ContDiffOn ℝ ∞ (V j) wideBox) {p : BoxSpace} (hp : p ∈ wideBox) :
    covLap V 0 (defect f) p =
      conj (covLap V A f p) * f p + conj (f p) * covLap V A f p +
      2 * ∑ j, conj (cd A f (V j) p) * cd A f (V j) p := by
  have nh := isOpen_ball.mem_nhds hp
  have hd := (hf.contDiffAt nh).differentiableAt (by simp)
  have step (j : Fin 3) :
      cd 0 (cd 0 (defect f) (V j)) (V j) p =
        conj (cd A (cd A f (V j)) (V j) p) * f p +
        conj (f p) * cd A (cd A f (V j)) (V j) p +
        2 * (conj (cd A f (V j) p) * cd A f (V j) p) := by
    let d := cd A f (V j)
    have dd : DifferentiableAt ℝ d p :=
      ((cd_smooth hA hf (hV j)).contDiffAt nh).differentiableAt (by simp)
    have he : cd 0 (defect f) (V j) =ᶠ[𝓝 p]
        fun x => conj (d x) * f x + conj (f x) * d x := by
      filter_upwards [nh] with x hx
      exact (zero_cov _ _ _).trans
        (defect_derivative A ((hf.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)) _)
    change cov (0 : Potential) _ p _ = _
    have h₁ : DifferentiableAt ℝ (fun x => conj (d x) * f x) p :=
      (conjCLE.differentiableAt.comp p dd).mul hd
    have h₂ : DifferentiableAt ℝ (fun x => conj (f x) * d x) p :=
      (conjCLE.differentiableAt.comp p hd).mul dd
    rw [zero_cov, he.fderiv_eq, fderiv_fun_add h₁ h₂, add_apply,
      fderiv_spin_pairing A dd hd, fderiv_spin_pairing A hd dd]
    change _ + (conj (d p) * d p + _) = _
    dsimp only [d, cd]
    ring
  simp only [covLap, step, map_sum, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]

lemma defect_laplacian_le {A : Potential} {f : BoxSpace → ℂ} {V : Fin 3 → BoxSpace → BoxSpace}
    (hA : ContDiffOn ℝ ∞ A wideBox) (hf : ContDiffOn ℝ ∞ f wideBox)
    (hV : ∀ j, ContDiffOn ℝ ∞ (V j) wideBox) {p : BoxSpace} (hp : p ∈ wideBox)
    {N : ℝ} (hn : ∀ j, ‖V j p‖ ≤ N) :
    ‖covLap V 0 (defect f) p‖ ≤
      2 * ‖f p‖ * ‖covLap V A f p‖ + 6 * (‖cdMap A f p‖ * N)^2 := by
  rw [defect_laplacian A f V hA hf hV hp]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_add_le _ _).trans
    simp only [norm_mul, norm_conj]
    exact le_of_eq (by ring)
  · rw [norm_mul, Complex.norm_ofNat]
    have bnd (j : Fin 3) : ‖cd A f (V j) p‖ ≤ ‖cdMap A f p‖ * N := by
      change ‖cov A f p (V j p)‖ ≤ _
      rw [← cdMap_apply]
      exact ((cdMap A f p).le_opNorm (V j p)).trans (mul_le_mul_of_nonneg_left (hn j) (norm_nonneg _))
    have term (j : Fin 3) :
        ‖conj (cd A f (V j) p) * cd A f (V j) p‖ ≤ (‖cdMap A f p‖ * N)^2 := by
      rw [norm_mul, norm_conj, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (bnd j) 2
    have hs := (norm_sum_le (Finset.univ : Finset (Fin 3)) _).trans
      (Finset.sum_le_sum (fun j _ => term j))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hs
    linarith only [hs]

end Submission.Obl.Weinstein__fixedDegreeCriticalFamily.NearUnit
