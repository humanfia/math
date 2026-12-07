-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Complex/Beltrami/Coefficient.lean, DifferentialGeometry/Analysis/Complex/Beltrami/LinearParts.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.RealDeriv

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Complex/Beltrami/Coefficient.lean ======
section


section

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate

namespace DifferentialGeometry.Analysis

def beltramiCoefficient (a b c : ℝ) : ℂ :=
  ((a - b : ℝ) + (2 * c : ℝ) * Complex.I) / (a + b + 2 * Real.sqrt (a * b - c ^ 2) : ℝ)

theorem norm_beltramiCoefficient_lt_one {a b c : ℝ}
    (ha : 0 < a) (hdet : 0 < a * b - c ^ 2) :
    ‖beltramiCoefficient a b c‖ < 1 := by
  have hb : 0 < b := by nlinarith [sq_nonneg c]
  let d := Real.sqrt (a * b - c ^ 2)
  have hd : 0 < d := Real.sqrt_pos.mpr hdet
  have hd2 : d ^ 2 = a * b - c ^ 2 := Real.sq_sqrt hdet.le
  have hs : 0 < a + b + 2 * d := by positivity
  have hn : ‖((a - b : ℝ) : ℂ) + (2 * c : ℝ) * Complex.I‖ ^ 2 =
      (a - b) ^ 2 + (2 * c) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have hsmall : ‖((a - b : ℝ) : ℂ) + (2 * c : ℝ) * Complex.I‖ < a + b + 2 * d := by
    nlinarith [norm_nonneg (((a - b : ℝ) : ℂ) + (2 * c : ℝ) * Complex.I), mul_pos hd hs]
  rw [beltramiCoefficient, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le]
  exact (div_lt_one hs).mpr hsmall

theorem contDiffOn_beltramiCoefficient
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ∞ω} {a b c : X → ℝ} {s : Set X}
    (ha : ContDiffOn ℝ n a s) (hb : ContDiffOn ℝ n b s) (hc : ContDiffOn ℝ n c s)
    (ha0 : ∀ x ∈ s, 0 < a x)
    (hdet : ∀ x ∈ s, 0 < a x * b x - c x ^ 2) :
    ContDiffOn ℝ n (fun x => beltramiCoefficient (a x) (b x) (c x)) s := by
  have hsq := ((ha.mul hb).sub (hc.pow 2)).sqrt (fun x hx => (hdet x hx).ne')
  have hnum : ContDiffOn ℝ n (fun x => ((a x - b x : ℝ) : ℂ) +
      (2 * c x : ℝ) * Complex.I) s :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (ha.sub hb)).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul hc)).mul contDiffOn_const)
  have hden : ContDiffOn ℝ n (fun x => (a x + b x + 2 * Real.sqrt (a x * b x - c x ^ 2) : ℝ)) s :=
    (ha.add hb).add (contDiffOn_const.mul hsq)
  have hinv := hden.inv (fun x hx => by
    have hp : 0 < a x + b x + 2 * Real.sqrt (a x * b x - c x ^ 2) :=
      add_pos_of_pos_of_nonneg
        (add_pos (ha0 x hx) (by nlinarith [hdet x hx, ha0 x hx, sq_nonneg (c x)])) (by positivity)
    exact hp.ne')
  have hresult := hinv.smul hnum
  exact hresult.congr fun x hx => by
    change beltramiCoefficient (a x) (b x) (c x) =
      (a x + b x + 2 * Real.sqrt (a x * b x - c x ^ 2))⁻¹ •
        (((a x - b x : ℝ) : ℂ) + (2 * c x : ℝ) * Complex.I)
    simp only [beltramiCoefficient, Complex.real_smul, div_eq_mul_inv,
      Complex.ofReal_inv, mul_comm]

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Complex/Beltrami/Coefficient.lean ======

-- ====== begin DifferentialGeometry/Analysis/Complex/Beltrami/LinearParts.lean ======
section


section

noncomputable section
open scoped ComplexConjugate

namespace DifferentialGeometry.Analysis

def complexLinearPart (L : ℂ →L[ℝ] ℂ) : ℂ := (L 1 - Complex.I * L Complex.I) / 2

def complexAntilinearPart (L : ℂ →L[ℝ] ℂ) : ℂ := (L 1 + Complex.I * L Complex.I) / 2

theorem apply_eq_complexLinearPart_mul_add_complexAntilinearPart_mul_conj
    (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    L z = complexLinearPart L * z + complexAntilinearPart L * conj z := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  rw [hz, map_add, map_smul, map_smul]
  apply Complex.ext <;>
    simp [complexLinearPart, complexAntilinearPart, Complex.mul_re, Complex.mul_im,
      Complex.real_smul] <;> ring

theorem beltrami_eq_iff_complex_linear_factor (L : ℂ →L[ℝ] ℂ) (μ : ℂ) :
    complexAntilinearPart L = μ * complexLinearPart L ↔
      ∀ z : ℂ, L z = complexLinearPart L * (z + μ * conj z) := by
  constructor
  · intro h z
    rw [apply_eq_complexLinearPart_mul_add_complexAntilinearPart_mul_conj, h]
    ring
  · intro h
    have h1 := h 1
    have hI := h Complex.I
    have ha : complexAntilinearPart L = (L 1 + Complex.I * L Complex.I) / 2 := rfl
    rw [ha, h1, hI]
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im] <;> ring

end DifferentialGeometry.Analysis

end

end

section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem complexLinearPart_smul (c : ℂ) (L : ℂ →L[ℝ] ℂ) :
    complexLinearPart (c • L) = c * complexLinearPart L := by
  simp only [complexLinearPart, smul_apply, smul_eq_mul]
  ring

theorem complexAntilinearPart_smul (c : ℂ) (L : ℂ →L[ℝ] ℂ) :
    complexAntilinearPart (c • L) = c * complexAntilinearPart L := by
  simp only [complexAntilinearPart, smul_apply, smul_eq_mul]
  ring

theorem beltrami_fderiv_comp_holomorphic
    {W F : ℂ → ℂ} {z μ : ℂ} (hW : DifferentiableAt ℝ W z)
    (hF : DifferentiableAt ℂ F (W z))
    (hBel : complexAntilinearPart (fderiv ℝ W z) = μ * complexLinearPart (fderiv ℝ W z)) :
    complexAntilinearPart (fderiv ℝ (fun w => F (W w)) z) =
      μ * complexLinearPart (fderiv ℝ (fun w => F (W w)) z) := by
  have hh := (hF.hasDerivAt.complexToReal_fderiv.comp z hW.hasFDerivAt).fderiv
  have heq : fderiv ℝ (fun w => F (W w)) z = deriv F (W z) • fderiv ℝ W z := by
    change fderiv ℝ (fun w => F (W w)) z = _ at hh
    rw [hh]
    ext v
    simp
  rw [heq, complexAntilinearPart_smul, complexLinearPart_smul, hBel]
  ring

end DifferentialGeometry.Analysis

end

end

section

noncomputable section
open scoped ComplexConjugate

namespace DifferentialGeometry.Analysis

theorem complexLinearPart_ne_zero_of_beltrami_of_ne_zero
    {L : ℂ →L[ℝ] ℂ} {μ : ℂ} (hL : L ≠ 0)
    (hBel : complexAntilinearPart L = μ * complexLinearPart L) : complexLinearPart L ≠ 0 := by
  intro ha
  apply hL
  ext z
  rw [apply_eq_complexLinearPart_mul_add_complexAntilinearPart_mul_conj, hBel, ha]
  simp

theorem apply_eq_smul_of_same_beltrami
    (L K : ℂ →L[ℝ] ℂ) {μ : ℂ} (hK : K ≠ 0)
    (hLBel : complexAntilinearPart L = μ * complexLinearPart L)
    (hKBel : complexAntilinearPart K = μ * complexLinearPart K) (z : ℂ) :
    L z = (complexLinearPart L / complexLinearPart K) * K z := by
  have hα := complexLinearPart_ne_zero_of_beltrami_of_ne_zero hK hKBel
  rw [(beltrami_eq_iff_complex_linear_factor L μ).mp hLBel z,
    (beltrami_eq_iff_complex_linear_factor K μ).mp hKBel z]
  field_simp

theorem comp_inverse_apply_eq_mul_of_same_beltrami
    (L : ℂ →L[ℝ] ℂ) (K : ℂ ≃L[ℝ] ℂ) {μ : ℂ}
    (hLBel : complexAntilinearPart L = μ * complexLinearPart L)
    (hKBel : complexAntilinearPart K.toContinuousLinearMap =
      μ * complexLinearPart K.toContinuousLinearMap) (z : ℂ) :
    L (K.symm z) = (complexLinearPart L / complexLinearPart K.toContinuousLinearMap) * z := by
  have hK : K.toContinuousLinearMap ≠ 0 := by
    intro hz
    have hh : K (1 : ℂ) = K 0 := by rw [map_zero]; exact congrArg (fun k : ℂ →L[ℝ] ℂ => k 1) hz
    exact one_ne_zero (K.injective hh)
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using
    apply_eq_smul_of_same_beltrami L K.toContinuousLinearMap hK hLBel hKBel (K.symm z)

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Complex/Beltrami/LinearParts.lean ======
