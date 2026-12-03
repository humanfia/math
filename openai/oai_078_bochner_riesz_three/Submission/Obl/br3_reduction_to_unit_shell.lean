import Mathlib
import ChallengeDeps
import Submission.Seed.BR3.Basic
import Submission.Obl.br3_disc_slicing
import Submission.Obl.br3_endpoint_expansion
import Submission.Obl.br3_schwartz_convolution
import Submission.Obl.br3_young_l1_l3
import Submission.Obl.br3_symbol_dyadic_decomposition
import Submission.Obl.br3_reduction_to_unit_shell.SignedRescaling
import Submission.Obl.br3_dyadic_convolution_sum

open MeasureTheory FourierTransform

namespace Submission.Obl.br3_reduction_to_unit_shell

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The integral kernel in the frozen statements, with the Fourier normalization
of `ChallengeDeps`. -/
noncomputable def kernel (δ : ℝ) (x : E) : ℂ :=
  ∫ ξ : E, ((max (1 - ‖ξ‖ ^ 2) 0 ^ δ : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℝ))

theorem kernel_eq_fourierInv (δ : ℝ) :
    kernel δ = 𝓕⁻ (fun ξ : E => (Seed.BR3.brMult δ ξ : ℂ)) := by
  funext x
  rw [kernel, Real.fourierInv_eq']
  congr 1
  funext ξ
  rw [smul_eq_mul]
  have he : ((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * Complex.I * (inner ℝ x ξ : ℝ) := by
    rw [real_inner_comm x ξ]
    push_cast
    ring
  rw [he]
  exact mul_comm _ _

theorem kernel_continuous {δ : ℝ} (hδ : 0 < δ) : Continuous (kernel δ) := by
  rw [kernel_eq_fourierInv]
  have hc : Continuous (𝓕 (fun ξ : E => (Seed.BR3.brMult δ ξ : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (Seed.BR3.integrable_brMult hδ)
  change Continuous (fun x : E => 𝓕⁻ (fun ξ : E => (Seed.BR3.brMult δ ξ : ℂ)) x)
  simp_rw [Real.fourierInv_eq_fourier_neg]
  exact hc.comp continuous_neg

theorem kernel_bounded (δ : ℝ) : ∃ B : ℝ, ∀ x : E, ‖kernel δ x‖ ≤ B := by
  refine ⟨∫ ξ : E, ‖(Seed.BR3.brMult δ ξ : ℂ)‖, fun x => ?_⟩
  rw [kernel_eq_fourierInv, Real.fourierInv_eq_fourier_neg]
  exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

end Submission.Obl.br3_reduction_to_unit_shell

theorem Submission.br3_reduction_to_unit_shell : (∀ ν : ℝ, 0 < ν → ∀ M : ℕ → ℝ, ∃ C : ℝ, ∀ lam : ℝ, 2 ≤ lam → ∀ a : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a → tsupport a ⊆ {z : EuclideanSpace ℝ (Fin 3) | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} → (∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin 3)), ‖iteratedFDeriv ℝ k a z‖ ≤ M k) → ∀ f : EuclideanSpace ℝ (Fin 3) → ℂ, MeasureTheory.MemLp f 3 MeasureTheory.volume → MeasureTheory.eLpNorm (fun z : EuclideanSpace ℝ (Fin 3) => ∫ y, Complex.exp (2 * Real.pi * Complex.I * ((lam * ‖z - y‖ : ℝ) : ℂ)) * a (z - y) * f y) 3 MeasureTheory.volume ≤ ENNReal.ofReal (C * lam ^ (-1 + ν)) * MeasureTheory.eLpNorm f 3 MeasureTheory.volume) → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ, MeasureTheory.eLpNorm (bochnerRiesz δ f) 3 MeasureTheory.volume ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (⇑f) 3 MeasureTheory.volume := by
  intro hunit δ hδ
  let K := Obl.br3_reduction_to_unit_shell.kernel δ
  obtain ⟨bp, bm, hbp, hbm, hexp, hsymbol⟩ := br3_endpoint_expansion δ hδ
  have hKexp : ∀ x : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖x‖ →
      K x = ((Real.pi / (δ + 1) : ℝ) : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I * (‖x‖ : ℂ)) * bp ‖x‖ +
         Complex.exp (-(2 * Real.pi * Complex.I * (‖x‖ : ℂ))) * bm ‖x‖) := by
    intro x _
    dsimp [K, Obl.br3_reduction_to_unit_shell.kernel]
    rw [br3_disc_slicing δ hδ x, hexp ‖x‖]
  obtain ⟨M, K0, a, H, hK0, ha, hH, hHcompact, hlimit, hbounded⟩ :=
    br3_symbol_dyadic_decomposition δ hδ
      ((Real.pi / (δ + 1) : ℝ) : ℂ) bp bm hbp hbm hsymbol K
      (Obl.br3_reduction_to_unit_shell.kernel_continuous hδ)
      (Obl.br3_reduction_to_unit_shell.kernel_bounded δ) hKexp
  obtain ⟨Cs, hCs, hshell⟩ := Obl.br3_reduction_to_unit_shell.signed_shell_rescaling hunit δ (δ / 2)
    (by positivity) M
  have hnorm : ∀ (s : Bool) (n : ℕ)
      (f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ),
      eLpNorm (fun x : EuclideanSpace ℝ (Fin 3) => ∫ y,
        H s n (x - y) * f y) 3 volume ≤
      ENNReal.ofReal (Cs * ((2 : ℝ) ^ (n + 1)) ^ (-δ + δ / 2)) *
        eLpNorm (⇑f) 3 volume := by
    intro s n f
    have hlam : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      calc
        (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    simpa only [hH] using
      hshell ((2 : ℝ) ^ (n + 1)) hlam s (a s n)
        (ha s n).1 (ha s n).2.1 (ha s n).2.2 (⇑f) (f.memLp 3)
  obtain ⟨C, hC⟩ := br3_dyadic_convolution_sum br3_young_l1_l3 δ (δ / 2)
    (by positivity) (by linarith) K K0 H hK0 hHcompact hlimit hbounded Cs hCs hnorm
  refine ⟨C, fun f => ?_⟩
  have hrepre : bochnerRiesz δ (⇑f) = fun x : EuclideanSpace ℝ (Fin 3) =>
      ∫ y : EuclideanSpace ℝ (Fin 3), K (x - y) * f y := by
    funext x
    exact br3_schwartz_convolution δ hδ f x
  rw [hrepre]
  exact hC f
