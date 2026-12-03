import Submission.Obl.br3_unit_shell_localization.Localization

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Submission.Obl.br3_unit_shell_localization

/-- The planar positive-height estimate assumed in the frozen theorem. -/
def SlicedShell : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ M : ℕ → ℝ, ∃ C : ℝ, ∀ lam : ℝ, 2 ≤ lam →
    ∀ a : E3 → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a →
    tsupport a ⊆ {z : E3 | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ (1 / 8 : ℝ) ≤ z 2} →
    (∀ k z, ‖iteratedFDeriv ℝ k a z‖ ≤ M k) →
    ∀ g : E2 → ℂ, MemLp g 3 volume → (∀ v, (3 : ℝ) < ‖v‖ → g v = 0) →
    eLpNorm (fun z : E3 => ∫ y,
      Complex.exp (2 * Real.pi * Complex.I * ((lam * ‖z - plane y‖ : ℝ) : ℂ)) *
        a (z - plane y) * g y) 3 volume ≤
      ENNReal.ofReal (C * lam ^ (-1 + ν)) * eLpNorm g 3 volume

def shellKernel (lam : ℝ) (a : E3 → ℂ) (w : E3) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((lam * ‖w‖ : ℝ) : ℂ)) * a w

theorem measurable_shellKernel (lam : ℝ) {a : E3 → ℂ} (ha : Continuous a) :
    Measurable (shellKernel lam a) := by
  unfold shellKernel
  fun_prop

theorem norm_shellKernel (lam : ℝ) (a : E3 → ℂ) (w : E3) :
    ‖shellKernel lam a w‖ = ‖a w‖ := by
  simp [shellKernel, Complex.norm_exp]

/-- The planar hypothesis gives the cone estimate for all three-dimensional inputs. -/
theorem coneShell_of_slicedShell (h : SlicedShell) :
    ∀ ν : ℝ, 0 < ν → ∀ M : ℕ → ℝ, ∃ C : ℝ, ∀ lam : ℝ, 2 ≤ lam →
    ∀ a : E3 → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a →
    tsupport a ⊆ {z : E3 | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ (1 / 8 : ℝ) ≤ z 2} →
    (∀ k z, ‖iteratedFDeriv ℝ k a z‖ ≤ M k) →
    ∀ f : E3 → ℂ, MemLp f 3 volume →
    eLpNorm (fun z : E3 => ∫ y,
      Complex.exp (2 * Real.pi * Complex.I * ((lam * ‖z - y‖ : ℝ) : ℂ)) *
        a (z - y) * f y) 3 volume ≤
      ENNReal.ofReal (C * lam ^ (-1 + ν)) * eLpNorm f 3 volume := by
  intro ν hν M
  obtain ⟨C, hC⟩ := h ν hν M
  refine ⟨10 * C, ?_⟩
  intro lam hlam a ha has hMa f hf
  let K := shellKernel lam a
  have hKm : Measurable K := measurable_shellKernel lam ha.continuous
  have hKs : ∀ w, 2 < ‖w‖ → K w = 0 := by
    intro w hw
    have hzero : a w = 0 := by
      by_contra hn
      exact (not_le.mpr hw) (has (subset_tsupport a (Function.mem_support.mpr hn))).2.1
    simp [K, shellKernel, hzero]
  have hKb : ∃ B : ℝ, ∀ w, ‖K w‖ ≤ B := by
    refine ⟨M 0, fun w => ?_⟩
    rw [norm_shellKernel]
    simpa only [norm_iteratedFDeriv_zero] using hMa 0 w
  have hplanar : ∀ g : E2 → ℂ, MemLp g 3 volume →
      (∀ v, 3 < ‖v‖ → g v = 0) →
      eLpNorm (planar K g) 3 volume ≤
        ENNReal.ofReal (C * lam ^ (-1 + ν)) * eLpNorm g 3 volume :=
    hC lam hlam a ha has hMa
  have hb := convolution_bound_of_planar_ae hKm hKs hKb
    (ENNReal.ofReal (C * lam ^ (-1 + ν))) hplanar hf
  change eLpNorm (conv K f) 3 volume ≤ _
  calc
    _ ≤ 10 * ENNReal.ofReal (C * lam ^ (-1 + ν)) * eLpNorm f 3 volume := hb
    _ = ENNReal.ofReal (10 * (C * lam ^ (-1 + ν))) * eLpNorm f 3 volume := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 10)]
      norm_num
    _ = _ := by rw [mul_assoc]

end Submission.Obl.br3_unit_shell_localization
