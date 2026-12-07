import Submission.Obl.br3_reduction_to_unit_shell.Rescaling
import Submission.Obl.br3_reduction_to_unit_shell.Conjugation

/-!
# Rescaling the signed unit shell bound

A unit shell at frequency `R` becomes a physical shell at radius `R`.
The volume factor `R³`, kernel factor `R^(-2-δ)`, and unit shell estimate
`R^(-1+ν)` combine to give `R^(-δ+ν)`.
-/

open MeasureTheory

namespace Submission.Obl.br3_reduction_to_unit_shell

/-- Rescale a fixed positive-phase estimate to either sign on a shell of radius `R`. -/
theorem UnitShellBound.rescale {ν : ℝ} {M : ℕ → ℝ} {C : ℝ}
    (h : UnitShellBound ν M C) (δ : ℝ) {R : ℝ} (hR : 2 ≤ R)
    (s : Bool) {a : R3 → ℂ}
    (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a)
    (hsupp : tsupport a ⊆ {z : R3 | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2})
    (hderiv : ∀ (k : ℕ) (z : R3), ‖iteratedFDeriv ℝ k a z‖ ≤ M k)
    {f : R3 → ℂ} (hf : MemLp f 3 volume) :
    eLpNorm (fun x : R3 => ∫ y : R3,
        (((R ^ (-2 - δ) : ℝ) : ℂ) *
          Complex.exp ((if s then (1 : ℂ) else -1) *
            (2 * Real.pi * Complex.I * (‖x - y‖ : ℂ))) *
          a (R⁻¹ • (x - y))) * f y) 3 volume ≤
      ENNReal.ofReal (C * R ^ (-δ + ν)) * eLpNorm f 3 volume := by
  have hRp : 0 < R := lt_of_lt_of_le (by norm_num) hR
  let K : R3 → ℂ := fun z =>
    Complex.exp ((if s then (1 : ℂ) else -1) *
      (2 * Real.pi * Complex.I * ((R * ‖z‖ : ℝ) : ℂ))) * a z
  have hK (g : R3 → ℂ) (hg : MemLp g 3 volume) :
      eLpNorm (fun x => ∫ y, K (x - y) * g y) 3 volume ≤
        ENNReal.ofReal (C * R ^ (-1 + ν)) * eLpNorm g 3 volume := by
    cases s
    · have hn := h.negative hR ha hsupp hderiv hg
      unfold negativeUnitShell at hn
      simpa [K] using hn
    · have hp := h R hR a ha hsupp hderiv g hg
      unfold unitShell at hp
      simpa [K] using hp
  have hphase (w : R3) : R * ‖R⁻¹ • w‖ = ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRp),
      mul_inv_cancel_left₀ hRp.ne']
  have hfun : (fun x : R3 => ∫ y : R3,
      (((R ^ (-2 - δ) : ℝ) : ℂ) *
        Complex.exp ((if s then (1 : ℂ) else -1) *
          (2 * Real.pi * Complex.I * (‖x - y‖ : ℂ))) *
        a (R⁻¹ • (x - y))) * f y) =
      R ^ (-2 - δ) • (fun x => ∫ y, K (R⁻¹ • (x - y)) * f y) := by
    funext x
    change _ = R ^ (-2 - δ) • ∫ y, K (R⁻¹ • (x - y)) * f y
    rw [← integral_smul]
    congr 1
    funext y
    dsimp only [K]
    rw [hphase]
    simp only [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_eq_complex_ofReal, mul_assoc]
  rw [hfun, eLpNorm_const_smul,
    Real.enorm_eq_ofReal (Real.rpow_nonneg hRp.le _)]
  calc
    _ ≤ ENNReal.ofReal (R ^ (-2 - δ)) *
        (ENNReal.ofReal (R ^ 3) * ENNReal.ofReal (C * R ^ (-1 + ν)) *
          eLpNorm f 3 volume) :=
      mul_le_mul_right (convolution_dilate_bound K _ hK hRp hf) _
    _ = ENNReal.ofReal (C * R ^ (-δ + ν)) * eLpNorm f 3 volume := by
      have hreal : R ^ (-2 - δ) * (R ^ 3 * (C * R ^ (-1 + ν))) =
          C * R ^ (-δ + ν) := by
        calc
          _ = C * (R ^ (-2 - δ) * (R ^ 3 * R ^ (-1 + ν))) := by ring
          _ = _ := by
            rw [← Real.rpow_natCast R 3, ← Real.rpow_add hRp, ← Real.rpow_add hRp]
            congr 2
            ring
      calc
        _ = ENNReal.ofReal (R ^ (-2 - δ) * (R ^ 3 * (C * R ^ (-1 + ν)))) *
            eLpNorm f 3 volume := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg hRp.le _),
            ENNReal.ofReal_mul (pow_nonneg hRp.le 3)]
          ac_rfl
        _ = _ := by rw [hreal]

/-- Enlarging the real constant preserves a unit shell estimate. -/
theorem UnitShellBound.mono_constant {ν : ℝ} {M : ℕ → ℝ} {C D : ℝ}
    (h : UnitShellBound ν M C) (hCD : C ≤ D) : UnitShellBound ν M D := by
  intro R hR a ha hsupp hderiv f hf
  apply (h R hR a ha hsupp hderiv f hf).trans
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (by linarith) _)

/-- Uniform signed physical-shell bounds obtained from the frozen unit shell hypothesis. -/
theorem signed_shell_rescaling
    (h : ∀ ν : ℝ, 0 < ν → ∀ M : ℕ → ℝ, ∃ C : ℝ, UnitShellBound ν M C)
    (δ ν : ℝ) (hν : 0 < ν) (M : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → ∀ (s : Bool) (a : R3 → ℂ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a →
      tsupport a ⊆ {z : R3 | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} →
      (∀ (k : ℕ) (z : R3), ‖iteratedFDeriv ℝ k a z‖ ≤ M k) →
      ∀ f : R3 → ℂ, MemLp f 3 volume →
        eLpNorm (fun x : R3 => ∫ y : R3,
          (((R ^ (-2 - δ) : ℝ) : ℂ) *
            Complex.exp ((if s then (1 : ℂ) else -1) *
              (2 * Real.pi * Complex.I * (‖x - y‖ : ℂ))) *
            a (R⁻¹ • (x - y))) * f y) 3 volume ≤
          ENNReal.ofReal (C * R ^ (-δ + ν)) * eLpNorm f 3 volume := by
  obtain ⟨C, hC⟩ := h ν hν M
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro R hR s a ha hsupp hderiv f hf
  exact (hC.mono_constant (le_max_left _ _)).rescale δ hR s ha hsupp hderiv hf

end Submission.Obl.br3_reduction_to_unit_shell
