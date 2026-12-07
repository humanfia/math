import Submission.Obl.br3_uniform_reference_root_windows.Window

/-!
# Uniform jets of the phase-adapted windows

On a bounded position range `‖X‖ ≤ D`, with `λρ² = 1` and `ρ ≤ 1`, the residual phase is
uniformly Gevrey of order three on the window support `‖w‖ ≤ 2`:

* its gradient `λρ (Δ(w) - Δ(0))` (`Δ = gradDiff`) is at most `‖X‖ A² ‖w‖`, by the mean value
  inequality and the first-order bound `‖DΔ‖ ≤ ‖X‖ A² ρ`;
* its derivatives of order `j + 1 ≥ 2` are those of the pair phase, at most
  `λ ρ^(j+1) ‖X‖ A^(j+1) (j!)³ ≤ ‖X‖ A^(j+1) (j!)³`.

Hence `e^{iΨ}` and the window `η = χ e^{iΨ}` have the Gevrey bounds
`‖Dⁿη‖ ≤ C (C + 2B)ⁿ (n!)³` with `B = (1 + 2D) A²` (off the support `η` vanishes near the
point), and `θ = κ⁻¹ conj η` with `κ = C exp(C + 2B) + 1` is in the canonical root class.
-/

open MeasureTheory Set Metric Filter
open scoped ContDiff Nat RealInnerProductSpace ComplexConjugate Topology

namespace Submission.Obl.br3_uniform_reference_root_windows

open Submission.Obl.br3_restricted_root_packet_bounds.GramDecay
open GramPhase Pair

variable {χ : E2 → ℝ} {ζ : E2 → E2 → E2} {Φ : ℝ → E2 → E2 → ℝ}

theorem modVec_eq_gradDiff (ζ : E2 → E2 → E2) (ρ : ℝ) (V X : E2) :
    modVec ζ V X = gradDiff ζ (1 / 2) ρ V X 0 0 := by
  simp [modVec, gradDiff, neg_smul]

theorem hasFDerivAt_resPhase
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam ρ : ℝ) (V X w : E2) :
    HasFDerivAt (resPhase ζ Φ lam ρ V X)
      ((lam * ρ) • innerSL ℝ (gradDiff ζ (1 / 2) ρ V X 0 w - modVec ζ V X)) w := by
  have h1 := hasFDerivAt_pairPhase half_mem_Icc hgrad lam ρ V X 0 w
  have h2 : HasFDerivAt (fun w : E2 => lam * ρ * ⟪modVec ζ V X, w⟫)
      ((lam * ρ) • innerSL ℝ (modVec ζ V X)) w := by
    have : (fun w : E2 => lam * ρ * ⟪modVec ζ V X, w⟫) =
        ⇑((lam * ρ) • innerSL ℝ (modVec ζ V X)) := by
      funext w
      simp [innerSL_apply_apply]
    rw [this]
    exact ContinuousLinearMap.hasFDerivAt _
  have h3 := h1.sub h2
  rw [map_sub, smul_sub]
  exact h3

theorem fderiv_resPhase
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam ρ : ℝ) (V X : E2) :
    fderiv ℝ (resPhase ζ Φ lam ρ V X) =
      fun w => (lam * ρ) • innerSL ℝ (gradDiff ζ (1 / 2) ρ V X 0 w - modVec ζ V X) :=
  funext fun w => (hasFDerivAt_resPhase hgrad lam ρ V X w).fderiv

/-- Derivatives of the residual phase through those of the gradient difference. -/
theorem norm_iteratedFDeriv_resPhase_succ_le (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ) (V X : E2) (j : ℕ) (w : E2) :
    ‖iteratedFDeriv ℝ (j + 1) (resPhase ζ Φ lam ρ V X) w‖ ≤
      lam * ρ * ‖iteratedFDeriv ℝ j
        (fun w => gradDiff ζ (1 / 2) ρ V X 0 w - modVec ζ V X) w‖ := by
  rw [← norm_iteratedFDeriv_fderiv, fderiv_resPhase hgrad]
  set G : E2 → E2 := fun w => gradDiff ζ (1 / 2) ρ V X 0 w - modVec ζ V X with hG_def
  have hG : ContDiff ℝ ∞ G := (contDiff_gradDiff hζ _ ρ V X 0).sub contDiff_const
  have hIG : ContDiff ℝ ∞ (fun w => innerSL ℝ (G w)) := (innerSL ℝ).contDiff.comp hG
  have heq : (fun w => (lam * ρ) • innerSL ℝ (G w)) =
      (lam * ρ) • (fun w => innerSL ℝ (G w)) := rfl
  rw [heq, iteratedFDeriv_const_smul_apply (hIG.contDiffAt.of_le (by exact_mod_cast le_top)),
    norm_smul, Real.norm_of_nonneg (mul_nonneg hlam hρ)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hlam hρ)
  have h1 := (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ).norm_iteratedFDeriv_comp_left
    (f := G) (x := w) (n := j) hG.contDiffAt (by exact_mod_cast le_top)
  calc ‖iteratedFDeriv ℝ j (fun w => innerSL ℝ (G w)) w‖
      ≤ ‖(innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ)‖ * ‖iteratedFDeriv ℝ j G w‖ := h1
    _ ≤ 1 * ‖iteratedFDeriv ℝ j G w‖ :=
        mul_le_mul_of_nonneg_right (norm_innerSL_le ℝ) (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ j G w‖ := one_mul _

/-- Higher derivatives do not see the constant. -/
theorem iteratedFDeriv_sub_const_eq {f : E2 → E2} (hf : ContDiff ℝ ∞ f) (c : E2) {j : ℕ}
    (hj : j ≠ 0) (w : E2) :
    iteratedFDeriv ℝ j (fun w => f w - c) w = iteratedFDeriv ℝ j f w := by
  have h := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := j) (f := f) (g := fun _ => c) (x := w)
    (hf.contDiffAt.of_le (by exact_mod_cast le_top)) contDiffAt_const
  have h' : (f - fun _ => c) = fun w => f w - c := rfl
  rw [h'] at h
  rw [h, iteratedFDeriv_const_of_ne hj, Pi.zero_apply, sub_zero]

/-- The mean value bound for the gradient difference. -/
theorem norm_gradDiff_sub_le (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) {A : ℝ}
    (hA : ∀ (k : ℕ) (q : E2 × E2),
      ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤
        A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (V X w : E2) :
    ‖gradDiff ζ (1 / 2) ρ V X 0 w - gradDiff ζ (1 / 2) ρ V X 0 0‖ ≤ ‖X‖ * A ^ 2 * ρ * ‖w‖ := by
  have hd : Differentiable ℝ (gradDiff ζ (1 / 2) ρ V X 0) :=
    (contDiff_gradDiff hζ _ ρ V X 0).differentiable (by simp)
  have hb : ∀ y ∈ (univ : Set E2), ‖fderiv ℝ (gradDiff ζ (1 / 2) ρ V X 0) y‖ ≤
      ‖X‖ * A ^ 2 * ρ := by
    intro y _
    have h := norm_iteratedFDeriv_gradDiff_le hζ hA half_mem_Icc hρ V X 0 1 y
    rw [norm_iteratedFDeriv_one] at h
    simpa using h
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ => (hd y)) hb
    (mem_univ (0 : E2)) (mem_univ w)
  simpa using h

theorem factor_bound {D A : ℝ} (hD : 0 ≤ D) (hA : 1 ≤ A) (j : ℕ) :
    D * A ^ (j + 2) * (((j + 1)! : ℕ) : ℝ) ^ 3 ≤
      ((1 + 2 * D) * A ^ 2) ^ (j + 2) * (((j + 2)! : ℕ) : ℝ) ^ 3 := by
  have h1 : D ≤ (1 + 2 * D) ^ (j + 2) :=
    (by linarith : D ≤ 1 + 2 * D).trans (le_self_pow₀ (by linarith) (by omega))
  have h2 : A ^ (j + 2) ≤ (A ^ 2) ^ (j + 2) :=
    pow_le_pow_left₀ (by linarith) (le_self_pow₀ hA (by norm_num)) _
  have h3 : (((j + 1)! : ℕ) : ℝ) ^ 3 ≤ (((j + 2)! : ℕ) : ℝ) ^ 3 := by
    have h4 : ((j + 1)! : ℕ) ≤ (j + 2)! := Nat.factorial_le (by omega)
    have h5 : (((j + 1)! : ℕ) : ℝ) ≤ (((j + 2)! : ℕ) : ℝ) := by exact_mod_cast h4
    exact pow_le_pow_left₀ (by positivity) h5 3
  rw [mul_pow]
  have hA0 : 0 ≤ A ^ (j + 2) := pow_nonneg (by linarith) _
  calc D * A ^ (j + 2) * (((j + 1)! : ℕ) : ℝ) ^ 3
      ≤ (1 + 2 * D) ^ (j + 2) * (A ^ 2) ^ (j + 2) * (((j + 2)! : ℕ) : ℝ) ^ 3 := by
        gcongr

/-- **The residual phase is uniformly Gevrey of order three on the window support.** -/
theorem norm_iteratedFDeriv_resPhase_le (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) {A : ℝ}
    (hA1 : 1 ≤ A)
    (hA : ∀ (k : ℕ) (q : E2 × E2),
      ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤
        A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3)
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    {lam ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hlr : lam * ρ ^ 2 = 1) {D : ℝ} (hD : 0 ≤ D)
    (V X : E2) (hX : ‖X‖ ≤ D) (w : E2) (hw : ‖w‖ ≤ 2) (j : ℕ) :
    ‖iteratedFDeriv ℝ (j + 1) (resPhase ζ Φ lam ρ V X) w‖ ≤
      ((1 + 2 * D) * A ^ 2) ^ (j + 1) * (((j + 1)! : ℕ) : ℝ) ^ 3 := by
  have hlam : 0 ≤ lam := by
    by_contra h
    have : lam * ρ ^ 2 < 0 := mul_neg_of_neg_of_pos (not_le.mp h) (by positivity)
    linarith
  refine (norm_iteratedFDeriv_resPhase_succ_le hζ hgrad hlam hρ0.le V X j w).trans ?_
  have hX0 : 0 ≤ ‖X‖ := norm_nonneg _
  have hA0 : 0 ≤ A := by linarith
  rcases j with _ | j
  · rw [norm_iteratedFDeriv_zero, modVec_eq_gradDiff ζ ρ]
    have h := norm_gradDiff_sub_le hζ hA hρ0.le V X w
    calc lam * ρ * ‖gradDiff ζ (1 / 2) ρ V X 0 w - gradDiff ζ (1 / 2) ρ V X 0 0‖
        ≤ lam * ρ * (‖X‖ * A ^ 2 * ρ * ‖w‖) :=
          mul_le_mul_of_nonneg_left h (mul_nonneg hlam hρ0.le)
      _ = (lam * ρ ^ 2) * (‖X‖ * A ^ 2 * ‖w‖) := by ring
      _ = ‖X‖ * A ^ 2 * ‖w‖ := by rw [hlr, one_mul]
      _ ≤ D * A ^ 2 * 2 := by gcongr
      _ ≤ ((1 + 2 * D) * A ^ 2) ^ (0 + 1) * (((0 + 1)! : ℕ) : ℝ) ^ 3 := by
          simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, one_pow, mul_one]
          nlinarith [sq_nonneg A]
  · rw [iteratedFDeriv_sub_const_eq (contDiff_gradDiff hζ _ ρ V X 0) _ (by omega)]
    have h := norm_iteratedFDeriv_gradDiff_le hζ hA half_mem_Icc hρ0.le V X 0 (j + 1) w
    rw [sub_zero] at h
    have hρj : ρ ^ j ≤ 1 := pow_le_one₀ hρ0.le hρ1
    calc lam * ρ * ‖iteratedFDeriv ℝ (j + 1) (gradDiff ζ (1 / 2) ρ V X 0) w‖
        ≤ lam * ρ * (‖X‖ * (A ^ (j + 1 + 1) * (((j + 1)! : ℕ) : ℝ) ^ 3) * ρ ^ (j + 1)) :=
          mul_le_mul_of_nonneg_left h (mul_nonneg hlam hρ0.le)
      _ = (lam * ρ ^ 2) * ρ ^ j * (‖X‖ * A ^ (j + 2) * (((j + 1)! : ℕ) : ℝ) ^ 3) := by ring
      _ = ρ ^ j * (‖X‖ * A ^ (j + 2) * (((j + 1)! : ℕ) : ℝ) ^ 3) := by rw [hlr, one_mul]
      _ ≤ 1 * (D * A ^ (j + 2) * (((j + 1)! : ℕ) : ℝ) ^ 3) := by
          gcongr
      _ ≤ ((1 + 2 * D) * A ^ 2) ^ (j + 1 + 1) * (((j + 1 + 1)! : ℕ) : ℝ) ^ 3 := by
          rw [one_mul]
          exact factor_bound hD hA1 j

end Submission.Obl.br3_uniform_reference_root_windows
