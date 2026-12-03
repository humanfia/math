import Submission.Obl.br3_endpoint_moment_of_finite_synthesis_estimates.RootCertificates

/-!
A fixed scalar turns any uniformly Gevrey window family of order at most
nine into the exact canonical root class. The factorial slack absorbs an
arbitrary fixed exponential constant in the derivative order.
-/

namespace Submission.Obl.br3_endpoint_moment_of_finite_synthesis_estimates

open MeasureTheory
open scoped ContDiff

theorem canonical_jet_le_of_gevrey {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    {s : ℕ} (hs : s ≤ 9) (k : ℕ) :
    (K * Real.exp C + 1)⁻¹ * (K * C ^ k * (Nat.factorial k : ℝ) ^ s) ≤
      (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10 := by
  have hf : 0 < (Nat.factorial k : ℝ) := by positivity
  have hf1 : 1 ≤ (Nat.factorial k : ℝ) := by exact_mod_cast k.factorial_pos
  have hpow : C ^ k ≤ Real.exp C * (Nat.factorial k : ℝ) :=
    (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp C hC k)
  have hd : 0 < K * Real.exp C + 1 := by positivity
  have hratio : (K * Real.exp C + 1)⁻¹ * (K * Real.exp C) ≤ 1 := by
    have h : (K * Real.exp C) / (K * Real.exp C + 1) ≤ 1 :=
      (div_le_one hd).mpr (by linarith)
    simpa only [div_eq_mul_inv, mul_comm] using h
  calc
    _ ≤ (K * Real.exp C + 1)⁻¹ *
        (K * (Real.exp C * (Nat.factorial k : ℝ)) * (Nat.factorial k : ℝ) ^ s) := by
      gcongr
    _ = ((K * Real.exp C + 1)⁻¹ * (K * Real.exp C)) *
        (Nat.factorial k : ℝ) ^ (s + 1) := by ring
    _ ≤ (Nat.factorial k : ℝ) ^ (s + 1) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hratio (by positivity)
    _ ≤ (Nat.factorial k : ℝ) ^ 10 :=
      pow_le_pow_right₀ hf1 (by omega)
    _ ≤ (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10 := by
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

/-- The normalization factor depends only on the fixed Gevrey bounds. -/
theorem canonicalWindow_of_gevrey {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    {s : ℕ} (hs : s ≤ 9) {ψ : Plane → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : ∀ v, ψ v ≠ 0 → ‖v‖ ≤ 100)
    (hjet : ∀ k v, ‖iteratedFDeriv ℝ k ψ v‖ ≤
      K * C ^ k * (Nat.factorial k : ℝ) ^ s) :
    CanonicalWindow (fun v => (K * Real.exp C + 1)⁻¹ • ψ v) := by
  have hd : 0 < K * Real.exp C + 1 := by positivity
  refine ⟨hψ.const_smul _, ?_, ?_⟩
  · intro v hv
    apply hsupp v
    intro hzero
    exact hv (by simp [hzero])
  · intro k v
    rw [iteratedFDeriv_const_smul_apply' (hψ.contDiffAt.of_le (by exact_mod_cast le_top)),
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
    exact (mul_le_mul_of_nonneg_left (hjet k v) (inv_nonneg.mpr hd.le)).trans
      (canonical_jet_le_of_gevrey hK hC hs k)

/-- Scalar normalization has the expected exact effect on a root mass. -/
theorem rootMass_smul (Φ : ℝ → Plane → Plane → ℝ) (lam ρ α : ℝ)
    (f : Plane → ℂ) (V X : Plane) (ψ : Plane → ℂ) :
    rootMass Φ lam ρ f V X (fun v => α • ψ v) =
      α ^ 2 * rootMass Φ lam ρ f V X ψ := by
  unfold rootMass
  have hi : (∫ v, Complex.exp (Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ)) *
      (α • ψ (ρ⁻¹ • (v - V))) * f v) =
      (α : ℂ) * ∫ v, Complex.exp (Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ)) *
        ψ (ρ⁻¹ • (v - V)) * f v := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with v
    change Complex.exp (Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ)) *
      ((α : ℂ) * ψ (ρ⁻¹ • (v - V))) * f v =
        (α : ℂ) * (Complex.exp (Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ)) *
          ψ (ρ⁻¹ • (v - V)) * f v)
    ring
  rw [hi, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simp only [mul_pow, sq_abs]
  ring

/-- A Gevrey analysis test is controlled by a canonical root mass with a
single fixed loss, uniformly over frequency, phase, input and centers. -/
theorem exists_canonical_rootMass_control {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    {s : ℕ} (hs : s ≤ 9) {ψ : Plane → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : ∀ v, ψ v ≠ 0 → ‖v‖ ≤ 100)
    (hjet : ∀ k v, ‖iteratedFDeriv ℝ k ψ v‖ ≤
      K * C ^ k * (Nat.factorial k : ℝ) ^ s) :
    ∃ ψ₀ : Plane → ℂ, CanonicalWindow ψ₀ ∧
      ∀ (Φ : ℝ → Plane → Plane → ℝ) (lam ρ : ℝ) (f : Plane → ℂ) (V X : Plane),
        rootMass Φ lam ρ f V X ψ =
          (K * Real.exp C + 1) ^ 2 * rootMass Φ lam ρ f V X ψ₀ := by
  refine ⟨fun v => (K * Real.exp C + 1)⁻¹ • ψ v,
    canonicalWindow_of_gevrey hK hC hs hψ hsupp hjet, ?_⟩
  intro Φ lam ρ f V X
  rw [rootMass_smul]
  have hd : K * Real.exp C + 1 ≠ 0 := ne_of_gt (by positivity)
  field_simp

end Submission.Obl.br3_endpoint_moment_of_finite_synthesis_estimates
