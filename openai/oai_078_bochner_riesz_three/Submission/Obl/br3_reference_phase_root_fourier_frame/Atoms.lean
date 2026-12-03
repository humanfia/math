import Mathlib
import Submission.Obl.br3_reference_phase_root_fourier_frame.Windows
import Submission.Obl.br3_reference_phase_root_fourier_frame.PlaneFrame

/-!
# Root atoms against the reference phase

The root atom `ρ⁻¹ η((v - V)/ρ) exp(-iλΦ(1/2, X, v))` with the window `η = win …` of `Windows`
equals the explicit reference-phase Fourier modulation
`ρ⁻¹ χ((v - V)/ρ) exp(-iλΦ(1/2, 0, v)) exp(-iλ⟪ξ, v - V⟫)`, `ξ = freq ζ V X`.
When `ξ = -(2π/5) ρ n` for a lattice vector `n` and `λρ² = 1`, it is five times the atom of the
local Fourier frame with box side `5ρ` and multiplier `exp(-iλΦ(1/2, 0, ·))`. The windows divided
by a fixed constant are canonical root windows.
-/

open MeasureTheory Set
open scoped ContDiff Nat RealInnerProductSpace ComplexConjugate Real

namespace Submission.Obl.br3_reference_phase_root_fourier_frame.Atoms

open Submission.Obl.br3_restricted_root_packet_bounds.GramDecay
open GramPhase Pair Gevrey Windows PlaneFrame BoxFourier

/-- The root atom with window `η`. -/
noncomputable def rootAtom (Φ : ℝ → E2 → E2 → ℝ) (lam ρ : ℝ) (V X : E2) (η : E2 → ℂ) (v : E2) :
    ℂ :=
  ((ρ⁻¹ : ℝ) : ℂ) * η (ρ⁻¹ • (v - V)) *
    Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ)))

/-- The explicit reference-phase Fourier modulation. -/
noncomputable def refAtom (χ : E2 → ℝ) (Φ : ℝ → E2 → E2 → ℝ) (lam ρ : ℝ) (V ξ : E2) (v : E2) : ℂ :=
  ((ρ⁻¹ : ℝ) : ℂ) * (χ (ρ⁻¹ • (v - V)) : ℂ) *
    Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) 0 v : ℝ) : ℂ))) *
    Complex.exp (-(Complex.I * ((lam * inner ℝ ξ (v - V) : ℝ) : ℂ)))

variable {ζ : E2 → E2 → E2} {Φ : ℝ → E2 → E2 → ℝ}

/-- **The atom identity.** -/
theorem rootAtom_win (χ : E2 → ℝ) {lam ρ : ℝ} (hρ : ρ ≠ 0) (V X ξ v : E2) :
    rootAtom Φ lam ρ V X (win χ Φ lam ρ V X ξ) v = refAtom χ Φ lam ρ V ξ v := by
  have hv : V + ρ • (ρ⁻¹ • (v - V)) = v := by
    rw [smul_smul, mul_inv_cancel₀ hρ, one_smul, add_sub_cancel]
  have hin : ρ * ⟪ξ, ρ⁻¹ • (v - V)⟫ = ⟪ξ, v - V⟫ := by
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hρ, one_mul]
  have hphase : resPhase Φ lam ρ V X ξ (ρ⁻¹ • (v - V)) =
      lam * Φ (1 / 2) X v - lam * Φ (1 / 2) 0 v - lam * ⟪ξ, v - V⟫ := by
    simp only [resPhase, pairPhase, hv]
    rw [mul_assoc lam ρ, hin]
    ring
  simp only [rootAtom, refAtom, win, hphase, mul_assoc]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-- The window of the frame on the plane at lattice index `k`. -/
noncomputable def frameWindow (χ : E2 → ℝ) (ρ : ℝ) (c : (Fin 2 → ℤ) → E2) (k : Fin 2 → ℤ)
    (v : E2) : ℂ :=
  (χ (ρ⁻¹ • (v - c k)) : ℂ)

/-- The reference multiplier. -/
noncomputable def refMult (Φ : ℝ → E2 → E2 → ℝ) (lam : ℝ) (v : E2) : ℂ :=
  Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) 0 v : ℝ) : ℂ)))

/-- The lattice point `z ∈ ℤ²` in the plane. -/
noncomputable def latt (z : Fin 2 → ℤ) : E2 := WithLp.toLp 2 (fun j => (z j : ℝ))

theorem inner_latt (n : Fin 2 → ℤ) (x : E2) :
    ⟪latt n, x⟫ = ∑ i, (n i : ℝ) * x i := by
  simp only [latt, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-- **Reference atoms are five times the frame atoms** when the modulation frequency is on the
dual lattice of the box of side `5ρ`. -/
theorem refAtom_eq_planeAtom (χ : E2 → ℝ) {lam ρ : ℝ} (hρ : 0 < ρ) (hscale : lam * ρ ^ 2 = 1)
    (c : (Fin 2 → ℤ) → E2) (k n : Fin 2 → ℤ) (v : E2) :
    refAtom χ Φ lam ρ (c k) (-((2 * π / 5) * ρ) • latt n) v =
      5 * planeAtom (frameWindow χ ρ c) (refMult Φ lam) c (5 * ρ) k n v := by
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hsum : (∑ i : Fin 2, ((n i : ℤ) : ℂ) *
      ((((5 * ρ)⁻¹ • (WithLp.ofLp v - WithLp.ofLp (c k))) i : ℝ) : ℂ)) =
      (((5 * ρ)⁻¹ * ⟪latt n, v - c k⟫ : ℝ) : ℂ) := by
    rw [inner_latt, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, PiLp.sub_apply]
    push_cast
    ring
  have hl : lam = (ρ ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left hscale
  have hexp : Complex.exp (-(Complex.I * ((lam * inner ℝ (-((2 * π / 5) * ρ) • latt n)
      (v - c k) : ℝ) : ℂ))) =
      Complex.exp (2 * π * Complex.I * (((5 * ρ)⁻¹ * ⟪latt n, v - c k⟫ : ℝ) : ℂ)) := by
    congr 1
    rw [real_inner_smul_left, hl]
    push_cast
    field_simp
  have hscal : (((ρ⁻¹ : ℝ) : ℂ)) = 5 * (((5 * ρ)⁻¹ : ℝ) : ℂ) := by
    push_cast
    field_simp
  simp only [refAtom, planeAtom, frameWindow, refMult, boxExp, hsum, hexp, hscal]
  push_cast
  ring

theorem continuous_phi_slice {Φ : ℝ → E2 → E2 → ℝ}
    (hΦ : ContDiff ℝ ∞ (Function.uncurry (fun c => Function.uncurry (Φ c)))) (c : ℝ) (X : E2) :
    Continuous (fun v => Φ c X v) := by
  have h : (fun v => Φ c X v) = (Function.uncurry (fun c => Function.uncurry (Φ c))) ∘
      (fun v => (c, (X, v))) := by
    funext v; rfl
  rw [h]
  exact hΦ.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))

/-- The reference atoms are square integrable. -/
theorem memLp_refAtom {χ : E2 → ℝ} (hχ : Continuous χ) (hχs : ∀ v, χ v ≠ 0 → ‖v‖ ≤ 2)
    (hΦ : ContDiff ℝ ∞ (Function.uncurry (fun c => Function.uncurry (Φ c))))
    {lam ρ : ℝ} (hρ : 0 < ρ) (V ξ : E2) :
    MemLp (refAtom χ Φ lam ρ V ξ) 2 volume := by
  apply Continuous.memLp_of_hasCompactSupport
  · unfold refAtom
    have h1 : Continuous (fun v : E2 => (χ (ρ⁻¹ • (v - V)) : ℂ)) :=
      Complex.continuous_ofReal.comp (hχ.comp ((continuous_id.sub continuous_const).const_smul ρ⁻¹))
    have h2 : Continuous (fun v : E2 => Complex.exp (-(Complex.I *
        ((lam * Φ (1 / 2) 0 v : ℝ) : ℂ)))) :=
      Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_phi_slice hΦ (1 / 2) 0)))).neg)
    have h3 : Continuous (fun v : E2 => Complex.exp (-(Complex.I *
        ((lam * inner ℝ ξ (v - V) : ℝ) : ℂ)))) :=
      Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.inner (continuous_id.sub continuous_const))))).neg)
    exact ((continuous_const.mul h1).mul h2).mul h3
  · apply HasCompactSupport.intro (isCompact_closedBall V (2 * ρ))
    intro v hv
    simp only [Metric.mem_closedBall, not_le, dist_eq_norm] at hv
    have hχ0 : χ (ρ⁻¹ • (v - V)) = 0 := by
      by_contra h
      have h2 := hχs _ h
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)] at h2
      have : ‖v - V‖ ≤ 2 * ρ := by
        rw [inv_mul_le_iff₀ hρ] at h2
        linarith
      linarith
    simp [refAtom, hχ0]

/-! ### Canonical normalization -/

/-- The fixed normalizing constant for windows with Gevrey-3 bounds `C₁ B^k (k!)³`. -/
noncomputable def canonConst (C₁ B : ℝ) : ℝ := C₁ * Real.exp B

theorem one_le_canonConst {C₁ B : ℝ} (hC : 1 ≤ C₁) (hB : 0 ≤ B) : 1 ≤ canonConst C₁ B := by
  unfold canonConst
  have := Real.one_le_exp hB
  nlinarith

/-- A Gevrey-3 window supported in the ball of radius `2`, conjugated and divided by
`canonConst`, is a canonical root window. -/
theorem canonical_of_gevrey {η : E2 → ℂ} (hη : ContDiff ℝ ∞ η) (hs : ∀ v, η v ≠ 0 → ‖v‖ ≤ 2)
    {C₁ B : ℝ} (hC : 1 ≤ C₁) (hB : 0 ≤ B)
    (hd : ∀ k v, ‖iteratedFDeriv ℝ k η v‖ ≤ C₁ * B ^ k * (k ! : ℝ) ^ 3) :
    ContDiff ℝ ∞ (fun v => ((canonConst C₁ B)⁻¹ : ℂ) * conj (η v)) ∧
      (∀ v, ((canonConst C₁ B)⁻¹ : ℂ) * conj (η v) ≠ 0 → ‖v‖ ≤ 100) ∧
      ∀ k v, ‖iteratedFDeriv ℝ k (fun v => ((canonConst C₁ B)⁻¹ : ℂ) * conj (η v)) v‖ ≤
        (100 : ℝ) ^ (k + 1) * (k ! : ℝ) ^ 10 := by
  have hK := one_le_canonConst hC hB
  have hK0 : 0 < canonConst C₁ B := by linarith
  have hconj : ContDiff ℝ ∞ (fun v => conj (η v)) := Complex.conjCLE.contDiff.comp hη
  refine ⟨contDiff_const.mul hconj, fun v hv => ?_, fun k v => ?_⟩
  · have : η v ≠ 0 := by
      intro h; apply hv; simp [h]
    linarith [hs v this]
  · have h1 : iteratedFDeriv ℝ k (fun v => ((canonConst C₁ B)⁻¹ : ℂ) * conj (η v)) v =
        ((canonConst C₁ B)⁻¹ : ℝ) • iteratedFDeriv ℝ k (fun v => conj (η v)) v := by
      have := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := k) (a := ((canonConst C₁ B)⁻¹ : ℝ))
        (f := fun v => conj (η v)) (x := v) (hconj.contDiffAt.of_le (by exact_mod_cast le_top))
      rw [← this]
      congr 1
      funext w
      simp [Complex.real_smul]
    have h2 : ‖iteratedFDeriv ℝ k (fun v => conj (η v)) v‖ = ‖iteratedFDeriv ℝ k η v‖ := by
      have := Complex.conjLIE.norm_iteratedFDeriv_comp_left η v k
      simpa [Function.comp_def] using this
    rw [h1, norm_smul, h2, Real.norm_of_nonneg (inv_nonneg.mpr hK0.le)]
    have hexp : B ^ k / (k ! : ℝ) ≤ Real.exp B := Real.pow_div_factorial_le_exp B hB k
    have hfac : (1 : ℝ) ≤ k ! := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hBk : B ^ k ≤ Real.exp B * (k ! : ℝ) := by
      rw [div_le_iff₀ (by positivity)] at hexp; linarith
    have hpow : (1 : ℝ) ≤ 100 ^ (k + 1) := one_le_pow₀ (by norm_num)
    have hf4 : (k ! : ℝ) ^ 4 ≤ (k ! : ℝ) ^ 10 := pow_le_pow_right₀ hfac (by norm_num)
    rw [inv_mul_le_iff₀ hK0]
    calc ‖iteratedFDeriv ℝ k η v‖ ≤ C₁ * B ^ k * (k ! : ℝ) ^ 3 := hd k v
      _ ≤ C₁ * (Real.exp B * (k ! : ℝ)) * (k ! : ℝ) ^ 3 := by gcongr
      _ = canonConst C₁ B * (k ! : ℝ) ^ 4 := by unfold canonConst; ring
      _ ≤ canonConst C₁ B * ((100 : ℝ) ^ (k + 1) * (k ! : ℝ) ^ 10) := by
          gcongr
          calc (k ! : ℝ) ^ 4 ≤ (k ! : ℝ) ^ 10 := hf4
            _ = 1 * (k ! : ℝ) ^ 10 := (one_mul _).symm
            _ ≤ (100 : ℝ) ^ (k + 1) * (k ! : ℝ) ^ 10 := by gcongr

end Submission.Obl.br3_reference_phase_root_fourier_frame.Atoms
