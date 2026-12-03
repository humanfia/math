import Mathlib
import Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Pair
import Submission.Obl.br3_uniform_reference_root_windows.GevreyExp

/-!
# Phase-adapted windows of the reference-phase frame

An atom of the frame sits at a velocity `V` and a root center `X`. Its modulation vector is
`ξ = ζ(V, X - V/2) - ζ(V, -V/2)` and it is

  `ρ⁻¹ χ((v - V)/ρ) e^{-iλΦ(1/2,0,v)} e^{-iλ⟨ξ, v - V⟩}`.

Writing it against the root phase `Φ(1/2, X, v)` gives the synthesis window
`η(w) = χ(w) e^{i Ψ(w)}`, where in the rescaled variable `v = V + ρ w` the residual phase is
`Ψ(w) = λ(Φ(1/2,X,v) - Φ(1/2,0,v)) - λρ⟨ξ, w⟩`. Its gradient
`λρ (ζ(v, X - v/2) - ζ(v, -v/2) - ξ)` vanishes at `w = 0`, and all its derivatives are
controlled by the frozen bounds on `∂ₚζ` only (`Pair.norm_iteratedFDeriv_pairPhase_le` of o043).
On `|X| ≤ D` and `|w| ≤ 2` this makes `Ψ` uniformly Gevrey of order three, hence so are
`e^{iΨ}` and `η`; the conjugate of `η`, divided by one fixed scalar `κ`, is in the canonical
root class (radius 100, `100^(k+1) (k!)^10`), and the frame coefficient `∫ f · conj(atom)` is
`κ ρ⁻¹` times the canonical root pairing.
-/

open MeasureTheory Set Metric Filter
open scoped ContDiff Nat RealInnerProductSpace ComplexConjugate Topology

namespace Submission.Obl.br3_uniform_reference_root_windows

open Submission.Obl.br3_restricted_root_packet_bounds.GramDecay
open GramPhase Pair

/-- The modulation vector matched to the root center `X` at the velocity `V`. -/
noncomputable def modVec (ζ : E2 → E2 → E2) (V X : E2) : E2 :=
  ζ V (X - (1 / 2 : ℝ) • V) - ζ V (-(1 / 2 : ℝ) • V)

/-- The residual phase in the rescaled variable `w`, with `v = V + ρ w`. -/
noncomputable def resPhase (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ) (lam ρ : ℝ) (V X : E2)
    (w : E2) : ℝ :=
  pairPhase Φ lam (1 / 2) ρ V X 0 w - lam * ρ * ⟪modVec ζ V X, w⟫

/-- The synthesis window. -/
noncomputable def etaWin (χ : E2 → ℝ) (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ) (lam ρ : ℝ)
    (V X : E2) (w : E2) : ℂ :=
  (χ w : ℂ) * Complex.exp (Complex.I * (resPhase ζ Φ lam ρ V X w : ℂ))

/-- The analysis window: the conjugate synthesis window divided by the fixed scalar `κ`. -/
noncomputable def thetaWin (κ : ℝ) (χ : E2 → ℝ) (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ)
    (lam ρ : ℝ) (V X : E2) (w : E2) : ℂ :=
  ((κ⁻¹ : ℝ) : ℂ) * conj (etaWin χ ζ Φ lam ρ V X w)

/-- The atom, in the form of the frozen statement. -/
noncomputable def atom (χ : E2 → ℝ) (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ) (lam ρ : ℝ)
    (V X : E2) (v : E2) : ℂ :=
  ((ρ⁻¹ : ℝ) : ℂ) * etaWin χ ζ Φ lam ρ V X (ρ⁻¹ • (v - V)) *
    Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ)))

/-! ### The exact identity of the atom -/

theorem add_smul_inv_smul {ρ : ℝ} (hρ : ρ ≠ 0) (V v : E2) : V + ρ • (ρ⁻¹ • (v - V)) = v := by
  rw [smul_smul, mul_inv_cancel₀ hρ, one_smul]
  abel

theorem resPhase_rescaled {ζ : E2 → E2 → E2} {Φ : ℝ → E2 → E2 → ℝ} {lam ρ : ℝ} (hρ : ρ ≠ 0)
    (V X v : E2) :
    resPhase ζ Φ lam ρ V X (ρ⁻¹ • (v - V)) =
      lam * Φ (1 / 2) X v - lam * Φ (1 / 2) 0 v - lam * ⟪modVec ζ V X, v - V⟫ := by
  simp only [resPhase, pairPhase, add_smul_inv_smul hρ, inner_smul_right]
  field_simp

/-- **The atom identity** (clause 4 of the frozen statement). -/
theorem atom_eq (χ : E2 → ℝ) (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ) (lam : ℝ) {ρ : ℝ}
    (hρ : ρ ≠ 0) (V X v : E2) :
    ((ρ⁻¹ : ℝ) : ℂ) * etaWin χ ζ Φ lam ρ V X (ρ⁻¹ • (v - V)) *
        Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ))) =
      ((ρ⁻¹ : ℝ) : ℂ) * (χ (ρ⁻¹ • (v - V)) : ℂ) *
        Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) 0 v : ℝ) : ℂ))) *
        Complex.exp (-(Complex.I * ((lam * inner ℝ (ζ V (X - (1 / 2 : ℝ) • V) -
          ζ V (-(1 / 2 : ℝ) • V)) (v - V) : ℝ) : ℂ))) := by
  have key : Complex.exp (Complex.I * (resPhase ζ Φ lam ρ V X (ρ⁻¹ • (v - V)) : ℂ)) *
      Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) 0 v : ℝ) : ℂ))) *
        Complex.exp (-(Complex.I * ((lam * inner ℝ (ζ V (X - (1 / 2 : ℝ) • V) -
          ζ V (-(1 / 2 : ℝ) • V)) (v - V) : ℝ) : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, resPhase_rescaled hρ]
    congr 1
    simp only [modVec]
    push_cast
    ring
  calc ((ρ⁻¹ : ℝ) : ℂ) * etaWin χ ζ Φ lam ρ V X (ρ⁻¹ • (v - V)) *
        Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ)))
      = ((ρ⁻¹ : ℝ) : ℂ) * (χ (ρ⁻¹ • (v - V)) : ℂ) *
          (Complex.exp (Complex.I * (resPhase ζ Φ lam ρ V X (ρ⁻¹ • (v - V)) : ℂ)) *
            Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ)))) := by
        simp only [etaWin]; ring
    _ = _ := by rw [key]; ring

/-! ### Smoothness, support and square integrability -/

variable {χ : E2 → ℝ} {ζ : E2 → E2 → E2} {Φ : ℝ → E2 → E2 → ℝ}

theorem half_mem_Icc : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem contDiff_resPhase (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam ρ : ℝ) (V X : E2) : ContDiff ℝ ∞ (resPhase ζ Φ lam ρ V X) := by
  unfold resPhase
  exact (contDiff_pairPhase hζ half_mem_Icc hgrad lam ρ V X 0).sub
    (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id))

theorem contDiff_etaWin (hχ : ContDiff ℝ ∞ χ) (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam ρ : ℝ) (V X : E2) : ContDiff ℝ ∞ (etaWin χ ζ Φ lam ρ V X) := by
  unfold etaWin
  exact (Complex.ofRealCLM.contDiff.comp hχ).mul
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_resPhase hζ hgrad lam ρ V X))).cexp)

theorem etaWin_eq_zero {w : E2} (hw : χ w = 0) (lam ρ : ℝ) (V X : E2) :
    etaWin χ ζ Φ lam ρ V X w = 0 := by
  simp [etaWin, hw]

theorem etaWin_support {R₀ : ℝ} (hχs : ∀ v, χ v ≠ 0 → ‖v‖ ≤ R₀) (lam ρ : ℝ) (V X : E2) :
    ∀ w, etaWin χ ζ Φ lam ρ V X w ≠ 0 → ‖w‖ ≤ R₀ := by
  intro w hw
  by_contra h
  exact hw (etaWin_eq_zero (by by_contra h'; exact h (hχs w h')) lam ρ V X)

theorem norm_etaWin_le (hχb : ∀ v, 0 ≤ χ v ∧ χ v ≤ 1) (lam ρ : ℝ) (V X w : E2) :
    ‖etaWin χ ζ Φ lam ρ V X w‖ ≤ 1 := by
  unfold etaWin
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hχb w).1]
  exact (hχb w).2

theorem continuous_phase_half (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2,
    HasGradientAt (Φ c x) (ζ v (x - c • v)) v) (X : E2) :
    Continuous (Φ (1 / 2) X) :=
  continuous_iff_continuousAt.mpr fun v =>
    (hgrad _ half_mem_Icc X v).hasFDerivAt.continuousAt

theorem continuous_atom (hχ : ContDiff ℝ ∞ χ) (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam ρ : ℝ) (V X : E2) : Continuous (atom χ ζ Φ lam ρ V X) := by
  unfold atom
  have h1 : Continuous fun v : E2 => etaWin χ ζ Φ lam ρ V X (ρ⁻¹ • (v - V)) :=
    (contDiff_etaWin hχ hζ hgrad lam ρ V X).continuous.comp (by fun_prop)
  have h2 : Continuous fun v : E2 =>
      Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ))) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_phase_half hgrad X)))).neg.cexp
  exact (continuous_const.mul h1).mul h2

theorem atom_eq_zero_of_far (hχs : ∀ v, χ v ≠ 0 → ‖v‖ ≤ 2) {ρ : ℝ} (hρ : 0 < ρ)
    (lam : ℝ) (V X v : E2) (hv : v ∉ closedBall V (2 * ρ)) :
    atom χ ζ Φ lam ρ V X v = 0 := by
  have hw : χ (ρ⁻¹ • (v - V)) = 0 := by
    by_contra h
    apply hv
    have h2 := hχs _ h
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)] at h2
    rw [mem_closedBall, dist_eq_norm]
    have := (inv_mul_le_iff₀ hρ).mp h2
    linarith
  simp [atom, etaWin_eq_zero hw]

theorem hasCompactSupport_atom (hχs : ∀ v, χ v ≠ 0 → ‖v‖ ≤ 2) {ρ : ℝ} (hρ : 0 < ρ)
    (lam : ℝ) (V X : E2) : HasCompactSupport (atom χ ζ Φ lam ρ V X) :=
  HasCompactSupport.intro (isCompact_closedBall V (2 * ρ))
    fun v hv => atom_eq_zero_of_far hχs hρ lam V X v hv

/-- **Square integrability of the atom** (clause 5 of the frozen statement). -/
theorem memLp_atom (hχ : ContDiff ℝ ∞ χ) (hχs : ∀ v, χ v ≠ 0 → ‖v‖ ≤ 2)
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    {ρ : ℝ} (hρ : 0 < ρ) (lam : ℝ) (V X : E2) (p : ENNReal) :
    MemLp (atom χ ζ Φ lam ρ V X) p volume :=
  (continuous_atom hχ hζ hgrad lam ρ V X).memLp_of_hasCompactSupport
    (hasCompactSupport_atom hχs hρ lam V X)

end Submission.Obl.br3_uniform_reference_root_windows
