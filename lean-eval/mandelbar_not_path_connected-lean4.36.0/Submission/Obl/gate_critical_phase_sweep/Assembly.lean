import Submission.Port.RealIrreducible
import Submission.Obl.gate_critical_phase_sweep.Dynamics

-- v4.36 port: noncomputable section
noncomputable section


open Filter Topology Set Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.gate_critical_phase_sweep

def Gate (z : ℂ) (ρ : ℝ) (a : ℂ) : Prop :=
  ∀ v : ℂ, dist v z < ρ → (Tantibar a)^[5] v ≠ v

def Transit (c z : ℂ) (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (τ : ℂ → ℂ) (M : ℝ) : Prop :=
  ∀ ρ H e : ℝ, 0 < ρ → 0 < H → 0 < e → ∃ X : ℝ,
    ∀ xin xout : ℝ, X ≤ xin → xout ≤ -X → ∃ δ : ℝ, 0 < δ ∧
      ∀ a : ℂ, dist a c < δ → Gate z ρ a →
      |(τ a).im| ≤ M ∧ ∀ w ∈ U, xin ≤ (Φ w).re → (Φ w).re ≤ xin + 1 →
      |(Φ w).im| ≤ H → ∃ n₀ : ℕ, ∃ ξ₀ : ℂ, xout ≤ ξ₀.re ∧ ξ₀.re < xout + 2 ∧
      (F a)^[n₀] w = Ψ ξ₀ ∧ ‖ξ₀ - (Φ w + (n₀ : ℂ) + τ a)‖ < e ∧
      ∀ n : ℕ, n ≤ n₀ + 2 → ∀ ξ : ℂ, xout - 1 ≤ ξ.re → ξ.re ≤ xout + 3 →
      |ξ.im| ≤ H + M + 2 → (F a)^[n] w = Ψ ξ → ‖ξ - (Φ w + (n : ℂ) + τ a)‖ < e

lemma landing_of_transit {a : ℂ} {Φ Ψ τ : ℂ → ℂ} {U : Set ℂ} {w : ℂ}
    {xin xout H M e : ℝ} (he : e < 1)
    (h : |(τ a).im| ≤ M ∧ ∀ w ∈ U, xin ≤ (Φ w).re → (Φ w).re ≤ xin + 1 →
      |(Φ w).im| ≤ H → ∃ n₀ : ℕ, ∃ ξ₀ : ℂ, xout ≤ ξ₀.re ∧ ξ₀.re < xout + 2 ∧
      (F a)^[n₀] w = Ψ ξ₀ ∧ ‖ξ₀ - (Φ w + (n₀ : ℂ) + τ a)‖ < e ∧
      ∀ n : ℕ, n ≤ n₀ + 2 → ∀ ξ : ℂ, xout - 1 ≤ ξ.re → ξ.re ≤ xout + 3 →
      |ξ.im| ≤ H + M + 2 → (F a)^[n] w = Ψ ξ → ‖ξ - (Φ w + (n : ℂ) + τ a)‖ < e)
    (hw : w ∈ U) (hw1 : xin ≤ (Φ w).re) (hw2 : (Φ w).re ≤ xin + 1)
    (hw3 : |(Φ w).im| ≤ H) :
    Nonempty (Landing Ψ (fun n => (F a)^[n] w) (Φ w + τ a) xout (H + M + 1) e) := by
  obtain ⟨n, ξ, hlo, hhi, hhit, herr, hv⟩ := h.2 w hw hw1 hw2 hw3
  have him := im_error herr
  simp only [Complex.add_im, Complex.natCast_im, add_zero] at him
  refine ⟨⟨n, ξ, hlo, hhi, ?_, hhit, ?_, ?_⟩⟩
  · have hh := abs_add_le (Φ w).im (τ a).im
    have htri : |ξ.im| ≤ |ξ.im - ((Φ w).im + (τ a).im)| + |(Φ w).im + (τ a).im| :=
      by simpa only [sub_add_cancel] using
        abs_add_le (ξ.im - ((Φ w).im + (τ a).im)) ((Φ w).im + (τ a).im)
    linarith [h.1]
  · simpa only [add_right_comm (Φ w) (τ a) (n : ℂ)] using herr
  · intro m hm u hu1 hu2 hu3 heq
    have hh := hv m hm u hu1 hu2 (by linarith) heq
    simpa only [add_right_comm (Φ w) (τ a) (m : ℂ)] using hh

lemma landing_target {Ψ : ℂ → ℂ} {y : ℕ → ℂ} {B ζ : ℂ} {L e : ℝ} {J k : ℕ}
    (hJ : (5 : ℝ) ≤ J) (he : 0 < e) (he' : e < 1 / 10)
    (h : Landing Ψ y B (ζ.re - J) L e)
    (hp : |B.re - (ζ.re - k)| ≤ 3 * e) (hi : |B.im - ζ.im| < 2 * e) :
    ∃ j : ℕ, j ≤ J + 1 ∧ h.n + j = k ∧ ‖h.ξ + (j : ℂ) - ζ‖ < 8 * e := by
  have hr := abs_lt.mp (re_error h.error)
  have him := abs_lt.mp (im_error h.error)
  have hp' := abs_le.mp hp
  have hi' := abs_lt.mp hi
  simp only [Complex.add_re, Complex.natCast_re] at hr
  simp only [Complex.add_im, Complex.natCast_im, add_zero] at him
  have hn : h.n ≤ k := by
    by_contra hn
    have hnk : (k : ℝ) < h.n := by exact_mod_cast (lt_of_not_ge hn)
    linarith [h.hi]
  let j := k - h.n
  have hj : (j : ℝ) = (k : ℝ) - h.n := Nat.cast_sub hn
  have hjJ : j ≤ J + 1 := by
    have hh : (j : ℝ) < (J : ℝ) + 1 := by linarith [h.lo]
    exact_mod_cast hh.le
  refine ⟨j, hjJ, by dsimp [j]; omega, ?_⟩
  have hre : |(h.ξ + (j : ℂ) - ζ).re| < 4 * e := by
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re]
    rw [abs_lt]
    constructor <;> linarith
  have him' : |(h.ξ + (j : ℂ) - ζ).im| < 3 * e := by
    simp only [Complex.sub_im, Complex.add_im, Complex.natCast_im, add_zero]
    rw [abs_lt]
    constructor <;> linarith
  exact lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) (by linarith)

end Submission.Obl.gate_critical_phase_sweep
