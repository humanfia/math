import Mathlib
import Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Pair
import Submission.Obl.br3_reference_phase_root_fourier_frame.Gevrey

/-!
# Synthesis windows of the reference-phase root atoms

A root atom at velocity `V`, position `X`, written against the reference phase
`Φ(1/2, 0, ·)` and the linear modulation `exp (-iλ⟪ξ, v - V⟫)`,
`ξ = ζ(V, X - V/2) - ζ(V, -V/2)`, equals `ρ⁻¹ η((v - V)/ρ) exp(-iλΦ(1/2, X, v))` with the window
`η z = χ z · exp (i φ z)` and the residual phase
`φ z = λ (Φ(1/2, X, V + ρz) - Φ(1/2, 0, V + ρz)) - λρ ⟪ξ, z⟫`.

Its gradient vanishes at `z = 0` (this is the choice of `ξ`), and all its jets are controlled by
the jets of `∂ₚζ` (accepted o043's `gradDiff` bounds), uniformly once `‖X‖ ≤ D`:
on `‖z‖ ≤ 2`, `‖D^{j+1} φ‖ ≤ (2 D A²)^{j+1} ((j+1)!)³`. Hence `η` is Gevrey-3 with constants
depending only on `χ`, `A` and `D`, and `η` divided by a fixed constant is a canonical root window.
-/

open Set
open scoped ContDiff Nat RealInnerProductSpace ComplexConjugate

namespace Submission.Obl.br3_reference_phase_root_fourier_frame.Windows

open Submission.Obl.br3_restricted_root_packet_bounds.GramDecay
open GramPhase Pair Gevrey

/-- The residual phase in the rescaled variable. -/
noncomputable def resPhase (Φ : ℝ → E2 → E2 → ℝ) (lam ρ : ℝ) (V X ξ : E2) (z : E2) : ℝ :=
  pairPhase Φ lam (1 / 2) ρ V X 0 z - lam * ρ * ⟪ξ, z⟫

/-- The modulation frequency matched to the position `X` at velocity `V`. -/
noncomputable def freq (ζ : E2 → E2 → E2) (V X : E2) : E2 :=
  ζ V (X - (1 / 2 : ℝ) • V) - ζ V (-(1 / 2 : ℝ) • V)

/-- The synthesis window. -/
noncomputable def win (χ : E2 → ℝ) (Φ : ℝ → E2 → E2 → ℝ) (lam ρ : ℝ) (V X ξ : E2) (z : E2) : ℂ :=
  (χ z : ℂ) * Complex.exp (Complex.I * ((resPhase Φ lam ρ V X ξ z : ℝ) : ℂ))

variable {ζ : E2 → E2 → E2} {Φ : ℝ → E2 → E2 → ℝ}

theorem half_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num

theorem gradDiff_zero (ρ : ℝ) (V X : E2) : gradDiff ζ (1 / 2) ρ V X 0 0 = freq ζ V X := by
  simp [gradDiff, freq, neg_smul]

theorem contDiff_resPhase (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2))
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam ρ : ℝ) (V X ξ : E2) : ContDiff ℝ ∞ (resPhase Φ lam ρ V X ξ) := by
  unfold resPhase
  exact (contDiff_pairPhase hζ half_mem hgrad lam ρ V X 0).sub
    (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id))

theorem hasFDerivAt_resPhase
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam ρ : ℝ) (V X ξ z : E2) :
    HasFDerivAt (resPhase Φ lam ρ V X ξ)
      ((lam * ρ) • innerSL ℝ (gradDiff ζ (1 / 2) ρ V X 0 z - ξ)) z := by
  have h1 := hasFDerivAt_pairPhase half_mem hgrad lam ρ V X 0 z
  have h2 : HasFDerivAt (fun z : E2 => lam * ρ * ⟪ξ, z⟫) ((lam * ρ) • innerSL ℝ ξ) z :=
    ((innerSL ℝ ξ).hasFDerivAt (x := z)).const_mul (lam * ρ)
  have h := h1.sub h2
  rw [map_sub, smul_sub]
  exact h

/-- The norm of the gradient of the residual phase. -/
theorem norm_fderiv_resPhase
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ) (V X ξ z : E2) :
    ‖fderiv ℝ (resPhase Φ lam ρ V X ξ) z‖ = lam * ρ * ‖gradDiff ζ (1 / 2) ρ V X 0 z - ξ‖ := by
  rw [(hasFDerivAt_resPhase hgrad lam ρ V X ξ z).fderiv, norm_smul, innerSL_apply_norm,
    Real.norm_of_nonneg (mul_nonneg hlam hρ)]

/-- First-order bound: the gradient vanishes at the center and grows linearly. -/
theorem norm_fderiv_resPhase_le (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2)) {A : ℝ}
    (hA : ∀ (j : ℕ) (q : E2 × E2), ‖iteratedFDeriv ℝ j (pDeriv ζ) q‖ ≤ A ^ (j + 1) * (j ! : ℝ) ^ 3)
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ) (hscale : lam * ρ ^ 2 = 1) (V X z : E2) :
    ‖fderiv ℝ (resPhase Φ lam ρ V X (freq ζ V X)) z‖ ≤ ‖X‖ * A ^ 2 * ‖z‖ := by
  rw [norm_fderiv_resPhase hgrad hlam hρ, ← gradDiff_zero ρ V X]
  have hd : ∀ y : E2, DifferentiableAt ℝ (gradDiff ζ (1 / 2) ρ V X 0) y := fun y =>
    (contDiff_gradDiff hζ (1 / 2) ρ V X 0).differentiable (by simp) y
  have hb : ∀ y ∈ (univ : Set E2), ‖fderiv ℝ (gradDiff ζ (1 / 2) ρ V X 0) y‖ ≤
      ‖X‖ * A ^ 2 * ρ := by
    intro y _
    rw [← norm_iteratedFDeriv_one]
    have := norm_iteratedFDeriv_gradDiff_le hζ hA half_mem hρ V X 0 1 y
    simpa using this
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hd y) hb convex_univ
    (mem_univ (0 : E2)) (mem_univ z)
  rw [sub_zero] at hmv
  calc lam * ρ * ‖gradDiff ζ (1 / 2) ρ V X 0 z - gradDiff ζ (1 / 2) ρ V X 0 0‖
      ≤ lam * ρ * (‖X‖ * A ^ 2 * ρ * ‖z‖) := mul_le_mul_of_nonneg_left hmv (by positivity)
    _ = (lam * ρ ^ 2) * (‖X‖ * A ^ 2 * ‖z‖) := by ring
    _ = ‖X‖ * A ^ 2 * ‖z‖ := by rw [hscale, one_mul]

/-- Higher-order bounds: for `j ≥ 1` the linear modulation drops out. -/
theorem norm_iteratedFDeriv_resPhase_le (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2))
    {A : ℝ}
    (hA : ∀ (j : ℕ) (q : E2 × E2), ‖iteratedFDeriv ℝ j (pDeriv ζ) q‖ ≤ A ^ (j + 1) * (j ! : ℝ) ^ 3)
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hscale : lam * ρ ^ 2 = 1)
    (V X ξ : E2) {j : ℕ} (hj : 1 ≤ j) (z : E2) :
    ‖iteratedFDeriv ℝ (j + 1) (resPhase Φ lam ρ V X ξ) z‖ ≤ ‖X‖ * (A ^ (j + 1) * (j ! : ℝ) ^ 3) := by
  have hP := contDiff_pairPhase hζ half_mem hgrad lam ρ V X 0
  have hL : ContDiff ℝ ∞ (fun z : E2 => lam * ρ * ⟪ξ, z⟫) :=
    contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)
  have hsub : iteratedFDeriv ℝ (j + 1) (resPhase Φ lam ρ V X ξ) z =
      iteratedFDeriv ℝ (j + 1) (pairPhase Φ lam (1 / 2) ρ V X 0) z -
        iteratedFDeriv ℝ (j + 1) (fun z : E2 => lam * ρ * ⟪ξ, z⟫) z := by
    have := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := j + 1) (x := z)
      (hP.contDiffAt.of_le (by exact_mod_cast le_top)) (hL.contDiffAt.of_le (by exact_mod_cast le_top))
    exact this
  have hlin : iteratedFDeriv ℝ (j + 1) (fun z : E2 => lam * ρ * ⟪ξ, z⟫) z = 0 := by
    have hfd : fderiv ℝ (fun z : E2 => lam * ρ * ⟪ξ, z⟫) = fun _ => (lam * ρ) • innerSL ℝ ξ := by
      funext y
      exact (((innerSL ℝ ξ).hasFDerivAt (x := y)).const_mul (lam * ρ)).fderiv
    have h0 : ‖iteratedFDeriv ℝ (j + 1) (fun z : E2 => lam * ρ * ⟪ξ, z⟫) z‖ = 0 := by
      rw [← norm_iteratedFDeriv_fderiv, hfd, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply,
        norm_zero]
    exact norm_eq_zero.mp h0
  rw [hsub, hlin, sub_zero]
  have hb := norm_iteratedFDeriv_pairPhase_le hζ hA half_mem hgrad hlam hρ V X 0 j z
  rw [sub_zero] at hb
  have hρj : lam * ρ * ρ ^ j ≤ 1 := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    calc lam * ρ * ρ ^ (i + 1) = (lam * ρ ^ 2) * ρ ^ i := by ring
      _ = ρ ^ i := by rw [hscale, one_mul]
      _ ≤ 1 := pow_le_one₀ hρ hρ1
  have hK : 0 ≤ ‖X‖ * (A ^ (j + 1) * (j ! : ℝ) ^ 3) :=
    mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hA j 0))
  calc _ ≤ lam * ρ * (‖X‖ * (A ^ (j + 1) * (j ! : ℝ) ^ 3) * ρ ^ j) := hb
    _ = (lam * ρ * ρ ^ j) * (‖X‖ * (A ^ (j + 1) * (j ! : ℝ) ^ 3)) := by ring
    _ ≤ 1 * (‖X‖ * (A ^ (j + 1) * (j ! : ℝ) ^ 3)) := mul_le_mul_of_nonneg_right hρj hK
    _ = _ := one_mul _

/-- **Gevrey-3 jets of the residual phase** on the window support. -/
theorem norm_iteratedFDeriv_resPhase_gevrey (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2))
    {A : ℝ} (hA1 : 1 ≤ A)
    (hA : ∀ (j : ℕ) (q : E2 × E2), ‖iteratedFDeriv ℝ j (pDeriv ζ) q‖ ≤ A ^ (j + 1) * (j ! : ℝ) ^ 3)
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hscale : lam * ρ ^ 2 = 1)
    {D : ℝ} (hD : 1 ≤ D) {V X : E2} (hX : ‖X‖ ≤ D) {z : E2} (hz : ‖z‖ ≤ 2) (j : ℕ) :
    ‖iteratedFDeriv ℝ (j + 1) (resPhase Φ lam ρ V X (freq ζ V X)) z‖ ≤
      (2 * D * A ^ 2) ^ (j + 1) * ((j + 1)! : ℝ) ^ 3 := by
  have hG1 : 1 ≤ 2 * D * A ^ 2 := by nlinarith [one_le_pow₀ (n := 2) hA1]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [norm_iteratedFDeriv_one]
    have h := norm_fderiv_resPhase_le hζ hA hgrad hlam hρ hscale V X z
    calc _ ≤ ‖X‖ * A ^ 2 * ‖z‖ := h
      _ ≤ D * A ^ 2 * 2 := by gcongr
      _ = (2 * D * A ^ 2) ^ (0 + 1) * ((0 + 1)! : ℝ) ^ 3 := by simp; ring
  · have h := norm_iteratedFDeriv_resPhase_le hζ hA hgrad hlam hρ hρ1 hscale V X (freq ζ V X)
      (j := j) hj z
    have hA0 : 0 ≤ A := by linarith
    calc _ ≤ ‖X‖ * (A ^ (j + 1) * (j ! : ℝ) ^ 3) := h
      _ ≤ D * (A ^ (j + 1) * (j ! : ℝ) ^ 3) := by gcongr
      _ ≤ (2 * D) ^ (j + 1) * ((A ^ 2) ^ (j + 1) * ((j + 1)! : ℝ) ^ 3) := by
          gcongr
          · calc D ≤ 2 * D := by linarith
              _ ≤ (2 * D) ^ (j + 1) := le_self_pow₀ (by linarith) (by omega)
          · exact le_self_pow₀ hA1 (by norm_num)
          · omega
      _ = (2 * D * A ^ 2) ^ (j + 1) * ((j + 1)! : ℝ) ^ 3 := by rw [mul_pow (2 * D)]; ring

theorem contDiff_win {χ : E2 → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2))
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam ρ : ℝ) (V X ξ : E2) : ContDiff ℝ ∞ (win χ Φ lam ρ V X ξ) := by
  unfold win
  have h1 : ContDiff ℝ ∞ (fun z => (χ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
  have h2 : ContDiff ℝ ∞ (fun z => ((resPhase Φ lam ρ V X ξ z : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_resPhase hζ hgrad lam ρ V X ξ)
  exact h1.mul (contDiff_const.mul h2).cexp

theorem win_ne_zero {χ : E2 → ℝ} {lam ρ : ℝ} {V X ξ z : E2}
    (h : win χ Φ lam ρ V X ξ z ≠ 0) : χ z ≠ 0 := by
  intro h0
  apply h
  simp [win, h0]

theorem norm_win_le {χ : E2 → ℝ} (hχ1 : ∀ v, 0 ≤ χ v ∧ χ v ≤ 1) (lam ρ : ℝ) (V X ξ z : E2) :
    ‖win χ Φ lam ρ V X ξ z‖ ≤ 1 := by
  unfold win
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (hχ1 z).1]
  exact (hχ1 z).2

/-- **Gevrey-3 bound for the synthesis window**, uniform once `‖X‖ ≤ D`. -/
theorem norm_iteratedFDeriv_win_le {χ : E2 → ℝ} {C : ℝ} (hC : 1 ≤ C) (hχ : ContDiff ℝ ∞ χ)
    (hχs : ∀ v, χ v ≠ 0 → ‖v‖ ≤ 2)
    (hχd : ∀ k v, ‖iteratedFDeriv ℝ k χ v‖ ≤ C ^ (k + 1) * (k ! : ℝ) ^ 3)
    (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2)) {A : ℝ} (hA1 : 1 ≤ A)
    (hA : ∀ (j : ℕ) (q : E2 × E2), ‖iteratedFDeriv ℝ j (pDeriv ζ) q‖ ≤ A ^ (j + 1) * (j ! : ℝ) ^ 3)
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hscale : lam * ρ ^ 2 = 1)
    {D : ℝ} (hD : 1 ≤ D) {V X : E2} (hX : ‖X‖ ≤ D) (n : ℕ) (z : E2) :
    ‖iteratedFDeriv ℝ n (win χ Φ lam ρ V X (freq ζ V X)) z‖ ≤
      C * (C + 4 * D * A ^ 2) ^ n * (n ! : ℝ) ^ 3 := by
  have hbound : 0 ≤ C * (C + 4 * D * A ^ 2) ^ n * (n ! : ℝ) ^ 3 := by
    have : 0 ≤ D * A ^ 2 := by positivity
    have : 0 ≤ C + 4 * D * A ^ 2 := by linarith
    positivity
  by_cases hz : ‖z‖ ≤ 2
  · have hχC : ContDiff ℝ ∞ (fun z => (χ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
    have hθ := contDiff_resPhase hζ hgrad lam ρ V X (freq ζ V X)
    have hE : ContDiff ℝ ∞ (fun z => Complex.exp (Complex.I * ((resPhase Φ lam ρ V X
        (freq ζ V X) z : ℝ) : ℂ))) :=
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hθ)).cexp
    have hb1 : ∀ k : ℕ, ‖iteratedFDeriv ℝ k (fun z => (χ z : ℂ)) z‖ ≤ C * C ^ k * (k ! : ℝ) ^ 3 := by
      intro k
      have h := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (f := χ) (x := z) (i := k)
        hχ.contDiffAt (by exact_mod_cast le_top)
      have heq : (⇑Complex.ofRealLI ∘ χ) = fun z => (χ z : ℂ) := by ext; simp
      rw [heq] at h
      rw [h]
      calc _ ≤ C ^ (k + 1) * (k ! : ℝ) ^ 3 := hχd k z
        _ = C * C ^ k * (k ! : ℝ) ^ 3 := by ring
    have hb2 : ∀ k : ℕ, ‖iteratedFDeriv ℝ k (fun z => Complex.exp (Complex.I * ((resPhase Φ lam ρ
        V X (freq ζ V X) z : ℝ) : ℂ))) z‖ ≤ 1 * (2 * (2 * D * A ^ 2)) ^ k * (k ! : ℝ) ^ 3 := by
      intro k
      rw [one_mul]
      exact norm_iteratedFDeriv_cexp_I_le hθ (by positivity) (by norm_num) z
        (fun j => norm_iteratedFDeriv_resPhase_gevrey hζ hA1 hA hgrad hlam hρ hρ1 hscale hD hX hz j) k
    have h := norm_iteratedFDeriv_mul_gevrey_le hχC hE (by linarith) (by positivity) (by norm_num)
      z hb1 hb2 n
    calc _ ≤ C * 1 * (C + 2 * (2 * D * A ^ 2)) ^ n * (n ! : ℝ) ^ 3 := h
      _ = C * (C + 4 * D * A ^ 2) ^ n * (n ! : ℝ) ^ 3 := by ring
  · -- outside the closed ball of radius 2 the window vanishes near `z`
    have hnot : z ∉ tsupport (win χ Φ lam ρ V X (freq ζ V X)) := by
      intro hmem
      have hsub : tsupport (win χ Φ lam ρ V X (freq ζ V X)) ⊆ Metric.closedBall 0 2 := by
        refine closure_minimal ?_ Metric.isClosed_closedBall
        intro w hw
        simpa using hχs w (win_ne_zero hw)
      have := hsub hmem
      simp at this
      exact hz this
    have h0 : iteratedFDeriv ℝ n (win χ Φ lam ρ V X (freq ζ V X)) z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hnot (tsupport_iteratedFDeriv_subset n h))
    rw [h0, norm_zero]
    exact hbound

end Submission.Obl.br3_reference_phase_root_fourier_frame.Windows
