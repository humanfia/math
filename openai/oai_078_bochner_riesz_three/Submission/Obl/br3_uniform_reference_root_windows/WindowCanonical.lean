import Submission.Obl.br3_uniform_reference_root_windows.WindowJets

/-!
# Uniform window bounds, the canonical analysis window and the coefficient comparison

With `B = (1 + 2D) A²`, every synthesis window at a root center `‖X‖ ≤ D` satisfies
`‖Dⁿη‖ ≤ jetConst C A D n = C (C + 2B)ⁿ (n!)³`, and the analysis window
`θ = κ⁻¹ conj η` with `κ = winScale C A D = C exp(C + 2B) + 1` is in the canonical root class
(support radius `100`, `‖Dᵏθ‖ ≤ 100^(k+1) (k!)^10`). Both constants are fixed before the
frequency, the phase, the input and the centers. A frame coefficient `c₀ ∫ f · conj(atom)` is
`c₀ κ ρ⁻¹` times the canonical root pairing of `f` with `θ`.
-/

open MeasureTheory Set Metric Filter
open scoped ContDiff Nat RealInnerProductSpace ComplexConjugate Topology

namespace Submission.Obl.br3_uniform_reference_root_windows

open Submission.Obl.br3_restricted_root_packet_bounds.GramDecay
open GramPhase Pair

/-- The uniform jet bounds of the synthesis windows. -/
noncomputable def jetConst (C A D : ℝ) (k : ℕ) : ℝ :=
  C * (C + 2 * ((1 + 2 * D) * A ^ 2)) ^ k * (k ! : ℝ) ^ 3

/-- The fixed scalar normalizing the analysis windows. -/
noncomputable def winScale (C A D : ℝ) : ℝ :=
  C * Real.exp (C + 2 * ((1 + 2 * D) * A ^ 2)) + 1

theorem one_le_winScale {C : ℝ} (hC : 0 ≤ C) (A D : ℝ) : 1 ≤ winScale C A D := by
  unfold winScale
  have : 0 ≤ C * Real.exp (C + 2 * ((1 + 2 * D) * A ^ 2)) := by positivity
  linarith

theorem winScale_pos {C : ℝ} (hC : 0 ≤ C) (A D : ℝ) : 0 < winScale C A D :=
  lt_of_lt_of_le one_pos (one_le_winScale hC A D)

/-- The scale facts of the frozen statement: `ρ = λ^{-1/2}` with `λ ≥ 2`. -/
theorem rho_facts {lam ρ : ℝ} (hlam : 2 ≤ lam) (hρ : ρ = lam ^ (-(1 : ℝ) / 2)) :
    0 < ρ ∧ ρ ≤ 1 ∧ lam * ρ ^ 2 = 1 := by
  subst hρ
  have hl0 : 0 < lam := by linarith
  refine ⟨Real.rpow_pos_of_pos hl0 _, ?_, ?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le]
    norm_num
    rw [Real.rpow_neg_one]
    field_simp

variable {χ : E2 → ℝ} {ζ : E2 → E2 → E2} {Φ : ℝ → E2 → E2 → ℝ}

theorem norm_iteratedFDeriv_ofReal_comp (hχ : ContDiff ℝ ∞ χ) (k : ℕ) (w : E2) :
    ‖iteratedFDeriv ℝ k (fun w => (χ w : ℂ)) w‖ = ‖iteratedFDeriv ℝ k χ w‖ := by
  have : (fun w => (χ w : ℂ)) = ⇑Complex.ofRealLI ∘ χ := by
    funext w
    simp
  rw [this, Complex.ofRealLI.norm_iteratedFDeriv_comp_left hχ.contDiffAt
    (by exact_mod_cast le_top)]

/-- **Uniform jets of the synthesis window** on a bounded position range. -/
theorem norm_iteratedFDeriv_etaWin_le (hχ : ContDiff ℝ ∞ χ) (hχs : ∀ v, χ v ≠ 0 → ‖v‖ ≤ 2)
    {C : ℝ} (hC : 1 ≤ C)
    (hχg : ∀ k v, ‖iteratedFDeriv ℝ k χ v‖ ≤ C ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3)
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) {A : ℝ} (hA1 : 1 ≤ A)
    (hA : ∀ (k : ℕ) (q : E2 × E2),
      ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤
        A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3)
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    {lam ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hlr : lam * ρ ^ 2 = 1) {D : ℝ} (hD : 0 ≤ D)
    (V X : E2) (hX : ‖X‖ ≤ D) (n : ℕ) (w : E2) :
    ‖iteratedFDeriv ℝ n (etaWin χ ζ Φ lam ρ V X) w‖ ≤ jetConst C A D n := by
  set B := (1 + 2 * D) * A ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have hC0 : 0 ≤ C := by linarith
  by_cases hw : ‖w‖ ≤ 2
  · have hexp := norm_iteratedFDeriv_cexp_I_le (contDiff_resPhase hζ hgrad lam ρ V X) hB0
      (by norm_num : 1 ≤ 3) w
      (fun j => norm_iteratedFDeriv_resPhase_le hζ hA1 hA hgrad hρ0 hρ1 hlr hD V X hX w hw j)
    have h := norm_iteratedFDeriv_mul_gevrey_le
      (f := fun w => (χ w : ℂ))
      (g := fun w => Complex.exp (Complex.I * (resPhase ζ Φ lam ρ V X w : ℂ)))
      (Complex.ofRealCLM.contDiff.comp hχ)
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (contDiff_resPhase hζ hgrad lam ρ V X))).cexp)
      (Kf := C) (Kg := 1) (Af := C) (Ag := 2 * B) hC0 (by positivity) (s := 3) (by norm_num) w
      (fun k => by
        rw [norm_iteratedFDeriv_ofReal_comp hχ]
        calc ‖iteratedFDeriv ℝ k χ w‖ ≤ C ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3 := hχg k w
          _ = C * C ^ k * (k ! : ℝ) ^ 3 := by ring)
      (fun k => by
        calc ‖iteratedFDeriv ℝ k
              (fun w => Complex.exp (Complex.I * (resPhase ζ Φ lam ρ V X w : ℂ))) w‖
            ≤ (2 * B) ^ k * (k ! : ℝ) ^ 3 := hexp k
          _ = 1 * (2 * B) ^ k * (k ! : ℝ) ^ 3 := by ring) n
    calc ‖iteratedFDeriv ℝ n (etaWin χ ζ Φ lam ρ V X) w‖
        ≤ C * 1 * (C + 2 * B) ^ n * (n ! : ℝ) ^ 3 := h
      _ = jetConst C A D n := by simp only [jetConst, hB, mul_one]
  · have hev : etaWin χ ζ Φ lam ρ V X =ᶠ[𝓝 w] fun _ => (0 : ℂ) := by
      have hopen : IsOpen {u : E2 | 2 < ‖u‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds (not_le.mp hw)] with u hu
      refine etaWin_eq_zero ?_ lam ρ V X
      by_contra h
      exact absurd (hχs u h) (not_le.mpr hu)
    rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    unfold jetConst
    positivity

theorem contDiff_thetaWin (κ : ℝ) (hχ : ContDiff ℝ ∞ χ) (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam ρ : ℝ) (V X : E2) : ContDiff ℝ ∞ (thetaWin κ χ ζ Φ lam ρ V X) := by
  unfold thetaWin
  have h : ContDiff ℝ ∞ (fun w => conj (etaWin χ ζ Φ lam ρ V X w)) :=
    Complex.conjCLE.contDiff.comp (contDiff_etaWin hχ hζ hgrad lam ρ V X)
  exact contDiff_const.mul h

theorem thetaWin_support (κ : ℝ) (hχs : ∀ v, χ v ≠ 0 → ‖v‖ ≤ 2) (lam ρ : ℝ) (V X : E2) :
    ∀ w, thetaWin κ χ ζ Φ lam ρ V X w ≠ 0 → ‖w‖ ≤ 100 := by
  intro w hw
  have h : etaWin χ ζ Φ lam ρ V X w ≠ 0 := by
    intro h0
    apply hw
    simp [thetaWin, h0]
  linarith [etaWin_support hχs lam ρ V X w h]

theorem norm_iteratedFDeriv_thetaWin_le {κ : ℝ} (hκ : 0 < κ) (hχ : ContDiff ℝ ∞ χ)
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam ρ : ℝ) (V X : E2) (k : ℕ) (w : E2) :
    ‖iteratedFDeriv ℝ k (thetaWin κ χ ζ Φ lam ρ V X) w‖ ≤
      κ⁻¹ * ‖iteratedFDeriv ℝ k (etaWin χ ζ Φ lam ρ V X) w‖ := by
  have hη := contDiff_etaWin hχ hζ hgrad lam ρ V X
  have hc : ContDiff ℝ ∞ (⇑Complex.conjLIE.toLinearIsometry ∘ etaWin χ ζ Φ lam ρ V X) :=
    Complex.conjCLE.contDiff.comp hη
  have heq : thetaWin κ χ ζ Φ lam ρ V X =
      fun w => κ⁻¹ • (⇑Complex.conjLIE.toLinearIsometry ∘ etaWin χ ζ Φ lam ρ V X) w := by
    funext w
    simp [thetaWin, Complex.real_smul]
  rw [heq, iteratedFDeriv_const_smul_apply' (hc.contDiffAt.of_le (by exact_mod_cast le_top)),
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hκ.le),
    Complex.conjLIE.toLinearIsometry.norm_iteratedFDeriv_comp_left hη.contDiffAt
      (by exact_mod_cast le_top)]

theorem canonical_jet_le {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (n : ℕ) :
    (K * Real.exp M + 1)⁻¹ * (K * M ^ n * (n ! : ℝ) ^ 3) ≤
      (100 : ℝ) ^ (n + 1) * (n ! : ℝ) ^ 10 := by
  have hf : 0 < (n ! : ℝ) := by positivity
  have hf1 : 1 ≤ (n ! : ℝ) := by exact_mod_cast n.factorial_pos
  have hpow : M ^ n ≤ Real.exp M * (n ! : ℝ) :=
    (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp M hM n)
  have hd : 0 < K * Real.exp M + 1 := by positivity
  have hratio : (K * Real.exp M + 1)⁻¹ * (K * Real.exp M) ≤ 1 := by
    rw [inv_mul_le_iff₀ hd]
    linarith
  calc (K * Real.exp M + 1)⁻¹ * (K * M ^ n * (n ! : ℝ) ^ 3)
      ≤ (K * Real.exp M + 1)⁻¹ * (K * (Real.exp M * (n ! : ℝ)) * (n ! : ℝ) ^ 3) := by
        gcongr
    _ = ((K * Real.exp M + 1)⁻¹ * (K * Real.exp M)) * (n ! : ℝ) ^ 4 := by ring
    _ ≤ 1 * (n ! : ℝ) ^ 4 := by gcongr
    _ ≤ (n ! : ℝ) ^ 10 := by
        rw [one_mul]
        exact pow_le_pow_right₀ hf1 (by norm_num)
    _ ≤ (100 : ℝ) ^ (n + 1) * (n ! : ℝ) ^ 10 :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

/-- **The analysis window is canonical** on a bounded position range. -/
theorem norm_iteratedFDeriv_thetaWin_canonical (hχ : ContDiff ℝ ∞ χ)
    (hχs : ∀ v, χ v ≠ 0 → ‖v‖ ≤ 2) {C : ℝ} (hC : 1 ≤ C)
    (hχg : ∀ k v, ‖iteratedFDeriv ℝ k χ v‖ ≤ C ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3)
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) {A : ℝ} (hA1 : 1 ≤ A)
    (hA : ∀ (k : ℕ) (q : E2 × E2),
      ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤
        A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3)
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    {lam ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hlr : lam * ρ ^ 2 = 1) {D : ℝ} (hD : 0 ≤ D)
    (V X : E2) (hX : ‖X‖ ≤ D) (k : ℕ) (w : E2) :
    ‖iteratedFDeriv ℝ k (thetaWin (winScale C A D) χ ζ Φ lam ρ V X) w‖ ≤
      (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10 := by
  have hC0 : 0 ≤ C := by linarith
  refine (norm_iteratedFDeriv_thetaWin_le (winScale_pos hC0 A D) hχ hζ hgrad lam ρ V X k w).trans
    ?_
  have h := norm_iteratedFDeriv_etaWin_le hχ hχs hC hχg hζ hA1 hA hgrad hρ0 hρ1 hlr hD V X hX k w
  calc (winScale C A D)⁻¹ * ‖iteratedFDeriv ℝ k (etaWin χ ζ Φ lam ρ V X) w‖
      ≤ (winScale C A D)⁻¹ * jetConst C A D k :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (winScale_pos hC0 A D).le)
    _ ≤ (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10 :=
        canonical_jet_le hC0 (by positivity) k

/-! ### The coefficient comparison -/

theorem conj_atom {κ : ℝ} (hκ : κ ≠ 0) (lam ρ : ℝ) (V X v : E2) :
    conj (atom χ ζ Φ lam ρ V X v) =
      ((ρ⁻¹ * κ : ℝ) : ℂ) * (Complex.exp (Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ)) *
        thetaWin κ χ ζ Φ lam ρ V X (ρ⁻¹ • (v - V))) := by
  have hexp : conj (Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ)))) =
      Complex.exp (Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  have hκc : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  simp only [atom, thetaWin, map_mul, hexp, Complex.conj_ofReal]
  push_cast
  field_simp

theorem integral_mul_conj_atom {κ : ℝ} (hκ : κ ≠ 0) (f : E2 → ℂ) (lam ρ : ℝ) (V X : E2) :
    ∫ v, f v * conj (atom χ ζ Φ lam ρ V X v) =
      ((ρ⁻¹ * κ : ℝ) : ℂ) * ∫ v, Complex.exp (Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ)) *
        thetaWin κ χ ζ Φ lam ρ V X (ρ⁻¹ • (v - V)) * f v := by
  rw [← integral_const_mul]
  congr 1
  funext v
  rw [conj_atom hκ]
  ring

/-- **Coefficient comparison**: a frame coefficient `c₀ ∫ f · conj(atom)` is controlled by the
canonical root pairing with the analysis window, with the loss `‖c₀‖ κ`. -/
theorem norm_coeff_sq_le {κ K : ℝ} (hκ : 0 < κ) {ρ : ℝ} (hρ : 0 < ρ) (c₀ : ℂ)
    (hK : ‖c₀‖ * κ ≤ K) (f : E2 → ℂ) (lam : ℝ) (V X : E2) :
    ‖c₀ * ∫ v, f v * conj (atom χ ζ Φ lam ρ V X v)‖ ^ 2 ≤
      K ^ 2 * ((ρ⁻¹ * ‖∫ v, Complex.exp (Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ)) *
        thetaWin κ χ ζ Φ lam ρ V X (ρ⁻¹ • (v - V)) * f v‖) ^ 2) := by
  rw [integral_mul_conj_atom hκ.ne' f lam ρ V X, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hρ.le) hκ.le)]
  set I := ‖∫ v, Complex.exp (Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ)) *
        thetaWin κ χ ζ Φ lam ρ V X (ρ⁻¹ • (v - V)) * f v‖
  have h0 : 0 ≤ ‖c₀‖ * κ := mul_nonneg (norm_nonneg _) hκ.le
  have hI : 0 ≤ ρ⁻¹ * I := mul_nonneg (inv_nonneg.mpr hρ.le) (norm_nonneg _)
  calc (‖c₀‖ * (ρ⁻¹ * κ * I)) ^ 2 = (‖c₀‖ * κ) ^ 2 * (ρ⁻¹ * I) ^ 2 := by ring
    _ ≤ K ^ 2 * (ρ⁻¹ * I) ^ 2 := by gcongr

end Submission.Obl.br3_uniform_reference_root_windows
