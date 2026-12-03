import Submission.Obl.br3_finite_gevrey_packet_frame.Interface
import Submission.Obl.br3_uniform_reference_root_windows.WindowCanonical
import Submission.Obl.br3_reference_phase_root_fourier_frame.Atoms

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace Submission.Obl.br3_finite_gevrey_packet_frame

open Submission.Obl.br3_uniform_reference_root_windows

/-- The factor `1/5` is the normalization for boxes of side `5s`. -/
noncomputable def frameEta (χ : E2 → ℝ) (ζ : E2 → E2 → E2)
    (Φ : ℝ → E2 → E2 → ℝ) (lam s : ℝ) (V X : E2) (v : E2) : ℂ :=
  (5 : ℂ)⁻¹ * etaWin χ ζ Φ lam s V X v

theorem frameEta_atom (χ : E2 → ℝ) (ζ : E2 → E2 → E2)
    (Φ : ℝ → E2 → E2 → ℝ) (lam : ℝ) {s : ℝ} (hs : s ≠ 0) (V X v : E2) :
    atom Φ lam s V X (frameEta χ ζ Φ lam s V X) v =
      (5 : ℂ)⁻¹ * modAtom Φ lam s V 0 (modVec ζ V X) (fun z => (χ z : ℂ)) v := by
  have h := atom_eq χ ζ Φ lam hs V X v
  change _ = (5 : ℂ)⁻¹ * _
  dsimp only [atom, frameEta, modAtom, modVec]
  calc
    _ = (5 : ℂ)⁻¹ * (((s⁻¹ : ℝ) : ℂ) * etaWin χ ζ Φ lam s V X (s⁻¹ • (v - V)) *
      Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ)))) := by ring
    _ = _ := by rw [h]

theorem frameEta_smooth {χ : E2 → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {a₀ a₁ A σ : ℝ} {ζ : E2 → E2 → E2} {Φ : ℝ → E2 → E2 → ℝ}
    (hphase : PhaseClass a₀ a₁ A σ ζ Φ) (lam s : ℝ) (V X : E2) :
    ContDiff ℝ ∞ (frameEta χ ζ Φ lam s V X) :=
  contDiff_const.mul (contDiff_etaWin hχ hphase.2.1 hphase.2.2.2.2.2 lam s V X)

theorem frameEta_support {χ : E2 → ℝ} (hχ : ∀ v, χ v ≠ 0 → ‖v‖ ≤ 2)
    (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ) (lam s : ℝ) (V X : E2) :
    ∀ v, frameEta χ ζ Φ lam s V X v ≠ 0 → ‖v‖ ≤ 2 := by
  intro v hv
  apply etaWin_support (ζ := ζ) (Φ := Φ) hχ lam s V X v
  intro h
  exact hv (by simp [frameEta, h])

theorem norm_iteratedFDeriv_frameEta_le {χ : E2 → ℝ} {K : ℝ}
    (hpart : SquarePartition χ K) {a₀ a₁ A σ : ℝ} (hA : 1 ≤ A)
    {ζ : E2 → E2 → E2} {Φ : ℝ → E2 → E2 → ℝ}
    (hphase : PhaseClass a₀ a₁ A σ ζ Φ) {lam s : ℝ}
    (hlam : 2 ≤ lam) (hs : s = lam ^ (-(1 : ℝ) / 2))
    {D : ℝ} (hD : 0 ≤ D) (V X : E2) (hX : ‖X‖ ≤ D) (k : ℕ) (v : E2) :
    ‖iteratedFDeriv ℝ k (frameEta χ ζ Φ lam s V X) v‖ ≤ jetConst K A D k := by
  obtain ⟨hs0, hs1, hlams⟩ := rho_facts hlam hs
  have hsmooth := contDiff_etaWin hpart.2.1 hphase.2.1 hphase.2.2.2.2.2 lam s V X
  have heq : frameEta χ ζ Φ lam s V X =
      fun v => (5 : ℝ)⁻¹ • etaWin χ ζ Φ lam s V X v := by
    ext v
    simp [frameEta, Complex.real_smul]
  rw [heq, iteratedFDeriv_const_smul_apply'
    (hsmooth.contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul]
  have hb := norm_iteratedFDeriv_etaWin_le hpart.2.1 hpart.2.2.2.1 hpart.1
    hpart.2.2.2.2.1 hphase.2.1 hA hphase.2.2.2.2.1 hphase.2.2.2.2.2
    hs0 hs1 hlams hD V X hX k v
  calc
    ‖(5 : ℝ)⁻¹‖ * ‖iteratedFDeriv ℝ k (etaWin χ ζ Φ lam s V X) v‖
        ≤ 1 * ‖iteratedFDeriv ℝ k (etaWin χ ζ Φ lam s V X) v‖ := by
          gcongr; norm_num
    _ ≤ jetConst K A D k := by simpa using hb

theorem reference_window_win {χ : E2 → ℝ} {K : ℝ} (hpart : SquarePartition χ K) :
    Win 2 (fun k => K ^ (k + 1) * (k.factorial : ℝ) ^ 3) (fun z => (χ z : ℂ)) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp hpart.2.1, ?_, ?_⟩
  · intro v hv
    apply hpart.2.2.2.1 v
    exact fun h => hv (by simp [h])
  · intro k v
    rw [norm_iteratedFDeriv_ofReal_comp hpart.2.1]
    exact hpart.2.2.2.2.1 k v

theorem frameEta_win {χ : E2 → ℝ} {K : ℝ} (hpart : SquarePartition χ K)
    {a₀ a₁ A σ : ℝ} (hA : 1 ≤ A) {ζ : E2 → E2 → E2}
    {Φ : ℝ → E2 → E2 → ℝ} (hphase : PhaseClass a₀ a₁ A σ ζ Φ)
    {lam s : ℝ} (hlam : 2 ≤ lam) (hs : s = lam ^ (-(1 : ℝ) / 2))
    {D₀ D : ℝ} (hD₀ : 0 ≤ D₀) (hD : 1 ≤ D) (hK : K ≤ D)
    (hL : K + 2 * ((1 + 2 * D₀) * A ^ 2) ≤ D)
    (V X : E2) (hX : ‖X‖ ≤ D₀) :
    Win 4 (fun k => D ^ (k + 1) * (k.factorial : ℝ) ^ 5)
      (frameEta χ ζ Φ lam s V X) := by
  refine ⟨frameEta_smooth hpart.2.1 hphase lam s V X, ?_, ?_⟩
  · intro v hv
    exact (frameEta_support hpart.2.2.2.1 ζ Φ lam s V X v hv).trans (by norm_num)
  · intro k v
    have hK0 : 0 ≤ K := by linarith [hpart.1]
    have hD0 : 0 ≤ D := zero_le_one.trans hD
    have hfac : (1 : ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
    calc
      _ ≤ jetConst K A D₀ k :=
        norm_iteratedFDeriv_frameEta_le hpart hA hphase hlam hs hD₀ V X hX k v
      _ ≤ D * D ^ k * (k.factorial : ℝ) ^ 5 := by
        unfold jetConst
        have hb : 0 ≤ K + 2 * ((1 + 2 * D₀) * A ^ 2) := by positivity
        have hfac35 : (k.factorial : ℝ) ^ 3 ≤ (k.factorial : ℝ) ^ 5 :=
          pow_le_pow_right₀ hfac (by norm_num)
        exact mul_le_mul
          (mul_le_mul hK (pow_le_pow_left₀ hb hL k) (pow_nonneg hb k) hD0)
          hfac35 (by positivity) (mul_nonneg hD0 (pow_nonneg hD0 k))
      _ = _ := by ring

theorem frameEta_atom_memLp {χ : E2 → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχs : ∀ v, χ v ≠ 0 → ‖v‖ ≤ 2)
    {a₀ a₁ A σ : ℝ} {ζ : E2 → E2 → E2} {Φ : ℝ → E2 → E2 → ℝ}
    (hphase : PhaseClass a₀ a₁ A σ ζ Φ) (lam : ℝ) {s : ℝ} (hs : 0 < s) (V X : E2) :
    MemLp (atom Φ lam s V X (frameEta χ ζ Φ lam s V X)) 2 volume := by
  have h := (Submission.Obl.br3_reference_phase_root_fourier_frame.Atoms.memLp_refAtom
    (lam := lam) hχ.continuous hχs hphase.1 hs V (modVec ζ V X)).const_mul (5 : ℂ)⁻¹
  convert h using 1
  ext v
  exact frameEta_atom χ ζ Φ lam hs.ne' V X v

/-- A common larger divisor preserves the canonical analysis bounds. -/
theorem canonical_of_jets {η : E2 → ℂ} (hη : ContDiff ℝ ∞ η)
    (hsupp : ∀ v, η v ≠ 0 → ‖v‖ ≤ 2) {K L C : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hC : K * Real.exp L + 1 ≤ C)
    (hjet : ∀ k v, ‖iteratedFDeriv ℝ k η v‖ ≤ K * L ^ k * (k.factorial : ℝ) ^ 3) :
    Win 100 (fun k => (100 : ℝ) ^ (k + 1) * (k.factorial : ℝ) ^ 10)
      (fun v => star (η v) / (C : ℂ)) := by
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hC
  have hconj : ContDiff ℝ ∞ (fun v => star (η v)) :=
    Complex.conjCLE.contDiff.comp hη
  have heq : (fun v => star (η v) / (C : ℂ)) =
      fun v => C⁻¹ • star (η v) := by
    ext v
    simp [Complex.real_smul, div_eq_mul_inv, mul_comm]
  refine ⟨hconj.div_const _, ?_, ?_⟩
  · intro v hv
    have hne : η v ≠ 0 := by
      intro h
      exact hv (by simp [h])
    exact (hsupp v hne).trans (by norm_num)
  · intro k v
    rw [heq, iteratedFDeriv_const_smul_apply'
      (hconj.contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hC0.le)]
    have hnorm : ‖iteratedFDeriv ℝ k (fun v => star (η v)) v‖ =
        ‖iteratedFDeriv ℝ k η v‖ := by
      simpa only [Function.comp_def, Complex.conjLIE_apply, Complex.star_def] using
        Complex.conjLIE.norm_iteratedFDeriv_comp_left η v k
    rw [hnorm]
    calc
      C⁻¹ * ‖iteratedFDeriv ℝ k η v‖ ≤
          (K * Real.exp L + 1)⁻¹ * (K * L ^ k * (k.factorial : ℝ) ^ 3) :=
        mul_le_mul (inv_anti₀ (by positivity) hC) (hjet k v) (norm_nonneg _) (by positivity)
      _ ≤ _ := canonical_jet_le hK hL k

theorem analysis_coefficient_eq (Φ : ℝ → E2 → E2 → ℝ) (lam s : ℝ)
    (V X : E2) (η f : E2 → ℂ) {C : ℝ} (hC : C ≠ 0) :
    (∫ v, star (atom Φ lam s V X η v) * f v) =
      (C : ℂ) * test Φ lam (1 / 2) s V X (fun v => star (η v) / (C : ℂ)) f := by
  have hCc : (C : ℂ) ≠ 0 := by exact_mod_cast hC
  rw [test, ← mul_assoc, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with v
  change conj (atom Φ lam s V X η v) * f v = _
  simp only [atom, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_ofReal,
    Complex.conj_I, neg_mul, neg_neg]
  simp only [Complex.star_def]
  field_simp

end Submission.Obl.br3_finite_gevrey_packet_frame
