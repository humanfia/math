/- Adapted from this LOT tree, o083 session x0307, commit 82e536d,
   Submission/Obl/br3_intermediate_packet_decomposition/MixedDecay.lean. Original attributions are retained below. -/
import Submission.Obl.br3_mixed_packet_decay_and_tails.RescaledPairing
import Submission.Obl.br3_mixed_packet_decay_and_tails.CentralDecay
import Submission.Obl.br3_reference_phase_root_fourier_frame.ZetaInverse

open MeasureTheory Set Metric
open scoped ContDiff RealInnerProductSpace

namespace Submission.Obl.br3_mixed_packet_decay_and_tails.MixedDecay

open Submission.Obl.br3_mixed_packet_decay_and_tails.MixedPhase
open Submission.Obl.br3_mixed_packet_decay_and_tails.RescaledPairing
open Submission.Obl.br3_restricted_root_packet_bounds.GramDecay

/-- The physical mixed packet/test entry decays in its central frequency,
including an arbitrary linear Fourier modulation. All constants precede
the phase, frequency, scales, sites and windows. -/
theorem exists_modulated_entry_decay (R D r₀ : ℝ)
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hr₀ : 0 ≤ r₀)
    (N B M : ℕ → ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ζ : E → E → E) (Φ : ℝ → E → E → ℝ),
      ContDiff ℝ ∞ (Function.uncurry ζ) →
      (∀ k q, ‖iteratedFDeriv ℝ k (GramPhase.pDeriv ζ) q‖ ≤ N k) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x v : E,
        HasGradientAt (Φ t x) (ζ v (x - t • v)) v) →
      ∀ cr ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
      ∀ lam s rho : ℝ, 0 ≤ lam → 0 < s → s ≤ 1 → lam * s ^ 2 = 1 → s ≤ rho →
      ∀ (V X W Y ξ : E) (η ψ : E → ℂ),
      ‖V‖ ≤ D → ‖X‖ ≤ D → ‖Y‖ ≤ R →
      ContDiff ℝ ∞ η → ContDiff ℝ ∞ ψ →
      (∀ z, η z ≠ 0 → ‖z‖ ≤ r₀) →
      (∀ k z, ‖iteratedFDeriv ℝ k η z‖ ≤ B k) →
      (∀ k z, ‖iteratedFDeriv ℝ k ψ z‖ ≤ M k) →
      ‖entry Φ lam cr c s rho V X W Y ξ η ψ‖ ≤
        C * (s / rho) * ((1 + s⁻¹ *
          ‖ζ V (Y - c • V) - ζ V (X - cr • V) - ξ‖)⁻¹) ^ m := by
  let K : ℕ → ℝ := fun k => gradientMajorant N (R + 2 * D + r₀ + 1) (k - 1)
  obtain ⟨C, hC0, hC⟩ := CentralDecay.exists_central_gradient_decay r₀ hr₀
    K (amplitudeMajorant B M) m
  refine ⟨C, hC0, ?_⟩
  intro ζ Φ hζ hN hgrad cr hcr c hc lam s rho hlam hs hs1 hscale hsrho
    V X W Y ξ η ψ hV hX hY hη hψ hsupp hB hM
  have hrho : 0 < rho := hs.trans_le hsrho
  have hq0 : 0 ≤ s / rho := div_nonneg hs.le hrho.le
  have hq1 : s / rho ≤ 1 := (div_le_one hrho).mpr hsrho
  have hδ : |c - cr| ≤ 1 := abs_le.mpr
    ⟨by linarith [hc.1, hcr.2], by linarith [hc.2, hcr.1]⟩
  have hd : ‖displacement cr c V X Y‖ ≤ R + 2 * D := by
    calc
      _ ≤ ‖Y - X‖ + ‖(c - cr) • V‖ := norm_sub_le _ _
      _ ≤ (‖Y‖ + ‖X‖) + ‖(c - cr) • V‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ = (‖Y‖ + ‖X‖) + |c - cr| * ‖V‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (R + D) + 1 * D := by gcongr
      _ = _ := by ring
  let g : E := (lam * s) • (ζ V (Y - c • V) - ζ V (X - cr • V) - ξ)
  have hjet : ∀ k z, 2 ≤ k → ‖z‖ ≤ r₀ + 1 →
      ‖iteratedFDeriv ℝ k (modulatedPhase Φ lam cr c s V X Y ξ) z‖ ≤ K k := by
    intro k z hk hz
    simpa only [K, add_assoc] using norm_iteratedFDeriv_modulatedPhase_le
      hζ N hN hcr hc hgrad hlam hs.le hs1 hscale (by linarith : 0 ≤ r₀ + 1)
      V X Y ξ hd k hk hz
  have H := hC (modulatedPhase Φ lam cr c s V X Y ξ) g
    (amplitude η ψ (s / rho) (rho⁻¹ • (V - W)))
    (contDiff_modulatedPhase hζ hcr hc hgrad lam s V X Y ξ)
    (central_gradient hcr hc hgrad lam s V X Y ξ) hjet
    (contDiff_amplitude hη hψ _ _)
    (fun z hz => support_amplitude hsupp ψ _ _ z hz)
    (norm_iteratedFDeriv_amplitude_le hη hψ B M hB hM hq0 hq1 _)
  have hls : lam * s = s⁻¹ := by
    calc
      lam * s = (lam * s ^ 2) / s := by field_simp
      _ = s⁻¹ := by rw [hscale, one_div]
  have hg : ‖g‖ = s⁻¹ * ‖ζ V (Y - c • V) - ζ V (X - cr • V) - ξ‖ := by
    dsimp [g]
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hlam hs.le), hls]
  rw [hg] at H
  rw [entry_rescale Φ lam cr c hs hrho, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hq0]
  exact (mul_le_mul_of_nonneg_left H hq0).trans_eq (by ring)

theorem inverse_kernel_comparison {a x y : ℝ} (ha : 0 < a)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : a * y ≤ x) (m : ℕ) :
    ((1 + x)⁻¹) ^ m ≤ (1 + a⁻¹) ^ m * ((1 + y)⁻¹) ^ m := by
  let F := 1 + a⁻¹
  have hF : 1 ≤ F := by dsimp [F]; linarith [inv_nonneg.mpr ha.le]
  have hFa : 1 ≤ F * a := by
    dsimp [F]
    rw [add_mul, inv_mul_cancel₀ ha.ne', one_mul]
    linarith
  have hm : y ≤ F * x := by
    calc
      y ≤ (F * a) * y := le_mul_of_one_le_left hy hFa
      _ = F * (a * y) := by ring
      _ ≤ F * x := mul_le_mul_of_nonneg_left hxy (by linarith)
  have hs : 1 + y ≤ F * (1 + x) := by nlinarith
  have hi : 1 / (1 + x) ≤ F / (1 + y) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using hs)
  have hi' : (1 + x)⁻¹ ≤ F * (1 + y)⁻¹ := by
    simpa only [one_div, div_eq_mul_inv, one_mul] using hi
  simpa only [mul_pow, F] using pow_le_pow_left₀ (by positivity) hi' m

theorem gradient_mismatch_ge {ζ : E → E → E}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) {a₀ σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (hdef : ∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u)
    (cr c : ℝ) (V X Y : E) :
    a₀ * ‖displacement cr c V X Y‖ ≤
      ‖ζ V (Y - c • V) - ζ V (X - cr • V)‖ := by
  have h := Submission.Obl.br3_reference_phase_root_fourier_frame.ZetaInverse.norm_sub_ge
    hζ hσ hdef V (Y - c • V) (X - cr • V)
  have hd : (Y - c • V) - (X - cr • V) = displacement cr c V X Y := by
    unfold displacement
    module
  rwa [hd] at h

end Submission.Obl.br3_mixed_packet_decay_and_tails.MixedDecay
