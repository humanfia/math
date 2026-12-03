/- Adapted from this LOT tree, o083 session x0307, commit 82e536d,
   Submission/Obl/br3_intermediate_packet_decomposition/RescaledPairing.lean. Original attributions are retained below. -/
import Submission.Obl.br3_mixed_packet_decay_and_tails.MixedOscillation
import Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Packet

open MeasureTheory Set Metric
open scoped ContDiff RealInnerProductSpace

namespace Submission.Obl.br3_mixed_packet_decay_and_tails.RescaledPairing

open Submission.Obl.br3_mixed_packet_decay_and_tails.MixedPhase
open Submission.Obl.br3_mixed_packet_decay_and_tails.MixedOscillation
open Submission.Obl.br3_restricted_root_packet_bounds
open Submission.Obl.br3_restricted_root_packet_bounds.GramDecay

noncomputable def amplitude (η ψ : E → ℂ) (q : ℝ) (w z : E) : ℂ :=
  η z * ψ (w + q • z)

theorem contDiff_amplitude {η ψ : E → ℂ}
    (hη : ContDiff ℝ ∞ η) (hψ : ContDiff ℝ ∞ ψ) (q : ℝ) (w : E) :
    ContDiff ℝ ∞ (amplitude η ψ q w) := by
  exact hη.mul (hψ.comp (contDiff_const.add (contDiff_id.const_smul q)))

theorem support_amplitude {η : E → ℂ} {R₀ : ℝ}
    (hη : ∀ z, η z ≠ 0 → ‖z‖ ≤ R₀) (ψ : E → ℂ) (q : ℝ) (w z : E)
    (hz : amplitude η ψ q w z ≠ 0) : ‖z‖ ≤ R₀ := by
  apply hη z
  intro h
  exact hz (by simp [amplitude, h])

noncomputable def amplitudeMajorant (B M : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B i * M (k - i)

theorem norm_iteratedFDeriv_amplitude_le {η ψ : E → ℂ}
    (hη : ContDiff ℝ ∞ η) (hψ : ContDiff ℝ ∞ ψ) (B M : ℕ → ℝ)
    (hB : ∀ k z, ‖iteratedFDeriv ℝ k η z‖ ≤ B k)
    (hM : ∀ k z, ‖iteratedFDeriv ℝ k ψ z‖ ≤ M k)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (w : E) (k : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ k (amplitude η ψ q w) z‖ ≤ amplitudeMajorant B M k := by
  have hc : ContDiff ℝ ∞ (fun z : E => ψ (w + q • z)) := by fun_prop
  have hs (j : ℕ) : ‖iteratedFDeriv ℝ j (fun z : E => ψ (w + q • z)) z‖ ≤ M j := by
    exact norm_iteratedFDeriv_comp_affine_le ψ hψ
      (q • ContinuousLinearMap.id ℝ E)
      (by simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq] using hq1)
      w M hM j z
  apply (norm_iteratedFDeriv_mul_le hη hc z (by simp)).trans
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul (mul_le_mul_of_nonneg_left (hB i z) (by positivity))
    (hs (k - i)) (norm_nonneg _)
  exact mul_nonneg (by positivity) ((norm_nonneg _).trans (hB i z))

noncomputable def integrand (Φ : ℝ → E → E → ℝ) (lam cr c s rho : ℝ)
    (V X W Y ξ : E) (η ψ : E → ℂ) (v : E) : ℂ :=
  Complex.exp (Complex.I * ((lam * Φ c Y v : ℝ) : ℂ)) *
    ψ (rho⁻¹ • (v - W)) * η (s⁻¹ • (v - V)) *
    Complex.exp (-(Complex.I * ((lam * Φ cr X v : ℝ) : ℂ))) *
    Complex.exp (-(Complex.I * ((lam * inner ℝ ξ (v - V) : ℝ) : ℂ)))

noncomputable def entry (Φ : ℝ → E → E → ℝ) (lam cr c s rho : ℝ)
    (V X W Y ξ : E) (η ψ : E → ℂ) : ℂ :=
  ((rho⁻¹ * s⁻¹ : ℝ) : ℂ) * ∫ v, integrand Φ lam cr c s rho V X W Y ξ η ψ v

noncomputable def modulatedPhase (Φ : ℝ → E → E → ℝ) (lam cr c s : ℝ)
    (V X Y ξ z : E) : ℝ :=
  lam * (phase Φ cr c s V X Y z - s * inner ℝ ξ z)

theorem integrand_rescale (Φ : ℝ → E → E → ℝ) (lam cr c : ℝ)
    {s rho : ℝ} (hs : 0 < s) (V X W Y ξ : E) (η ψ : E → ℂ) (z : E) :
    integrand Φ lam cr c s rho V X W Y ξ η ψ (V + s • z) =
      Complex.exp (Complex.I * (modulatedPhase Φ lam cr c s V X Y ξ z : ℂ)) *
        amplitude η ψ (s / rho) (rho⁻¹ • (V - W)) z := by
  have h1 : s⁻¹ • (V + s • z - V) = z := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have h2 : rho⁻¹ • (V + s • z - W) = rho⁻¹ • (V - W) + (s / rho) • z := by
    rw [show V + s • z - W = (V - W) + s • z by abel, smul_add, smul_smul]
    congr 1
    congr 1
    ring
  have h3 : inner ℝ ξ (V + s • z - V) = s * inner ℝ ξ z := by
    simp [real_inner_smul_right]
  have hexp :
      Complex.exp (Complex.I * ((lam * Φ c Y (V + s • z) : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((lam * Φ cr X (V + s • z) : ℝ) : ℂ))) *
        Complex.exp (-(Complex.I * ((lam * (s * inner ℝ ξ z) : ℝ) : ℂ))) =
      Complex.exp (Complex.I * (modulatedPhase Φ lam cr c s V X Y ξ z : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    unfold modulatedPhase phase
    push_cast
    ring
  unfold integrand amplitude
  rw [h1, h2, h3, ← hexp]
  ring

/-- The two-dimensional Jacobian leaves exactly the factor `s/rho`. -/
theorem entry_rescale (Φ : ℝ → E → E → ℝ) (lam cr c : ℝ)
    {s rho : ℝ} (hs : 0 < s) (hrho : 0 < rho)
    (V X W Y ξ : E) (η ψ : E → ℂ) :
    entry Φ lam cr c s rho V X W Y ξ η ψ =
      ((s / rho : ℝ) : ℂ) * ∫ z,
        Complex.exp (Complex.I * (modulatedPhase Φ lam cr c s V X Y ξ z : ℂ)) *
          amplitude η ψ (s / rho) (rho⁻¹ • (V - W)) z := by
  have hc := Packet.integral_comp_affine
    (integrand Φ lam cr c s rho V X W Y ξ η ψ) V hs
  simp_rw [integrand_rescale Φ lam cr c hs V X W Y ξ η ψ] at hc
  rw [Complex.real_smul] at hc
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hrhoC : (rho : ℂ) ≠ 0 := by exact_mod_cast hrho.ne'
  unfold entry
  rw [hc]
  push_cast
  field_simp

theorem hasFDerivAt_modulatedPhase {ζ : E → E → E} {Φ : ℝ → E → E → ℝ}
    {cr c : ℝ} (hcr : cr ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hgrad : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x v : E,
      HasGradientAt (Φ t x) (ζ v (x - t • v)) v)
    (lam s : ℝ) (V X Y ξ z : E) :
    HasFDerivAt (modulatedPhase Φ lam cr c s V X Y ξ)
      ((lam * s) • innerSL ℝ (gradientDifference ζ cr c s V X Y z - ξ)) z := by
  have hh := ((hasFDerivAt_phase hcr hc hgrad s V X Y z).sub
    ((innerSL ℝ ξ).hasFDerivAt.const_mul s)).const_mul lam
  apply hh.congr_fderiv
  ext u
  simp only [smul_apply, smul_eq_mul, sub_apply,
    innerSL_apply_apply, inner_sub_left]
  ring

theorem contDiff_modulatedPhase {ζ : E → E → E} {Φ : ℝ → E → E → ℝ}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) {cr c : ℝ}
    (hcr : cr ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hgrad : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x v : E,
      HasGradientAt (Φ t x) (ζ v (x - t • v)) v)
    (lam s : ℝ) (V X Y ξ : E) :
    ContDiff ℝ ∞ (modulatedPhase Φ lam cr c s V X Y ξ) := by
  have hlin : ContDiff ℝ ∞ (fun z : E => s * inner ℝ ξ z) :=
    contDiff_const.mul (innerSL ℝ ξ).contDiff
  exact contDiff_const.mul ((contDiff_phase hζ hcr hc hgrad s V X Y).sub hlin)

theorem central_gradient {ζ : E → E → E} {Φ : ℝ → E → E → ℝ}
    {cr c : ℝ} (hcr : cr ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hgrad : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x v : E,
      HasGradientAt (Φ t x) (ζ v (x - t • v)) v)
    (lam s : ℝ) (V X Y ξ : E) :
    fderiv ℝ (modulatedPhase Φ lam cr c s V X Y ξ) 0 =
      innerSL ℝ ((lam * s) •
        (ζ V (Y - c • V) - ζ V (X - cr • V) - ξ)) := by
  rw [(hasFDerivAt_modulatedPhase hcr hc hgrad lam s V X Y ξ 0).fderiv]
  ext u
  simp [gradientDifference]

/-- At the natural scale the rescaled phase has fixed higher derivatives,
uniformly in an arbitrary Fourier modulation. -/
theorem norm_iteratedFDeriv_modulatedPhase_le {ζ : E → E → E} {Φ : ℝ → E → E → ℝ}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) (B : ℕ → ℝ)
    (hB : ∀ k q, ‖iteratedFDeriv ℝ k (GramPhase.pDeriv ζ) q‖ ≤ B k)
    {cr c lam s R L : ℝ} (hcr : cr ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hgrad : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x v : E,
      HasGradientAt (Φ t x) (ζ v (x - t • v)) v)
    (hlam : 0 ≤ lam) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hscale : lam * s ^ 2 = 1)
    (hR : 0 ≤ R) (V X Y ξ : E) (hd : ‖displacement cr c V X Y‖ ≤ L)
    (k : ℕ) (hk : 2 ≤ k) {z : E} (hz : ‖z‖ ≤ R) :
    ‖iteratedFDeriv ℝ k (modulatedPhase Φ lam cr c s V X Y ξ) z‖ ≤
      gradientMajorant B (L + R) (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : 1 ≤ j := by omega
  have hG : ContDiff ℝ ∞ (gradientDifference ζ cr c s V X Y) := by
    unfold gradientDifference
    have hv : ContDiff ℝ ∞ (fun z : E => V + s • z) := by fun_prop
    exact (hζ.comp (hv.prodMk (contDiff_const.sub (hv.const_smul c)))).sub
      (hζ.comp (hv.prodMk (contDiff_const.sub (hv.const_smul cr))))
  have hIG : ContDiff ℝ ∞ (fun z => innerSL ℝ (gradientDifference ζ cr c s V X Y z)) :=
    (innerSL ℝ).contDiff.comp hG
  have hf : fderiv ℝ (modulatedPhase Φ lam cr c s V X Y ξ) = fun z =>
      (lam * s) • innerSL ℝ (gradientDifference ζ cr c s V X Y z) -
        (lam * s) • innerSL ℝ ξ := by
    funext w
    rw [(hasFDerivAt_modulatedPhase hcr hc hgrad lam s V X Y ξ w).fderiv]
    ext u
    simp [inner_sub_left, mul_sub]
  rw [← norm_iteratedFDeriv_fderiv, hf,
    fun_iteratedFDeriv_sub_apply
      ((hIG.const_smul (lam * s)).contDiffAt.of_le (by simp))
      contDiffAt_const,
    iteratedFDeriv_const_of_ne (by omega : j ≠ 0), Pi.zero_apply, sub_zero,
    iteratedFDeriv_const_smul_apply' (hIG.contDiffAt.of_le (by simp)),
    norm_smul, Real.norm_of_nonneg (mul_nonneg hlam hs)]
  have hI := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).norm_iteratedFDeriv_comp_left
    (x := z) hG.contDiffAt (by simp : (j : WithTop ℕ∞) ≤ ∞)
  have hGb := norm_iteratedFDeriv_gradientDifference_scale_le hζ B hB hcr hc
    hs hs1 hR V X Y hd j hz
  have hIGb : ‖iteratedFDeriv ℝ j
      (fun z => innerSL ℝ (gradientDifference ζ cr c s V X Y z)) z‖ ≤
        gradientMajorant B (L + R) j * s ^ j := by
    apply hI.trans
    exact (mul_le_mul (norm_innerSL_le ℝ) hGb (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hL : 0 ≤ L := (norm_nonneg _).trans hd
  have hmaj : 0 ≤ gradientMajorant B (L + R) j := by
    unfold gradientMajorant
    apply Finset.sum_nonneg
    intro i hi
    have hBi : 0 ≤ B i := (norm_nonneg _).trans (hB i 0)
    positivity
  have hp : s ^ j = s * s ^ (j - 1) := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
  calc
    _ ≤ lam * s * (gradientMajorant B (L + R) j * s ^ j) :=
      mul_le_mul_of_nonneg_left hIGb (mul_nonneg hlam hs)
    _ = gradientMajorant B (L + R) j * (lam * s ^ 2) * s ^ (j - 1) := by rw [hp]; ring
    _ = gradientMajorant B (L + R) j * s ^ (j - 1) := by rw [hscale, mul_one]
    _ ≤ gradientMajorant B (L + R) j := mul_le_of_le_one_right hmaj (pow_le_one₀ hs hs1)
    _ = _ := by simp

end Submission.Obl.br3_mixed_packet_decay_and_tails.RescaledPairing
