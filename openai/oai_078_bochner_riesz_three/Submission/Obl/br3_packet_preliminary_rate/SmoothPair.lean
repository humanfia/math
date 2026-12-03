-- Adapted from this LOT tree, obligation o060 (br3_finite_synthesis_moment_of_positive_transport),
-- session x0227, branch x0227, commit 813bd77, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/SmoothPair.lean.
-- Only the namespace and the module paths were changed (and, where noted, the class bounds).
import Submission.Obl.br3_packet_preliminary_rate.MixedPhase
import Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Pair

namespace Submission.Obl.br3_packet_preliminary_rate.SmoothPair

open MeasureTheory Set Finset
open scoped ContDiff RealInnerProductSpace
open MixedPhase
open br3_restricted_root_packet_bounds.GramDecay
open GramPhase Pair NonStationary

/-- The equal-time gradient difference has arbitrary prescribed smooth
jets, with the position displacement factored out. -/
theorem norm_gradDiff_jet_le {ζ : E → E → E}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) (G : ℕ → ℝ)
    (hG : ∀ k q, ‖iteratedFDeriv ℝ k (pDeriv ζ) q‖ ≤ G k)
    {c ρ : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (V X Y : E) (k : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ k (gradDiff ζ c ρ V X Y) z‖ ≤ ‖X - Y‖ * |G k| := by
  let L := ContinuousLinearMap.apply ℝ E (X - Y)
  have heq : gradDiff ζ c ρ V X Y = L ∘ meanDerivative ζ c c ρ V Y X := by
    funext w
    have hh := gradientDifference_eq hζ c c ρ V Y X w
    simpa [gradientDifference, displacement, gradDiff, L] using hh
  rw [heq]
  exact (L.norm_iteratedFDeriv_comp_left
    (contDiff_meanDerivative hζ c c ρ V Y X).contDiffAt (by exact_mod_cast le_top)).trans
      (mul_le_mul (norm_apply_vec_le _) ((norm_iteratedFDeriv_meanDerivative_le
        hζ G hG hc hc hρ hρ1 V Y X k z).trans (le_abs_self _))
        (norm_nonneg _) (norm_nonneg _))

theorem norm_pairPhase_jet_le {ζ : E → E → E} {Φ : ℝ → E → E → ℝ}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) (G : ℕ → ℝ)
    (hG : ∀ k q, ‖iteratedFDeriv ℝ k (pDeriv ζ) q‖ ≤ G k)
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v,
      HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    {lam c ρ : ℝ} (hlam : 0 ≤ lam) (hc : c ∈ Icc (0 : ℝ) 1)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (V X Y : E) (k : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ (k + 1) (pairPhase Φ lam c ρ V X Y) z‖ ≤
      lam * ρ * (‖X - Y‖ * |G k|) := by
  rw [← norm_iteratedFDeriv_fderiv, fderiv_pairPhase hc hgrad]
  have hD := contDiff_gradDiff hζ c ρ V X Y
  have hlin : ContDiff ℝ ∞ (fun z => innerSL ℝ (gradDiff ζ c ρ V X Y z)) :=
    (innerSL ℝ).contDiff.comp hD
  change ‖iteratedFDeriv ℝ k
    ((lam * ρ) • (fun z => innerSL ℝ (gradDiff ζ c ρ V X Y z))) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hlin.contDiffAt.of_le (by exact_mod_cast le_top)),
    norm_smul, Real.norm_of_nonneg (mul_nonneg hlam hρ)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hlam hρ)
  have hb := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).norm_iteratedFDeriv_comp_left
    hD.contDiffAt (x := z) (n := k) (by exact_mod_cast le_top)
  exact hb.trans ((mul_le_mul_of_nonneg_right (norm_innerSL_le ℝ) (norm_nonneg _)).trans
    (by simpa only [one_mul] using norm_gradDiff_jet_le hζ G hG hc hρ hρ1 V X Y k z))

/-- Arbitrary smooth phase classes suffice for rapid Gram decay. Only the
spatial derivative of zeta is bounded. -/
theorem exists_pair_decay (a₀ R : ℝ) (G B : ℕ → ℝ) (N : ℕ) (ha₀ : 0 < a₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) →
      ∀ (ζ : E → E → E) (Φ : ℝ → E → E → ℝ),
      ContDiff ℝ ∞ (Function.uncurry ζ) →
      (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u) →
      (∀ k q, ‖iteratedFDeriv ℝ k (pDeriv ζ) q‖ ≤ G k) →
      (∀ c ∈ Icc (0 : ℝ) 1, ∀ x v,
        HasGradientAt (Φ c x) (ζ v (x - c • v)) v) →
      ∀ c ∈ Icc (0 : ℝ) 1, ∀ ψ ψ' : E → ℂ,
      ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ ψ' →
      (∀ z, ψ z ≠ 0 → ‖z‖ ≤ R) →
      (∀ k z, ‖iteratedFDeriv ℝ k ψ z‖ ≤ B k) →
      (∀ k z, ‖iteratedFDeriv ℝ k ψ' z‖ ≤ B k) →
      ∀ (lam ρ : ℝ) (V X Y w : E), 0 < lam → 0 < ρ → ρ ≤ 1 →
      ‖∫ z, pairAmp ψ ψ' w z * Complex.exp
        (Complex.I * (pairPhase Φ lam c ρ V X Y z : ℂ))‖ ≤
        C * ((1 + lam * ρ * ‖X - Y‖)⁻¹) ^ N := by
  let K : ℕ → ℝ := fun k => |G (k - 1)| / a₀
  let BA : ℕ → ℝ := fun k => ∑ i ∈ range (k + 1),
    (k.choose i : ℝ) * B i * B (k - i)
  obtain ⟨D, hD, hNS⟩ := norm_integral_phaseExp_mul_le (E := E) volume K BA N
  let vol := volume.real (Metric.closedBall (0 : E) R)
  let C := (2 : ℝ) ^ N * vol * (D * a₀⁻¹ ^ N + |B 0| ^ 2)
  refine ⟨C, by dsimp [C, vol]; positivity, ?_⟩
  intro σ hσ ζ Φ hζ hdef hG hgrad c hc ψ ψ' hψ hψ' hs hB hB' lam ρ V X Y w hlam hρ hρ1
  let x := lam * ρ * ‖X - Y‖
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hsupp := tsupport_pairAmp_subset hs ψ' w
  have hvol : volume.real (tsupport (pairAmp ψ ψ' w)) ≤ vol :=
    measureReal_mono hsupp measure_closedBall_lt_top.ne
  by_cases hsmall : x ≤ 1
  · have htriv : ‖∫ z, pairAmp ψ ψ' w z * Complex.exp
        (Complex.I * (pairPhase Φ lam c ρ V X Y z : ℂ))‖ ≤ |B 0| ^ 2 * vol := by
      have hz : ∀ z ∉ Metric.closedBall (0 : E) R,
          pairAmp ψ ψ' w z * Complex.exp
            (Complex.I * (pairPhase Φ lam c ρ V X Y z : ℂ)) = 0 := by
        intro z hz
        have hn : z ∉ tsupport (pairAmp ψ ψ' w) := fun hh => hz (hsupp hh)
        simp [image_eq_zero_of_notMem_tsupport hn]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
      apply norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top
      intro z hz
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
      exact (norm_pairAmp_le hB hB' w z).trans (by rw [sq_abs]; nlinarith)
    have hi : (2 : ℝ)⁻¹ ^ N ≤ ((1 + x)⁻¹) ^ N :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) (by linarith)) N
    calc
      _ ≤ |B 0| ^ 2 * vol := htriv
      _ = ((2 : ℝ) ^ N * vol * |B 0| ^ 2) * (2 : ℝ)⁻¹ ^ N := by
        rw [inv_pow]; field_simp
      _ ≤ C * ((1 + x)⁻¹) ^ N := by
        apply mul_le_mul _ hi (by positivity) (by dsimp [C, vol]; positivity)
        dsimp [C]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
          (by dsimp [vol]; positivity)
  · have hlarge : 1 < x := lt_of_not_ge hsmall
    have hd : 0 < ‖X - Y‖ := by
      by_contra hn
      have hz : ‖X - Y‖ = 0 := le_antisymm (not_lt.mp hn) (norm_nonneg _)
      simp only [x, hz, mul_zero] at hlarge
      linarith
    let μ := a₀ * x
    have hμ : 0 < μ := mul_pos ha₀ (by linarith)
    let θ : E → ℝ := μ⁻¹ • pairPhase Φ lam c ρ V X Y
    let e : E := (σ / ‖X - Y‖) • (X - Y)
    have hφ := contDiff_pairPhase hζ hc hgrad lam ρ V X Y
    have hθ : ContDiff ℝ ∞ θ := contDiff_const.mul hφ
    have hσabs : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    have he : ‖e‖ ≤ 1 := by
      simp only [e, norm_smul, Real.norm_eq_abs, abs_div, hσabs, abs_norm]
      exact (div_mul_cancel₀ (1 : ℝ) hd.ne').le
    have hθder (z : E) : fderiv ℝ θ z =
        μ⁻¹ • ((lam * ρ) • innerSL ℝ (gradDiff ζ c ρ V X Y z)) :=
      ((hasFDerivAt_pairPhase hc hgrad lam ρ V X Y z).const_smul μ⁻¹).fderiv
    have hslope (z : E) : 1 ≤ fderiv ℝ θ z e := by
      rw [hθder]
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, e, real_inner_smul_right]
      have heq : μ⁻¹ * (lam * ρ * (σ / ‖X - Y‖ * inner ℝ (gradDiff ζ c ρ V X Y z) (X - Y))) =
          (σ * inner ℝ (gradDiff ζ c ρ V X Y z) (X - Y)) / (a₀ * ‖X - Y‖ ^ 2) := by
        dsimp [μ, x]
        field_simp
      rw [heq, le_div_iff₀ (by positivity), one_mul]
      exact inner_gradDiff_ge hζ hdef c ρ V X Y z
    have hKθ (k : ℕ) (z : E) (hk : 2 ≤ k) : ‖iteratedFDeriv ℝ k θ z‖ ≤ K k := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      change ‖iteratedFDeriv ℝ (j + 1) (μ⁻¹ • pairPhase Φ lam c ρ V X Y) z‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply (hφ.contDiffAt.of_le (by exact_mod_cast le_top)),
        norm_smul, Real.norm_of_nonneg (by positivity)]
      calc
        _ ≤ μ⁻¹ * (lam * ρ * (‖X - Y‖ * |G j|)) :=
          mul_le_mul_of_nonneg_left (norm_pairPhase_jet_le hζ G hG hgrad
            hlam.le hc hρ.le hρ1 V X Y j z) (by positivity)
        _ = K (j + 1) := by dsimp [K, μ, x]; field_simp
    have hbound := hNS θ e (pairAmp ψ ψ' w) hθ he hslope hKθ
      (contDiff_pairAmp hψ hψ' w) (hasCompactSupport_pairAmp hs ψ' w)
      (norm_iteratedFDeriv_pairAmp_le hψ hψ' hB hB' w) μ hμ.ne'
    have hrw : (fun z => pairAmp ψ ψ' w z * Complex.exp
        (Complex.I * (pairPhase Φ lam c ρ V X Y z : ℂ))) =
        fun z => phaseExp μ θ z * pairAmp ψ ψ' w z := by
      funext z
      rw [mul_comm]
      congr 2
      dsimp [phaseExp, θ]
      congr 2
      push_cast
      field_simp
    have hi : x⁻¹ ≤ 2 * (1 + x)⁻¹ := by
      rw [inv_le_comm₀ (by linarith) (by positivity), mul_inv, inv_inv]
      have : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
      rw [this]
      linarith
    have hp : (|μ|⁻¹) ^ N ≤ a₀⁻¹ ^ N * 2 ^ N * ((1 + x)⁻¹) ^ N := by
      rw [abs_of_pos hμ, show μ = a₀ * x from rfl, mul_inv, mul_pow]
      calc
        _ ≤ a₀⁻¹ ^ N * (2 * (1 + x)⁻¹) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi N) (by positivity)
        _ = _ := by rw [mul_pow]; ring
    rw [hrw]
    calc
      _ ≤ D * volume.real (tsupport (pairAmp ψ ψ' w)) * (|μ|⁻¹) ^ N := hbound
      _ ≤ D * vol * (a₀⁻¹ ^ N * 2 ^ N * ((1 + x)⁻¹) ^ N) := by gcongr
      _ = (2 ^ N * vol * (D * a₀⁻¹ ^ N)) * ((1 + x)⁻¹) ^ N := by ring
      _ ≤ C * ((1 + x)⁻¹) ^ N :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
            (by dsimp [vol]; positivity)) (by positivity)

end Submission.Obl.br3_packet_preliminary_rate.SmoothPair
