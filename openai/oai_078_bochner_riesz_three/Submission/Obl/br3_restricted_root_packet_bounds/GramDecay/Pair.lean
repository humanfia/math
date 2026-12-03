import Mathlib
import Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.NonStationary
import Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.GramPhase

/-!
Adapted from session x0099, root branch x0099, commit 5fb5ede,
Submission/Lib/BR3GramDecay/Pair.lean. Developed in this LOT tree.

# Gram decay of packets in the frozen phase class (Lemma 9.2, (9.6))

For the frozen phase class of the Bochner–Riesz split (a jointly smooth `ζ` whose `p`-derivative
is definite and has the Gevrey-type derivative bounds, and a phase `Φ` with
`∇ᵥ Φ (c, x, v) = ζ (v, x - c v)` for `c ∈ [0, 1]`), two packets at the same time anchor with
velocity scale `ρ ≤ 1`, frequency `λ` and positions `X, X'` have Gram pairing
`O_M((1 + λ ρ |X - X'|)^{-M})`, uniformly over the class and over amplitudes supported in a
fixed ball with fixed derivative bounds.

In the rescaled variable `v = V + ρ z` the pairing is
`∫ ψ (z) conj (ψ' (z + w₀)) exp (i λ (Φ (c, X, V + ρ z) - Φ (c, X', V + ρ z))) dz`;
`norm_packet_pair_integral_le` bounds it, and `norm_packet_gram_le` gives the same bound for the
packet form `ρ⁻² ∫ ψ ((v - V)/ρ) conj (ψ' ((v - V')/ρ)) exp (i λ (Φ (c,X,v) - Φ (c,X',v))) dv`.
-/

open MeasureTheory Set Metric
open scoped ContDiff Nat RealInnerProductSpace ComplexConjugate

namespace Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Pair

open GramPhase NonStationary

/-- The phase of a pair of packets in the rescaled variable. -/
noncomputable def pairPhase (Φ : ℝ → E2 → E2 → ℝ) (lam c ρ : ℝ) (V X X' : E2) (z : E2) : ℝ :=
  lam * (Φ c X (V + ρ • z) - Φ c X' (V + ρ • z))

/-- The amplitude of a pair of packets in the rescaled variable. -/
noncomputable def pairAmp (ψ ψ' : E2 → ℂ) (w₀ : E2) (z : E2) : ℂ :=
  ψ z * conj (ψ' (z + w₀))

variable {ζ : E2 → E2 → E2} {Φ : ℝ → E2 → E2 → ℝ}

theorem hasFDerivAt_pairPhase {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam ρ : ℝ) (V X X' z : E2) :
    HasFDerivAt (pairPhase Φ lam c ρ V X X')
      ((lam * ρ) • innerSL ℝ (gradDiff ζ c ρ V X X' z)) z := by
  have hv : HasFDerivAt (fun z : E2 => V + ρ • z) (ρ • ContinuousLinearMap.id ℝ E2) z :=
    ((hasFDerivAt_id z).const_smul ρ).const_add V
  have h1 := (hasGradientAt_iff_hasFDerivAt.mp (hgrad c hc X (V + ρ • z))).comp z hv
  have h2 := (hasGradientAt_iff_hasFDerivAt.mp (hgrad c hc X' (V + ρ • z))).comp z hv
  have h := (h1.sub h2).const_mul lam
  refine h.congr_fderiv ?_
  ext h'
  simp [gradDiff, InnerProductSpace.toDual_apply_apply]
  ring

theorem fderiv_pairPhase {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam ρ : ℝ) (V X X' : E2) :
    fderiv ℝ (pairPhase Φ lam c ρ V X X') =
      fun z => (lam * ρ) • innerSL ℝ (gradDiff ζ c ρ V X X' z) :=
  funext fun z => (hasFDerivAt_pairPhase hc hgrad lam ρ V X X' z).fderiv

theorem contDiff_pairPhase (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2)) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1)
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam ρ : ℝ) (V X X' : E2) : ContDiff ℝ ∞ (pairPhase Φ lam c ρ V X X') := by
  rw [contDiff_infty_iff_fderiv]
  refine ⟨fun z => (hasFDerivAt_pairPhase hc hgrad lam ρ V X X' z).differentiableAt, ?_⟩
  rw [fderiv_pairPhase hc hgrad]
  exact ((innerSL ℝ).contDiff.comp (contDiff_gradDiff hζ c ρ V X X')).const_smul (lam * ρ)

/-- Derivative bounds for the pair phase, of every order `k ≥ 1`. -/
theorem norm_iteratedFDeriv_pairPhase_le (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2))
    {A : ℝ}
    (hA : ∀ (j : ℕ) (q : E2 × E2), ‖iteratedFDeriv ℝ j (pDeriv ζ) q‖ ≤ A ^ (j + 1) * (j ! : ℝ) ^ 3)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ) (V X X' : E2) (j : ℕ) (z : E2) :
    ‖iteratedFDeriv ℝ (j + 1) (pairPhase Φ lam c ρ V X X') z‖ ≤
      lam * ρ * (‖X - X'‖ * (A ^ (j + 1) * (j ! : ℝ) ^ 3) * ρ ^ j) := by
  rw [← norm_iteratedFDeriv_fderiv, fderiv_pairPhase hc hgrad]
  have hG : ContDiff ℝ ∞ (fun z => innerSL ℝ (gradDiff ζ c ρ V X X' z)) :=
    (innerSL ℝ).contDiff.comp (contDiff_gradDiff hζ c ρ V X X')
  have heq : (fun z => (lam * ρ) • innerSL ℝ (gradDiff ζ c ρ V X X' z)) =
      (lam * ρ) • (fun z => innerSL ℝ (gradDiff ζ c ρ V X X' z)) := rfl
  rw [heq, iteratedFDeriv_const_smul_apply (hG.contDiffAt.of_le (by exact_mod_cast le_top)),
    norm_smul, Real.norm_of_nonneg (mul_nonneg hlam hρ)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hlam hρ)
  have h1 := (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ).norm_iteratedFDeriv_comp_left
    (f := gradDiff ζ c ρ V X X') (x := z) (n := j)
    (contDiff_gradDiff hζ c ρ V X X').contDiffAt (by exact_mod_cast le_top)
  have h2 := norm_iteratedFDeriv_gradDiff_le hζ hA hc hρ V X X' j z
  calc ‖iteratedFDeriv ℝ j (fun z => innerSL ℝ (gradDiff ζ c ρ V X X' z)) z‖
      ≤ ‖(innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ)‖ * ‖iteratedFDeriv ℝ j (gradDiff ζ c ρ V X X') z‖ :=
        h1
    _ ≤ 1 * (‖X - X'‖ * (A ^ (j + 1) * (j ! : ℝ) ^ 3) * ρ ^ j) :=
        mul_le_mul (norm_innerSL_le ℝ) h2 (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem contDiff_pairAmp {ψ ψ' : E2 → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψ' : ContDiff ℝ ∞ ψ')
    (w₀ : E2) : ContDiff ℝ ∞ (pairAmp ψ ψ' w₀) := by
  unfold pairAmp
  have h : ContDiff ℝ ∞ (fun z => conj (ψ' (z + w₀))) :=
    Complex.conjCLE.contDiff.comp (hψ'.comp (contDiff_id.add contDiff_const))
  exact hψ.mul h

theorem tsupport_pairAmp_subset {ψ : E2 → ℂ} {R₀ : ℝ} (hsupp : ∀ z, ψ z ≠ 0 → ‖z‖ ≤ R₀)
    (ψ' : E2 → ℂ) (w₀ : E2) : tsupport (pairAmp ψ ψ' w₀) ⊆ closedBall 0 R₀ := by
  refine closure_minimal ?_ isClosed_closedBall
  intro z hz
  have : ψ z ≠ 0 := fun h => hz (by simp [pairAmp, h])
  simpa using hsupp z this

theorem hasCompactSupport_pairAmp {ψ : E2 → ℂ} {R₀ : ℝ} (hsupp : ∀ z, ψ z ≠ 0 → ‖z‖ ≤ R₀)
    (ψ' : E2 → ℂ) (w₀ : E2) : HasCompactSupport (pairAmp ψ ψ' w₀) :=
  (isCompact_closedBall 0 R₀).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_pairAmp_subset hsupp ψ' w₀)

theorem norm_iteratedFDeriv_pairAmp_le {ψ ψ' : E2 → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ' : ContDiff ℝ ∞ ψ') {B : ℕ → ℝ} (hB : ∀ k z, ‖iteratedFDeriv ℝ k ψ z‖ ≤ B k)
    (hB' : ∀ k z, ‖iteratedFDeriv ℝ k ψ' z‖ ≤ B k) (w₀ : E2) (k : ℕ) (z : E2) :
    ‖iteratedFDeriv ℝ k (pairAmp ψ ψ' w₀) z‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B i * B (k - i) := by
  have hc : ContDiff ℝ ∞ (fun z => conj (ψ' (z + w₀))) :=
    Complex.conjCLE.contDiff.comp (hψ'.comp (contDiff_id.add contDiff_const))
  have h := norm_iteratedFDeriv_mul_le (n := k) hψ hc z (by exact_mod_cast le_top)
  refine h.trans (Finset.sum_le_sum fun i _ => ?_)
  have hconj : ‖iteratedFDeriv ℝ (k - i) (fun z => conj (ψ' (z + w₀))) z‖ ≤ B (k - i) := by
    have h1 := Complex.conjLIE.norm_iteratedFDeriv_comp_left (fun z => ψ' (z + w₀)) z (k - i)
    have heq : (⇑Complex.conjLIE ∘ fun z => ψ' (z + w₀)) = fun z => conj (ψ' (z + w₀)) := by
      ext z; simp
    rw [heq] at h1
    rw [h1, iteratedFDeriv_comp_add_right']
    exact hB' _ _
  apply mul_le_mul (mul_le_mul_of_nonneg_left (hB i z) (by positivity)) hconj (norm_nonneg _)
  exact mul_nonneg (by positivity) ((norm_nonneg _).trans (hB i z))

theorem norm_pairAmp_le {ψ ψ' : E2 → ℂ} {B : ℕ → ℝ}
    (hB : ∀ k z, ‖iteratedFDeriv ℝ k ψ z‖ ≤ B k)
    (hB' : ∀ k z, ‖iteratedFDeriv ℝ k ψ' z‖ ≤ B k) (w₀ z : E2) :
    ‖pairAmp ψ ψ' w₀ z‖ ≤ B 0 * B 0 := by
  have h0 := hB 0 z
  have h0' := hB' 0 (z + w₀)
  rw [norm_iteratedFDeriv_zero] at h0 h0'
  rw [pairAmp, norm_mul, Complex.norm_conj]
  exact mul_le_mul h0 h0' (norm_nonneg _) ((norm_nonneg _).trans h0)

/-- **Gram decay of packet pairs, rescaled form.** -/
theorem norm_packet_pair_integral_le (a₀ A R₀ : ℝ) (B : ℕ → ℝ) (M : ℕ) (ha₀ : 0 < a₀)
    (hA1 : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) →
      ∀ (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ),
      ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2) →
      (∀ v p u : E2, a₀ * ‖u‖ ^ 2 ≤ σ * ⟪fderiv ℝ (ζ v) p u, u⟫) →
      (∀ (j : ℕ) (q : E2 × E2), ‖iteratedFDeriv ℝ j
        (fun r : E2 × E2 => fderiv ℝ (ζ r.1) r.2) q‖ ≤ A ^ (j + 1) * (j ! : ℝ) ^ 3) →
      (∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v) →
      ∀ c ∈ Icc (0 : ℝ) 1, ∀ (ψ ψ' : E2 → ℂ), ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ ψ' →
      (∀ z, ψ z ≠ 0 → ‖z‖ ≤ R₀) →
      (∀ k z, ‖iteratedFDeriv ℝ k ψ z‖ ≤ B k) → (∀ k z, ‖iteratedFDeriv ℝ k ψ' z‖ ≤ B k) →
      ∀ (lam ρ : ℝ) (V X X' w₀ : E2), 0 < lam → 0 < ρ → ρ ≤ 1 →
        ‖∫ z : E2, pairAmp ψ ψ' w₀ z *
            Complex.exp (Complex.I * ((pairPhase Φ lam c ρ V X X' z : ℝ) : ℂ))‖ ≤
          C * ((1 + lam * ρ * ‖X - X'‖)⁻¹) ^ M := by
  -- constants
  set K : ℕ → ℝ := fun k => A ^ k * ((k - 1) ! : ℝ) ^ 3 / a₀ with hK
  set Bamp : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B i * B (k - i)
    with hBamp
  obtain ⟨CN, hCN0, hCN⟩ := norm_integral_phaseExp_mul_le (E := E2) volume K Bamp M
  set vol : ℝ := volume.real (closedBall (0 : E2) R₀) with hvol
  have hvol0 : 0 ≤ vol := measureReal_nonneg
  refine ⟨2 ^ M * vol * max (CN * (a₀⁻¹) ^ M) (max (B 0 * B 0) 0), by positivity, ?_⟩
  intro σ hσ ζ Φ hζ hdef hAζ hgrad c hc ψ ψ' hψ hψ' hsupp hB hB' lam ρ V X X' w₀ hlam hρ hρ1
  have hAζ' : ∀ (j : ℕ) (q : E2 × E2), ‖iteratedFDeriv ℝ j (pDeriv ζ) q‖ ≤
      A ^ (j + 1) * (j ! : ℝ) ^ 3 := hAζ
  obtain ⟨x, hx⟩ : ∃ x, x = lam * ρ * ‖X - X'‖ := ⟨_, rfl⟩
  rw [← hx]
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hsuppa := tsupport_pairAmp_subset hsupp ψ' w₀
  have hvolsupp : volume.real (tsupport (pairAmp ψ ψ' w₀)) ≤ vol :=
    measureReal_mono hsuppa (measure_closedBall_lt_top).ne
  have h2M : (2 : ℝ)⁻¹ ^ M ≤ ((1 + x)⁻¹) ^ M ∨ 1 < x := by
    rcases le_or_gt x 1 with h | h
    · left
      apply pow_le_pow_left₀ (by positivity)
      exact inv_anti₀ (by positivity) (by linarith)
    · right; exact h
  rcases h2M with hsmall | hlarge
  · -- trivial bound
    have hint : ‖∫ z : E2, pairAmp ψ ψ' w₀ z *
        Complex.exp (Complex.I * ((pairPhase Φ lam c ρ V X X' z : ℝ) : ℂ))‖ ≤
        max (B 0 * B 0) 0 * vol := by
      have hzero : ∀ z ∉ closedBall (0 : E2) R₀, pairAmp ψ ψ' w₀ z *
          Complex.exp (Complex.I * ((pairPhase Φ lam c ρ V X X' z : ℝ) : ℂ)) = 0 := by
        intro z hz
        have : z ∉ tsupport (pairAmp ψ ψ' w₀) := fun h => hz (hsuppa h)
        simp [image_eq_zero_of_notMem_tsupport this]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
      refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun z _ => ?_
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
      exact (norm_pairAmp_le hB hB' w₀ z).trans (le_max_left _ _)
    calc _ ≤ max (B 0 * B 0) 0 * vol := hint
      _ = 2 ^ M * vol * max (B 0 * B 0) 0 * (2 : ℝ)⁻¹ ^ M := by
          rw [inv_pow]; field_simp
      _ ≤ 2 ^ M * vol * max (CN * (a₀⁻¹) ^ M) (max (B 0 * B 0) 0) * ((1 + x)⁻¹) ^ M := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left
            (le_max_right (CN * (a₀⁻¹) ^ M) (max (B 0 * B 0) 0)) (by positivity)) hsmall
            (by positivity) (by positivity)
  · -- non-stationary phase
    have hd : 0 < ‖X - X'‖ := by
      by_contra h
      have : ‖X - X'‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
      rw [hx, this, mul_zero] at hlarge
      linarith
    set μ₀ := a₀ * x with hμ₀
    have hμ₀pos : 0 < μ₀ := by positivity
    set θ : E2 → ℝ := fun z => μ₀⁻¹ * pairPhase Φ lam c ρ V X X' z with hθ
    set e : E2 := (σ / ‖X - X'‖) • (X - X') with he
    have hσabs : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    have hφ := contDiff_pairPhase hζ hc hgrad lam ρ V X X'
    have hθc : ContDiff ℝ ∞ θ := contDiff_const.mul hφ
    have he1 : ‖e‖ ≤ 1 := by
      rw [he, norm_smul, norm_div, Real.norm_eq_abs, hσabs, norm_norm]
      rw [one_div_mul_cancel hd.ne']
    have hfθ : ∀ z, fderiv ℝ θ z = μ₀⁻¹ • ((lam * ρ) • innerSL ℝ (gradDiff ζ c ρ V X X' z)) := by
      intro z
      have := ((hasFDerivAt_pairPhase hc hgrad lam ρ V X X' z).const_mul μ₀⁻¹).fderiv
      exact this
    have hslope : ∀ z, 1 ≤ fderiv ℝ θ z e := by
      intro z
      rw [hfθ z]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
        he, inner_smul_right]
      have hlow := inner_gradDiff_ge hζ hdef c ρ V X X' z
      have hkey : μ₀⁻¹ * (lam * ρ * (σ / ‖X - X'‖ * ⟪gradDiff ζ c ρ V X X' z, X - X'⟫)) =
          (σ * ⟪gradDiff ζ c ρ V X X' z, X - X'⟫) / (a₀ * ‖X - X'‖ ^ 2) := by
        rw [hμ₀, hx]; field_simp
      rw [hkey, le_div_iff₀ (by positivity), one_mul]
      exact hlow
    have hKθ : ∀ k z, 2 ≤ k → ‖iteratedFDeriv ℝ k θ z‖ ≤ K k := by
      intro k z hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hθeq : θ = μ₀⁻¹ • pairPhase Φ lam c ρ V X X' := rfl
      rw [hθeq, iteratedFDeriv_const_smul_apply (hφ.contDiffAt.of_le (by exact_mod_cast le_top)),
        norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 := norm_iteratedFDeriv_pairPhase_le hζ hAζ' hc hgrad hlam.le hρ.le V X X' j z
      have hρj : ρ ^ j ≤ 1 := pow_le_one₀ hρ.le hρ1
      have hApos : 0 ≤ A ^ (j + 1) * (j ! : ℝ) ^ 3 := by positivity
      calc μ₀⁻¹ * ‖iteratedFDeriv ℝ (j + 1) (pairPhase Φ lam c ρ V X X') z‖
          ≤ μ₀⁻¹ * (lam * ρ * (‖X - X'‖ * (A ^ (j + 1) * (j ! : ℝ) ^ 3) * ρ ^ j)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (A ^ (j + 1) * (j ! : ℝ) ^ 3) * ρ ^ j / a₀ := by
            rw [hμ₀, hx]; field_simp
        _ ≤ (A ^ (j + 1) * (j ! : ℝ) ^ 3) * 1 / a₀ := by gcongr
        _ = K (j + 1) := by simp [hK]
    have hamp := hasCompactSupport_pairAmp hsupp ψ' w₀
    have hNS := hCN θ e (pairAmp ψ ψ' w₀) hθc he1 hslope hKθ (contDiff_pairAmp hψ hψ' w₀) hamp
      (norm_iteratedFDeriv_pairAmp_le hψ hψ' hB hB' w₀) μ₀ hμ₀pos.ne'
    have hrw : (fun z => pairAmp ψ ψ' w₀ z *
        Complex.exp (Complex.I * ((pairPhase Φ lam c ρ V X X' z : ℝ) : ℂ))) =
        fun z => phaseExp μ₀ θ z * pairAmp ψ ψ' w₀ z := by
      ext z
      rw [mul_comm]
      congr 2
      simp only [hθ]
      congr 3
      field_simp
    rw [hrw]
    have hxinv : x⁻¹ ≤ 2 * (1 + x)⁻¹ := by
      have hxpos : 0 < x := by linarith
      rw [inv_le_comm₀ hxpos (by positivity), mul_inv, inv_inv]
      rw [show 2⁻¹ * (1 + x) = (1 + x) / 2 by ring, div_le_iff₀ (by norm_num)]
      linarith
    have hμinv : |μ₀|⁻¹ ^ M ≤ (a₀⁻¹) ^ M * 2 ^ M * ((1 + x)⁻¹) ^ M := by
      have h1 : |μ₀|⁻¹ ^ M = (a₀⁻¹) ^ M * (x⁻¹) ^ M := by
        rw [abs_of_pos hμ₀pos, hμ₀, mul_inv, mul_pow]
      have h2 : (x⁻¹) ^ M ≤ (2 * (1 + x)⁻¹) ^ M :=
        pow_le_pow_left₀ (inv_nonneg.mpr hx0) hxinv M
      calc |μ₀|⁻¹ ^ M = (a₀⁻¹) ^ M * (x⁻¹) ^ M := h1
        _ ≤ (a₀⁻¹) ^ M * (2 * (1 + x)⁻¹) ^ M := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (a₀⁻¹) ^ M * 2 ^ M * ((1 + x)⁻¹) ^ M := by rw [mul_pow]; ring
    calc ‖∫ z, phaseExp μ₀ θ z * pairAmp ψ ψ' w₀ z‖
        ≤ CN * volume.real (tsupport (pairAmp ψ ψ' w₀)) * |μ₀|⁻¹ ^ M := hNS
      _ ≤ CN * vol * ((a₀⁻¹) ^ M * 2 ^ M * ((1 + x)⁻¹) ^ M) := by
          gcongr
      _ = 2 ^ M * vol * (CN * (a₀⁻¹) ^ M) * ((1 + x)⁻¹) ^ M := by ring
      _ ≤ 2 ^ M * vol * max (CN * (a₀⁻¹) ^ M) (max (B 0 * B 0) 0) * ((1 + x)⁻¹) ^ M := by
          gcongr
          exact le_max_left _ _

end Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Pair
