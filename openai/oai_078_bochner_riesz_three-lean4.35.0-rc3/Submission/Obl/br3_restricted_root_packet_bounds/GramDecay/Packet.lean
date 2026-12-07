import Mathlib
import Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Pair

/-!
Adapted from session x0099, root branch x0099, commit 5fb5ede,
Submission/Lib/BR3GramDecay/Packet.lean. Developed in this LOT tree.

# Packets and their Gram matrix

The normalized synthesis packet at time anchor `c`, velocity center `V`, position `X`, velocity
scale `ρ` and amplitude `ψ` is
`packet (v) = ρ⁻¹ conj (ψ (ρ⁻¹ (v - V))) exp (-i λ Φ (c, X, v))`,
so that `∫ conj (packet) f = ρ⁻¹ ∫ exp (i λ Φ (c, X, v)) ψ (ρ⁻¹ (v - V)) f (v) dv` is the packet
pairing of the paper (9.3). For the frozen phase class its Gram matrix satisfies (9.6):
`|⟨packet, packet'⟩| ≤ C_M (1 + λ ρ |X - X'|)^{-M}`, and it vanishes when the velocity
supports are disjoint. `L2` versions are given for use with the abstract Bessel estimates.
-/

open MeasureTheory Set Metric
open scoped ContDiff Nat RealInnerProductSpace ComplexConjugate

namespace Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Packet

open GramPhase Pair

/-- The normalized synthesis packet. -/
noncomputable def packet (Φ : ℝ → E2 → E2 → ℝ) (lam c ρ : ℝ) (V X : E2) (ψ : E2 → ℂ)
    (v : E2) : ℂ :=
  (ρ⁻¹ : ℂ) * (conj (ψ (ρ⁻¹ • (v - V))) *
    Complex.exp (-(Complex.I * ((lam * Φ c X v : ℝ) : ℂ))))

theorem conj_packet (Φ : ℝ → E2 → E2 → ℝ) (lam c ρ : ℝ) (V X : E2) (ψ : E2 → ℂ) (v : E2) :
    conj (packet Φ lam c ρ V X ψ v) =
      (ρ⁻¹ : ℂ) * (Complex.exp (Complex.I * ((lam * Φ c X v : ℝ) : ℂ)) * ψ (ρ⁻¹ • (v - V))) := by
  simp only [packet, map_mul, Complex.conj_conj, ← Complex.exp_conj, map_neg, Complex.conj_I,
    Complex.conj_ofReal, map_inv₀]
  ring_nf

/-- The packet pairing is the paper's packet amplitude. -/
theorem integral_conj_packet_mul (Φ : ℝ → E2 → E2 → ℝ) (lam c ρ : ℝ) (V X : E2) (ψ : E2 → ℂ)
    (f : E2 → ℂ) :
    ∫ v, conj (packet Φ lam c ρ V X ψ v) * f v =
      (ρ⁻¹ : ℂ) * ∫ v, Complex.exp (Complex.I * ((lam * Φ c X v : ℝ) : ℂ)) *
        ψ (ρ⁻¹ • (v - V)) * f v := by
  rw [← integral_const_mul]
  congr 1
  ext v
  rw [conj_packet]
  ring

/-- Affine change of variables in the plane. -/
theorem integral_comp_affine (F : E2 → ℂ) (V : E2) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ z, F (V + ρ • z) = ((ρ ^ 2)⁻¹ : ℝ) • ∫ v, F v := by
  have h := Measure.integral_comp_smul (volume : Measure E2) (fun w => F (V + w)) ρ
  rw [finrank_euclideanSpace_fin, integral_add_left_eq_self (fun v => F v) V] at h
  rw [h, abs_of_pos (by positivity)]

theorem continuous_phase {ζ : E2 → E2 → E2} {Φ : ℝ → E2 → E2 → ℝ} {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1)
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (X : E2) : Continuous (Φ c X) :=
  continuous_iff_continuousAt.mpr fun v =>
    (hasGradientAt_iff_hasFDerivAt.mp (hgrad c hc X v)).continuousAt

theorem continuous_packet {ζ : E2 → E2 → E2} {Φ : ℝ → E2 → E2 → ℝ} {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1)
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam ρ : ℝ) (V X : E2) {ψ : E2 → ℂ} (hψ : Continuous ψ) :
    Continuous (packet Φ lam c ρ V X ψ) := by
  have h1 : Continuous fun v => conj (ψ (ρ⁻¹ • (v - V))) :=
    Complex.continuous_conj.comp (hψ.comp ((continuous_id.sub continuous_const).const_smul ρ⁻¹))
  have h2 : Continuous fun v => Complex.exp (-(Complex.I * ((lam * Φ c X v : ℝ) : ℂ))) :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_phase hc hgrad X)))).neg).cexp
  exact continuous_const.mul (h1.mul h2)

theorem packet_eq_zero {Φ : ℝ → E2 → E2 → ℝ} {lam c ρ : ℝ} (hρ : 0 < ρ) {V X : E2}
    {ψ : E2 → ℂ} {R₀ : ℝ} (hsupp : ∀ z, ψ z ≠ 0 → ‖z‖ ≤ R₀) {v : E2}
    (hv : R₀ * ρ < ‖v - V‖) : packet Φ lam c ρ V X ψ v = 0 := by
  have : ψ (ρ⁻¹ • (v - V)) = 0 := by
    by_contra h
    have h1 := hsupp _ h
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)] at h1
    have : ‖v - V‖ ≤ R₀ * ρ := by
      rw [inv_mul_le_iff₀ hρ] at h1; linarith
    linarith
  simp [packet, this]

theorem hasCompactSupport_packet {Φ : ℝ → E2 → E2 → ℝ} {lam c ρ : ℝ} (hρ : 0 < ρ) (V X : E2)
    {ψ : E2 → ℂ} {R₀ : ℝ} (hsupp : ∀ z, ψ z ≠ 0 → ‖z‖ ≤ R₀) :
    HasCompactSupport (packet Φ lam c ρ V X ψ) := by
  refine HasCompactSupport.intro (isCompact_closedBall V (R₀ * ρ)) fun v hv => ?_
  rw [mem_closedBall, dist_eq_norm, not_le] at hv
  exact packet_eq_zero hρ hsupp hv

theorem memLp_packet {ζ : E2 → E2 → E2} {Φ : ℝ → E2 → E2 → ℝ} {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1)
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (V X : E2) {ψ : E2 → ℂ} (hψ : Continuous ψ) {R₀ : ℝ}
    (hsupp : ∀ z, ψ z ≠ 0 → ‖z‖ ≤ R₀) (p : ENNReal) :
    MemLp (packet Φ lam c ρ V X ψ) p volume :=
  (continuous_packet hc hgrad lam ρ V X hψ).memLp_of_hasCompactSupport
    (hasCompactSupport_packet hρ V X hsupp)

/-- The Gram entry in the rescaled variable. -/
theorem integral_conj_packet_mul_packet (Φ : ℝ → E2 → E2 → ℝ) (lam c : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (V X V' X' : E2) (ψ ψ' : E2 → ℂ) :
    ∫ v, conj (packet Φ lam c ρ V X ψ v) * packet Φ lam c ρ V' X' ψ' v =
      ∫ z, pairAmp ψ ψ' (ρ⁻¹ • (V - V')) z *
        Complex.exp (Complex.I * ((pairPhase Φ lam c ρ V X X' z : ℝ) : ℂ)) := by
  set G : E2 → ℂ := fun v => conj (packet Φ lam c ρ V X ψ v) * packet Φ lam c ρ V' X' ψ' v
  have hG : ∀ z, G (V + ρ • z) = ((ρ ^ 2)⁻¹ : ℂ) * (pairAmp ψ ψ' (ρ⁻¹ • (V - V')) z *
      Complex.exp (Complex.I * ((pairPhase Φ lam c ρ V X X' z : ℝ) : ℂ))) := by
    intro z
    have h1 : ρ⁻¹ • (V + ρ • z - V) = z := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
    have h2 : ρ⁻¹ • (V + ρ • z - V') = z + ρ⁻¹ • (V - V') := by
      rw [show V + ρ • z - V' = ρ • z + (V - V') by abel, smul_add, smul_smul,
        inv_mul_cancel₀ hρ.ne', one_smul]
    have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have hexp : Complex.exp (Complex.I * ((lam * Φ c X (V + ρ • z) : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((lam * Φ c X' (V + ρ • z) : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((lam * (Φ c X (V + ρ • z) - Φ c X' (V + ρ • z)) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    show conj (packet Φ lam c ρ V X ψ (V + ρ • z)) * packet Φ lam c ρ V' X' ψ' (V + ρ • z) = _
    rw [conj_packet]
    unfold packet pairAmp pairPhase
    rw [h1, h2, ← hexp]
    push_cast
    field_simp
  have hcv := integral_comp_affine G V hρ
  simp_rw [hG] at hcv
  rw [integral_const_mul] at hcv
  have hρ2 : ((ρ ^ 2)⁻¹ : ℝ) ≠ 0 := by positivity
  have hρ2C : ((ρ ^ 2)⁻¹ : ℂ) ≠ 0 := by exact_mod_cast hρ2
  rw [Complex.real_smul] at hcv
  push_cast at hcv
  exact (mul_left_cancel₀ hρ2C hcv).symm

/-- Disjoint velocity supports give a vanishing Gram entry. -/
theorem integral_conj_packet_mul_packet_eq_zero (Φ : ℝ → E2 → E2 → ℝ) (lam c : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (V X V' X' : E2) {ψ ψ' : E2 → ℂ} {R₀ : ℝ} (hsupp : ∀ z, ψ z ≠ 0 → ‖z‖ ≤ R₀)
    (hsupp' : ∀ z, ψ' z ≠ 0 → ‖z‖ ≤ R₀) (hfar : 2 * R₀ * ρ < ‖V - V'‖) :
    ∫ v, conj (packet Φ lam c ρ V X ψ v) * packet Φ lam c ρ V' X' ψ' v = 0 := by
  have : ∀ v, conj (packet Φ lam c ρ V X ψ v) * packet Φ lam c ρ V' X' ψ' v = 0 := by
    intro v
    by_cases h1 : R₀ * ρ < ‖v - V‖
    · simp [packet_eq_zero hρ hsupp h1]
    · have h2 : R₀ * ρ < ‖v - V'‖ := by
        by_contra h2
        have := norm_sub_le_norm_sub_add_norm_sub V v V'
        rw [norm_sub_rev V v] at this
        linarith [not_lt.mp h1, not_lt.mp h2]
      simp [packet_eq_zero hρ hsupp' h2]
  simp [this]

/-- **Gram decay of packets (paper (9.6)).** -/
theorem norm_packet_gram_le (a₀ A R₀ : ℝ) (B : ℕ → ℝ) (M : ℕ) (ha₀ : 0 < a₀) (hA1 : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) →
      ∀ (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ),
      ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2) →
      (∀ v p u : E2, a₀ * ‖u‖ ^ 2 ≤ σ * ⟪fderiv ℝ (ζ v) p u, u⟫) →
      (∀ (j : ℕ) (q : E2 × E2), ‖iteratedFDeriv ℝ j
        (fun r : E2 × E2 => fderiv ℝ (ζ r.1) r.2) q‖ ≤ A ^ (j + 1) * (j ! : ℝ) ^ 3) →
      (∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v) →
      ∀ c ∈ Icc (0 : ℝ) 1, ∀ (ψ ψ' : E2 → ℂ), ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ ψ' →
      (∀ z, ψ z ≠ 0 → ‖z‖ ≤ R₀) → (∀ z, ψ' z ≠ 0 → ‖z‖ ≤ R₀) →
      (∀ k z, ‖iteratedFDeriv ℝ k ψ z‖ ≤ B k) → (∀ k z, ‖iteratedFDeriv ℝ k ψ' z‖ ≤ B k) →
      ∀ (lam ρ : ℝ) (V X V' X' : E2), 0 < lam → 0 < ρ → ρ ≤ 1 →
        ‖∫ v, conj (packet Φ lam c ρ V X ψ v) * packet Φ lam c ρ V' X' ψ' v‖ ≤
          if ‖V - V'‖ ≤ 2 * R₀ * ρ then C * ((1 + lam * ρ * ‖X - X'‖)⁻¹) ^ M else 0 := by
  obtain ⟨C, hC0, hC⟩ := norm_packet_pair_integral_le a₀ A R₀ B M ha₀ hA1
  refine ⟨C, hC0, fun σ hσ ζ Φ hζ hdef hAζ hgrad c hc ψ ψ' hψ hψ' hsupp hsupp' hB hB'
    lam ρ V X V' X' hlam hρ hρ1 => ?_⟩
  split_ifs with hnear
  · rw [integral_conj_packet_mul_packet Φ lam c hρ V X V' X' ψ ψ']
    exact hC σ hσ ζ Φ hζ hdef hAζ hgrad c hc ψ ψ' hψ hψ' hsupp hB hB' lam ρ V X X'
      (ρ⁻¹ • (V - V')) hlam hρ hρ1
  · rw [integral_conj_packet_mul_packet_eq_zero Φ lam c hρ V X V' X' hsupp hsupp'
      (not_le.mp hnear), norm_zero]

/-! ### `L²` packets -/

variable {ζ : E2 → E2 → E2} {Φ : ℝ → E2 → E2 → ℝ}

/-- The packet as an element of `L²`. -/
noncomputable def packetLp {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (V X : E2) {ψ : E2 → ℂ} (hψ : Continuous ψ) {R₀ : ℝ}
    (hsupp : ∀ z, ψ z ≠ 0 → ‖z‖ ≤ R₀) : Lp ℂ 2 (volume : Measure E2) :=
  (memLp_packet hc hgrad lam hρ V X hψ hsupp 2).toLp _

/-- Pairing of an `L²` packet with an `L²` function. -/
theorem inner_packetLp_toLp {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (V X : E2) {ψ : E2 → ℂ} (hψ : Continuous ψ) {R₀ : ℝ}
    (hsupp : ∀ z, ψ z ≠ 0 → ‖z‖ ≤ R₀) {f : E2 → ℂ} (hf : MemLp f 2 volume) :
    inner ℂ (packetLp hc hgrad lam hρ V X hψ hsupp) (hf.toLp f) =
      ∫ v, conj (packet Φ lam c ρ V X ψ v) * f v := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_packet hc hgrad lam hρ V X hψ hsupp 2).coeFn_toLp, hf.coeFn_toLp]
    with v h1 h2
  rw [packetLp, h1, h2, RCLike.inner_apply, mul_comm]

/-- Gram entries of `L²` packets. -/
theorem inner_packetLp_packetLp {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v : E2, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    (lam : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (V X V' X' : E2) {ψ ψ' : E2 → ℂ} (hψ : Continuous ψ)
    (hψ' : Continuous ψ') {R₀ : ℝ} (hsupp : ∀ z, ψ z ≠ 0 → ‖z‖ ≤ R₀)
    (hsupp' : ∀ z, ψ' z ≠ 0 → ‖z‖ ≤ R₀) :
    inner ℂ (packetLp hc hgrad lam hρ V X hψ hsupp) (packetLp hc hgrad lam hρ V' X' hψ' hsupp') =
      ∫ v, conj (packet Φ lam c ρ V X ψ v) * packet Φ lam c ρ V' X' ψ' v :=
  inner_packetLp_toLp hc hgrad lam hρ V X hψ hsupp (memLp_packet hc hgrad lam hρ V' X' hψ' hsupp' 2)

end Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Packet
