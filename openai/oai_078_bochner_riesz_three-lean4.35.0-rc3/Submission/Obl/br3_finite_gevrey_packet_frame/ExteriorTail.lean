import Mathlib
import Submission.Obl.br3_finite_gevrey_packet_frame.Interface
import Submission.Obl.br3_reference_modulation_exterior_square_tail.TailPacking
import Submission.Obl.br3_reference_phase_root_fourier_frame.ZetaInverse
import Submission.Obl.br3_reference_phase_root_fourier_frame.Windows

/-!
# Uniform exterior square tail from the mixed entry estimate

The premise `MixedDecay`, taken at reference position `0` with the matched modulation
`ξ = freq ζ V X = ζ(V, X - V/2) - ζ(V, -V/2)`, bounds the test pairing of a reference-phase
Fourier modulation by `C (s/ρ) (1 + s⁻¹|q|)^(-K)` with `q = ζ(V, Y - cV) - ζ(V, X - V/2)`.
Strong monotonicity of `ζ V` gives `|q| ≥ a₀ (1 + |X|)/4` once `|X|` exceeds the fixed radius
`2R + S + 1`, and the colored phase-space packing of o068 (`colored_decay_sum`) sums the squares
over any finite colored separated family: the total is at most `(E λ^(-P))²`, with `E` fixed
before the frequency, the phase, the test and the family.
-/

open scoped ContDiff RealInnerProductSpace

namespace Submission.Obl.br3_finite_gevrey_packet_frame

/-- The modulation gradient mismatch of an exterior reference mode is bounded below by the root
distance. -/
theorem exterior_mismatch_ge {a₀ a₁ A σ R S c : ℝ} {ζ : E2 → E2 → E2}
    {Φ : ℝ → E2 → E2 → ℝ} (hσ : σ = 1 ∨ σ = -1) (hP : PhaseClass a₀ a₁ A σ ζ Φ)
    (ha₀ : 0 < a₀) (hc : c ∈ Set.Icc (0 : ℝ) 1) {V X Y : E2} (hY : ‖Y‖ ≤ R) (hV : ‖V‖ ≤ S)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hX : 2 * R + S + 1 < ‖X‖) :
    a₀ * (1 + ‖X‖) / 4 ≤
      ‖ζ V (Y - c • V) - ζ V ((0 : E2) - (1 / 2 : ℝ) • V) -
        Submission.Obl.br3_reference_phase_root_fourier_frame.Windows.freq ζ V X‖ := by
  obtain ⟨_, hζ, _, hell, _, _⟩ := hP
  have hdef : ∀ v p u : E2, a₀ * ‖u‖ ^ 2 ≤ σ * ⟪fderiv ℝ (ζ v) p u, u⟫ :=
    fun v p u => (hell v p u).1
  have heq : ζ V (Y - c • V) - ζ V ((0 : E2) - (1 / 2 : ℝ) • V) -
      Submission.Obl.br3_reference_phase_root_fourier_frame.Windows.freq ζ V X =
      ζ V (Y - c • V) - ζ V (X - (1 / 2 : ℝ) • V) := by
    simp only [Submission.Obl.br3_reference_phase_root_fourier_frame.Windows.freq, zero_sub,
      neg_smul]
    abel
  rw [heq]
  have h1 := Submission.Obl.br3_reference_phase_root_fourier_frame.ZetaInverse.norm_sub_ge
    hζ hσ hdef V (Y - c • V) (X - (1 / 2 : ℝ) • V)
  have hcV : ‖(c - 1 / 2) • V‖ ≤ S / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hc' : |c - 1 / 2| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith [hc.1, hc.2]
    calc |c - 1 / 2| * ‖V‖ ≤ 1 / 2 * S := mul_le_mul hc' hV (norm_nonneg _) (by norm_num)
      _ = S / 2 := by ring
  have hXeq : X = Y - ((Y - c • V) - (X - (1 / 2 : ℝ) • V)) - (c - 1 / 2) • V := by
    simp only [sub_smul]; abel
  have hn : ‖X‖ ≤ ‖Y‖ + ‖(Y - c • V) - (X - (1 / 2 : ℝ) • V)‖ + ‖(c - 1 / 2) • V‖ := by
    calc ‖X‖ = ‖Y - ((Y - c • V) - (X - (1 / 2 : ℝ) • V)) - (c - 1 / 2) • V‖ := by
          rw [← hXeq]
      _ ≤ ‖Y - ((Y - c • V) - (X - (1 / 2 : ℝ) • V))‖ + ‖(c - 1 / 2) • V‖ := norm_sub_le _ _
      _ ≤ ‖Y‖ + ‖(Y - c • V) - (X - (1 / 2 : ℝ) • V)‖ + ‖(c - 1 / 2) • V‖ := by
          gcongr; exact norm_sub_le _ _
  have h3 : (1 + ‖X‖) / 4 ≤ ‖(Y - c • V) - (X - (1 / 2 : ℝ) • V)‖ := by linarith
  calc a₀ * (1 + ‖X‖) / 4 = a₀ * ((1 + ‖X‖) / 4) := by ring
    _ ≤ a₀ * ‖(Y - c • V) - (X - (1 / 2 : ℝ) • V)‖ := mul_le_mul_of_nonneg_left h3 ha₀.le
    _ ≤ _ := h1

/-- The entry bound of `MixedDecay` once the mismatch is bounded below by the root distance. -/
theorem entry_bound_le {C s ρ a₀ x q : ℝ} (K : ℕ) (hC : 0 ≤ C) (hs : 0 < s) (hsρ : s ≤ ρ)
    (ha₀ : 0 < a₀) (hx : 0 ≤ x) (hq : a₀ * (1 + x) / 4 ≤ q) :
    C * (s / ρ) * ((1 + s⁻¹ * q)⁻¹) ^ K ≤ C * (4 * s / a₀) ^ K / (1 + x) ^ K := by
  have hρ : 0 < ρ := lt_of_lt_of_le hs hsρ
  have hsρ1 : s / ρ ≤ 1 := (div_le_one hρ).mpr hsρ
  have hpos : 0 < a₀ * (1 + x) / 4 := by positivity
  have hq0 : 0 < q := lt_of_lt_of_le hpos hq
  have hinv : (1 + s⁻¹ * q)⁻¹ ≤ 4 * s / a₀ / (1 + x) := by
    have h1 : s⁻¹ * (a₀ * (1 + x) / 4) ≤ 1 + s⁻¹ * q := by
      have := mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hs.le)
      linarith
    have h2 : 0 < s⁻¹ * (a₀ * (1 + x) / 4) := by positivity
    calc (1 + s⁻¹ * q)⁻¹ ≤ (s⁻¹ * (a₀ * (1 + x) / 4))⁻¹ := inv_anti₀ h2 h1
      _ = 4 * s / a₀ / (1 + x) := by field_simp
  have hinv0 : 0 ≤ (1 + s⁻¹ * q)⁻¹ := by positivity
  calc C * (s / ρ) * ((1 + s⁻¹ * q)⁻¹) ^ K ≤ C * 1 * (4 * s / a₀ / (1 + x)) ^ K := by
        gcongr
    _ = C * (4 * s / a₀) ^ K / (1 + x) ^ K := by rw [div_pow]; ring

/-- **Uniform exterior square tail.** For every finite colored `s`-separated family of
reference-phase modulations with bounded velocities and positions beyond the fixed radius `D₀`,
the squared test pairings sum to at most `(E λ^(-P))²`, uniformly in the admissible tests. -/
theorem exterior_square_tail (hMD : MixedDecay) :
    ∀ (a₀ A R S r₀ P : ℝ) (M B : ℕ → ℝ) (J : ℕ), 0 < a₀ → 1 ≤ A → 1 ≤ R → 0 ≤ S →
    ∃ D₀ E : ℝ, 0 ≤ D₀ ∧ 0 ≤ E ∧ ∀ lam : ℝ, 2 ≤ lam → ∀ (a₁ σ : ℝ) (ζ : E2 → E2 → E2)
    (Φ : ℝ → E2 → E2 → ℝ), (σ = 1 ∨ σ = -1) → PhaseClass a₀ a₁ A σ ζ Φ →
    ∀ s : ℝ, s = lam ^ (-(1 : ℝ) / 2) → ∀ c ρ : ℝ, c ∈ Set.Icc (0 : ℝ) 1 → s ≤ ρ → ρ ≤ 1 →
    ∀ (W Y : E2) (ψ w : E2 → ℂ), ‖W‖ ≤ R → ‖Y‖ ≤ R → Win R M ψ → Win r₀ B w →
    ∀ {ι : Type*} (F : Finset ι) (V X : ι → E2) (col : ι → Fin J),
    (∀ i ∈ F, ∀ j ∈ F, i ≠ j → col i = col j → s ≤ ‖V i - V j‖ ∨ s ≤ ‖X i - X j‖) →
    (∀ i ∈ F, ‖V i‖ ≤ S ∧ D₀ < ‖X i‖) →
    ∑ i ∈ F, ‖test Φ lam c ρ W Y ψ (modAtom Φ lam s (V i) 0
        (Submission.Obl.br3_reference_phase_root_fourier_frame.Windows.freq ζ (V i) (X i)) w)‖ ^ 2
      ≤ (E * lam ^ (-P)) ^ 2 := by
  intro a₀ A R S r₀ P M B J ha₀ hA hR hS
  set k₀ : ℕ := ⌈2 * P⌉₊ with hk₀
  set K : ℕ := k₀ + 2 with hK
  obtain ⟨C, hC0, hC⟩ := hMD a₀ A R 0 r₀ M B K ha₀ hA hR
  set L : ℝ := 800 * (J : ℝ) * (8 * S + 2) ^ 2 with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨2 * R + S + 1, C * (4 / a₀) ^ K * Real.sqrt L, by linarith, by positivity, ?_⟩
  intro lam hlam a₁ σ ζ Φ hσ hP s hs c ρ hc hsρ hρ1 W Y ψ w hW hY hψ hw ι F V X col hsep hVX
  obtain ⟨hs0, hs1⟩ :=
    Submission.Obl.br3_reference_modulation_exterior_square_tail.window_scale_bounds hlam hs
  have hssq : s ^ 2 = lam⁻¹ :=
    Submission.Obl.br3_reference_modulation_exterior_square_tail.window_scale_sq hlam hs
  -- the single-entry bound
  have hentry : ∀ i ∈ F, ‖test Φ lam c ρ W Y ψ (modAtom Φ lam s (V i) 0
      (Submission.Obl.br3_reference_phase_root_fourier_frame.Windows.freq ζ (V i) (X i)) w)‖ ≤
      C * (4 * s / a₀) ^ K / (1 + ‖X i‖) ^ K := by
    intro i hi
    have h := hC lam hlam a₁ σ ζ Φ hσ hP s hs c ρ hc hsρ hρ1 W Y (V i) 0
      (Submission.Obl.br3_reference_phase_root_fourier_frame.Windows.freq ζ (V i) (X i)) ψ w
      hW hY (by simp) hψ hw
    refine h.trans (entry_bound_le K hC0 hs0 hsρ ha₀ (norm_nonneg _) ?_)
    exact exterior_mismatch_ge hσ hP ha₀ hc hY (hVX i hi).1 (by linarith) hS (hVX i hi).2
  -- the colored packing sum
  have hpack := Submission.Obl.br3_reference_modulation_exterior_square_tail.colored_decay_sum
    F V X hs0 hs1 hS col hsep (fun i hi => (hVX i hi).1) (2 * k₀ + 1)
  have hexp : 2 * k₀ + 1 + 3 = 2 * K := by omega
  rw [hexp] at hpack
  have hsum : ∑ i ∈ F, ‖test Φ lam c ρ W Y ψ (modAtom Φ lam s (V i) 0
      (Submission.Obl.br3_reference_phase_root_fourier_frame.Windows.freq ζ (V i) (X i)) w)‖ ^ 2
      ≤ (C * (4 * s / a₀) ^ K) ^ 2 * (L * s⁻¹ ^ 4) := by
    calc _ ≤ ∑ i ∈ F, (C * (4 * s / a₀) ^ K / (1 + ‖X i‖) ^ K) ^ 2 :=
          Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hentry i hi) 2
      _ = (C * (4 * s / a₀) ^ K) ^ 2 * ∑ i ∈ F, 1 / (1 + ‖X i‖) ^ (2 * K) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [div_pow, ← pow_mul, mul_comm K 2]
          ring
      _ ≤ (C * (4 * s / a₀) ^ K) ^ 2 * (L * s⁻¹ ^ 4) :=
          mul_le_mul_of_nonneg_left hpack (by positivity)
  have hs4 : (4 * s / a₀) ^ K = (4 / a₀) ^ K * s ^ K := by rw [mul_div_right_comm, mul_pow]
  have hsK : (s ^ K) ^ 2 * s⁻¹ ^ 4 = (lam⁻¹) ^ k₀ := by
    rw [← pow_mul, hK, ← hssq, ← pow_mul]
    field_simp
    ring
  have hlam1 : 1 ≤ lam := by linarith
  have hk : (lam⁻¹) ^ k₀ ≤ lam ^ (-(2 * P)) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le hlam1
    have := Nat.le_ceil (2 * P)
    linarith
  have hE : (C * (4 / a₀) ^ K * Real.sqrt L * lam ^ (-P)) ^ 2 =
      (C * (4 / a₀) ^ K) ^ 2 * L * lam ^ (-(2 * P)) := by
    have h2 : (lam ^ (-P)) ^ 2 = lam ^ (-(2 * P)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      ring_nf
    rw [mul_pow, mul_pow, Real.sq_sqrt hL0, h2]
  calc _ ≤ (C * (4 * s / a₀) ^ K) ^ 2 * (L * s⁻¹ ^ 4) := hsum
    _ = (C * (4 / a₀) ^ K) ^ 2 * L * (lam⁻¹) ^ k₀ := by
        rw [hs4, mul_pow, mul_pow, ← hsK]
        ring
    _ ≤ (C * (4 / a₀) ^ K) ^ 2 * L * lam ^ (-(2 * P)) := by gcongr
    _ = _ := hE.symm

end Submission.Obl.br3_finite_gevrey_packet_frame
