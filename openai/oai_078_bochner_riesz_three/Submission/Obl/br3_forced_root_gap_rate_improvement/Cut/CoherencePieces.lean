-- Adapted from this LOT tree, obligation o139, session x0506, commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/CoherencePieces.lean
-- Earlier provenance is retained below. The accepted o110 model is unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Hypotheses

/-!
# Coherence for inputs cut into admissible pieces

The frozen coherence estimate `MovingCoherence` asks the input to lie in ONE
normal strip of width `s` (`d = 1`) or one `s`-ball (`d = 2`). Packet
superpositions occupy several such strips. Since the estimate needs only
`L²` inputs, we cut the input by sharp indicators into pieces satisfying the
support condition, apply the estimate to each piece, and recombine by
Cauchy--Schwarz over the pieces and orthogonality of the disjoint pieces:

  `Σ_O |T_O f|² ≤ #pieces · C (s/ρ)^d ‖f‖²`.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open MeasureTheory
open scoped BigOperators

/-- The normalized moving test of `MovingCoherence`. -/
noncomputable def movingTest (s ρ : ℝ) (Φ : ℝ → E2 → E2 → ℝ) (c : ℝ) (Y W : E2)
    (ψ : E2 → ℂ) (f : E2 → ℂ) : ℂ :=
  ((ρ⁻¹ : ℝ) : ℂ) * ∫ v, Complex.exp (Complex.I * ((s ^ (-2 : ℤ) * Φ c Y v : ℝ) : ℂ)) *
    ψ (ρ⁻¹ • (v - W)) * f v

/-- The kernel of a moving test is square integrable. -/
theorem movingKernel_memLp {s ρ : ℝ} {Φ : ℝ → E2 → E2 → ℝ} {c : ℝ} {Y W : E2}
    {ψ : E2 → ℂ} {R : ℝ} (hΦ : Continuous fun v => Φ c Y v) (hψ : Continuous ψ)
    (hsupp : ∀ v, ψ v ≠ 0 → ‖v‖ ≤ R) (hρ : 0 < ρ) :
    MemLp (fun v => Complex.exp (Complex.I * ((s ^ (-2 : ℤ) * Φ c Y v : ℝ) : ℂ)) *
      ψ (ρ⁻¹ • (v - W))) 2 volume := by
  apply Continuous.memLp_of_hasCompactSupport
  · fun_prop
  · apply HasCompactSupport.intro (isCompact_closedBall W (R * ρ))
    intro v hv
    have hfar : ¬ ‖ρ⁻¹ • (v - W)‖ ≤ R := by
      intro h
      apply hv
      rw [Metric.mem_closedBall, dist_eq_norm]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)] at h
      have := (inv_mul_le_iff₀ hρ).mp h
      linarith
    have : ψ (ρ⁻¹ • (v - W)) = 0 := by
      by_contra h
      exact hfar (hsupp _ h)
    simp [this]

/-- Moving tests are additive over finitely many square integrable inputs. -/
theorem movingTest_finset_sum {s ρ : ℝ} {Φ : ℝ → E2 → E2 → ℝ} {c : ℝ} {Y W : E2}
    {ψ : E2 → ℂ} {R : ℝ} (hΦ : Continuous fun v => Φ c Y v) (hψ : Continuous ψ)
    (hsupp : ∀ v, ψ v ≠ 0 → ‖v‖ ≤ R) (hρ : 0 < ρ) {ι : Type*} (K : Finset ι)
    (g : ι → E2 → ℂ) (hg : ∀ i ∈ K, MemLp (g i) 2 volume) :
    movingTest s ρ Φ c Y W ψ (fun v => ∑ i ∈ K, g i v) =
      ∑ i ∈ K, movingTest s ρ Φ c Y W ψ (g i) := by
  have hk := movingKernel_memLp (s := s) (W := W) hΦ hψ hsupp hρ
  unfold movingTest
  rw [← Finset.mul_sum]
  congr 1
  have hint : ∀ i ∈ K, Integrable (fun v => Complex.exp (Complex.I *
      ((s ^ (-2 : ℤ) * Φ c Y v : ℝ) : ℂ)) * ψ (ρ⁻¹ • (v - W)) * g i v) volume := by
    intro i hi
    exact hk.integrable_mul (hg i hi)
  rw [← integral_finsetSum K hint]
  congr 1
  funext v
  rw [Finset.mul_sum]

/-- `(Σ_{i∈K} ‖a i‖)² ≤ #K Σ ‖a i‖²` in the complex form used below. -/
theorem norm_sum_sq_le_card_mul {ι : Type*} (K : Finset ι) (a : ι → ℂ) :
    ‖∑ i ∈ K, a i‖ ^ 2 ≤ (K.card : ℝ) * ∑ i ∈ K, ‖a i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ K, a i‖ ≤ ∑ i ∈ K, ‖a i‖ := norm_sum_le K a
  have h2 : ‖∑ i ∈ K, a i‖ ^ 2 ≤ (∑ i ∈ K, ‖a i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact h2.trans sq_sum_le_card_mul_sum_sq

/-- **Coherence for inputs cut into admissible pieces.** The input is cut by a
measurable index map into pieces; every piece satisfies the support condition of
`MovingCoherence` with its own center, and every output is admissible for every
used center. The constant is that of `MovingCoherence`, times the number of
pieces. -/
theorem coherence_of_pieces (hH1 : MovingCoherence) (R a₀ a₁ : ℝ) (A M : ℕ → ℝ) (J : ℕ)
    (hR : 1 ≤ R) (ha₀ : 0 < a₀) (hJ : 0 < J) :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ : ℝ) (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ),
      PhaseClass a₀ a₁ A σ ζ Φ →
      ∀ (s ρ c₀ : ℝ) (U : E2 →ₗᵢ[ℝ] E2) (X : E2) (d : ℕ),
      0 < s → s ≤ ρ → ρ ≤ 1 → c₀ ∈ Set.Icc (0 : ℝ) 1 → d ≤ 2 →
      ∀ {ι : Type} [DecidableEq ι] (K : Finset ι) (idx : E2 → ι) (Vc : ι → E2)
        (f : E2 → ℂ), MemLp f 2 volume →
      (∀ k ∈ K, MeasurableSet {v | idx v = k}) →
      (∀ v, f v ≠ 0 → idx v ∈ K ∧ ‖v - Vc (idx v)‖ ≤ R * ρ ∧
        (d ≠ 0 → |(U (v - Vc (idx v))) 1| ≤ s) ∧ (d = 2 → ‖v - Vc (idx v)‖ ≤ s)) →
      ∀ (m : ℕ) (c : Fin m → ℝ) (W Y : Fin m → E2) (ψ : Fin m → E2 → ℂ)
        (χ : Fin m → Fin J),
      (∀ O, c O ∈ Set.Icc (0 : ℝ) 1 ∧ |c O - c₀| ≤ (s / ρ) ^ 2 ∧
        (∀ k ∈ K, ‖W O - Vc k‖ ≤ R * ρ) ∧ WindowClass R M (ψ O) ∧
        (d ≠ 0 → InRect U X (if d = 1 then s else s ^ 2 / ρ) (s ^ 2 / ρ)
          (Y O + (c₀ - c O) • W O))) →
      (∀ O O', O ≠ O' → χ O = χ O' → ρ ≤ ‖W O - W O'‖ ∨
        s ^ 2 / ρ ≤ ‖(Y O + (c₀ - c O) • W O) - (Y O' + (c₀ - c O') • W O')‖) →
      (∑ O, ‖movingTest s ρ Φ (c O) (Y O) (W O) (ψ O) f‖ ^ 2) ≤
        (K.card : ℝ) * (C * (s / ρ) ^ d * ∫ v, ‖f v‖ ^ 2) := by
  classical
  obtain ⟨C, hC, hH⟩ := hH1 R a₀ a₁ A M J hR ha₀ hJ
  refine ⟨C, hC, ?_⟩
  intro σ ζ Φ hΦ s ρ c₀ U X d hs hsρ hρ1 hc₀ hd ι _ K idx Vc f hf hmeas hsuppf m c W Y ψ χ
    hout hsep
  have hρ : 0 < ρ := hs.trans_le hsρ
  -- the pieces
  let g : ι → E2 → ℂ := fun k => Set.indicator {v | idx v = k} f
  have hg : ∀ k ∈ K, MemLp (g k) 2 volume := fun k hk => hf.indicator (hmeas k hk)
  have hfsum : f = fun v => ∑ k ∈ K, g k v := by
    funext v
    by_cases hv : f v = 0
    · simp [g, Set.indicator, hv]
    · have hk := (hsuppf v hv).1
      simp only [g, Set.indicator, Set.mem_ofPred_eq]
      rw [Finset.sum_eq_single (idx v)]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · intro h
        exact absurd hk h
  -- continuity facts for the kernels
  have hΦc : ∀ O, Continuous fun v => Φ (c O) (Y O) v := by
    intro O
    have hcont := hΦ.2.1.continuous
    exact hcont.comp (by fun_prop : Continuous fun v : E2 => (c O, (Y O, v)))
  have hψc : ∀ O, Continuous (ψ O) := fun O => (hout O).2.2.2.1.1.continuous
  have hψs : ∀ O, ∀ v, ψ O v ≠ 0 → ‖v‖ ≤ R := fun O => (hout O).2.2.2.1.2.1
  -- additivity and Cauchy--Schwarz over the pieces
  have hpoint : ∀ O, ‖movingTest s ρ Φ (c O) (Y O) (W O) (ψ O) f‖ ^ 2 ≤
      (K.card : ℝ) * ∑ k ∈ K, ‖movingTest s ρ Φ (c O) (Y O) (W O) (ψ O) (g k)‖ ^ 2 := by
    intro O
    have hadd := movingTest_finset_sum (s := s) (Y := Y O) (W := W O) (hΦc O) (hψc O)
      (hψs O) hρ K g hg
    rw [← hfsum] at hadd
    rw [hadd]
    exact norm_sum_sq_le_card_mul K _
  -- the estimate on each piece
  have hpiece : ∀ k ∈ K, (∑ O, ‖movingTest s ρ Φ (c O) (Y O) (W O) (ψ O) (g k)‖ ^ 2) ≤
      C * (s / ρ) ^ d * ∫ v, ‖g k v‖ ^ 2 := by
    intro k hk
    have := hH σ ζ Φ hΦ s ρ c₀ U (Vc k) X (g k) d hs hsρ hρ1 hc₀ hd (hg k hk) ?_ m c W Y ψ χ
      ?_ hsep
    · simpa only [movingTest,
        Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.test] using this
    · intro v hv
      have hv' : idx v = k ∧ f v ≠ 0 := by
        by_contra hcon
        apply hv
        simp only [g, Set.indicator, Set.mem_ofPred_eq]
        split_ifs with h
        · by_contra hfv
          exact hcon ⟨h, hfv⟩
        · rfl
      obtain ⟨-, h1, h2, h3⟩ := hsuppf v hv'.2
      rw [hv'.1] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
    · intro O
      obtain ⟨h1, h2, h3, h4, h5⟩ := hout O
      exact ⟨h1, h2, h3 k hk, h4, h5⟩
  -- orthogonality of the disjoint pieces
  have hnorm : (fun v => ‖f v‖ ^ 2) = fun v => ∑ k ∈ K, ‖g k v‖ ^ 2 := by
    funext v
    by_cases hv : f v = 0
    · simp [g, Set.indicator, hv]
    · have hk := (hsuppf v hv).1
      simp only [g, Set.indicator, Set.mem_ofPred_eq]
      rw [Finset.sum_eq_single (idx v)]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · intro h
        exact absurd hk h
  have hint : ∀ k ∈ K, Integrable (fun v => ‖g k v‖ ^ 2) volume := by
    intro k hk
    have := (hg k hk).integrable_norm_rpow (by norm_num) (by norm_num)
    simpa using this
  have hL2 : (∫ v, ‖f v‖ ^ 2) = ∑ k ∈ K, ∫ v, ‖g k v‖ ^ 2 := by
    rw [hnorm, integral_finsetSum K hint]
  calc (∑ O, ‖movingTest s ρ Φ (c O) (Y O) (W O) (ψ O) f‖ ^ 2)
      ≤ ∑ O, (K.card : ℝ) * ∑ k ∈ K, ‖movingTest s ρ Φ (c O) (Y O) (W O) (ψ O) (g k)‖ ^ 2 :=
        Finset.sum_le_sum fun O _ => hpoint O
    _ = (K.card : ℝ) * ∑ k ∈ K, ∑ O, ‖movingTest s ρ Φ (c O) (Y O) (W O) (ψ O) (g k)‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (K.card : ℝ) * ∑ k ∈ K, C * (s / ρ) ^ d * ∫ v, ‖g k v‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact Finset.sum_le_sum hpiece
    _ = (K.card : ℝ) * (C * (s / ρ) ^ d * ∫ v, ‖f v‖ ^ 2) := by
        rw [hL2, Finset.mul_sum K (fun k => ∫ v, ‖g k v‖ ^ 2) (C * (s / ρ) ^ d)]

end Submission.Obl.br3_forced_root_gap_rate_improvement
