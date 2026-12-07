import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.CurrentBridge

/-!
# The tail floor of the selected class from the physical floor

On a sample whose original site has the physical floor `ε^P Σ|c|² ≤ m_O`, the selected
(winning) class pairing is at least `ε^(P/2) √(Σ|c|²) / (4q)` (winner comparison
`m_O ≤ 16 q² m_win`), while the local coefficient energy is at most `C K Σ|c|²` (family
energy bounds). Hence the transport tail floor of `current_iso_repayment` holds under the
scalar guard `8 q H √(C K) T₀^-(k+1) ≤ ε^(P/2)`.
-/

open scoped BigOperators

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cell

open Submission.Obl.br3_critical_packet_forced_root_reduction.Cut

variable {S : PacketSystem} {B B' : ClassBounds}
  {r floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r 0 floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r 0, Fin (F.localSystem j).n → Fin q}

/-- **Tail floor of the selected class.** -/
theorem retained_tail_floor (hS : S.InClass B) (W : F.CurrentWinnerData x R prep) (hC : 0 ≤ C)
    (hK : 0 ≤ Kenergy) (hq : 0 < q) {ω : Ω} (hω : 0 < x.probability ω) {P Htail T : ℝ} (hH : 0 ≤ Htail)
    (hT : 0 ≤ T) (hphys : S.ε ^ P * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass (x.site ω))
    (hguard : 8 * (q : ℝ) * Htail * Real.sqrt (C * Kenergy) * T ≤ S.ε ^ (P / 2)) :
    2 * (Htail * T *
        Real.sqrt (∑ i, ‖(F.localSystem (F.jointWinnerTag x W.win ω).1).co i‖ ^ 2)) ≤
      ‖(F.localSystem (F.jointWinnerTag x W.win ω).1).pairing
        (geometricSite S r 0 (F.jointWinnerTag x W.win ω).1 (x.site ω))
        ((F.localSystem (F.jointWinnerTag x W.win ω).1).superpos
          (W.retained (F.jointWinnerTag x W.win ω))
          (F.localSystem (F.jointWinnerTag x W.win ω).1).co)‖ := by
  classical
  set j := F.jointWinnerTag x W.win ω with hj
  set Etot := ∑ i, ‖S.co i‖ ^ 2 with hEtot
  have hE0 : 0 ≤ Etot := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hε : 0 < S.ε := hS.1
  -- the winning amplitude
  set A := ‖(F.localSystem j.1).pairing (geometricSite S r 0 j.1 (x.site ω))
    ((F.localSystem j.1).superpos (W.retained j) (F.localSystem j.1).co)‖ with hA
  have hwin : S.mass (x.site ω) ≤ 16 * (q : ℝ) ^ 2 * A ^ 2 := by
    have e := winningSystem_mass (F.localSystem j.1) (prep j.1) j.2
      (geometricSite S r 0 j.1 (x.site ω))
    calc S.mass (x.site ω) ≤ 16 * (q : ℝ) ^ 2 *
          (winningSystem (F.localSystem j.1) (prep j.1) j.2).mass
            (geometricSite S r 0 j.1 (x.site ω)) := W.mass ω hω
      _ = 16 * (q : ℝ) ^ 2 * A ^ 2 := congrArg (fun m => 16 * (q : ℝ) ^ 2 * m) e
  have hA0 : 0 ≤ A := norm_nonneg _
  -- local energy
  have hloc : ∑ i, ‖(F.localSystem j.1).co i‖ ^ 2 ≤ C * Kenergy * Etot := by
    have h1 := F.energy j.1
    have h2 := F.input_energy j.1
    calc ∑ i, ‖(F.localSystem j.1).co i‖ ^ 2 = ∑ i, ‖(F.roots j.1).co i‖ ^ 2 := rfl
      _ ≤ C * geometricInputNorm S B r 0 j.1 ^ 2 := h1
      _ ≤ C * (Kenergy * Etot) := mul_le_mul_of_nonneg_left h2 hC
      _ = C * Kenergy * Etot := by ring
  have hsq : Real.sqrt (∑ i, ‖(F.localSystem j.1).co i‖ ^ 2) ≤
      Real.sqrt (C * Kenergy) * Real.sqrt Etot := by
    rw [← Real.sqrt_mul (mul_nonneg hC hK)]
    exact Real.sqrt_le_sqrt hloc
  -- the amplitude lower bound
  have hεP : 0 < S.ε ^ (P / 2) := Real.rpow_pos_of_pos hε (P / 2)
  have h1 : (S.ε ^ (P / 2)) ^ 2 = S.ε ^ P := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    norm_num
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h2 : S.ε ^ (P / 2) * Real.sqrt Etot ≤ 4 * (q : ℝ) * A := by
    have hsq2 : (S.ε ^ (P / 2) * Real.sqrt Etot) ^ 2 ≤ (4 * (q : ℝ) * A) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hE0, h1]
      nlinarith [hphys, hwin]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hsq2
  have hsE := Real.sqrt_nonneg Etot
  have hsCK := Real.sqrt_nonneg (C * Kenergy)
  have h3 : 2 * (Htail * T * Real.sqrt (∑ i, ‖(F.localSystem j.1).co i‖ ^ 2)) ≤
      2 * (Htail * T * (Real.sqrt (C * Kenergy) * Real.sqrt Etot)) := by
    have := mul_nonneg hH hT
    nlinarith
  have h4 : 8 * (q : ℝ) * Htail * Real.sqrt (C * Kenergy) * T * Real.sqrt Etot ≤
      S.ε ^ (P / 2) * Real.sqrt Etot := mul_le_mul_of_nonneg_right hguard hsE
  have h5 : 4 * (q : ℝ) * (2 * (Htail * T * (Real.sqrt (C * Kenergy) * Real.sqrt Etot))) ≤
      4 * (q : ℝ) * A := by nlinarith
  have h6 : 2 * (Htail * T * (Real.sqrt (C * Kenergy) * Real.sqrt Etot)) ≤ A :=
    le_of_mul_le_mul_left h5 (by positivity)
  linarith

/-- A tail order beyond any floor exponent. -/
theorem exists_tail_order {P θ ξ : ℝ} (hθ : 0 < θ) :
    ∃ k : ℕ, P / 2 + ξ < θ * ((k : ℝ) + 1) := by
  refine ⟨⌈(P / 2 + ξ) / θ⌉₊, ?_⟩
  have h := Nat.le_ceil ((P / 2 + ξ) / θ)
  have h' : P / 2 + ξ ≤ θ * (⌈(P / 2 + ξ) / θ⌉₊ : ℝ) := by
    rw [div_le_iff₀ hθ] at h; linarith
  nlinarith

/-- **Uniform scalar guard** for the tail floor: with `T₀ = ε^(-θ)`, a tail order `k` with
`P/2 + ξ < θ (k+1)` and a fixed constant `A`, for all small `ε` and all `q ≤ ε^(-ξ)`:
`8 q A T₀^-(k+1) ≤ ε^(P/2)`. -/
theorem exists_tail_guard {P θ ξ A : ℝ} {k : ℕ} (hk : P / 2 + ξ < θ * ((k : ℝ) + 1))
    (hA : 0 ≤ A) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ q : ℕ, (q : ℝ) ≤ ε ^ (-ξ) →
      8 * (q : ℝ) * A * (ε ^ (-θ)) ^ (-((k : ℝ) + 1)) ≤ ε ^ (P / 2) := by
  set δ := θ * ((k : ℝ) + 1) - ξ - P / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  refine ⟨min 1 ((1 / (8 * A + 1)) ^ (1 / δ)), lt_min one_pos
    (Real.rpow_pos_of_pos (by positivity) _), ?_⟩
  intro ε hε hε₁ q hq
  have hε1 : ε < 1 := hε₁.trans_le (min_le_left _ _)
  have hεb : ε < (1 / (8 * A + 1)) ^ (1 / δ) := hε₁.trans_le (min_le_right _ _)
  have hpow : (ε ^ (-θ)) ^ (-((k : ℝ) + 1)) = ε ^ (θ * ((k : ℝ) + 1)) := by
    rw [← Real.rpow_mul hε.le]; ring_nf
  rw [hpow]
  -- ε^δ ≤ 1/(8A+1)
  have hεδ : ε ^ δ ≤ 1 / (8 * A + 1) := by
    have h1 : ε ^ δ ≤ ((1 / (8 * A + 1)) ^ (1 / δ)) ^ δ :=
      Real.rpow_le_rpow hε.le hεb.le hδ0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ0.ne', Real.rpow_one] at h1
    exact h1
  have hsplit : ε ^ (θ * ((k : ℝ) + 1)) = ε ^ ξ * ε ^ (P / 2) * ε ^ δ := by
    rw [← Real.rpow_add hε, ← Real.rpow_add hε]; congr 1; rw [hδ]; ring
  rw [hsplit]
  have hq' : (q : ℝ) * ε ^ ξ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hq (Real.rpow_pos_of_pos hε ξ).le
    rwa [← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero] at this
  have hP := Real.rpow_pos_of_pos hε (P / 2)
  have hδp := Real.rpow_pos_of_pos hε δ
  have hξp := Real.rpow_pos_of_pos hε ξ
  have hAε : 8 * A * ε ^ δ ≤ 1 := by
    have h8 : 0 < 8 * A + 1 := by positivity
    rw [le_div_iff₀ h8] at hεδ
    nlinarith
  calc 8 * (q : ℝ) * A * (ε ^ ξ * ε ^ (P / 2) * ε ^ δ)
      = ((q : ℝ) * ε ^ ξ) * (8 * A * ε ^ δ) * ε ^ (P / 2) := by ring
    _ ≤ 1 * 1 * ε ^ (P / 2) := by
        apply mul_le_mul_of_nonneg_right _ hP.le
        exact mul_le_mul hq' hAε (by positivity) zero_le_one
    _ = ε ^ (P / 2) := by ring

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cell
