import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentLocalLaw

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily.CurrentWinnerData

open scoped BigOperators Classical

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep)
  {γ ξ : ℝ} {nm ng : ℕ}
  (M : ∀ j : GeometricIndex S r bstar,
    FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
      (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
  (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng)

set_option backward.isDefEq.respectTransparency false in
/-- The biased entropy theorem's lower score follows from the literal
constructed root certificate and the local third deficit. It is not an
additional near-saturation or source entropy premise. -/
theorem localLaw_biased_score_lower (hS : S.InClass B) (hB' : B'.Valid)
    {β err : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ S.t - r) (herr : 0 ≤ err)
    (j : GeometricIndex S r bstar × Fin q) (hj : 0 < W.currentProb j) :
    let δ := (W.localTest M tag j).rootBound + β * (S.t - r) -
      (W.localTest M tag j).nscore γ + err
    Real.log ((W.retained j).card : ℝ) + (3 / 2 : ℝ) * Real.log ((M j.1).mass (tag j).1) +
      ((((tag j).2.val : ℝ) * ξ + 2 * ξ) / 2 - δ) * S.ℓ ≤
        (W.localLaw j hj).score γ := by
  have hell := PacketSystem.logPrecision_pos hS
  have hceil : (1 : ℝ) ≤ (⌈B'.R⌉₊ : ℝ) := hB'.2.2.2.2.1.trans (Nat.le_ceil _)
  have hlog : 0 ≤ Real.log ((⌈B'.R⌉₊ : ℝ) ^ 4) := Real.log_nonneg (one_le_pow₀ hceil)
  have hcert : (W.localTest M tag j).rootBound * S.ℓ =
      Real.log ((W.retained j).card : ℝ) + (3 / 2 : ℝ) * Real.log ((M j.1).mass (tag j).1) +
        (1 / 2 : ℝ) * (((tag j).2.val : ℝ) * ξ + 2 * ξ) * S.ℓ +
        (1 / 2 : ℝ) * Real.log ((⌈B'.R⌉₊ : ℝ) ^ 4) := by
    change (_ / S.ℓ) * S.ℓ = _
    rw [div_mul_cancel₀ _ hell.ne']
  have hn : (W.localTest M tag j).nscore γ * S.ℓ = (W.localTest M tag j).score γ := by
    change ((W.localTest M tag j).score γ / S.ℓ) * S.ℓ = _
    exact div_mul_cancel₀ _ hell.ne'
  rw [W.localLaw_score M tag j hj]
  dsimp only
  nlinarith [mul_nonneg hβ ht, mul_nonneg herr hell.le]

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily.CurrentWinnerData
