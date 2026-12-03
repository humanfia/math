-- Adapted from this LOT tree, obligation o060 (br3_finite_synthesis_moment_of_positive_transport),
-- session x0227, branch x0227, commit 813bd77, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/ScaleBessel.lean.
-- Only the namespace and the module paths were changed (and, where noted, the class bounds).
import Submission.Obl.br3_packet_preliminary_rate.Atoms

namespace Submission.Obl.br3_packet_preliminary_rate

open MeasureTheory
open scoped ContDiff ComplexConjugate
open br3_restricted_root_packet_bounds (IsRootPhase)
open br3_restricted_root_packet_bounds.GramDecay

/-- The two natural spacings may differ. Scaling the position coordinates
reduces their packing estimate to the already proved equal-spacing estimate. -/
theorem anisotropic_colored_gram_row_bound {ι κ H : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V X : ι → Plane) (col : ι → κ) (g : ι → H) {s δ K D : ℝ}
    (hs : 0 < s) (hδ : 0 < δ) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hsep : ∀ i j, i ≠ j → col i = col j →
      s ≤ ‖V i - V j‖ ∨ δ ≤ ‖X i - X j‖)
    (m : ℕ)
    (hgram : ∀ i j, ‖inner ℂ (g i) (g j)‖ ≤
      if ‖V i - V j‖ ≤ K * s then
        D / (1 + ‖X i - X j‖ / δ) ^ (m + 3) else 0) :
    ∀ i, ∑ j, ‖inner ℂ (g i) (g j)‖ ≤
      Fintype.card κ * (D * (800 * (8 * K + 2) ^ 2)) := by
  let X' : ι → Plane := fun i => (s / δ) • X i
  have hnorm (i j : ι) : ‖X' i - X' j‖ = (s / δ) * ‖X i - X j‖ := by
    rw [show X' i - X' j = (s / δ) • (X i - X j) from (smul_sub _ _ _).symm,
      norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsep' : ∀ i j, i ≠ j → col i = col j →
      s ≤ ‖V i - V j‖ ∨ s ≤ ‖X' i - X' j‖ := by
    intro i j hij hc
    rcases hsep i j hij hc with hv | hx
    · exact Or.inl hv
    · right
      rw [hnorm]
      calc
        s = (s / δ) * δ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)
  have hgram' : ∀ i j, ‖inner ℂ (g i) (g j)‖ ≤
      if ‖V i - V j‖ ≤ K * s then
        D / (1 + ‖X' i - X' j‖ / s) ^ (m + 3) else 0 := by
    intro i j
    have hn : ‖X' i - X' j‖ / s = ‖X i - X j‖ / δ := by
      rw [hnorm]
      field_simp
    rw [hn]
    exact hgram i j
  exact colored_gram_row_bound V X' col g hs hK hD hsep' m hgram'

/-- Uniform packet Gram rows at any natural velocity/position scale. This is
the equal-time Bessel input needed at intermediate cuts. -/
theorem exists_natural_scale_packet_rows (R a₀ a₁ A : ℝ) (hR : 0 ≤ R)
    (ha₀ : 0 < a₀) (hA : 1 ≤ A) (J : ℕ) (M : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (ζ : Plane → Plane → Plane) (Φ : ℝ → Plane → Plane → ℝ),
      ∀ hPhase : IsRootPhase a₀ a₁ A σ ζ Φ,
      ∀ (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1),
      ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ 1 →
      ∀ (n : ℕ) (V X : Fin n → Plane) (ψ : Fin n → Plane → ℂ) (col : Fin n → Fin J),
      (∀ i j, i ≠ j → col i = col j →
        ρ ≤ ‖V i - V j‖ ∨ (lam * ρ)⁻¹ ≤ ‖X i - X j‖) →
      ∀ hψ : ∀ i, IsModelWindow R M (ψ i),
      ∀ i, ∑ j, ‖inner ℂ
        (Packet.packetLp hc hPhase.2.2.2.2.2 lam hρ (V i) (X i) (hψ i).1.continuous (hψ i).2.1)
        (Packet.packetLp hc hPhase.2.2.2.2.2 lam hρ (V j) (X j) (hψ j).1.continuous (hψ j).2.1)‖ ≤ C := by
  obtain ⟨D, hD, hGram⟩ := Packet.norm_packet_gram_le a₀ A R M 3 ha₀ hA
  refine ⟨J * (D * (800 * (8 * (2 * R) + 2) ^ 2)), by positivity, ?_⟩
  intro lam hlam σ hσ ζ Φ hPhase c hc ρ hρ hρ1 n V X ψ col hsep hψ
  let P : Fin n → Lp ℂ 2 (volume : Measure Plane) := fun i =>
    Packet.packetLp hc hPhase.2.2.2.2.2 lam hρ (V i) (X i) (hψ i).1.continuous (hψ i).2.1
  have hgram : ∀ i j, ‖inner ℂ (P i) (P j)‖ ≤
      if ‖V i - V j‖ ≤ 2 * R * ρ then
        D / (1 + ‖X i - X j‖ / (lam * ρ)⁻¹) ^ (0 + 3) else 0 := by
    intro i j
    have heq : inner ℂ (P i) (P j) = ∫ v,
        conj (Packet.packet Φ lam c ρ (V i) (X i) (ψ i) v) *
          Packet.packet Φ lam c ρ (V j) (X j) (ψ j) v :=
      Packet.inner_packetLp_packetLp hc hPhase.2.2.2.2.2 lam hρ
        (V i) (X i) (V j) (X j) (hψ i).1.continuous (hψ j).1.continuous
        (hψ i).2.1 (hψ j).2.1
    rw [heq]
    have hg := hGram σ hσ ζ Φ hPhase.2.1
      (fun v p u => (hPhase.2.2.2.1 v p u).1) hPhase.2.2.2.2.1 hPhase.2.2.2.2.2
      c hc (ψ i) (ψ j) (hψ i).1 (hψ j).1 (hψ i).2.1 (hψ j).2.1
      (hψ i).2.2 (hψ j).2.2 lam ρ (V i) (X i) (V j) (X j) hlam hρ hρ1
    simpa only [div_eq_mul_inv, inv_inv, mul_comm (lam * ρ), inv_pow, Nat.zero_add] using hg
  simpa only [Fintype.card_fin] using
    anisotropic_colored_gram_row_bound V X col P hρ (by positivity) (by positivity) hD hsep 0 hgram

end Submission.Obl.br3_packet_preliminary_rate
