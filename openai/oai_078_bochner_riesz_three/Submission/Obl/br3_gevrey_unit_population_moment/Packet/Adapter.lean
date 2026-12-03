import Submission.Obl.br3_gevrey_unit_population_moment.Packet.Frozen
import Submission.Obl.br3_gevrey_unit_population_moment.Packet.Reduction
import Submission.Lib.BR3PacketFinite.Repayment

namespace Submission.Obl.br3_gevrey_unit_population_moment

/-- Flattening the system and aperture structures preserves the exact growth predicate. -/
theorem rawPacketGrowth_iff (γ β : ℝ) : RawPacketGrowth γ β ↔ PacketGrowth γ β := by
  constructor
  · intro h B hB ν hν
    obtain ⟨e₀, he₀, H⟩ := h B.R B.a₀ B.a₁ B.A B.M B.J B.Hlo B.Hhi B.tlo hB ν hν
    refine ⟨e₀, he₀, ?_⟩
    intro S hS he K hK k pi D hpi
    exact H S.ε S.lam S.t S.σ S.ζ S.Φ S.n S.V S.X S.η S.co S.col
      S.m S.c S.W S.Y S.ψ S.scol hS he K hK k pi
      (fun j => (D j).k) (fun j => (D j).U) (fun j => (D j).z) (fun j => (D j).w)
      (fun j => (D j).b) (fun j => (D j).a) hpi
  · intro h R a₀ a₁ A M J Hlo Hhi tlo hB ν hν
    let B : ClassBounds := ⟨a₀, a₁, A, R, M, J, Hlo, Hhi, tlo⟩
    obtain ⟨e₀, he₀, H⟩ := h B hB ν hν
    refine ⟨e₀, he₀, ?_⟩
    intro e lam t σ ζ Φ
    dsimp only
    intro n V X eta co col m c W Y psi scol
    intro hS he K hK k pi dk U z w b a hpi
    let S : PacketSystem := ⟨e, lam, t, σ, ζ, Φ, n, V, X, eta, co, col, m, c, W, Y, psi, scol⟩
    exact H S hS he K hK k pi (fun j => ⟨dk j, U j, z j, w j, b j, a j⟩) hpi

/-- The scalar closure uses the accepted repayment arithmetic, while the
hypothesis supplies the physical cuts and their finite error schedule. -/
theorem half_growth_of_critical_chains
    (hpre : PrelimGrowth)
    (hchain : ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ β : ℝ, 0 ≤ β → β ≤ 1 →
      PacketGrowth γ β → (∀ Δ : ℝ, 0 < Δ → ¬ PacketGrowth γ (β - Δ)) →
      γ / 2 < β → ∀ q : ℕ, ∃ h : ℝ, 0 < h ∧ ∃ k err : ℕ → ℝ, ∃ E : ℝ,
      k 0 = 0 ∧ (∀ i < q, k i + (4 * β - 2 * γ) * h - err i ≤ k (i + 1)) ∧
      k q ≤ 2 * h + E ∧ (∑ i ∈ Finset.range q, err i) + E ≤ h) :
    ∀ γ : ℝ, 0 < γ → γ < 1 → PacketGrowth γ (γ / 2) := by
  intro γ hγ hγ1
  let T : Set ℝ := {β : ℝ | γ / 2 ≤ β ∧ PacketGrowth γ β}
  have h1 : (1 : ℝ) ∈ T := ⟨by linarith, hpre γ hγ hγ1⟩
  have hbdd : BddBelow T := ⟨γ / 2, fun β hβ => hβ.1⟩
  let β₀ := sInf T
  have hlo : γ / 2 ≤ β₀ := le_csInf ⟨1, h1⟩ (fun β hβ => hβ.1)
  have hhi : β₀ ≤ 1 := csInf_le hbdd h1
  have hgrow : PacketGrowth γ β₀ := by
    apply PacketGrowth.of_forall_gt
    intro β' hβ'
    obtain ⟨β'', hβ''T, hβ''lt⟩ := exists_lt_of_csInf_lt ⟨1, h1⟩ hβ'
    exact hβ''T.2.mono hβ''lt.le
  rcases hlo.eq_or_lt with heq | hlt
  · rw [heq]
    exact hgrow
  · have hfail : ∀ Δ : ℝ, 0 < Δ → ¬ PacketGrowth γ (β₀ - Δ) := by
      intro Δ hΔ hgood
      have hmem : max (β₀ - Δ) (γ / 2) ∈ T :=
        ⟨le_max_right _ _, hgood.mono (le_max_left _ _)⟩
      have hle := csInf_le hbdd hmem
      have hless : max (β₀ - Δ) (γ / 2) < β₀ := max_lt (by linarith) hlt
      linarith
    have hzero : 0 ≤ β₀ := by linarith
    have hle := Submission.Lib.BR3PacketFinite.rate_le_half_of_finite_repayment β₀ γ
      (fun hbad => hchain γ hγ hγ1 β₀ hzero hhi hgrow hfail hbad)
    linarith

/-- Transfer the definition-free frozen chain interface to the structured helpers. -/
theorem half_growth_of_raw_chains
    (hpre : ∀ γ : ℝ, 0 < γ → γ < 1 → RawPacketGrowth γ 1)
    (hchain : RawCriticalRepayment) :
    ∀ γ : ℝ, 0 < γ → γ < 1 → PacketGrowth γ (γ / 2) := by
  apply half_growth_of_critical_chains
  · intro γ hγ hγ1
    exact (rawPacketGrowth_iff γ 1).mp (hpre γ hγ hγ1)
  · intro γ hγ hγ1 β hβ hβ1 hgrowth hfail hbad
    exact hchain γ hγ hγ1 β hβ hβ1 ((rawPacketGrowth_iff γ β).mpr hgrowth)
      (fun Δ hΔ hgood => hfail Δ hΔ ((rawPacketGrowth_iff γ (β - Δ)).mp hgood)) hbad

end Submission.Obl.br3_gevrey_unit_population_moment
