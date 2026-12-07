import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.SourceGeometry
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceTail.SourcePrecision

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped Classical

namespace PacketSystem

/-- A truncation enlargement below half the local duration still fits
inside the native coarse velocity scale. -/
theorem truncation_scale_le_rhot {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) {θ : ℝ} (hθ : θ ≤ S.t / 2) :
    S.ε ^ (-θ) * S.ρ0 ≤ S.ρt := by
  rw [rho0_eq_eps_rpow hS,
    Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_eq_rpow hS,
    ← Real.rpow_add hS.1]
  exact Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le (by linarith)

end PacketSystem

namespace ExtendedLaw

/-- Positive physical mass and actual candidate domination force a
nonempty literal candidate set at every occupied sample. -/
theorem candidates_nonempty_of_mass_bound {S : PacketSystem} {k : ℕ}
    {D : Fin k → Aperture} {Ω Q : Type*} [Fintype Ω]
    (p : ExtendedLaw S D Ω) (query : Ω → Q) (cand : Q → Finset (Fin S.n))
    {Cm : ℝ}
    (hdom : ∀ ω, 0 < p.probability ω →
      S.mass (p.site ω) ≤ Cm * ‖S.pairing (p.site ω) (S.superpos (cand (query ω)) S.co)‖ ^ 2) :
    ∀ ω, 0 < p.probability ω → (cand (query ω)).Nonempty := by
  intro ω hω
  by_contra hn
  have he : cand (query ω) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  have hd := hdom ω hω
  rw [he] at hd
  have hz : S.superpos ∅ S.co = 0 := by
    funext v
    simp [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.superpos]
  rw [hz] at hd
  have hp : S.pairing (p.site ω) 0 = 0 := by
    simp [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.pairing]
  rw [hp, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hd
  exact (not_lt_of_ge hd) (p.support ω hω).2.2

end ExtendedLaw

end Submission.Obl.br3_forced_root_gap_rate_improvement
