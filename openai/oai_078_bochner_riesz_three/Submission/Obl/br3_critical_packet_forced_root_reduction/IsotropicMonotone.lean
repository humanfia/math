import Submission.Obl.br3_critical_packet_forced_root_reduction.IsotropicSample

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

/-- Pointwise geometric credit can be weakened without changing the
actual test or any of its geometric observables. -/
theorem IsotropicGeometricCredit.mono {T : ScoreTest} {B : ClassBounds}
    {γ k α k' α' h C : ℝ} (hT : T.Valid B γ)
    (hc : IsotropicGeometricCredit T k α h C) (hexp : k' - α' ≤ k - α) :
    IsotropicGeometricCredit T k' α' h C := by
  obtain ⟨Ω, P, W, _, _, _, s, hphysical⟩ := hc.exists_sample
  let s' := s.weaken hT.1.1 hT.1.2.1.le hexp
  have hh := s'.toCredit T.rootBound
  have hx : s'.x.physicalTable = T.law := hphysical
  have heq : s'.x.toTest T.rootBound = T := by
    change ⟨T.system, T.rootBound, T.labels, s'.x.physicalTable, T.aperture⟩ = T
    rw [hx]
  rwa [heq] at hh

end Submission.Obl.br3_critical_packet_forced_root_reduction
