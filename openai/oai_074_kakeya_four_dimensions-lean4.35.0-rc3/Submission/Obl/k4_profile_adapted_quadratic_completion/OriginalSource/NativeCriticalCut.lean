import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.SignalGradient

/-!
# The actual original-packet maximal-gradient cut

Both the derivative's algebraic extension and the source's native-core cap are supplied
by the actual quadratic branch and original prepared law. The loss retains the FULL
original reference and is uniform over all later intercept classes.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Metric
open Submission.Obl.k4_physical_parent_potential_candidates.Analytic
open Submission.Obl.k4_physical_parent_potential_candidates.FubiniJets

noncomputable section

section Actual

variable {d : ProblemData} {Sdim η : ℝ} (hd : d.Valid Sdim η) {k : ℕ}
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df qd : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df qd α e H)
    {τ loss : ℝ} {U : Finset ℝ}

include hd hp ha in
/-- All functional and density hypotheses of the critical cut are derived from the ACTUAL
native sheet, its literal polynomial signal and the original prepared packet ceiling. -/
theorem PreparedDensitySource.native_gradient_critical_mass_le (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m α Sdim τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α))
    (hrL : p.r (p.lev b.1) ≤ d.L) (μ : Measure Incidence)
    (hμ : μ ≤ q.packetLaw b.2 b.1) (c : Base) {r σ : ℝ}
    (hr : 0 < r) (hσ : σ ^ 2 = 1)
    (hpos : Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing.DiscPosOn
      (unitNativeTest p b.1 (d.B k (p.world b.1)) (p.test b.1)) c (2 * r))
    (S : Poly) (hS : S.totalDegree ≤ 2) (lam : ℝ) (hlam : lam ≠ 0)
    (g : SignalGradientData
      (fun x => quarterNativeSignal p b.1 (d.B k (p.world b.1)) σ S c r x / lam))
    (hG : 0 < g.amplitude) {D J : ℕ} (hD : 578 ≤ D) (hjet : JetBound D J)
    {A : ℝ} (hA : 2 ≤ A) :
    let base := quarterNativePoint p b.1 (hp.chart b.1).1
      (zero_lt_one.trans_le hp.one_le_slack) c r
    μ {z | base z ∈ closedBall (0 : Base) 1 ∧
      |signalPartial (fun x => quarterNativeSignal p b.1 (d.B k (p.world b.1)) σ S c r x / lam)
        g.coordinate (base z)| ≤ g.amplitude / (2 * A ^ J)} ≤
      quarterPacketBaseFactor (d.N k) loss τ p.κ r *
        originalReference p (d.ω k) (d.ν k) b.1 * ENNReal.ofReal A⁻¹ := by
  have hext := (quarterNativeSignal_first_extensions p b.1 (hp.chart b.1).2.2.2.2.1
    (d.B k (p.world b.1)) c hr hσ hpos S hS lam hlam).2 (basis g.coordinate)
  have hex0 : HasRealExtension 578 (signalPartial
      (fun x => quarterNativeSignal p b.1 (d.B k (p.world b.1)) σ S c r x / lam) g.coordinate) :=
    hext
  have hex : AlgebraicExtension D (signalPartial
      (fun x => quarterNativeSignal p b.1 (d.B k (p.world b.1)) σ S c r x / lam) g.coordinate) :=
    hex0.mono_degree hD
  exact g.original_critical_mass_le hjet hG hex μ _
    (measurable_quarterNativePoint p b.1 (hp.chart b.1).1 _ c r) _ _
    (q.quarter_packet_cap hd hp ha hloss b hrL μ hμ c hr) hA

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
