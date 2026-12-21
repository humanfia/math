import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.CoreGraphGeometry

/-! Original-reference critical cuts for either genuine roots or normalized affine centers. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Metric
open Submission.Obl.k4_physical_parent_potential_candidates.Analytic
open Submission.Obl.k4_physical_parent_potential_candidates.FubiniJets
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing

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
/-- Any actual safe graph test uses the SAME actual original-packet ceiling. The choice
of its signal and maximal partial precedes all intercept classes, and the bill retains
the full original reference. Root and high-curvature center graphs are both admissible. -/
theorem PreparedDensitySource.core_graph_gradient_critical_mass_le (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m α Sdim τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α))
    (hrL : p.r (p.lev b.1) ≤ d.L) (μ : Measure Incidence)
    (hμ : μ ≤ q.packetLaw b.2 b.1) (c : Base) {r σ : ℝ}
    (hr : 0 < r) (hσ : σ ^ 2 = 1) (Q : Poly) (hQ : Q.totalDegree ≤ 2)
    (hpos : DiscPosOn Q c (2 * r)) (S : Poly) (hS : S.totalDegree ≤ 2)
    (lam : ℝ) (hlam : lam ≠ 0)
    (g : SignalGradientData (fun x => coreSheetSignal Q S c r σ x / lam))
    (hG : 0 < g.amplitude) {D J : ℕ} (hD : 578 ≤ D) (hjet : JetBound D J)
    {A : ℝ} (hA : 2 ≤ A) :
    let base := quarterNativePoint p b.1 (hp.chart b.1).1
      (zero_lt_one.trans_le hp.one_le_slack) c r
    μ {z | base z ∈ closedBall (0 : Base) 1 ∧
      |signalPartial (fun x => coreSheetSignal Q S c r σ x / lam) g.coordinate (base z)| ≤
        g.amplitude / (2 * A ^ J)} ≤
      quarterPacketBaseFactor (d.N k) loss τ p.κ r *
        originalReference p (d.ω k) (d.ν k) b.1 * ENNReal.ofReal A⁻¹ := by
  have hext := (coreSheetSignal_first_extensions Q hQ c hr hσ hpos S hS lam hlam).2
    (basis g.coordinate)
  have hex0 : HasRealExtension 578
      (signalPartial (fun x => coreSheetSignal Q S c r σ x / lam) g.coordinate) := hext
  have hex : AlgebraicExtension D
      (signalPartial (fun x => coreSheetSignal Q S c r σ x / lam) g.coordinate) :=
    hex0.mono_degree hD
  exact g.original_critical_mass_le hjet hG hex μ _
    (measurable_quarterNativePoint p b.1 (hp.chart b.1).1 _ c r) _ _
    (q.quarter_packet_cap hd hp ha hloss b hrL μ hμ c hr) hA

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
