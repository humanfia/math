import Submission.Obl.br3_ren_wang.WeightedChart.InheritedProfileCost
import Submission.Obl.br3_ren_wang.WeightedChart.ChartLawTransport

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open MI

/-- Full inherited profile information on CANONICAL ORIGINAL labels.
Every tube uses the same original finite atom space as label alphabet, so
independently constructed native chart spaces may be mixed directly. -/
theorem uniform_canonical_inherited_profile_information {γ s ε : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s < 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (s₀ d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 ≤ s₀ → s₀ ≤ 1 → Supercritical.RegularSource ρ η s₀ d N n P m T →
      ∀ (_ : Nonempty (IΩ P T)) (k : ℕ), k ≤ n → ρ ≤ mesh N k →
      (∀ x ∈ P, ∀ j ≤ k,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N j) ^ s * ((T x).image (blockGrid N j)).card) →
      ∀ (H : ℕ → ℝ) (I E : ℝ),
      (∀ j ≤ k, H j - I - E ≤ Real.log ((P.image (blockGrid N j)).card : ℝ)) →
      ∀ {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]
        (q : Ω → ℝ), (∀ ω, 0 ≤ q ω) → (∑ ω, q ω = 1) → ∀ pt ln : Ω → Plane,
      (∀ y l : Plane, fiberMass q (fun ω => (pt ω, ln ω)) (y, l) =
        if y ∈ P ∧ l ∈ T y then 1 / ((m : ℝ) * P.card) else 0) →
      inheritedWindowProfile N H (s / 2 - γ) 0 k - I - E - Real.log 16 -
          ε * Real.log (1 / ρ) ≤
        mutualInformation (tableMeasure q) (lab pt) (lab ln) := by
  obtain ⟨η, hη, hfamily⟩ := uniform_native_profile_information hγ hs hs1 hbase hend hε
  refine ⟨η, hη, ?_⟩
  intro N hN
  obtain ⟨Δ, hΔ, hchoice⟩ := hfamily N hN
  refine ⟨Δ, hΔ, ?_⟩
  intro ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ k hkn hρk hprefix
    H I E hlower Ω _ _ _ _ q hq hq1 pt ln hpush
  haveI := hΩ
  have hmin := inherited_chart_profile_le_original hN P src.cfg.1 src.cfg.2.1
    H (s / 2 - γ) I E hlower
  have hcost := hchoice ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ
    0 k (by simpa only [Nat.zero_add] using hkn) (by simpa only [Nat.zero_add] using hρk) hprefix
  rw [chart_information_eq_of_uniform_pair_law q hq hq1 pt ln src.cfg.1
    src.cfg.2.2.2.2.1 (fun y hy => (src.cfg.2.2.2.2.2 y hy).1) hpush]
  linarith only [hmin, hcost]

end Submission.Obl.br3_ren_wang.WeightedChart
