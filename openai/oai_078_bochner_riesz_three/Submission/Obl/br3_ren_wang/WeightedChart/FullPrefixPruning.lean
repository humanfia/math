-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/FullPrefixPruning.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.OriginalChartCounts
import Submission.Obl.br3_ren_wang.WeightedChart.FullChartAtoms

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3ChartChain
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open MI SupercriticalChart.Chart
open scoped Classical

/-- Actual heavy original chart-prefix COUNTS, measured relative to the
whole original incidence population. No retained normalization enters. -/
theorem uniform_original_full_chart_counts {γ s ε : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily) (hε : 0 < ε) :
    ∃ η ζ : ℝ, 0 < η ∧ 0 < ζ ∧
      ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (s₀ d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 ≤ s₀ → s₀ ≤ 1 → Supercritical.RegularSource ρ η s₀ d N n P m T →
      ∀ (_ : Nonempty (IΩ P T)) (E : Finset (IΩ P T)) (I : ℝ),
      ∀ (a₀ k J j a qL : ℕ) (σ : ℝ), a₀ ≤ a → a + k ≤ qL → qL ≤ n →
      ρ ≤ mesh N qL → 0 < σ → σ ≤ mesh J j →
      cside N a₀ * mesh J j ≤ mesh N a →
      (∀ x ∈ P, ∀ t ≤ k,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N t) ^ s * ((T x).image (blockGrid N t)).card) →
      (∀ ω ∈ E, originalObservationLogRatio (fun _ : IΩ P T => unif P m)
        (tubeObservation N a₀ k P T) (cLab N qL P T) (cLab N a₀ P T) ω ≤ I) →
      let g := tubeObservation N a₀ k P T
      let z := chartPrefixObservation N a₀ k J j σ P T
      let H := Real.log (((P.image (blockGrid N a)).card : ℝ)) -
        Real.log (((P.image (blockGrid N a₀)).card : ℝ)) +
        fullOriginalWindowProfile N P s γ a k - I - ε * Real.log (1 / ρ)
      ((E.filter (fun ω => Real.exp (-H) * ((E.filter (fun v => g v = g ω)).card : ℝ) ≤
        ((E.filter (fun v => z v = z ω ∧ g v = g ω)).card : ℝ))).card : ℝ) <
          ρ ^ ζ * P.card * m := by
  obtain ⟨η, ζ, hη, hζ, hfamily⟩ := uniform_original_full_chart_atoms hγ hs hs1 hbase hend hε
  refine ⟨η, ζ, hη, hζ, ?_⟩
  intro N hN
  obtain ⟨Δ, hΔ, hchoice⟩ := hfamily N hN
  refine ⟨Δ, hΔ, ?_⟩
  intro ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ E I
    a₀ k J j a qL σ ha₀ haq hqn hρq hσ hσr hfit hprefix hpoverty
  let g := tubeObservation N a₀ k P T
  let z := chartPrefixObservation N a₀ k J j σ P T
  let H := Real.log (((P.image (blockGrid N a)).card : ℝ)) -
    Real.log (((P.image (blockGrid N a₀)).card : ℝ)) +
    fullOriginalWindowProfile N P s γ a k - I - ε * Real.log (1 / ρ)
  have hmass := hchoice ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ E I
    a₀ k J j a qL σ ha₀ haq hqn hρq hσ hσr hfit hprefix hpoverty
  change (∑ ω : IΩ P T, if Real.exp (-H) *
      Submission.Lib.BR3Transport.fiberMass (selectedIncidenceWeight m E) g (g ω) ≤
        Submission.Lib.BR3Transport.fiberMass (selectedIncidenceWeight m E)
          (fun v => (z v, g v)) (z ω, g ω)
    then selectedIncidenceWeight m E ω else 0) < ρ ^ ζ at hmass
  rw [selected_incidence_event_mass] at hmass
  have hu := unif_pos src.cfg.1 src.cfg.2.2.2.2.1
  have hiff (ω : IΩ P T) :
      (Real.exp (-H) * Submission.Lib.BR3Transport.fiberMass
          (selectedIncidenceWeight m E) g (g ω) ≤
        Submission.Lib.BR3Transport.fiberMass (selectedIncidenceWeight m E)
          (fun v => (z v, g v)) (z ω, g ω)) ↔
      Real.exp (-H) * ((E.filter (fun v => g v = g ω)).card : ℝ) ≤
        ((E.filter (fun v => z v = z ω ∧ g v = g ω)).card : ℝ) := by
    rw [selected_incidence_fiber_mass, selected_incidence_fiber_mass,
      ← mul_assoc, mul_le_mul_iff_of_pos_right hu]
    simp only [Prod.mk.injEq]
  have hfilters : E.filter (fun ω => Real.exp (-H) *
      Submission.Lib.BR3Transport.fiberMass (selectedIncidenceWeight m E) g (g ω) ≤
        Submission.Lib.BR3Transport.fiberMass (selectedIncidenceWeight m E)
          (fun v => (z v, g v)) (z ω, g ω)) =
      E.filter (fun ω => Real.exp (-H) * ((E.filter (fun v => g v = g ω)).card : ℝ) ≤
        ((E.filter (fun v => z v = z ω ∧ g v = g ω)).card : ℝ)) := by
    ext ω
    simp only [mem_filter, hiff]
  rw [hfilters] at hmass
  have hden : (0 : ℝ) < P.card * m :=
    mul_pos (Nat.cast_pos.mpr src.cfg.1.card_pos) (Nat.cast_pos.mpr src.cfg.2.2.2.2.1)
  unfold unif at hmass
  rw [mul_one_div, div_lt_iff₀ hden] at hmass
  simpa only [mul_assoc] using hmass

/-- One ACTUAL original subset satisfies every selected chart-prefix
cap simultaneously. The only global loss is the sum of the proved
small-power exceptional counts plus half the selected event; each
occupied tube retains at least half its ORIGINAL selected-event mass. -/
theorem uniform_simultaneous_full_chart_caps {γ s ε : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily) (hε : 0 < ε) :
    ∃ η ζ : ℝ, 0 < η ∧ 0 < ζ ∧
      ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (s₀ d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 ≤ s₀ → s₀ ≤ 1 → Supercritical.RegularSource ρ η s₀ d N n P m T →
      ∀ (_ : Nonempty (IΩ P T)) (E : Finset (IΩ P T)) (I : ℝ),
      ∀ (a₀ k J qL : ℕ) (σ : ℝ) (S : Finset ℕ) (a : ℕ → ℕ),
      qL ≤ n → ρ ≤ mesh N qL → 0 < σ →
      (∀ j ∈ S, a₀ ≤ a j ∧ a j + k ≤ qL ∧ σ ≤ mesh J j ∧
        cside N a₀ * mesh J j ≤ mesh N (a j)) →
      (∀ x ∈ P, ∀ t ≤ k,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N t) ^ s * ((T x).image (blockGrid N t)).card) →
      (∀ ω ∈ E, originalObservationLogRatio (fun _ : IΩ P T => unif P m)
        (tubeObservation N a₀ k P T) (cLab N qL P T) (cLab N a₀ P T) ω ≤ I) →
      let g := tubeObservation N a₀ k P T
      let z := fun j => chartPrefixObservation N a₀ k J j σ P T
      let H := fun j => Real.log (((P.image (blockGrid N (a j))).card : ℝ)) -
        Real.log (((P.image (blockGrid N a₀)).card : ℝ)) +
        fullOriginalWindowProfile N P s γ (a j) k - I - ε * Real.log (1 / ρ)
      ∃ R ⊆ E,
        (1 / 2 : ℝ) * E.card - S.card * ρ ^ ζ * P.card * m ≤ R.card ∧
        (∀ b : IΩ P T, (R.filter (fun ω => g ω = b)).Nonempty →
          (1 / 2 : ℝ) * (E.filter (fun ω => g ω = b)).card ≤
            (R.filter (fun ω => g ω = b)).card) ∧
        ∀ ω ∈ R, ∀ j ∈ S,
          ((R.filter (fun v => z j v = z j ω ∧ g v = g ω)).card : ℝ) ≤
            2 * Real.exp (-H j) * (R.filter (fun v => g v = g ω)).card := by
  obtain ⟨η, ζ, hη, hζ, hfamily⟩ := uniform_original_full_chart_counts hγ hs hs1 hbase hend hε
  refine ⟨η, ζ, hη, hζ, ?_⟩
  intro N hN
  obtain ⟨Δ, hΔ, hchoice⟩ := hfamily N hN
  refine ⟨Δ, hΔ, ?_⟩
  intro ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ E I
    a₀ k J qL σ S a hqn hρq hσ hfit hprefix hpoverty
  let g := tubeObservation N a₀ k P T
  let z := fun j => chartPrefixObservation N a₀ k J j σ P T
  let H := fun j => Real.log (((P.image (blockGrid N (a j))).card : ℝ)) -
    Real.log (((P.image (blockGrid N a₀)).card : ℝ)) +
    fullOriginalWindowProfile N P s γ (a j) k - I - ε * Real.log (1 / ρ)
  obtain ⟨R, hRE, hsize, hrows, hcaps⟩ := exists_simultaneous_original_caps
    E g z S (fun j => Real.exp (-H j)) (fun j _ => (Real.exp_pos _).le)
  have hbad : (∑ j ∈ S, ((E.filter (fun ω =>
      Real.exp (-H j) * ((E.filter (fun v => g v = g ω)).card : ℝ) ≤
        ((E.filter (fun v => z j v = z j ω ∧ g v = g ω)).card : ℝ))).card : ℝ)) ≤
      (S.card : ℝ) * ρ ^ ζ * P.card * m := by
    calc
      _ ≤ ∑ _j ∈ S, ρ ^ ζ * P.card * m := by
        apply sum_le_sum
        intro j hj
        obtain ⟨ha₀, haq, hσr, hphysical⟩ := hfit j hj
        exact (hchoice ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ E I
          a₀ k J j (a j) qL σ ha₀ haq hqn hρq hσ hσr hphysical hprefix hpoverty).le
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  refine ⟨R, hRE, ?_, hrows, hcaps⟩
  linarith only [hsize, hbad]

end Submission.Obl.br3_ren_wang.WeightedChart
