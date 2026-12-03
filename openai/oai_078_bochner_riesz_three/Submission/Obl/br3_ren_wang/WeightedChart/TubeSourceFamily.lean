-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/TubeSourceFamily.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.CertifiedTubeSource
import Submission.Obl.br3_ren_wang.WeightedChart.ActualRectangles

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane residual)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
open Supercritical (RegularSource)
open SupercriticalChart.Chart
open scoped Classical

/-- Simultaneous certified sources on EVERY occupied retained ORIGINAL
tube. The common native clock and scale precede all original source data.
Every new law stays on the same original incidence alphabet and is
controlled by its actual retained tube fraction. -/
theorem exists_certified_tube_source_family {C τ κ : ℝ}
    (hC : 0 < C) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hκ : 0 < κ) :
    ∃ J : ℕ, 0 < J ∧ ∃ D : ℝ, 0 < D ∧ D ≤ 1 ∧
      ∀ σ : ℝ, 0 < σ → σ < D → ∃ v : ℕ,
        mesh J v ≤ (8 * σ) / 4 ∧ (8 * σ) / 4 < mesh J (v - 1) ∧
      ∀ (N a k : ℕ) (ρ : ℝ) (P : Finset Plane) (T : Plane → Finset Plane),
      ∀ (_ : Nonempty (IΩ P T)) (G R : Finset (IΩ P T))
        (H A : ℕ → ℝ) (I E η β : ℝ) (t : ℕ),
      (G.card : ℝ) ≤ σ ^ (-C) → R ⊆ G →
      ρ ≤ twidth N a k → ρ / (4 * twidth N a k) ≤ σ →
      (∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ ρ) →
      0 ≤ η → 8 * σ ≤ 1 → t ≤ v →
      let g := tubeObservation N a k P T
      let pt := fun ω : IΩ P T => chartPt N a k σ P ω.1.1 ω.1.2
      let ln := fun ω : IΩ P T => chartLn N a k σ P ω.1.1 ω.1.2
      (∀ b ∈ R.image g, σ ^ κ * ((G.filter (fun ω => g ω = b)).card : ℝ) ≤
        (R.filter (fun ω => g ω = b)).card) →
      (∀ b ∈ R.image g, ∀ j ≤ t, ∀ c : Fin 2 → ℤ,
        (((R.filter (fun ω => g ω = b)).filter
          (fun ω => blockGrid J j (pt ω) = c)).card : ℝ) ≤
          2 * Real.exp (-(H j - I - E)) * (R.filter (fun ω => g ω = b)).card) →
      (∀ j ≤ t, 0 < A j) →
      (∀ b ∈ R.image g, ∀ j ≤ t, ∀ y ∈ (G.filter (fun ω => g ω = b)).image pt, ∀ z : Plane,
        (((G.filter (fun ω => g ω = b)).filter
          (fun ω => pt ω = y ∧ dist (ln ω) z ≤ 2 * mesh J j)).card : ℝ) ≤
          A j * ((G.filter (fun ω => g ω = b)).filter (fun ω => pt ω = y)).card) →
      (∀ j ≤ t, 16 * ((386 * σ ^ (-(2 * κ))) * A j / σ ^ (τ + 2 * κ)) ≤
        (8 * σ) ^ (-η) * (mesh J j) ^ β) →
      ∃ (Q : IΩ P T → Finset Plane) (m₁ : IΩ P T → ℕ)
        (W : IΩ P T → Plane → Finset Plane) (qb : IΩ P T → IΩ P T → ℝ),
      ∀ b ∈ R.image g,
        RegularSource (8 * σ) η 0 0 J v (Q b) (m₁ b) (W b) ∧
        (∀ ω, 0 ≤ qb b ω) ∧ (∑ ω, qb b ω = 1) ∧
        (∀ ω, qb b ω ≤ σ ^ (-(τ + 2 * κ)) *
          atomLaw (R.filter (fun ω => g ω = b)) ω) ∧
        (∀ y l : Plane, fiberMass (qb b) (fun ω => (pt ω, ln ω)) (y, l) =
          if y ∈ Q b ∧ l ∈ W b y then 1 / ((m₁ b : ℝ) * (Q b).card) else 0) ∧
        (∀ j ≤ t, H j - I - (E + Real.log 2 + (τ + 2 * κ) * Real.log (1 / σ)) ≤
          Real.log (((Q b).image (blockGrid J j)).card : ℝ)) ∧
        (∀ y ∈ Q b, ∀ j ≤ t,
          ((((W b) y).image (blockGrid J 0)).card : ℝ) ≤
            (8 * σ) ^ (-η) * (mesh J j) ^ β * (((W b) y).image (blockGrid J j)).card) := by
  obtain ⟨J, hJ, D, hD, hD1, hfamily⟩ := exists_certified_actual_tube_source hC hτ hτ1 hκ
  refine ⟨J, hJ, D, hD, hD1, ?_⟩
  intro σ hσ hσD
  obtain ⟨v, hscale, hprev, hchoice⟩ := hfamily σ hσ hσD
  refine ⟨v, hscale, hprev, ?_⟩
  intro N a k ρ P T hΩ G R H A I E η β t hcard hRG hwidth hchart hinc hη hδ1 ht
  haveI := hΩ
  dsimp only
  intro hlarge hpoint hA hball hbudget
  let g := tubeObservation N a k P T
  let pt := fun ω : IΩ P T => chartPt N a k σ P ω.1.1 ω.1.2
  let ln := fun ω : IΩ P T => chartLn N a k σ P ω.1.1 ω.1.2
  have hex : ∀ b : IΩ P T, ∃ (Q : Finset Plane) (m₁ : ℕ)
      (W : Plane → Finset Plane) (q : IΩ P T → ℝ), b ∈ R.image g →
      RegularSource (8 * σ) η 0 0 J v Q m₁ W ∧
      (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω = 1) ∧
      (∀ ω, q ω ≤ σ ^ (-(τ + 2 * κ)) * atomLaw (R.filter (fun ω => g ω = b)) ω) ∧
      (∀ y l : Plane, fiberMass q (fun ω => (pt ω, ln ω)) (y, l) =
        if y ∈ Q ∧ l ∈ W y then 1 / ((m₁ : ℝ) * Q.card) else 0) ∧
      (∀ j ≤ t, H j - I - (E + Real.log 2 + (τ + 2 * κ) * Real.log (1 / σ)) ≤
        Real.log ((Q.image (blockGrid J j)).card : ℝ)) ∧
      (∀ y ∈ Q, ∀ j ≤ t,
        (((W y).image (blockGrid J 0)).card : ℝ) ≤
          (8 * σ) ^ (-η) * (mesh J j) ^ β * ((W y).image (blockGrid J j)).card) := by
    intro b
    by_cases hb : b ∈ R.image g
    · let G₀ := G.filter (fun ω => g ω = b)
      let R₀ := R.filter (fun ω => g ω = b)
      have hR₀ : R₀.Nonempty := by
        obtain ⟨ω, hω, he⟩ := mem_image.mp hb
        exact ⟨ω, mem_filter.mpr ⟨hω, he⟩⟩
      have hsub : R₀ ⊆ G₀ := filter_subset_filter _ hRG
      have hG₀ : G₀.Nonempty := hR₀.mono hsub
      have hcard₀ : (G₀.card : ℝ) ≤ σ ^ (-C) :=
        (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hcard
      obtain ⟨Q, m₁, W, q, hsrc, hq, hq1, hqdom, _, hpush, hpointQ, hpencil⟩ :=
        hchoice N a k ρ P G₀ R₀ (fun ω => ω.1.1) (fun ω => ω.1.2) H A I E η β t
          hG₀ hcard₀ hsub (hlarge b hb) hwidth hchart
          (fun ω hω => (mem_incPairs.mp ω.2).1)
          (fun ω hω => hinc ω.1.1 (mem_incPairs.mp ω.2).1 ω.1.2 (mem_incPairs.mp ω.2).2)
          hη hδ1 ht (hpoint b hb) hA (hball b hb) hbudget
      exact ⟨Q, m₁, W, q, fun _ => ⟨hsrc, hq, hq1, hqdom, hpush, hpointQ, hpencil⟩⟩
    · exact ⟨∅, 0, fun _ => ∅, fun _ => 0, fun hh => False.elim (hb hh)⟩
  choose Q m₁ W qb hcert using hex
  exact ⟨Q, m₁, W, qb, hcert⟩

end Submission.Obl.br3_ren_wang.WeightedChart
