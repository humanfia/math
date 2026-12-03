-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/FullProfileSelection.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.LargePhysicalPruning
import Submission.Obl.br3_ren_wang.WeightedChart.ReferencePencilEvent
import Submission.Obl.br3_ren_wang.WeightedChart.OriginalInformationBins
import Submission.Obl.br3_ren_wang.WeightedChart.PointProfileTransport

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3ChartChain
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos mesh_mono)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open MI SupercriticalChart.Chart
open scoped Classical

/-- A complete selection on the ORIGINAL incidences: long pencil rows,
one original information bin, ALL full-profile point caps, and large
reference-tube fractions on ONE retained event. Its global fraction is
fixed before the grids and sources; only explicit scalar loss budgets
are required. No selected chart or information bound is assumed. -/
theorem uniform_full_profile_tube_selection_of_matched_tail {γ α ε εbin : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hα1 : α < 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily)
    (hε : 0 < ε) (hεbin : 0 < εbin) :
    let θ₀ : ℝ := 1 / (32 * (⌊10 / εbin⌋₊ + 1 : ℕ))
    ∃ η ζ : ℝ, 0 < η ∧ 0 < ζ ∧
      ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (s₀ d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 ≤ s₀ → s₀ ≤ 1 → d ≤ 2 → Supercritical.Source ρ η s₀ d N n P m T →
      ∀ (_ : Nonempty (IΩ P T)) (a₀ k J qL t : ℕ) (σ β A θrow κ : ℝ),
      qL ≤ n → ρ ≤ mesh N qL → a₀ + k ≤ qL →
      0 < σ → ρ / (4 * twidth N a₀ k) ≤ σ → ρ ≤ twidth N a₀ k → σ ≤ mesh J t →
      0 ≤ β → 1 ≤ A → 0 < θrow → 7 * θrow ≤ 1 / 2 →
      σ ^ κ ≤ θ₀ → ((t : ℝ) + 1) * ρ ^ ζ ≤ θ₀ →
      (∀ x ∈ P, ∀ u ≤ k,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N u) ^ α * ((T x).image (blockGrid N u)).card) →
      (∀ x ∈ P, ∀ j ≤ t, 2 ≤ J * j →
        (((T x).image (blockGrid N k)).card : ℝ) ≤
          A * (mesh N (pencilParentLevel N k J j - k)) ^ β *
            ((T x).image (blockGrid N (pencilParentLevel N k J j))).card) →
      let g := tubeObservation N a₀ k P T
      let pt := fun ω : IΩ P T => chartPt N a₀ k σ P ω.1.1 ω.1.2
      let ln := fun ω : IΩ P T => chartLn N a₀ k σ P ω.1.1 ω.1.2
      let H := fun j => Real.log (((P.image (blockGrid N (chartParentLevel N a₀ k qL J j))).card : ℝ)) -
        Real.log (((P.image (blockGrid N a₀)).card : ℝ)) +
        originalWindowProfile N P (α / 2 - γ) (chartParentLevel N a₀ k qL J j) k
      ∃ (G R : Finset (IΩ P T)) (I : ℝ), R ⊆ G ∧
        θ₀ * ((P.card : ℝ) * m) ≤ R.card ∧ (G.card : ℝ) ≤ (P.card : ℝ) * m ∧
        (∀ ω ∈ R, I - εbin * Real.log (1 / ρ) ≤
          originalObservationLogRatio (fun _ : IΩ P T => unif P m) g (cLab N qL P T) (cLab N a₀ P T) ω ∧
          originalObservationLogRatio (fun _ : IΩ P T => unif P m) g (cLab N qL P T) (cLab N a₀ P T) ω ≤ I) ∧
        (∀ b ∈ R.image g, σ ^ κ * ((G.filter (fun ω => g ω = b)).card : ℝ) ≤
          (R.filter (fun ω => g ω = b)).card) ∧
        (∀ b ∈ R.image g, ∀ j ≤ t, ∀ c : Fin 2 → ℤ,
          (((R.filter (fun ω => g ω = b)).filter
            (fun ω => blockGrid J j (pt ω) = c)).card : ℝ) ≤
              2 * Real.exp (-(H j - I - ε * Real.log (1 / ρ))) * (R.filter (fun ω => g ω = b)).card) ∧
        (∀ b ∈ G.image g, ∀ j ≤ t, ∀ y z : Plane,
          (((G.filter (fun ω => g ω = b)).filter
            (fun ω => pt ω = y ∧ dist (ln ω) z ≤ 2 * mesh J j)).card : ℝ) ≤
              ((28 * A / θrow) * ((2 : ℝ) ^ (N + 2)) ^ β * (mesh J j) ^ β) *
                (((G.filter (fun ω => g ω = b)).filter (fun ω => pt ω = y)).card : ℝ)) := by
  dsimp only
  let B : ℝ := (⌊10 / εbin⌋₊ + 1 : ℕ)
  let θ₀ : ℝ := 1 / (32 * B)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hθ₀ : 0 < θ₀ := by dsimp only [θ₀]; positivity
  obtain ⟨η₁, ζ, hη₁, hζ, hfamily⟩ :=
    uniform_large_physical_chart_caps hγ hα hα1 hbase hend hε
  let η := min η₁ 1
  have hη : 0 < η := lt_min hη₁ zero_lt_one
  refine ⟨η, ζ, hη, hζ, ?_⟩
  intro N hN
  obtain ⟨Δ, hΔ, hchoice⟩ := hfamily N hN
  refine ⟨Δ, hΔ, ?_⟩
  intro ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 hd src hΩ
    a₀ k J qL t σ β A θrow κ hqn hρq hlength hσ hchart hwidth hσt
    hβ hA hθrow hrowBudget htubeBudget hlevelsBudget hprefix htail
  haveI := hΩ
  let g := tubeObservation N a₀ k P T
  let pt := fun ω : IΩ P T => chartPt N a₀ k σ P ω.1.1 ω.1.2
  let H := fun j => Real.log (((P.image (blockGrid N (chartParentLevel N a₀ k qL J j))).card : ℝ)) -
    Real.log (((P.image (blockGrid N a₀)).card : ℝ)) +
    originalWindowProfile N P (α / 2 - γ) (chartParentLevel N a₀ k qL J j) k
  let D := (P.card : ℝ) * m
  have hD : 0 < D := mul_pos (Nat.cast_pos.mpr src.cfg.1.card_pos)
    (Nat.cast_pos.mpr src.cfg.2.2.2.2.1)
  have hkn : k ≤ n := by omega
  obtain ⟨G, hGsize, hball⟩ := exists_large_reference_pencil_caps_of_matched_tail src.regular
    hN hρ hσ hβ hA hθrow (by linarith only [hrowBudget]) hchart hσt hscale hkn hwidth htail
  have hGcard : (G.card : ℝ) ≤ D := by
    have hh : (G.card : ℝ) ≤ ((univ : Finset (IΩ P T)).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card (subset_univ G))
    simpa only [card_univ, Fintype.card_coe,
      card_incPairs (fun x hx => (src.cfg.2.2.2.2.2 x hx).1), Nat.cast_mul, D] using hh
  have hGhalf : D / 2 ≤ G.card := by
    have hh := mul_le_mul_of_nonneg_right hrowBudget hD.le
    change (1 - 7 * θrow) * D ≤ G.card at hGsize
    linarith only [hh, hGsize]
  have hG : G.Nonempty := card_pos.mp (Nat.cast_pos.mp ((half_pos hD).trans_le hGhalf))
  obtain ⟨E, I, hEG, hEsize, hclass⟩ := exists_large_original_information_bin src hρ hρ1
    (min_le_right _ _) hs₀1 hd hεbin G hG g (cLab N qL P T) (cLab N a₀ P T)
  have hElarge : 8 * θ₀ * D ≤ E.card := by
    calc
      _ = (D / 2) / (2 * B) := by dsimp only [θ₀]; field_simp; ring
      _ ≤ (G.card : ℝ) / (2 * B) := div_le_div_of_nonneg_right hGhalf (by positivity)
      _ ≤ _ := hEsize
  have hsrc₁ := src.regular.mono_eta hρ hρ1.le (min_le_left η₁ 1)
  have hprefix₁ : ∀ x ∈ P, ∀ u ≤ k,
      (((T x).image (blockGrid N 0)).card : ℝ) ≤
        ρ ^ (-η₁) * (mesh N u) ^ α * ((T x).image (blockGrid N u)).card := by
    intro x hx u hu
    apply (hprefix x hx u hu).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by dsimp only [η]; linarith only [min_le_left η₁ 1]))
      (Real.rpow_nonneg (mesh_pos N u).le _)) (Nat.cast_nonneg _)
  let S := range (t + 1)
  obtain ⟨R, hRE, hRsize, hrows, hcaps⟩ := hchoice
    ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 hsrc₁ hΩ G E I (σ ^ κ) hEG
    (Real.rpow_nonneg hσ.le _) a₀ k J qL σ S hqn hρq hσ hlength
    (fun j hj => hσt.trans (mesh_mono J (Nat.le_of_lt_succ (mem_range.mp hj))))
    hprefix₁ (fun ω hω => (hclass ω hω).2)
  have hlevelLoss : (S.card : ℝ) * ρ ^ ζ * P.card * m ≤ θ₀ * D := by
    calc
      _ = (((t : ℝ) + 1) * ρ ^ ζ) * D := by
        dsimp only [S, D]
        rw [card_range, Nat.cast_add, Nat.cast_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlevelsBudget hD.le
  have htubeLoss : σ ^ κ * (G.card : ℝ) ≤ θ₀ * D :=
    mul_le_mul htubeBudget hGcard (Nat.cast_nonneg _) hθ₀.le
  have hRlarge : θ₀ * D ≤ R.card := by
    have hθD := mul_nonneg hθ₀.le hD.le
    linarith only [hRsize, hElarge, hlevelLoss, htubeLoss, hθD]
  refine ⟨G, R, I, hRE.trans hEG, hRlarge, hGcard,
    (fun ω hω => hclass ω (hRE hω)), ?_, ?_, hball⟩
  · intro b hb
    have hRb : (R.filter (fun ω => g ω = b)).Nonempty := by
      obtain ⟨ω, hω, he⟩ := mem_image.mp hb
      exact ⟨ω, mem_filter.mpr ⟨hω, he⟩⟩
    exact (hrows b hRb).1
  · intro b hb j hj c
    have hraw := point_cap_of_canonical_joint_cap R g (fun ω => blockGrid J j (pt ω))
      (δ := 2 * Real.exp (-(H j - I - ε * Real.log (1 / ρ)))) (by positivity) (by
        intro ω hω
        have hh := hcaps ω hω j (mem_range.mpr (Nat.lt_succ_of_le hj))
        convert hh using 1 <;> congr 2 <;> ext v <;>
          simp only [mem_filter] <;> rfl)
    exact hraw b c

/-- A complete selection on the ORIGINAL incidences: long pencil rows,
one original information bin, ALL full-profile point caps, and large
reference-tube fractions on ONE retained event. Its global fraction is
fixed before the grids and sources; only explicit scalar loss budgets
are required. No selected chart or information bound is assumed. -/
theorem uniform_full_profile_tube_selection {γ α ε εbin : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hα1 : α < 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily)
    (hε : 0 < ε) (hεbin : 0 < εbin) :
    let θ₀ : ℝ := 1 / (32 * (⌊10 / εbin⌋₊ + 1 : ℕ))
    ∃ η ζ : ℝ, 0 < η ∧ 0 < ζ ∧
      ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (s₀ d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 ≤ s₀ → s₀ ≤ 1 → d ≤ 2 → Supercritical.Source ρ η s₀ d N n P m T →
      ∀ (_ : Nonempty (IΩ P T)) (a₀ k J qL t : ℕ) (σ β A θrow κ : ℝ),
      qL ≤ n → ρ ≤ mesh N qL → a₀ + k ≤ qL →
      0 < σ → ρ / (4 * twidth N a₀ k) ≤ σ → ρ ≤ twidth N a₀ k → σ ≤ mesh J t →
      0 ≤ β → 1 ≤ A → 0 < θrow → 7 * θrow ≤ 1 / 2 →
      σ ^ κ ≤ θ₀ → ((t : ℝ) + 1) * ρ ^ ζ ≤ θ₀ →
      (∀ x ∈ P, ∀ u ≤ k,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N u) ^ α * ((T x).image (blockGrid N u)).card) →
      (∀ x ∈ P, ∀ u : ℕ, k ≤ u → a₀ + u ≤ n →
        (((T x).image (blockGrid N k)).card : ℝ) ≤
          A * (mesh N (u - k)) ^ β * ((T x).image (blockGrid N u)).card) →
      let g := tubeObservation N a₀ k P T
      let pt := fun ω : IΩ P T => chartPt N a₀ k σ P ω.1.1 ω.1.2
      let ln := fun ω : IΩ P T => chartLn N a₀ k σ P ω.1.1 ω.1.2
      let H := fun j => Real.log (((P.image (blockGrid N (chartParentLevel N a₀ k qL J j))).card : ℝ)) -
        Real.log (((P.image (blockGrid N a₀)).card : ℝ)) +
        originalWindowProfile N P (α / 2 - γ) (chartParentLevel N a₀ k qL J j) k
      ∃ (G R : Finset (IΩ P T)) (I : ℝ), R ⊆ G ∧
        θ₀ * ((P.card : ℝ) * m) ≤ R.card ∧ (G.card : ℝ) ≤ (P.card : ℝ) * m ∧
        (∀ ω ∈ R, I - εbin * Real.log (1 / ρ) ≤
          originalObservationLogRatio (fun _ : IΩ P T => unif P m) g (cLab N qL P T) (cLab N a₀ P T) ω ∧
          originalObservationLogRatio (fun _ : IΩ P T => unif P m) g (cLab N qL P T) (cLab N a₀ P T) ω ≤ I) ∧
        (∀ b ∈ R.image g, σ ^ κ * ((G.filter (fun ω => g ω = b)).card : ℝ) ≤
          (R.filter (fun ω => g ω = b)).card) ∧
        (∀ b ∈ R.image g, ∀ j ≤ t, ∀ c : Fin 2 → ℤ,
          (((R.filter (fun ω => g ω = b)).filter
            (fun ω => blockGrid J j (pt ω) = c)).card : ℝ) ≤
              2 * Real.exp (-(H j - I - ε * Real.log (1 / ρ))) * (R.filter (fun ω => g ω = b)).card) ∧
        (∀ b ∈ G.image g, ∀ j ≤ t, ∀ y z : Plane,
          (((G.filter (fun ω => g ω = b)).filter
            (fun ω => pt ω = y ∧ dist (ln ω) z ≤ 2 * mesh J j)).card : ℝ) ≤
              ((28 * A / θrow) * ((2 : ℝ) ^ (N + 2)) ^ β * (mesh J j) ^ β) *
                (((G.filter (fun ω => g ω = b)).filter (fun ω => pt ω = y)).card : ℝ)) := by
  dsimp only
  obtain ⟨η, ζ, hη, hζ, hfamily⟩ :=
    uniform_full_profile_tube_selection_of_matched_tail hγ hα hα1 hbase hend hε hεbin
  refine ⟨η, ζ, hη, hζ, ?_⟩
  intro N hN
  obtain ⟨Δ, hΔ, hchoice⟩ := hfamily N hN
  refine ⟨Δ, hΔ, ?_⟩
  intro ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 hd src hΩ
    a₀ k J qL t σ β A θrow κ hqn hρq hlength hσ hchart hwidth hσt
    hβ hA hθrow hrowBudget htubeBudget hlevelsBudget hprefix htail
  apply hchoice ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 hd src hΩ
    a₀ k J qL t σ β A θrow κ hqn hρq hlength hσ hchart hwidth hσt
    hβ hA hθrow hrowBudget htubeBudget hlevelsBudget hprefix
  intro x hx j hj hbits
  have hgeom := pencilParentLevel_geometry (k := k) hN hbits
  have hhorizon := pencilParentLevel_fine_horizon hN hbits hρ hchart
    (hσt.trans (mesh_mono J hj)) hscale
  exact htail x hx (pencilParentLevel N k J j) hgeom.1 hhorizon.2.le

end Submission.Obl.br3_ren_wang.WeightedChart
