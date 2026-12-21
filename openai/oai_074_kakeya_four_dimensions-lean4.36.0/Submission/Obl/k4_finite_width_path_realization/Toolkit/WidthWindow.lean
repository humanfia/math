/- Adapted from same-tree o119, session x0401, commit 19d6f4b3eda81f6d7228948a9996d889733ab672,
   Submission/Obl/k4_finite_width_critical_contradiction/WidthWindow.lean (namespace renamed; any
   earlier provenance is kept below). -/
import Submission.Obl.k4_finite_width_path_realization.Toolkit.WidthSelection

/-! Homogeneous width windows for true terminal systems. -/

namespace Submission.Obl.k4_finite_width_path_realization

open MeasureTheory Filter

theorem twice_inverse_rpow_le {N ρ δ : ℝ} (hN : 1 ≤ N)
    (hδ : δ ≤ ρ / 2) (hroot : 2 ≤ N ^ (ρ / 2)) :
    (N ^ ρ)⁻¹ + (N ^ ρ)⁻¹ ≤ (N ^ δ)⁻¹ := by
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  calc
    (N ^ ρ)⁻¹ + (N ^ ρ)⁻¹ = 2 * N ^ (-ρ) := by rw [Real.rpow_neg hN0.le]; ring
    _ ≤ N ^ (ρ / 2) * N ^ (-ρ) :=
      mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hN0.le _)
    _ = N ^ (-(ρ / 2)) := by
      rw [← Real.rpow_add hN0]
      congr 1
      ring
    _ ≤ N ^ (-δ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    _ = (N ^ δ)⁻¹ := Real.rpow_neg hN0.le _

/-- An attainable lower narrowness and a forbidden upper narrowness give true
terminal systems with every chart in that width window. The format bounds
precede every requested slack tolerance. -/
theorem terminal_width_window {p : Data} (hp : p.Valid)
    {h₀ h₁ w₀ w₁ : ℝ} (hgap : h₀ < h₁)
    (hlower : NarrowTerminal p h₀ w₀) (hupper : ¬ NarrowTerminal p h₁ w₁) :
    ∃ M D : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop, ∃ a : Atlas p k,
      1 ≤ a.κ ∧ p.K k ≤ a.κ ∧ a.κ ≤ p.N k ^ ε ∧
      (2 : ℝ) ^ a.T ≤ p.N k ^ h₁ ∧
      (∀ b, p.N k ^ (-w₁) < |Matrix.det (a.Q b)| * (4 : ℝ) ^ a.T ∧
        |Matrix.det (a.Q b)| * (4 : ℝ) ^ a.T ≤ p.N k ^ (-w₀ + ε)) ∧
      a.TrueAt M D p.L := by
  classical
  obtain ⟨M, D, hcharts⟩ := hlower
  obtain ⟨ε₀, hε₀, hguard⟩ := (not_narrowTerminal_iff p h₁ w₁).mp hupper M D
  refine ⟨M, D, fun ε hε => ?_⟩
  let ρ := min ε ε₀
  have hρ : 0 < ρ := lt_min hε hε₀
  have hρε : ρ ≤ ε := min_le_left _ _
  have hρε₀ : ρ ≤ ε₀ := min_le_right _ _
  let δ := min (ρ / 2) ((h₁ - h₀) / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by linarith)
  have hδρ : δ ≤ ρ / 2 := min_le_left _ _
  have hδε : δ ≤ ε := le_trans (by dsimp [δ]; linarith [min_le_left (ρ / 2) ((h₁ - h₀) / 2)]) hρε
  have htime : h₀ + δ ≤ h₁ := by
    have := min_le_right (ρ / 2) ((h₁ - h₀) / 2)
    dsimp [δ]
    linarith
  have hlarge : ∀ᶠ k in atTop, 2 ≤ p.N k ^ (ρ / 2) :=
    ((tendsto_rpow_atTop (by positivity : 0 < ρ / 2)).comp hp.2.1).eventually
      (eventually_ge_atTop 2)
  apply ((hcharts δ hδ).and_eventually (hguard.and hlarge)).mono
  intro k hk
  obtain ⟨a, hκ, hK, hκN, hT, hwidth, htrue⟩ := hk.1
  have hN : 1 ≤ p.N k := le_trans (by norm_num) (hp.N_ge k)
  have hN0 : 0 < p.N k := lt_of_lt_of_le zero_lt_one hN
  have hκpos : 0 < a.κ := lt_of_lt_of_le zero_lt_one hκ
  have hκρ : a.κ ≤ p.N k ^ ρ :=
    hκN.trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
  have hρN : p.N k ^ ρ ≤ p.N k ^ ε₀ :=
    Real.rpow_le_rpow_of_exponent_le hN hρε₀
  have hT₁ : (2 : ℝ) ^ a.T ≤ p.N k ^ h₁ :=
    hT.trans (Real.rpow_le_rpow_of_exponent_le hN htime)
  have hTguard : (2 : ℝ) ^ a.T ≤ p.N k ^ (h₁ + ε₀) :=
    hT₁.trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
  have hmass : ENNReal.ofReal (p.N k ^ ρ)⁻¹ + ENNReal.ofReal (p.N k ^ ρ)⁻¹ ≤ a.mass := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply (ENNReal.ofReal_le_ofReal (twice_inverse_rpow_le hN hδρ hk.2.2)).trans
    apply (ENNReal.ofReal_le_ofReal _).trans htrue.2.2.2
    simpa only [one_div] using one_div_le_one_div_of_le hκpos hκN
  obtain ⟨s, hs, hwide, hselected⟩ := wide_subatlas hp hk.2.1 hκ hK hκρ hρN
    hTguard htrue hmass
  let b := (a.restrictTo s).enlarge (p.N k ^ ρ)
  refine ⟨b, hκ.trans hκρ, hK.trans hκρ,
    Real.rpow_le_rpow_of_exponent_le hN hρε, hT₁, fun i => ?_, hselected⟩
  let e := s.orderEmbOfFin rfl
  have hi : e i ∈ s := s.orderEmbOfFin_mem rfl i
  change p.N k ^ (-w₁) < |Matrix.det (a.Q (e i))| * (4 : ℝ) ^ a.T ∧
    |Matrix.det (a.Q (e i))| * (4 : ℝ) ^ a.T ≤ p.N k ^ (-w₀ + ε)
  exact ⟨lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
      (hwide _ hi),
    (hwidth _).trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith))⟩

/-- A strict lower bound on the horizon also forces a lower time exponent on
these same width-selected systems, at the same fixed format. -/
theorem terminal_time_width_window {p : Data} (hp : p.Valid)
    {h h₀ h₁ w₀ w₁ : ℝ} (hh : h < horizon p) (hgap : h₀ < h₁)
    (hlower : NarrowTerminal p h₀ w₀) (hupper : ¬ NarrowTerminal p h₁ w₁) :
    ∃ M D : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop, ∃ a : Atlas p k,
      1 ≤ a.κ ∧ p.K k ≤ a.κ ∧ a.κ ≤ p.N k ^ ε ∧
      (p.N k ^ h < (2 : ℝ) ^ a.T ∧ (2 : ℝ) ^ a.T ≤ p.N k ^ h₁) ∧
      (∀ b, p.N k ^ (-w₁) < |Matrix.det (a.Q b)| * (4 : ℝ) ^ a.T ∧
        |Matrix.det (a.Q b)| * (4 : ℝ) ^ a.T ≤ p.N k ^ (-w₀ + ε)) ∧
      a.TrueAt M D p.L := by
  obtain ⟨M, D, hwindow⟩ := terminal_width_window hp hgap hlower hupper
  obtain ⟨ρ, hρ, hguard⟩ := finite_horizon_atlas_guard hp hh M D
  refine ⟨M, D, fun ε hε => ?_⟩
  apply ((hwindow (min ε ρ) (lt_min hε hρ)).and_eventually hguard).mono
  intro k hk
  obtain ⟨a, hκ, hK, hκN, hT, hwidth, htrue⟩ := hk.1
  have hN : 1 ≤ p.N k := le_trans (by norm_num) (hp.N_ge k)
  refine ⟨a, hκ, hK,
    hκN.trans (Real.rpow_le_rpow_of_exponent_le hN (min_le_left _ _)),
    ⟨hk.2 a hκ hK (hκN.trans
      (Real.rpow_le_rpow_of_exponent_le hN (min_le_right _ _))) htrue, hT⟩,
    fun b => ⟨(hwidth b).1, (hwidth b).2.trans ?_⟩, htrue⟩
  exact Real.rpow_le_rpow_of_exponent_le hN (by linarith [min_le_left ε ρ])

end Submission.Obl.k4_finite_width_path_realization
