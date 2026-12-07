import Submission.Obl.br3_ren_wang.OriginalChainArrays

/-! Literal finite arrays give the actual controlled-middle certificates. -/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.ControlledWindowInformation

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
open WeightedChart

noncomputable def bChainArrayCost (H : ℕ) (h : ℕ → ℝ) (s γ r : ℝ)
    (a b oP oQ u v : ℕ) : ℝ :=
  arrayWindowCost h (s / 2 - γ) 0 a oP oQ + r * ((b : ℝ) - a) +
    arrayWindowCost h (s / 2 - γ) b H u v

/-- All natural head and tail cuts give their actual original infima. -/
theorem b_chain_array_cost_lower {N H a b : ℕ}
    (hab : a ≤ b) (hbH : b ≤ H) (P : Finset Plane)
    {h : ℕ → ℝ} {C s γ r G : ℝ}
    (hmatch : ∀ j ≤ H, h j = gridLogProfile N P j - C)
    (hgain : ∀ oP oQ u v : ℕ, oP ≤ oQ → oQ ≤ a → b ≤ u → u ≤ v → v ≤ H →
      G * H ≤ bChainArrayCost H h s γ r a b oP oQ u v) :
    G * ((N : ℝ) * Real.log 2) * H ≤
      originalWindowProfile N P (s / 2 - γ) 0 a +
        r * (((N : ℝ) * Real.log 2) * ((b : ℝ) - a)) +
        originalWindowProfile N P (s / 2 - γ) b (H - b) := by
  have haH := hab.trans hbH
  obtain ⟨o, ho, hov⟩ := exists_mem_eq_inf' (originalWindowCuts_nonempty 0 a)
    (fun q : ℕ × ℕ => originalWindowCost N P (s / 2 - γ) 0 (0 + a) q.1 q.2)
  obtain ⟨u, hu, huv⟩ := exists_mem_eq_inf' (originalWindowCuts_nonempty b (H - b))
    (fun q : ℕ × ℕ => originalWindowCost N P (s / 2 - γ) b (b + (H - b)) q.1 q.2)
  obtain ⟨hoprod, hopq⟩ := mem_filter.mp ho
  have hoqa := (mem_Icc.mp (mem_product.mp hoprod).2).2
  simp only [Nat.zero_add] at hoqa
  obtain ⟨huprod, huv'⟩ := mem_filter.mp hu
  have hbu := (mem_Icc.mp (mem_product.mp huprod).1).1
  have hvH := (mem_Icc.mp (mem_product.mp huprod).2).2
  rw [Nat.add_sub_of_le hbH] at hvH
  have hg := hgain o.1 o.2 u.1 u.2 hopq hoqa hbu huv' hvH
  have hh := array_window_cost_eq_original (k := s / 2 - γ) (b := a) P hmatch
    (Nat.zero_le H) ((hopq.trans hoqa).trans haH) (hoqa.trans haH)
  have ht := array_window_cost_eq_original (k := s / 2 - γ) (b := H) P hmatch
    hbH (huv'.trans hvH) hvH
  have hNlog : 0 ≤ (N : ℝ) * Real.log 2 := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hg hNlog
  unfold bChainArrayCost at hscaled
  rw [mul_add, mul_add, ← hh, ← ht] at hscaled
  change originalWindowProfile N P (s / 2 - γ) 0 a = _ at hov
  change originalWindowProfile N P (s / 2 - γ) b (H - b) = _ at huv
  simp only [Nat.zero_add] at hov
  rw [Nat.add_sub_of_le hbH] at huv
  rw [← hov, ← huv] at hscaled
  nlinarith only [hscaled]

/-- A true chord of the finite point array is the actual original chord;
its entire discrete control has exactly the same relative error. -/
theorem controlled_chord_of_original_array {N H a b : ℕ}
    (hab : a < b) (hbH : b ≤ H) (P : Finset Plane)
    {h : ℕ → ℝ} {C D ε : ℝ}
    (hmatch : ∀ j ≤ H, h j = gridLogProfile N P j - C)
    (hD : D * ((b : ℝ) - a) = h b - h a)
    (hchord : ∀ j : ℕ, a ≤ j → j ≤ b →
      |h j - h a - D * ((j : ℝ) - a)| ≤ ε * ((b : ℝ) - a)) :
    chordSlope (gridLogProfile N P) a b = D ∧
      ChordControlled (gridLogProfile N P) ε a b := by
  have ha := hmatch a (hab.le.trans hbH)
  have hb := hmatch b hbH
  have hslope : chordSlope (gridLogProfile N P) a b = D := by
    unfold chordSlope
    apply (div_eq_iff (sub_pos.mpr (Nat.cast_lt.mpr hab : (a : ℝ) < b)).ne').mpr
    nlinarith only [ha, hb, hD]
  refine ⟨hslope, ?_⟩
  intro j haj hjb
  rw [hslope]
  have hj := hmatch j (hjb.trans hbH)
  have heq : gridLogProfile N P j - gridLogProfile N P a = h j - h a := by
    nlinarith only [ha, hj]
  rw [heq]
  exact hchord j haj hjb

/-- Literal point arrays with a controlled middle and all natural-cut
gain give the actual BChainCostCertificate on the original point set. -/
theorem b_chain_certificate_of_original_array
    {N H a b : ℕ} (P : Finset Plane) (rate : ℝ → ℝ)
    {h : ℕ → ℝ} {C D ε lo hi s γ t g : ℝ}
    (hab : a < b) (hbH : b ≤ H) (hlength : g * H ≤ (b : ℝ) - a)
    (hmatch : ∀ j ≤ H, h j = gridLogProfile N P j - C)
    (hD : D * ((b : ℝ) - a) = h b - h a)
    (hchord : ∀ j : ℕ, a ≤ j → j ≤ b →
      |h j - h a - D * ((j : ℝ) - a)| ≤ ε * ((b : ℝ) - a))
    (hinterval : D ∈ Set.Icc lo hi)
    (hgain : ∀ oP oQ u v : ℕ, oP ≤ oQ → oQ ≤ a → b ≤ u → u ≤ v → v ≤ H →
      (t + g) * H ≤ bChainArrayCost H h s γ (rate D) a b oP oQ u v) :
    BChainCostCertificate rate ε lo hi s γ t g N H P := by
  obtain ⟨hslope, hcontrolled⟩ := controlled_chord_of_original_array hab hbH P hmatch hD hchord
  refine ⟨a, b, hab, hbH, hlength, hcontrolled, ?_, ?_⟩
  · simpa only [hslope] using hinterval
  · rw [hslope]
    exact b_chain_array_cost_lower hab.le hbH P hmatch hgain

end Submission.Obl.br3_ren_wang.ControlledWindowInformation
