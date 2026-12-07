import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Linewise
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Tolerances
import Submission.Obl.br3_rw_signed_point_cell_preparation
import Submission.Obl.br3_rw_folded_pencil_angle_preparation
import Submission.Obl.br3_rw_prepared_incidence_chart_assembly

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction

open Finset

theorem prepared_statement : Statement := by
  classical
  intro s d γ hs hs1 hds hγ hgap hγs HR HH h θ D₀ hh hθ hD₀
  let t := (d + s) / 2 - γ
  let b := d - t - γ / 10
  let g := s - γ / 10
  have hd : 0 < d := by linarith
  have hd2 : d ≤ 2 := by linarith
  have ht : 0 < t := by dsimp [t]; linarith
  have ht1 : t < 1 := by dsimp [t]; linarith
  have htd : t ≤ d := by dsimp [t]; linarith
  have hb : 0 < b := by dsimp [b, t]; linarith
  have hb1 : b ≤ 1 := by dsimp [b, t]; linarith
  have hg : 0 ≤ g := by dsimp [g]; linarith
  have hgs : g ≤ s := by dsimp [g]; linarith
  obtain ⟨ε, Dₐ, hε, hDₐ, assemble⟩ :=
    Submission.br3_rw_prepared_incidence_chart_assembly
      s d t b g h θ hs hs1.le hd hd2 ht ht1 hb hb1 hg hgs hh hθ
  obtain ⟨ηₚ, Dₚ, hηₚ, hDₚ, points⟩ :=
    Submission.br3_rw_signed_point_cell_preparation d ε hd hd2 hε
  obtain ⟨ηₐ, Dₑ, hηₐ, hDₑ, angles⟩ :=
    Submission.br3_rw_folded_pencil_angle_preparation s ε hs hs1.le hε
  obtain ⟨ηₗ, ξₗ, Dₗ, hηₗ, hξₗ, hDₗ, lines⟩ :=
    linewise_relation (t := t) HR hε hs.le hs1.le hd.le hd2 ht.le htd
  let η := min (ε / 2) (min (ηₗ / 2) (min (ηₚ / 2) (ηₐ / 2)))
  let ξ := min (ε / 2) (ξₗ / 2)
  have hη : 0 < η :=
    lt_min (half_pos hε) (lt_min (half_pos hηₗ)
      (lt_min (half_pos hηₚ) (half_pos hηₐ)))
  have hξ : 0 < ξ := lt_min (half_pos hε) (half_pos hξₗ)
  have hηε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hξε : ξ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hηηₗ : η ≤ ηₗ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (half_lt_self hηₗ).le
  have hηηₚ : η < ηₚ :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
      (half_lt_self hηₚ)
  have hηηₐ : η < ηₐ :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt
      (half_lt_self hηₐ)
  have hξξₗ : ξ ≤ ξₗ := (min_le_right _ _).trans (half_lt_self hξₗ).le
  let Dᵣ := min D₀ (min Dₐ (min Dₚ Dₑ))
  have hDᵣ : 0 < Dᵣ := lt_min hD₀ (lt_min hDₐ (lt_min hDₚ hDₑ))
  obtain ⟨δ, hδ, hδD, hδ1, P, m, T, hcfg, hlower, hfibers, hcount, hsupport⟩ :=
    HH ξ η (min Dₗ (Dᵣ * Dᵣ)) hξ hη (lt_min hDₗ (mul_pos hDᵣ hDᵣ))
  let r := Real.sqrt δ
  have hr : 0 < r := Real.sqrt_pos.mpr hδ
  have hrr : r * r = δ := Real.mul_self_sqrt hδ.le
  have hrD : r < Dᵣ := (Real.sqrt_lt' hDᵣ).mpr (by
    have := hδD.trans_le (min_le_right _ _)
    nlinarith)
  have hr1 : r < 1 := (Real.sqrt_lt' (show (0 : ℝ) < 1 by norm_num)).mpr (by
    simpa using hδ1)
  have hrD₀ : r < D₀ := hrD.trans_le (min_le_left _ _)
  have hrDₐ : r < Dₐ := hrD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrDₚ : r < Dₚ :=
    hrD.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrDₑ : r < Dₑ :=
    hrD.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hcfg' : IncidenceData (r * r) η s d P m T := by simpa only [hrr] using hcfg
  have hlower' : LowerPopulation (r * r) η d P := by simpa only [hrr] using hlower
  have hfibers' : ∀ x ∈ P, LowerPopulation (r * r) η s (T x) := by
    simpa only [hrr] using hfibers
  have hpoints : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∃ Q : Finset Plane, PreparedPoints d ε r σ P Q := by
    intro σ hσ
    exact points η r hη hηηₚ hr hrDₚ hr1 P hcfg'.1 hcfg'.2.2.2.1 hlower' σ hσ
  have hpencils : ∀ x : Plane, ∃ V : Finset Plane,
      x ∈ P → PreparedPencil s ε r (T x) V := by
    intro x
    by_cases hx : x ∈ P
    · obtain ⟨hcard, hbox, hsep, hnc, hinc⟩ := hcfg'.2.2.2.2.2 x hx
      have hne : (T x).Nonempty := card_pos.mp (by
        rw [hcard]
        exact hcfg'.2.2.2.2.1)
      obtain ⟨V, hV⟩ := angles η r hη hηηₐ hr hrDₑ hr1 x (T x) hne
        (hcfg'.2.1 x hx).1 hbox hsep hnc (hfibers' x hx) hinc
      exact ⟨V, fun _ => hV⟩
    · exact ⟨∅, fun hx' => False.elim (hx hx')⟩
  choose V hV using hpencils
  obtain ⟨W, hWT, hmass, hline⟩ := lines δ hδ
    (hδD.trans_le (min_le_left _ _)) P m T
    (incidenceData_mono_eta hδ hδ1.le hηηₗ hcfg)
    (lowerPopulation_mono_eta hδ hδ1.le hηηₗ hlower)
    (lineCount_mono_excess hδ hδ1.le hξξₗ hcount)
  have hlines : PreparedLines b ε r P m T W := by
    refine ⟨hWT, hmass, ?_⟩
    intro l hl z R hrR hR1
    have hR : 0 < R := hr.trans_le hrR
    calc
      _ ≤ δ ^ (-ε) * R ^ (d - t) * (P.filter (fun x => l ∈ W x)).card :=
        hline l hl z R hrR hR1
      _ ≤ (r * r) ^ (-ε) * R ^ b * (P.filter (fun x => l ∈ W x)).card := by
        rw [hrr]
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hδ.le _)
        apply Real.rpow_le_rpow_of_exponent_ge hR hR1
        dsimp [b]
        linarith
  refine ⟨r, hr, hrD₀, hr1, ?_⟩
  exact assemble η ξ r hη hηε hξ hξε hr hrDₐ hr1 P m T V W hcfg'
    (by simpa only [hrr] using hcount) (by simpa only [hrr] using hsupport)
    hpoints hV hlines

end Submission.Obl.br3_rw_small_slope_preprojection_extraction
