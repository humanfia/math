import Mathlib
import ChallengeDeps
import Submission.Lib.RankedDilation
import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.ResidueSampling
import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.RankGraph
/-! A common ordinary rank gives two positive sets of residues with strictly ordered
ranks. On a positive part of the first set, one shift takes the doubled phase into
the second. Comparing the two rank windows along that shift gives the bound on
every positive real layer up to a single null set. -/

open Submission.Lib.RankedDilation
open Filter MeasureTheory ProbabilityTheory Set

namespace Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues

private theorem weights_on_ordered_bins {m : Model} {e : Bool → ℕ → ℕ}
    (he : AvoidingPartition e) (hm : m.Full e) {s : Phase} (hs : s ∈ shiftGroup m)
    {c : Bool} {B : Set Phase} (hB : MeasurableSet B) {R : Phase → ℝ} (hR : Measurable R)
    (hgraph : ∀ᵐ u ∂(m.law : Measure Entry), u.2.1 = c → project m.ordinaryCoordinate u.1.2 ∈ B →
      u.2.2 = R (project m.ordinaryCoordinate u.1.2))
    (a b d : ℚ) {G : Set Phase} (hG : ∀ᵐ p ∂m.haar, p ∈ G) :
    ∀ᵐ v ∂m.haar, let w := (2 : ℕ) • v - s
      v ∈ G ∧ w ∈ G ∧ (project m.ordinaryCoordinate v ∈ B ∩ R ⁻¹' Ioo (a : ℝ) b →
        project m.ordinaryCoordinate w ∈ B ∩ R ⁻¹' Ioo (b : ℝ) d →
          ∀ᵐ x ∂expMeasure 1, weight m.law m.haar c (x, v) +
            weight m.law m.haar c (2*x, w) ≤ 1) := by
  let base := (expMeasure 1).prod m.haar
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let π := project m.ordinaryCoordinate
  let A := B ∩ R ⁻¹' Ioo (a : ℝ) b
  let D := B ∩ R ⁻¹' Ioo (b : ℝ) d
  obtain ⟨hq, hcomp⟩ := compare_windows_at_shift he hm hs c
  have hbins (lo hi : ℚ) : ∀ᵐ u ∂base, 0 < lo → u.1 ∈ Ioo (lo : ℝ) hi →
      2*u.1 ∈ Ioo (lo : ℝ) hi → π u.2 ∈ A → π (anchorAffine s u).2 ∈ D →
        weight m.law m.haar c u + weight m.law m.haar c (anchorAffine s u) ≤ 1 := by
    by_cases hlo : 0 < lo
    · let first : Label := ⟨c, lo, hi, a, b⟩
      let last : Label := ⟨c, lo, hi, b, d⟩
      filter_upwards [hcomp first last rfl rfl hlo le_rfl,
        density_on_rank_graph hB hR hgraph first rfl,
        hq.ae (density_on_rank_graph hB hR hgraph last rfl)] with u hu h₁ h₂ _ hx hy hv hw
      have hpos : (0 : ℝ) < lo := by exact_mod_cast hlo
      rwa [h₁ (hpos.trans hx.1) hx hv.1 hv.2, h₂ (hpos.trans hy.1) hy hw.1 hw.2] at hu
    · exact Eventually.of_forall fun _ h ↦ (hlo h).elim
  have hpos : ∀ᵐ x ∂expMeasure 1, 0 < x := by
    rw [expMeasure_eq_withDensity]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  have hg : ∀ᵐ u ∂base, u.2 ∈ G := Measure.quasiMeasurePreserving_snd.ae hG
  have hbase : ∀ᵐ u ∂base, u.2 ∈ G ∧ (anchorAffine s u).2 ∈ G ∧
      (π u.2 ∈ A → π (anchorAffine s u).2 ∈ D →
        weight m.law m.haar c u + weight m.law m.haar c (anchorAffine s u) ≤ 1) := by
    filter_upwards [hg, hq.ae hg, Measure.quasiMeasurePreserving_fst.ae hpos,
      ae_all_iff.mpr fun lo ↦ ae_all_iff.mpr (hbins lo)] with u hv hw hx hb
    obtain ⟨lo, hlo, hlx⟩ := exists_rat_btwn hx
    obtain ⟨hi, hhi⟩ := exists_rat_gt (2*u.1)
    exact ⟨hv, hw, hb lo hi (by exact_mod_cast hlo) ⟨hlx, by linarith⟩ ⟨by linarith, hhi⟩⟩
  have hswap := (Measure.measurePreserving_swap (μ := m.haar) (ν := expMeasure 1)).quasiMeasurePreserving.ae hbase
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with v hv
  obtain ⟨x, hvG, hwG, _⟩ := hv.exists
  exact ⟨hvG, hwG, fun hA hD ↦ hv.mono fun _ hu ↦ hu.2.2 hA hD⟩

end Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues

open Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues

theorem Submission.E197.exists_doubled_weight_bound_on_common_residues : ∀ (e : Bool → ℕ → ℕ) (m : Submission.Lib.RankedDilation.Model), Submission.Lib.RankedDilation.AvoidingPartition e → Submission.Lib.RankedDilation.Model.Full m e → ∀ (c : Bool) (B : Set Submission.Lib.RankedDilation.Phase), MeasurableSet B → 0 < m.ordinaryHaar B → B ⊆ Submission.Lib.RankedDilation.common (Submission.Lib.RankedDilation.projectLaw m.ordinaryCoordinate m.law) m.ordinaryHaar c Set.univ → ∀ G : Set Submission.Lib.RankedDilation.Phase, (∀ᵐ p ∂m.haar, p ∈ G) → ∃ v ∈ G, ∃ w ∈ G, Submission.Lib.RankedDilation.project m.ordinaryCoordinate v ∈ B ∧ Submission.Lib.RankedDilation.project m.ordinaryCoordinate w ∈ B ∧ ∀ᵐ x ∂ProbabilityTheory.expMeasure 1, Submission.Lib.RankedDilation.weight m.law m.haar c (x, v) + Submission.Lib.RankedDilation.weight m.law m.haar c (2 * x, w) ≤ 1 := by
  intro e m he hm c B hB hpos hcommon G hG
  obtain ⟨R, hR, hn, hgraph⟩ := ordinary_graph hm.1 c hB hcommon
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  obtain ⟨a, b, d, ha, hd⟩ := ordered_rank_bins hpos hR hn
  obtain ⟨s, hs, hhit⟩ := exists_shift_hitting hm.1 (hB.inter (hR measurableSet_Ioo)) ha
    (hB.inter (hR measurableSet_Ioo)) hd
  obtain ⟨v, ⟨hv, hw⟩, hvG, hwG, hweight⟩ := (hhit.and_eventually
    (weights_on_ordered_bins he hm hs hB hR hgraph a b d hG)).exists
  exact ⟨v, hvG, (2 : ℕ) • v - s, hwG, hv.1, hw.1, hweight hv hw⟩
