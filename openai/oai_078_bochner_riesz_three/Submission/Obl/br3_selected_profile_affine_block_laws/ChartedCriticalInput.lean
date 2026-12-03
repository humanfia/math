/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ChartedCriticalInput.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit4cedd07.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ChartedCriticalInput.lean. Written in this workspace by x0559.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.UnitSlopeCharts
import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteCapTransforms
import Submission.Obl.br3_selected_profile_affine_block_laws.LevelBounds

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3RateModel Submission.Lib.BR3DepthProfiles Submission.Lib.BR3Transport
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

/-- Normalize the terminal frame before selecting any limiting profile.
The actual chart class has uniformly positive mass, the cap pays its
exact logarithmic mass shift, and the critical excess still tends to β. -/
theorem exists_critical_sequence_in_unit_chart {γ β m : ℝ}
    (F : CriticalSequence γ β m) (Hbase : FiniteBound γ β m) :
    ∃ G : CriticalSequence γ β m, ∀ n i j, 0 < (G.data n).p i j →
      |((G.data n).r j).im| ≤ |((G.data n).r j).re| := by
  let η := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hη (n : ℕ) : 0 < η n := by dsimp only [η]; positivity
  have hηlim : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let tag := fun k j => unitChartTag ((F.data k).r j)
  have hell := log_precision_tendsto F.precision_pos F.precision_tendsto
  have hcostlim : Tendsto (fun k => 4 * Real.log 2 / Real.log (1 / F.ρ k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hell
  have htagEntropy (k : ℕ) : Obs.ent (Function.uncurry (F.data k).p) (fun ω => tag k ω.2) ≤ Real.log 2 := by
    apply Obs.ent_le_log_of_card
      (fun ω : Fin (F.data k).n × Fin (F.data k).m => (F.data k).nonneg ω.1 ω.2)
      (by rw [Fintype.sum_prod_type]; exact (F.data k).prob) (fun ω => tag k ω.2)
    have hc := card_le_card (subset_univ
      ((univ.filter (fun ω : Fin (F.data k).n × Fin (F.data k).m => 0 < (F.data k).p ω.1 ω.2)).image
        (fun ω => tag k ω.2)))
    simpa only [card_univ, Fintype.card_bool, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hc
  have hev (n : ℕ) : ∀ᶠ k in atTop,
      β - η n / 8 ≤ (F.data k).excess ∧
      4 * Real.log 2 / Real.log (1 / F.ρ k) ≤ η n / 8 ∧
      ∀ D : Submission.Lib.BR3RateModel.FiniteCapData γ (F.ρ k) (F.a k), D.excess ≤ β + η n / 4 := by
    obtain ⟨ρ₀, hρ₀, Hρ⟩ := Hbase (η n / 4) (by positivity)
    have hp := F.precision_tendsto.eventually (gt_mem_nhds (lt_min hρ₀ zero_lt_one))
    have hs := F.excess_tendsto.eventually (lt_mem_nhds (show β - η n / 8 < β by linarith [hη n]))
    have he := hcostlim.eventually (gt_mem_nhds (show 0 < η n / 8 by positivity))
    filter_upwards [hp, hs, he] with k hk hs he
    exact ⟨hs.le, he.le, fun D => Hρ _ (F.precision_pos k) hk _ (F.aspect_pos k).le (F.aspect_le k) D⟩
  obtain ⟨φ, hφ, hcut⟩ := extraction_forall_of_eventually hev
  have hchoose (n : ℕ) : ∃ q, ∃ hq : 0 < fiberMass (Function.uncurry (F.data (φ n)).p)
      (fun ω => tag (φ n) ω.2) q,
      1 / (2 * (Fintype.card Bool : ℝ)) ≤ fiberMass (Function.uncurry (F.data (φ n)).p)
        (fun ω => tag (φ n) ω.2) q ∧
      β - η n ≤ (FiniteCapData.conditionColumn (F.data (φ n)) (tag (φ n)) q
        (F.precision_pos _) (F.precision_lt_one _) hq).excess := by
    apply FiniteCapData.exists_column_cell_near_excess (F.data (φ n)) (tag (φ n))
      (F.precision_pos _) (F.precision_lt_one _) (hη n) (hcut n).1
    · apply le_trans _ (hcut n).2.1
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (htagEntropy (φ n)) (by norm_num : (0 : ℝ) ≤ 4))
        (Real.log_pos ((one_lt_div (F.precision_pos _)).mpr (F.precision_lt_one _))).le
    · intro q hq
      exact (hcut n).2.2 _
  choose q hq hmass hlower using hchoose
  let D := fun n => FiniteCapData.conditionColumn (F.data (φ n)) (tag (φ n)) (q n)
    (F.precision_pos _) (F.precision_lt_one _) (hq n)
  let data := fun n => FiniteCapData.rotateUnit (D n) (unitChartRotation (q n)) (unitChartRotation_norm _)
  have hdLower (n : ℕ) : β - η n ≤ (data n).excess := by
    change β - η n ≤ (FiniteCapData.rotateUnit (D n) _ _).excess
    rw [FiniteCapData.rotateUnit_excess]
    exact hlower n
  have hdUpper (n : ℕ) : (data n).excess ≤ β + η n / 4 := (hcut n).2.2 _
  have hdLim : Tendsto (fun n => (data n).excess) atTop (𝓝 β) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n => β - η n) atTop (𝓝 β) by simpa only [sub_zero] using tendsto_const_nhds.sub hηlim)
      (show Tendsto (fun n => β + η n / 4) atTop (𝓝 β) by
        simpa only [zero_div, add_zero] using tendsto_const_nhds.add (hηlim.div_const 4)) hdLower hdUpper
  let G : CriticalSequence γ β m := {
    ρ := F.ρ ∘ φ
    a := F.a ∘ φ
    data := data
    precision_pos := fun n => F.precision_pos _
    precision_lt_one := fun n => F.precision_lt_one _
    precision_tendsto := F.precision_tendsto.comp hφ.tendsto_atTop
    aspect_pos := fun n => F.aspect_pos _
    aspect_le := fun n => F.aspect_le _
    aspect_tendsto := F.aspect_tendsto.comp hφ.tendsto_atTop
    excess_tendsto := hdLim }
  refine ⟨G, ?_⟩
  intro n i j hij
  have htag := FiniteCapData.conditionColumn_positive_tag (F.data (φ n)) (tag (φ n)) (q n)
    (F.precision_pos _) (F.precision_lt_one _) (hq n) i j hij
  change unitChartTag ((F.data (φ n)).r j) = q n at htag
  have hdom := unitChartFrame_dominance (r := (F.data (φ n)).r j)
  rw [htag] at hdom
  exact hdom

/-- The positive least-aspect hypotheses yield one concrete critical
input whose positive terminal frames already lie in the bounded chart. -/
theorem exists_critical_input_in_unit_chart {γ β m : ℝ} (hm : 0 < m)
    (Hbase : FiniteBound γ β m)
    (Hcritical : ∀ δ : ℝ, 0 < δ → ¬ FiniteBound γ (β - δ) m)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E) :
    ∃ F : CriticalInput γ β m, ∀ n i j, 0 < (F.seq.data n).p i j →
      |((F.seq.data n).r j).im| ≤ |((F.seq.data n).r j).re| := by
  obtain ⟨F⟩ := exists_critical_sequence hm Hbase Hcritical Hbelow
  obtain ⟨G, hG⟩ := exists_critical_sequence_in_unit_chart F Hbase
  obtain ⟨τ, hτ0, hτup, s, hs, hlim⟩ := exists_critical_cap_level_limit G
  refine ⟨⟨criticalSequenceReindex G s hs, τ, hτ0, hτup, hlim⟩, ?_⟩
  intro n i j hij
  exact hG (s n) i j hij

end Submission.Obl.br3_selected_profile_affine_block_laws
