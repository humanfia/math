/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/LevelBounds.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0448, commit 46fd597623c5.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/LevelBounds.lean.
The source includes the work of x0291 and the attributed x0237 standardization adapters.
Relocated to o134 by x0483; the imports and namespace now belong to this obligation.
-/

import Submission.Lib.BR3RateModel
import Submission.Lib.BR3DepthProfiles
import Submission.Obl.br3_regular_time_mesh_transfer.CrudeBound

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3RateModel Submission.Lib.BR3DepthProfiles

/-- The accepted separated-time estimate controls the negative part of the
transport information without dependence on either finite alphabet. -/
theorem finite_cap_logTransport_lower_bound {γ ρ a : ℝ}
    (F : FiniteCapData γ ρ a) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    -2 * (Real.log (1 / ρ) + Real.log 2) ≤ logTransport F.p F.μ F.ν F.c := by
  have hs := Submission.Obl.br3_regular_time_mesh_transfer.score_le_two
    F.p F.c hρ hρ1 F.nonneg F.prob (fun j => (F.time j).1) F.sep
  have hs' : -logTransport F.p F.μ F.ν F.c / Real.log (1 / ρ) ≤
      2 + 2 * Real.log 2 / Real.log (1 / ρ) := by
    simpa only [Submission.Obl.br3_regular_time_mesh_transfer.score,
      logTransport, F.row, F.col] using hs
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hh := (div_le_iff₀ hell).mp hs'
  rw [add_mul, div_mul_cancel₀ _ hell.ne'] at hh
  linarith

/-- A near-extremizer's supplied cap level is bounded above independently
of its finite alphabets. -/
theorem finite_cap_level_upper_bound {γ ρ a : ℝ}
    (F : FiniteCapData γ ρ a) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    F.h ≤ (1 - γ) * a + 2 + 2 * Real.log 2 / Real.log (1 / ρ) - F.excess := by
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hl := div_le_div_of_nonneg_right (finite_cap_logTransport_lower_bound F hρ hρ1) hell.le
  have heq : (-2 * (Real.log (1 / ρ) + Real.log 2)) / Real.log (1 / ρ) =
      -2 - 2 * Real.log 2 / Real.log (1 / ρ) := by
    field_simp
    ring
  rw [heq] at hl
  dsimp [FiniteCapData.excess]
  linarith

/-- Apply the accepted sixteen-cap covering bound at horizon one. -/
theorem finite_cap_level_lower_bound {γ ρ a : ℝ}
    (F : FiniteCapData γ ρ a) (hρ : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 ≤ a) :
    -Real.log 16 / Real.log (1 / ρ) ≤ F.h := by
  have hμ (i : Fin F.n) : 0 ≤ F.μ i := by
    rw [F.row]
    exact sum_nonneg fun j _ => F.nonneg i j
  have hμsum : (∑ i, F.μ i) = 1 := by simpa only [F.row] using F.prob
  have hcap : CapMassBound ρ γ 1 F.μ F.V F.A₀ F.h := by
    intro B A R Z W hB hBA hA hR
    exact F.cap B A R Z W hB hBA (hA.trans (by linarith)) hR
  simpa only [neg_div] using
    Submission.Obl.br3_regular_time_mesh_transfer.cap_level_lower
      hρ hρ1 F.μ F.V F.A₀ hμ hμsum F.norm hcap

/-- The cap levels of a critical witness sequence have a finite,
nonnegative subsequential limit. -/
theorem exists_critical_cap_level_limit {γ β m : ℝ} (F : CriticalSequence γ β m) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ (1 - γ) * m + 2 - β ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧
        Tendsto (fun l => (F.data (s l)).h) atTop (𝓝 τ) := by
  let U := (1 - γ) * m + 2 - β
  have hlog := log_precision_tendsto F.precision_pos F.precision_tendsto
  have hsmall : Tendsto (fun l => 2 * Real.log 2 / Real.log (1 / F.ρ l))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog
  have hlow : Tendsto (fun l => -Real.log 16 / Real.log (1 / F.ρ l))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog
  have hupper : Tendsto (fun l => (1 - γ) * F.a l + 2 +
      2 * Real.log 2 / Real.log (1 / F.ρ l) - (F.data l).excess) atTop (𝓝 U) := by
    simpa [U] using (((tendsto_const_nhds.mul F.aspect_tendsto).add
      tendsto_const_nhds).add hsmall).sub F.excess_tendsto
  have hLo (l : ℕ) := finite_cap_level_lower_bound (F.data l) (F.precision_pos l)
    (F.precision_lt_one l) (F.aspect_pos l).le
  have hHi (l : ℕ) := finite_cap_level_upper_bound (F.data l) (F.precision_pos l)
    (F.precision_lt_one l)
  have hmem : ∀ᶠ l in atTop, (F.data l).h ∈ Set.Icc (-1) (U + 1) := by
    filter_upwards [hlow.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0)),
      hupper.eventually (gt_mem_nhds (by linarith : U < U + 1))] with l hl hu
    exact ⟨hl.le.trans (hLo l), (hHi l).trans hu.le⟩
  obtain ⟨τ, _, s, hs, hτ⟩ := isCompact_Icc.tendsto_subseq' hmem.frequently
  refine ⟨τ, ?_, ?_, s, hs, hτ⟩
  · exact le_of_tendsto_of_tendsto (hlow.comp hs.tendsto_atTop) hτ
      (Eventually.of_forall fun l => hLo (s l))
  · exact le_of_tendsto_of_tendsto hτ (hupper.comp hs.tendsto_atTop)
      (Eventually.of_forall fun l => hHi (s l))

/-- Reindexing retains the actual finite configurations and all three limits. -/
def criticalSequenceReindex {γ β m : ℝ} (F : CriticalSequence γ β m)
    (s : ℕ → ℕ) (hs : StrictMono s) : CriticalSequence γ β m where
  ρ := fun l => F.ρ (s l)
  a := fun l => F.a (s l)
  data := fun l => F.data (s l)
  precision_pos := fun l => F.precision_pos (s l)
  precision_lt_one := fun l => F.precision_lt_one (s l)
  precision_tendsto := F.precision_tendsto.comp hs.tendsto_atTop
  aspect_pos := fun l => F.aspect_pos (s l)
  aspect_le := fun l => F.aspect_le (s l)
  aspect_tendsto := F.aspect_tendsto.comp hs.tendsto_atTop
  excess_tendsto := F.excess_tendsto.comp hs.tendsto_atTop

/-- The finite starting input, selected before homogeneous profiles or traces. -/
structure CriticalInput (γ β m : ℝ) where
  seq : CriticalSequence γ β m
  τ : ℝ
  level_nonneg : 0 ≤ τ
  level_upper : τ ≤ (1 - γ) * m + 2 - β
  level_tendsto : Tendsto (fun l => (seq.data l).h) atTop (𝓝 τ)

theorem exists_critical_input {γ β m : ℝ} (hm : 0 < m)
    (Hbase : FiniteBound γ β m)
    (Hcritical : ∀ δ : ℝ, 0 < δ → ¬ FiniteBound γ (β - δ) m)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m →
      ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E) :
    Nonempty (CriticalInput γ β m) := by
  obtain ⟨F⟩ := exists_critical_sequence hm Hbase Hcritical Hbelow
  obtain ⟨τ, hτ0, hτup, s, hs, hlim⟩ := exists_critical_cap_level_limit F
  exact ⟨⟨criticalSequenceReindex F s hs, τ, hτ0, hτup, hlim⟩⟩

end Submission.Obl.br3_selected_profile_affine_block_laws
