/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CoherenceMass.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CoherencePartition
import Submission.Lib.BR3ApertureCoherence.AngleBins

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset MeasureTheory
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum Submission.Lib.BR3RateModel
open Submission.Lib.BR3ApertureCoherence
open Submission.Lib.BR3PacketFinite.Information (tableMeasure conditional information)
open Submission.Obl.br3_isotropic_uniform_rate_gap

namespace PhysicalCoherencePair

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {γ ρ b e t L : ℝ}

noncomputable def dependence (F : PhysicalCoherencePair γ ρ b e t L Ω) : ℝ :=
  information (tableMeasure F.pair.p) F.pair.left F.pair.right F.pair.particle -
    conditional (tableMeasure F.pair.p) F.pair.time F.pair.particle

noncomputable def angleSine (F : PhysicalCoherencePair γ ρ b e t L Ω) (ω : Ω) : ℝ :=
  |(F.pair.rightFrame (F.pair.right ω) / F.pair.leftFrame (F.pair.left ω)).im|

theorem angleSine_le_one (F : PhysicalCoherencePair γ ρ b e t L Ω) (ω : Ω) : F.angleSine ω ≤ 1 := by
  exact (Complex.abs_im_le_norm _).trans_eq (by simp [F.pair.right_unit, F.pair.left_unit])

theorem angleSine_eq_star (F : PhysicalCoherencePair γ ρ b e t L Ω) (ω : Ω) :
    F.angleSine ω = |(F.pair.rightFrame (F.pair.right ω) * star (F.pair.leftFrame (F.pair.left ω))).im| := by
  have hR : F.pair.leftFrame (F.pair.left ω) ≠ 0 := by
    intro h
    have hh := F.pair.left_unit (F.pair.left ω)
    simp only [h, norm_zero] at hh
    exact zero_ne_one hh
  have hmul : F.pair.leftFrame (F.pair.left ω) * star (F.pair.leftFrame (F.pair.left ω)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', F.pair.left_unit]
    norm_num
  have hdiv : F.pair.rightFrame (F.pair.right ω) / F.pair.leftFrame (F.pair.left ω) =
      F.pair.rightFrame (F.pair.right ω) * star (F.pair.leftFrame (F.pair.left ω)) := by
    apply (div_eq_iff hR).mpr
    rw [mul_assoc, mul_comm (star _) _, hmul, mul_one]
  unfold angleSine
  rw [hdiv]

abbrev AngleBandAlphabet (E ξ : ℝ) := Option (Fin (⌊E / ξ⌋₊ + 1))

noncomputable def angleTag (F : PhysicalCoherencePair γ ρ b e t L Ω) (E ξ : ℝ) :
    Ω → AngleBandAlphabet E ξ := fun ω => angleBandTag ρ E ξ (F.angleSine ω)

/-- The fixed-band obstruction after applying the finite rate to both
actual new apertures. The right side is the sum of two nonnegative cap
deficits whenever the same bound also applies to the originals. -/
theorem band_defect (F : PhysicalCoherencePair γ ρ b e t L Ω)
    {β κ d ξ error : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (Hbound : ∀ G : ApertureData ρ t L, ∀ h : ℝ,
      CapMassBound ρ γ L G.μ G.V G.A₀ h → G.score γ ≤ h + β * t + κ)
    (hd : 0 ≤ d) (hde : d ≤ e) (hgap : 0 ≤ d + ξ) (hbi : 0 ≤ b + e - d - ξ)
    (hupper : ∀ ω, 0 < F.pair.p ω → F.angleSine ω ≤ ρ ^ d)
    (hlower : ∀ ω, 0 < F.pair.p ω → ρ ^ (d + ξ) ≤ F.angleSine ω)
    (hdep : F.dependence ≤ error) :
    2 * γ * (e - d) ≤
      (F.level + β * t + κ - F.leftScore) + (F.level + β * t + κ - F.rightScore) + (1 + γ) * ξ +
        (Real.log (11 ^ 4 : ℕ) + 2 * Real.log (242 * 101 ^ 4 : ℕ) + error) / Real.log (1 / ρ) := by
  have hc := F.pair.common_score_le_of_aperture_bound hρ hρ1 Hbound F.shape.1 hd (by linarith [F.shape.2.2])
    F.V F.A F.clock F.clock_injective F.clock_range F.clock_sep F.norm F.velocity F.position F.cap
  have hi := F.pair.intersection_score_le_of_aperture_bound hρ hρ1 Hbound hbi hgap F.shape.2.2
    F.V F.A F.clock F.clock_injective F.clock_range F.clock_sep F.norm F.velocity F.position F.cap
  have hleft : F.level + β * t - (F.level + β * t - F.leftScore) ≤ F.pair.score (apertureWeight γ b (b + e)) F.pair.left := by
    change _ ≤ F.leftScore
    linarith
  have hright : F.level + β * t - (F.level + β * t - F.rightScore) ≤ F.pair.score (apertureWeight γ b (b + e)) F.pair.right := by
    change _ ≤ F.rightScore
    linarith
  have hdependence : information (tableMeasure F.pair.p) F.pair.left F.pair.right F.pair.particle ≤
      conditional (tableMeasure F.pair.p) F.pair.time F.pair.particle + error := by
    change _ - _ ≤ _ at hdep
    linarith only [hdep]
  have hh := F.pair.angle_band_defect hρ hρ1 hd hde
    (fun ω hω => by rw [← F.angleSine_eq_star ω]; exact hupper ω hω)
    hlower hdependence hleft hright hc hi
  linarith only [hh]

/-- Sum the actual angular classes. Conditioning pays the partition
entropy; no lower bound on any individual class mass is used. -/
theorem angle_event_mass_bound (F : PhysicalCoherencePair γ ρ b e t L Ω)
    {β κ E ξ error : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 ≤ γ)
    (hξ : 0 < ξ) (hE : E ≤ e) (hwidth : E + ξ ≤ e)
    (Hbound : ∀ G : ApertureData ρ t L, ∀ h : ℝ,
      CapMassBound ρ γ L G.μ G.V G.A₀ h → G.score γ ≤ h + β * t + κ)
    (hdep : ∀ (j : Fin (⌊E / ξ⌋₊ + 1))
      (hj : 0 < fiberMass F.pair.p (F.angleTag E ξ) (some j)),
      (F.condition (F.angleTag E ξ) (some j) hρ hρ1 hj).dependence ≤
        error + Real.log (1 / fiberMass F.pair.p (F.angleTag E ξ) (some j))) :
    (2 * γ * (e - E) - ((1 + γ) * ξ +
        (Real.log (11 ^ 4 : ℕ) + 2 * Real.log (242 * 101 ^ 4 : ℕ) + error) / Real.log (1 / ρ))) *
      (∑ ω, if ρ ^ E ≤ F.angleSine ω then F.pair.p ω else 0) ≤
      (F.level + β * t - F.leftScore) + (F.level + β * t - F.rightScore) + 2 * κ +
        9 * Real.log (Fintype.card (AngleBandAlphabet E ξ)) / Real.log (1 / ρ) := by
  classical
  let tag := F.angleTag E ξ
  let π := fiberMass F.pair.p tag
  let P := fun j => F.component tag j hρ hρ1
  let deficit := fun j => ((P j).level + β * t + κ - (P j).leftScore) +
    ((P j).level + β * t + κ - (P j).rightScore)
  let B : Finset (AngleBandAlphabet E ξ) := univ.filter (fun j => j ≠ none)
  have hπ (j : AngleBandAlphabet E ξ) : 0 ≤ π j := fiberMass_nonneg F.pair.p tag F.pair.nonneg j
  have hπ1 : ∑ j, π j = 1 := (conditional_cell_mass_sum F.pair.p tag).trans F.pair.prob
  have hd (j : AngleBandAlphabet E ξ) : 0 ≤ deficit j := by
    dsimp only [deficit]
    have hl := (P j).leftScore_le hρ hρ1 Hbound
    have hr := (P j).rightScore_le hρ hρ1 Hbound
    linarith only [hl, hr]
  have hbudget := F.component_deficit_budget tag hρ hρ1 β κ
  have hent := Obs.ent_le_log_of_card F.pair.nonneg F.pair.prob tag
    (N := (Fintype.card (AngleBandAlphabet E ξ) : ℝ))
    (by exact_mod_cast Finset.card_le_univ _)
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hbgt : ∑ j, π j * deficit j ≤
      (F.level + β * t - F.leftScore) + (F.level + β * t - F.rightScore) + 2 * κ +
        8 * Real.log (Fintype.card (AngleBandAlphabet E ξ)) / Real.log (1 / ρ) := by
    have he := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hent (by norm_num : (0 : ℝ) ≤ 8)) hell.le
    exact hbudget.trans (add_le_add le_rfl he)
  have hband (j : AngleBandAlphabet E ξ) (hjB : j ∈ B) (hj : 0 < π j) :
      2 * γ * (e - E) ≤ deficit j + ((1 + γ) * ξ +
        (Real.log (11 ^ 4 : ℕ) + 2 * Real.log (242 * 101 ^ 4 : ℕ) + error) / Real.log (1 / ρ)) +
        Real.log (1 / π j) / Real.log (1 / ρ) := by
    have hjne : j ≠ none := (mem_filter.mp hjB).2
    obtain ⟨j, rfl⟩ := Option.ne_none_iff_exists'.mp hjne
    let Q := F.condition tag (some j) hρ hρ1 hj
    have hsame : P (some j) = Q := dif_pos hj
    have hgeometry (ω : Ω) (hω : 0 < Q.pair.p ω) :
        0 ≤ (j.val : ℝ) * ξ ∧ (j.val : ℝ) * ξ ≤ E ∧
          ρ ^ ((j.val : ℝ) * ξ + ξ) ≤ Q.angleSine ω ∧ Q.angleSine ω ≤ ρ ^ ((j.val : ℝ) * ξ) := by
      have hh := (condLaw_pos_iff F.pair.p tag (some j) hj ω).mp hω
      exact angleBandTag_geometry hρ hρ1 hξ (F.angleSine_le_one ω) j hh.1
    have hsumpos : 0 < ∑ ω, Q.pair.p ω := by rw [Q.pair.prob]; norm_num
    obtain ⟨ω₀, _, hω₀⟩ := (sum_pos_iff_of_nonneg (fun ω _ => Q.pair.nonneg ω)).mp hsumpos
    have hg₀ := hgeometry ω₀ hω₀
    have hde : (j.val : ℝ) * ξ ≤ e := hg₀.2.1.trans hE
    have hnonneg : 0 ≤ (j.val : ℝ) * ξ := mul_nonneg (Nat.cast_nonneg _) hξ.le
    have hh := Q.band_defect hρ hρ1 Hbound hnonneg hde (by positivity)
      (by linarith [F.shape.1, hwidth, hg₀.2.1])
      (fun ω hω => (hgeometry ω hω).2.2.2) (fun ω hω => (hgeometry ω hω).2.2.1) (hdep j hj)
    have hgain : 2 * γ * (e - E) ≤ 2 * γ * (e - (j.val : ℝ) * ξ) :=
      mul_le_mul_of_nonneg_left (by linarith [hg₀.2.1]) (by positivity)
    dsimp only [deficit]
    rw [hsame]
    dsimp only [π, tag] at *
    linear_combination (norm := ring_nf) hh + hgain
    norm_num
  have hh := weighted_band_mass_bound π deficit hπ hπ1 hd B hell hbgt hband
  have hevent : (∑ j ∈ B, π j) = ∑ ω, if ρ ^ E ≤ F.angleSine ω then F.pair.p ω else 0 := by
    have hm := sum_fiberMass_mul_all F.pair.p tag (fun j => if j ≠ none then (1 : ℝ) else 0)
    rw [sum_filter]
    simpa only [mul_ite, mul_one, mul_zero, tag, angleTag, angleBandTag_ne_none_iff] using hm
  rw [hevent] at hh
  convert hh using 1 <;> ring

end PhysicalCoherencePair

end Submission.Obl.br3_selected_profile_affine_block_laws
