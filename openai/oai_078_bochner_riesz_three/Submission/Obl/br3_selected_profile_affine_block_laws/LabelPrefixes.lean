/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/LabelPrefixes.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/LabelPrefixes.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/LabelPrefixes.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MixedDataProfiles
import Submission.Obl.br3_selected_profile_affine_block_laws.CoordinateBounds
import Submission.Obl.br3_selected_profile_affine_block_laws.MixedInformation

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

section

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Since every finite grid datum is a function of the sample, using the
sample as particle makes conditional information exactly conditional entropy. -/
lemma gridInformation_id_eq_gridConditional (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d e : ℕ} (f : Ω → Fin d → ℤ) (g : Ω → Fin e → ℤ) :
    gridInformation μ id (finiteGridTag g) f = gridConditional μ f g := by
  unfold gridInformation gridConditional
  rw [information_symm μ Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete,
    information_eq_conditional]
  have hz := conditional_eq_zero_of_ae_recovery μ (finiteGridTag f)
    (fun ω => (id ω, finiteGridTag g ω)) Measurable.of_discrete
    (fun p => finiteGridTag f p.1) (Filter.Eventually.of_forall fun _ => rfl)
  rw [hz, sub_zero]

lemma gridConditional_self (μ : Measure Ω) {d : ℕ} (f : Ω → Fin d → ℤ) :
    gridConditional μ f f = 0 := by
  exact conditional_eq_zero_of_ae_recovery μ (finiteGridTag f) (finiteGridTag f)
    Measurable.of_discrete id (Filter.Eventually.of_forall fun _ => rfl)

/-- Joint real-depth grid refinements have the sum of the scalar capacities.
No estimate of the entropy of the exact particle labels is used. -/
lemma dataDepthGrid_joint_conditional_capacity (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (data : Ω → Fin d → ℝ) (x y : Fin d → ℝ) (hxy : ∀ i, x i ≤ y i) :
    gridConditional μ (dataDepthGrid ρ y data) (dataDepthGrid ρ x data) ≤
      (∑ i, (y i - x i)) * Real.log (1 / ρ) + (d : ℝ) * Real.log 2 := by
  let coarse := dataDepthGrid ρ x data
  have hinc := coordinate_increment_sum
    (finiteDataDepthProfile μ id (finiteGridTag coarse) ρ data)
    (Real.log 2 / Real.log (1 / ρ))
    (fun L i b hb => finiteDataDepthProfile_coordinate_increment μ id (finiteGridTag coarse)
      hρ hρ1 L i hb data) x y hxy
  have hℓ : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hself : gridInformation μ id (finiteGridTag coarse) coarse = 0 := by
    rw [gridInformation_id_eq_gridConditional, gridConditional_self]
  have hmain := hinc.2
  unfold finiteDataDepthProfile at hmain
  change gridInformation μ id (finiteGridTag coarse) (dataDepthGrid ρ y data) /
      Real.log (1 / ρ) - gridInformation μ id (finiteGridTag coarse) coarse /
      Real.log (1 / ρ) ≤ _ at hmain
  rw [hself, zero_div, sub_zero, gridInformation_id_eq_gridConditional] at hmain
  have hs : ∑ i : Fin d, (y i - x i + Real.log 2 / Real.log (1 / ρ)) =
      (∑ i, (y i - x i)) + (d : ℝ) * (Real.log 2 / Real.log (1 / ρ)) := by
    rw [Finset.sum_add_distrib]
    simp
  rw [hs] at hmain
  have hh := (div_le_iff₀ hℓ).mp hmain
  calc
    _ ≤ ((∑ i, (y i - x i)) + (d : ℝ) * (Real.log 2 / Real.log (1 / ρ))) *
        Real.log (1 / ρ) := hh
    _ = _ := by field_simp [hℓ.ne'] <;> ring

/-- The exact common time/orientation prefix at the matched label clock. -/
noncomputable def matchedLabelGrid (ρ m v : ℝ) (time normal : Ω → ℝ)
    (ω : Ω) : Fin 2 → ℤ :=
  dataDepthGrid ρ ![v, m * v] (fun ω => ![time ω, normal ω]) ω

lemma matchedLabelGrid_conditional_capacity (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ρ m a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) (hab : a ≤ b)
    (time normal : Ω → ℝ) :
    gridConditional μ (matchedLabelGrid ρ m b time normal)
      (matchedLabelGrid ρ m a time normal) ≤
      (1 + m) * (b - a) * Real.log (1 / ρ) + 2 * Real.log 2 := by
  have hh := dataDepthGrid_joint_conditional_capacity μ hρ hρ1
    (fun ω => ![time ω, normal ω]) ![a, m * a] ![b, m * b] (by
      intro i
      fin_cases i
      · exact hab
      · exact mul_le_mul_of_nonneg_left hab hm)
  change gridConditional μ (matchedLabelGrid ρ m b time normal)
    (matchedLabelGrid ρ m a time normal) ≤ _ at hh
  norm_num only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.cast_ofNat, Nat.cast_succ, Nat.cast_zero, zero_add] at hh
  convert hh using 1 <;> ring

lemma matchedLabelGrid_factors {ρ m a b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hm : 0 ≤ m) (hab : a ≤ b)
    (time normal : Ω → ℝ) :
    Function.FactorsThrough (finiteGridTag (matchedLabelGrid ρ m a time normal))
      (finiteGridTag (matchedLabelGrid ρ m b time normal)) := by
  apply dataDepthGrid_monotone_factors hρ hρ1
  intro i
  fin_cases i
  · exact hab
  · exact mul_le_mul_of_nonneg_left hab hm

end

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
