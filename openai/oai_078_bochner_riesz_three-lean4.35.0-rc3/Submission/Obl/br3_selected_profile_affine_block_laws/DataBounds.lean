/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/DataBounds.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/DataBounds.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 498fcf6cac4ae18827cb8f6d7c6ad88edd726f24.
Source: Submission/Obl/br3_transport_of_cap_bounds/DataBounds.lean.
Relocated into o080; original provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.DataProfiles

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

lemma floor_abs_le_nat {x : ℝ} (N : ℕ) (hx : |x| ≤ (N : ℝ)) :
    |⌊x⌋| ≤ (N : ℤ) := by
  exact abs_le.mpr ⟨Int.le_floor.mpr (by exact_mod_cast (abs_le.mp hx).1),
    by simpa using Int.floor_mono (abs_le.mp hx).2⟩

lemma finite_grid_image_card_le {Ω : Type*} [Fintype Ω] {d : ℕ}
    (f : Ω → Fin d → ℤ) (N : ℕ) (hf : ∀ ω k, |f ω k| ≤ (N : ℤ)) :
    (Finset.univ.image f).card ≤ (2 * N + 1) ^ d := by
  have hsub : Finset.univ.image f ⊆ integerGridNeighbors (0 : Fin d → ℤ) N := by
    intro q hq
    obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hq
    apply mem_integerGridNeighbors_of_abs_le
    intro k
    simpa only [Pi.zero_apply, sub_zero] using hf ω k
  simpa only [card_integerGridNeighbors] using Finset.card_le_card hsub

section

variable {Ω I J : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

lemma finite_mutualInformation_eq_information_unit (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → I) (Y : Ω → J) :
    mutualInformation μ X Y = information μ X Y (fun _ => ()) := by
  have hX := entropy_comp_injective μ (Measurable.of_discrete : Measurable X)
    (fun x : I => (x, ())) (fun _ _ h => congrArg Prod.fst h)
  have hY := entropy_comp_injective μ (Measurable.of_discrete : Measurable Y)
    (fun y : J => (y, ())) (fun _ _ h => congrArg Prod.fst h)
  have hXY := entropy_comp_injective μ
    (Measurable.of_discrete : Measurable (fun ω => (X ω, Y ω)))
    (fun p : I × J => (p.1, p.2, ())) (by
      intro a b h
      exact Prod.ext (congrArg (fun q : I × J × Unit => q.1) h)
        (congrArg (fun q : I × J × Unit => q.2.1) h))
  simp only [Function.comp_def] at hX hY hXY
  unfold mutualInformation information
  rw [hX, hY, hXY, entropy_const μ ()]
  ring

lemma finite_mutualInformation_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → I) (Y : Ω → J) :
    0 ≤ mutualInformation μ X Y ∧ mutualInformation μ X Y ≤ entropy μ Y := by
  constructor
  · rw [finite_mutualInformation_eq_information_unit]
    exact information_nonneg μ Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  · have hn := conditional_nonneg μ (Measurable.of_discrete : Measurable Y)
      (Measurable.of_discrete : Measurable X)
    rw [conditional, entropy_swap μ (Measurable.of_discrete : Measurable Y)
      (Measurable.of_discrete : Measurable X)] at hn
    unfold mutualInformation
    linarith

lemma gridInformation_nonneg (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} (f : Ω → Fin d → ℤ) :
    0 ≤ gridInformation μ particle Z f :=
  information_nonneg μ Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete

/-- A bounded grid observation bounds particle information independently
of the number of exact particles and labels. -/
lemma gridInformation_le_log_of_grid_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} (f : Ω → Fin d → ℤ) (N : ℕ)
    (hbound : ∀ᵐ ω ∂μ, ∀ k, |f ω k| ≤ (N : ℤ)) :
    gridInformation μ particle Z f ≤ Real.log (((2 * N + 1) ^ d : ℕ) : ℝ) := by
  let : Nonempty (Finset.univ.image f) := ⟨finiteGridTag f (Classical.choice inferInstance)⟩
  have hinfo : gridInformation μ particle Z f ≤ conditional μ (finiteGridTag f) Z := by
    unfold gridInformation
    rw [information_symm μ Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete,
      information_eq_conditional]
    exact sub_le_self _ (conditional_nonneg μ Measurable.of_discrete Measurable.of_discrete)
  apply hinfo.trans (conditional_le_grid_ambiguity μ (finiteGridTag f) Z
    Subtype.val (fun _ => (0 : Fin d → ℤ)) Subtype.val_injective N ?_)
  filter_upwards [hbound] with ω hω k
  change |f ω k - (0 : ℤ)| ≤ (N : ℤ)
  simpa only [sub_zero] using hω k

lemma finiteDataDepthProfile_zero_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (data : Ω → Fin d → ℝ) (N : ℕ)
    (hbound : ∀ᵐ ω ∂μ, ∀ k, |data ω k| ≤ (N : ℝ)) :
    0 ≤ finiteDataDepthProfile μ particle Z ρ data 0 ∧
      finiteDataDepthProfile μ particle Z ρ data 0 ≤
        Real.log (((2 * N + 1) ^ d : ℕ) : ℝ) / Real.log (1 / ρ) := by
  have hℓ : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hb : ∀ᵐ ω ∂μ, ∀ k, |dataDepthGrid ρ 0 data ω k| ≤ (N : ℤ) := by
    filter_upwards [hbound] with ω hω k
    simpa only [dataDepthGrid, Pi.zero_apply, scalarDepthBin, parameterDepthLevel_zero,
      pow_zero, one_mul] using floor_abs_le_nat N (hω k)
  exact ⟨div_nonneg (gridInformation_nonneg μ particle Z _) hℓ.le,
    div_le_div_of_nonneg_right (gridInformation_le_log_of_grid_bound μ particle Z _ N hb) hℓ.le⟩

/-- Bounded physical data supply the anchor required by profile compactness
at every precision with log(1/rho) at least one. -/
lemma finiteDataDepthProfile_zero_abs_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hℓ : 1 ≤ Real.log (1 / ρ))
    (data : Ω → Fin d → ℝ) (N : ℕ)
    (hbound : ∀ᵐ ω ∂μ, ∀ k, |data ω k| ≤ (N : ℝ)) :
    |finiteDataDepthProfile μ particle Z ρ data 0| ≤
      Real.log (((2 * N + 1) ^ d : ℕ) : ℝ) := by
  have hh := finiteDataDepthProfile_zero_bounds μ particle Z hρ hρ1 data N hbound
  have hlog : 0 ≤ Real.log (((2 * N + 1) ^ d : ℕ) : ℝ) := by
    apply Real.log_nonneg
    have hp : 0 < (2 * N + 1) ^ d := by positivity
    exact_mod_cast (Nat.succ_le_of_lt hp)
  rw [abs_of_nonneg hh.1]
  apply hh.2.trans
  exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hℓ)).mpr
    (le_mul_of_one_le_right hlog hℓ)

/-- The full profile has a bounded anchor when the initial label alphabet
is bounded, independently of the exact particle alphabet. -/
lemma finiteObservationDepthProfile_zero_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (data : Ω → Fin d → ℝ) (N K : ℕ)
    (hcard : Fintype.card J ≤ K)
    (hbound : ∀ᵐ ω ∂μ, ∀ k, |data ω k| ≤ (N : ℝ)) :
    0 ≤ finiteObservationDepthProfile μ particle Z ρ data 0 ∧
      finiteObservationDepthProfile μ particle Z ρ data 0 ≤
        (Real.log (((2 * N + 1) ^ d : ℕ) : ℝ) + Real.log K) / Real.log (1 / ρ) := by
  let : Nonempty J := ⟨Z (Classical.choice inferInstance)⟩
  have hℓ : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hlabel : mutualInformation μ particle Z ≤ Real.log K := by
    calc
      _ ≤ entropy μ Z := (finite_mutualInformation_bounds μ particle Z).2
      _ ≤ Real.log (Fintype.card J) := entropy_le_log_card μ Z
      _ ≤ _ := Real.log_le_log (by exact_mod_cast (Fintype.card_pos (α := J)))
        (by exact_mod_cast hcard)
  constructor
  · exact div_nonneg (finite_mutualInformation_bounds μ particle
      (fun ω => (finiteGridTag (dataDepthGrid ρ 0 data) ω, Z ω))).1 hℓ.le
  · rw [finiteObservationDepthProfile_eq]
    have hd := (finiteDataDepthProfile_zero_bounds μ particle Z hρ hρ1 data N hbound).2
    have hl := div_le_div_of_nonneg_right hlabel hℓ.le
    rw [add_div]
    linarith

end

end Submission.Obl.br3_selected_profile_affine_block_laws
