/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/GridInformation.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/GridInformation.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 498fcf6cac4ae18827cb8f6d7c6ad88edd726f24.
Source: Submission/Obl/br3_transport_of_cap_bounds/GridInformation.lean.
Relocated into o080; original provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.InterceptCounts
import Submission.Lib.BR3PacketFinite.CoarseLabels
import Submission.Lib.BR3PacketFinite.InformationRepayment

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open MeasureTheory
open scoped BigOperators Classical

/-- Finite output labels whose decoded grid vectors lie in a fixed
neighborhood of a decoded coarse label. -/
noncomputable def gridLabelList {S T : Type*} [Fintype S] {d : ℕ}
    (decodeX : S → Fin d → ℤ) (decodeY : T → Fin d → ℤ) (N : ℕ) (y : T) : Finset S :=
  Finset.univ.filter (fun x => ∀ k, |decodeX x k - decodeY y k| ≤ (N : ℤ))

lemma card_gridLabelList_le {S T : Type*} [Fintype S] {d : ℕ}
    (decodeX : S → Fin d → ℤ) (decodeY : T → Fin d → ℤ)
    (hX : Function.Injective decodeX) (N : ℕ) (y : T) :
    (gridLabelList decodeX decodeY N y).card ≤ (2 * N + 1) ^ d := by
  have hsub : (gridLabelList decodeX decodeY N y).image decodeX ⊆
      integerGridNeighbors (decodeY y) N := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    exact mem_integerGridNeighbors_of_abs_le (Finset.mem_filter.mp hx).2
  calc
    _ = ((gridLabelList decodeX decodeY N y).image decodeX).card :=
      (Finset.card_image_of_injective _ hX).symm
    _ ≤ (integerGridNeighbors (decodeY y) N).card := Finset.card_le_card hsub
    _ = _ := card_integerGridNeighbors _ _

section FiniteObservations

variable {Ω S T I J : Type*}
  [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S]
  [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

/-- Bounded geometric ambiguity gives an entropy error on the actual law,
including when the geometry is asserted only almost everywhere. -/
lemma conditional_le_grid_ambiguity (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (Y : Ω → T) {d : ℕ}
    (decodeX : S → Fin d → ℤ) (decodeY : T → Fin d → ℤ)
    (hX : Function.Injective decodeX) (N : ℕ)
    (hclose : ∀ᵐ ω ∂μ, ∀ k, |decodeX (X ω) k - decodeY (Y ω) k| ≤ (N : ℤ)) :
    Submission.Lib.BR3PacketFinite.Information.conditional μ X Y ≤
      Real.log (((2 * N + 1) ^ d : ℕ) : ℝ) := by
  apply Submission.Lib.BR3PacketFinite.Information.conditional_le_log_of_ae_lists μ X Y
    (gridLabelList decodeX decodeY N) (by positivity)
  · filter_upwards [hclose] with ω hω
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩
  · exact card_gridLabelList_le decodeX decodeY hX N

lemma entropy_difference_le_grid_ambiguity (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (Y : Ω → T) {d : ℕ}
    (decodeX : S → Fin d → ℤ) (decodeY : T → Fin d → ℤ)
    (hX : Function.Injective decodeX) (N : ℕ)
    (hclose : ∀ᵐ ω ∂μ, ∀ k, |decodeX (X ω) k - decodeY (Y ω) k| ≤ (N : ℤ)) :
    Submission.Lib.BR3PacketFinite.Information.entropy μ X -
      Submission.Lib.BR3PacketFinite.Information.entropy μ Y ≤
      Real.log (((2 * N + 1) ^ d : ℕ) : ℝ) := by
  have hc := conditional_le_grid_ambiguity μ X Y decodeX decodeY hX N hclose
  have hn := Submission.Lib.BR3PacketFinite.Information.conditional_nonneg μ
    (Measurable.of_discrete : Measurable Y) (Measurable.of_discrete : Measurable X)
  rw [Submission.Lib.BR3PacketFinite.Information.conditional,
    ← Submission.Lib.BR3PacketFinite.Information.entropy_swap μ
      (Measurable.of_discrete : Measurable X) (Measurable.of_discrete : Measurable Y)] at hn
  unfold Submission.Lib.BR3PacketFinite.Information.conditional at hc
  linarith

/-- A geometric observation replacement costs the same fixed logarithmic
amount in conditional information, under any further finite conditioning. -/
lemma information_difference_le_grid_ambiguity (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) (X : Ω → S) (Y : Ω → T) {d : ℕ}
    (decodeX : S → Fin d → ℤ) (decodeY : T → Fin d → ℤ)
    (hX : Function.Injective decodeX) (N : ℕ)
    (hclose : ∀ᵐ ω ∂μ, ∀ k, |decodeX (X ω) k - decodeY (Y ω) k| ≤ (N : ℤ)) :
    Submission.Lib.BR3PacketFinite.Information.information μ particle X Z -
      Submission.Lib.BR3PacketFinite.Information.information μ particle Y Z ≤
      Real.log (((2 * N + 1) ^ d : ℕ) : ℝ) := by
  have hcomp := Submission.Lib.BR3PacketFinite.Information.information_comparison μ
    (Measurable.of_discrete : Measurable particle) (Measurable.of_discrete : Measurable X)
    (Measurable.of_discrete : Measurable Y) (Measurable.of_discrete : Measurable Z)
  exact hcomp.trans (conditional_le_grid_ambiguity μ X (fun ω => (Y ω, Z ω))
    decodeX (fun y : T × J => decodeY y.1) hX N hclose)

lemma abs_information_difference_le_grid_ambiguity [Nonempty T]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) (X : Ω → S) (Y : Ω → T) {d : ℕ}
    (decodeX : S → Fin d → ℤ) (decodeY : T → Fin d → ℤ)
    (hX : Function.Injective decodeX) (hY : Function.Injective decodeY) (N : ℕ)
    (hclose : ∀ᵐ ω ∂μ, ∀ k, |decodeX (X ω) k - decodeY (Y ω) k| ≤ (N : ℤ)) :
    |Submission.Lib.BR3PacketFinite.Information.information μ particle X Z -
      Submission.Lib.BR3PacketFinite.Information.information μ particle Y Z| ≤
      Real.log (((2 * N + 1) ^ d : ℕ) : ℝ) := by
  have h1 := information_difference_le_grid_ambiguity μ particle Z X Y decodeX decodeY hX N hclose
  have hreverse : ∀ᵐ ω ∂μ, ∀ k, |decodeY (Y ω) k - decodeX (X ω) k| ≤ (N : ℤ) := by
    filter_upwards [hclose] with ω hω k
    simpa only [abs_sub_comm] using hω k
  have h2 := information_difference_le_grid_ambiguity μ particle Z Y X decodeY decodeX hY N hreverse
  rw [abs_le]
  exact ⟨by linarith, h1⟩

end FiniteObservations

end Submission.Obl.br3_selected_profile_affine_block_laws
