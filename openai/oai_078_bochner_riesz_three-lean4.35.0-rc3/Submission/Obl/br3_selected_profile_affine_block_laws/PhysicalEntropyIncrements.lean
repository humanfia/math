/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/PhysicalEntropyIncrements.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 4f318fa8331db569ae5f96df32cb75d5695cb7c0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/PhysicalEntropyIncrements.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 8690ffb1ec3ec3377ca7f4b89b5c7094ac264d80.
Source: Submission/Obl/br3_transport_of_cap_bounds/PhysicalEntropyIncrements.lean.
Relocated into o080 PhysicalProfile; prior provenance retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MixedDataProfiles

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

variable {Ω P A B : Type*} [MeasurableSpace Ω]
  [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]
  [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]

/-- Recording an already known parent alongside its child has no extra
conditional entropy. -/
lemma conditional_join_parent_eq (μ : Measure Ω) (parent : Ω → P) (child : Ω → A)
    (hp : Measurable parent) (hc : Measurable child) :
    conditional μ (fun ω => (parent ω, child ω)) parent = conditional μ child parent := by
  rw [conditional_chain μ hp hc hp]
  have hz := conditional_eq_zero_of_ae_recovery μ parent (fun ω => (child ω, parent ω))
    (hc.prodMk hp) Prod.snd (Filter.Eventually.of_forall (fun _ => rfl))
  rw [hz, add_zero]

lemma conditional_joint_common_parent_eq (μ : Measure Ω)
    (parent : Ω → P) (x : Ω → A) (y : Ω → B)
    (hp : Measurable parent) (hx : Measurable x) (hy : Measurable y) :
    conditional μ (fun ω => (parent ω, x ω)) (fun ω => (parent ω, y ω)) =
      conditional μ x (fun ω => (parent ω, y ω)) := by
  rw [conditional_chain μ hp hx (hp.prodMk hy)]
  have hz := conditional_eq_zero_of_ae_recovery μ parent
    (fun ω => (x ω, (parent ω, y ω))) (hx.prodMk (hp.prodMk hy))
    (fun q => q.2.1) (Filter.Eventually.of_forall (fun _ => rfl))
  rw [hz, add_zero]

/-- Common-parent conditional entropies are compared using only recovery
of the two JOINT observations, without charging the parent alphabet. -/
lemma abs_conditional_common_parent_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (parent : Ω → P) (x : Ω → A) (y : Ω → B)
    (hp : Measurable parent) (hx : Measurable x) (hy : Measurable y) :
    |conditional μ x parent - conditional μ y parent| ≤
      conditional μ (fun ω => (parent ω, x ω)) (fun ω => (parent ω, y ω)) +
      conditional μ (fun ω => (parent ω, y ω)) (fun ω => (parent ω, x ω)) := by
  have hf := conditional_comparison μ (hp.prodMk hx) hp (hp.prodMk hy)
  have hb := conditional_comparison μ (hp.prodMk hy) hp (hp.prodMk hx)
  rw [conditional_join_parent_eq μ parent x hp hx,
    conditional_join_parent_eq μ parent y hp hy] at hf hb
  have hfn := conditional_nonneg μ (hp.prodMk hx) (hp.prodMk hy)
  have hbn := conditional_nonneg μ (hp.prodMk hy) (hp.prodMk hx)
  exact abs_le.mpr ⟨by linarith only [hb, hfn], by linarith only [hf, hbn]⟩

/-- Changing a parent costs its recovery from the other parent. -/
lemma conditional_change_parent_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → P) (a : Ω → A) (b : Ω → B)
    (hx : Measurable x) (ha : Measurable a) (hb : Measurable b) :
    conditional μ x a - conditional μ x b ≤ conditional μ b a := by
  have htri := conditional_triangle μ hx hb ha
  have hswap := conditional_comp_injective μ hx (hb.prodMk ha) Prod.swap Prod.swap_injective
  have hmono := conditional_monotone μ hx ha hb
  change conditional μ x (fun ω => (a ω, b ω)) =
    conditional μ x (fun ω => (b ω, a ω)) at hswap
  rw [← hswap] at htri
  linarith only [htri, hmono]

lemma abs_conditional_change_parent_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → P) (a : Ω → A) (b : Ω → B)
    (hx : Measurable x) (ha : Measurable a) (hb : Measurable b) :
    |conditional μ x a - conditional μ x b| ≤ conditional μ b a + conditional μ a b := by
  have hf := conditional_change_parent_le μ x a b hx ha hb
  have hr := conditional_change_parent_le μ x b a hx hb ha
  have hn1 := conditional_nonneg μ hb ha
  have hn2 := conditional_nonneg μ ha hb
  exact abs_le.mpr ⟨by linarith only [hr, hn1], by linarith only [hf, hn2]⟩

/-- Retaining a common label in the child and parent charges exactly the
recovery cost of the remaining child. -/
lemma conditional_retain_common_eq (μ : Measure Ω) (label : Ω → P) (x : Ω → A) (y : Ω → B)
    (hl : Measurable label) (hx : Measurable x) (hy : Measurable y) :
    conditional μ (fun ω => (x ω, label ω)) (fun ω => (y ω, label ω)) =
      conditional μ x (fun ω => (y ω, label ω)) := by
  rw [conditional_chain μ hx hl (hy.prodMk hl)]
  have hz := conditional_eq_zero_of_ae_recovery μ label (fun ω => (y ω, label ω))
    (hy.prodMk hl) Prod.snd (Filter.Eventually.of_forall (fun _ => rfl))
  have hdup := conditional_comp_injective μ hx (hy.prodMk hl)
    (fun q => (q.2, q)) (fun a b h => congrArg Prod.snd h)
  change conditional μ x (fun ω => (label ω, (y ω, label ω))) =
    conditional μ x (fun ω => (y ω, label ω)) at hdup
  rw [hz, zero_add, hdup]

section Refinements

variable [Fintype Ω] [Nonempty Ω] [MeasurableSingletonClass Ω] {d : ℕ}

/-- A genuine deterministic physical refinement has conditional entropy
exactly equal to its full particle-information increment. Neither the
particle entropy nor the parent alphabet is bounded. -/
theorem finiteObservationDepthProfile_refinement_entropy (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → P) (label : Ω → A) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (L L' : Fin d → ℝ) (hL : ∀ j, L j ≤ L' j) (data : Ω → Fin d → ℝ)
    (hdata : Function.FactorsThrough data (fun ω => (particle ω, label ω))) :
    finiteObservationDepthProfile μ particle label ε data L' -
        finiteObservationDepthProfile μ particle label ε data L =
      conditional μ (finiteGridTag (dataDepthGrid ε L' data))
        (fun ω => (finiteGridTag (dataDepthGrid ε L data) ω, label ω)) / Real.log (1 / ε) := by
  let fine := finiteGridTag (dataDepthGrid ε L' data)
  let coarse := finiteGridTag (dataDepthGrid ε L data)
  letI : Nonempty (Finset.univ.image (dataDepthGrid ε L' data)) :=
    ⟨fine (Classical.choice inferInstance)⟩
  have hz : conditional μ fine (fun ω => (particle ω, (coarse ω, label ω))) = 0 := by
    apply conditional_eq_zero_of_factorsThrough μ _ _ Measurable.of_discrete
    intro ω ω' h
    apply Subtype.ext
    have hd := hdata (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2)
    exact congrArg (fun q : Fin d → ℝ => fun j => scalarDepthBin ε (L' j) (q j)) hd
  have hinc := information_increment_of_coarsening μ particle fine coarse label
    (dataDepthGrid_monotone_factors hε hε1 L L' hL data)
  have heq : information μ particle fine (fun ω => (coarse ω, label ω)) =
      conditional μ fine (fun ω => (coarse ω, label ω)) := by
    rw [information_symm μ (Measurable.of_discrete : Measurable particle)
      (Measurable.of_discrete : Measurable fine)
      (Measurable.of_discrete : Measurable (fun ω => (coarse ω, label ω))),
      information_eq_conditional, hz, sub_zero]
  rw [heq] at hinc
  calc
    _ = (information μ particle fine label - information μ particle coarse label) /
        Real.log (1 / ε) := by
      simp only [finiteObservationDepthProfile_eq, finiteDataDepthProfile, gridInformation]
      ring
    _ = _ := congrArg (fun q => q / Real.log (1 / ε)) hinc

end Refinements

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
